#ifndef KS_ACTIVE_PARTS_HPP
#define KS_ACTIVE_PARTS_HPP
// 056bd. Canonical internal extra pairs in one side of the active problem.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Mask = unsigned;
using Pattern = __uint128_t;
inline Mask bit(int i) { return Mask(1)<<i; }
inline int first(Mask t) { return __builtin_ctz(t); }
inline int size_of(Mask t) { return __builtin_popcount(t); }
inline Pattern token(int i) { return Pattern(1)<<(127-i); }
inline int first_token(Pattern x) {
    auto h=std::uint64_t(x>>64);
    return h ? __builtin_clzll(h) : 64+__builtin_clzll(std::uint64_t(x));
}

struct Move {
    std::array<unsigned char,13> pos;
    Mask image(Mask t) const {
        Mask out=0;
        for(;t;t&=t-1) out|=bit(pos[first(t)]);
        return out;
    }
};

using Graph = std::array<Mask,13>;

struct Option {
    Mask dead=0;
    Graph extra{};
    std::vector<Move> autos;
    std::vector<Mask> sets;
    std::vector<std::vector<Mask>> relax;
};

struct Half {
    int index=0, shared=0, bases=0, size=0;
    Mask all=0, ordinary=0, required=0, frame[5]{};
    Graph mates{};
    std::vector<Option> options[5];
    std::vector<Move> group;
    std::vector<Mask> choices;

    void mappings(int x,Mask available,Move& mapping) {
        if(!available) {
            group.push_back(mapping);
            return;
        }
        for(Mask t=available;t;t&=t-1) {
            int y=first(t);
            if((x<shared)!=(y<shared) || size_of(mates[x])!=size_of(mates[y])) continue;
            bool ok=true;
            for(int i=0;i<x;i++)
                if(!!(mates[x]&bit(i))!=!!(mates[y]&bit(mapping.pos[i]))) ok=false;
            if(ok) {
                mapping.pos[x]=y;
                mappings(x+1,available^bit(y),mapping);
            }
        }
    }

    void read(std::istream& in) {
        in>>index>>shared>>bases;
        size=3*bases-shared;
        assert(in && bases>=4 && bases<=5 && shared>=0 && shared<=4 && size<=13);
        all=bit(size)-1;
        ordinary=bit(shared)-1;
        required=all^ordinary;
        for(int i=0;i<bases;i++) {
            int a,b,c;
            in>>a>>b>>c;
            assert(in && a>=0 && b>=0 && c>=0 && a<size && b<size && c<size);
            frame[i]=bit(a)|bit(b)|bit(c);
            for(int v:{a,b,c}) mates[v]|=frame[i]^bit(v);
            if(size_of(frame[i]&ordinary)==1) required|=frame[i]&ordinary;
        }
        Move mapping{};
        mappings(0,all,mapping);
        for(Mask s=1;s<=all;s++) {
            bool ok=true;
            for(int i=0;i<bases;i++) if(size_of(frame[i]&s)!=1) ok=false;
            if(ok) choices.push_back(s);
        }
    }
};

struct Generate {
    Half& h;
    Graph g,extra{};
    int k[13],limit[13],rank[13][13]{};
    Mask dead;
    bool four;
    std::vector<std::pair<int,int>> pairs;
    struct Automorphism {
        Move move;
        std::array<Pattern,80> value;
    };
    struct Selection {
        Mask s;
        Pattern conflict;
    };
    std::vector<Automorphism> sym;
    std::vector<Selection> valid;
    int chosen[80];

    Generate(Half& h, bool four) : h(h), g(h.mates), four(four) {}

    Mask forbidden(int i) const {
        Mask bad=g[i]|bit(i);
        for(Mask r=g[i];r;r&=r-1) {
            int j=first(r);
            bad|=g[j];
            for(Mask u=g[j];u;u&=u-1) bad|=g[first(u)];
        }
        return bad;
    }

    bool canonical(int length,Pattern code,Option& o) const {
        for(auto& a:sym) {
            Pattern image=0;
            for(int i=0;i<length;i++) image|=a.value[chosen[i]];
            if(image>code) return false;
            if(image==code) o.autos.push_back(a.move);
        }
        return true;
    }

    bool legal(int i,int j) const {
        for(int x:{i,j}) {
            if(k[x]>limit[x]) return false;
            for(Mask r=extra[x];r;r&=r-1) if(k[x]+k[first(r)]>8) return false;
        }
        return true;
    }

    // A partial graph is also a possible completed half.
    // Every internal edge must already admit a witness as the sole conflict.
    void visit(int start,int length,Pattern code) {
        Option o;
        if(!canonical(length,code,o)) return;
        o.extra=extra;
        o.dead=dead;
        o.relax.resize(length);
        int target[80];
        for(int i=0;i<length;i++) target[chosen[i]]=i;
        for(auto [s,conflict]:valid) {
            Pattern a=conflict&code;
            if(!a) o.sets.push_back(s);
            else if(!(a&(a-1))) o.relax[target[first_token(a)]].push_back(s);
        }
        if(o.sets.empty()) return;
        for(auto& v:o.relax) if(v.empty()) return;
        h.options[size_of(dead)].push_back(std::move(o));

        for(int z=start;z<int(pairs.size());z++) {
            auto [i,j]=pairs[z];
            if((forbidden(i)&bit(j)) || k[i]>=limit[i] || k[j]>=limit[j]) continue;
            g[i]|=bit(j);
            g[j]|=bit(i);
            extra[i]|=bit(j);
            extra[j]|=bit(i);
            k[i]+=1+(j<h.shared);
            k[j]+=1+(i<h.shared);
            chosen[length]=z;
            if(legal(i,j)) visit(z+1,length+1,code|token(z));
            k[i]-=1+(j<h.shared);
            k[j]-=1+(i<h.shared);
            extra[i]^=bit(j);
            extra[j]^=bit(i);
            g[i]^=bit(j);
            g[j]^=bit(i);
        }
    }

    // The mask p gives the inactive slots. Keep one placement per orbit.
    void start(Mask p) {
        for(Mask a=p;a;a&=a-1) {
            int i=first(a);
            if(g[i]&p) return;
            for(Mask b=a&(a-1);b;b&=b-1) if(g[i]&g[first(b)]) return;
        }
        for(auto& a:h.group) if(a.image(p)<p) return;
        dead=p;
        pairs.clear();
        sym.clear();
        valid.clear();
        for(int i=0;i<h.size;i++) {
            k[i]=size_of(h.mates[i]&h.ordinary);
            limit[i]=4-(i<h.shared)+!!(g[i]&p);
            if(four && i<h.shared && !(g[i]&p)) limit[i]=2;
            if(p&bit(i)) continue;
            for(int j=0;j<i;j++) if(!((p|forbidden(i))&bit(j))) {
                rank[i][j]=rank[j][i]=pairs.size();
                pairs.emplace_back(i,j);
            }
        }
        assert(pairs.size()<=80);
        for(Mask s:h.choices) if(!(s&p)) {
            Pattern conflict=0;
            for(int z=0;z<int(pairs.size());z++) {
                auto [i,j]=pairs[z];
                if((s&bit(i)) && (s&bit(j))) conflict|=token(z);
            }
            valid.push_back({s,conflict});
        }
        for(auto& a:h.group) if(a.image(p)==p) {
            Automorphism m{};
            m.move=a;
            for(int z=0;z<int(pairs.size());z++) {
                auto [i,j]=pairs[z];
                m.value[z]=token(rank[a.pos[i]][a.pos[j]]);
            }
            sym.push_back(m);
        }
        visit(0,0,0);
    }

    void all() {
        for(Mask p=0;p<=h.all;p++)
            if(!(p&h.ordinary) && size_of(p)<=(four?4:3)) {
                if(h.index==10 && (size_of(p)<2 || size_of(p)>3)) continue;
                start(p);
            }
    }
};
#endif

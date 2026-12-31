// Self-contained finite part of 047. Read the graphs from generate.cpp.
// Write the remaining systems of log inequalities for compare.py.
#include <algorithm>
#include <array>
#include <unordered_set>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
#ifndef KS_INTERIORS
#define KS_INTERIORS 11
#endif
constexpr int Limit = KS_INTERIORS;
static_assert(2<=Limit && Limit<=16);
using Mask = unsigned;
using Matrix = array<Mask,Limit>;
int n;
Mask bit(int i){return 1u<<i;}
int cyclic(int i){return i%3+1;}

struct Statistics {
    long long graphs=0, octants=0, orders=0, starts=0, nodes=0, leaves=0;
};
Statistics totals[Limit+1];

struct Pattern {
    string code;
    Matrix adjacent{}, forest{};
    vector<Mask> triples;
    array<int,Limit> colour{};
    Matrix paired[4]{};
    vector<Mask> edges[4];

    // The sign of x_j x_k at vertex x, for j,k complementary to i.
    bool positive(int x,int i) const {
        return colour[x]==0 || colour[x]==i;
    }

    bool read(const string& s){
        code=s;
        n=code.at(0)-63;
        assert(2<=n && n<=Limit);
        ++totals[n].graphs;
        for(int x=0,b=0;x<n;++x)for(int y=0;y<x;++y,++b){
            if(((code.at(1+b/6)-63)>>(5-b%6))&1){
                adjacent[x]|=bit(y);
                adjacent[y]|=bit(x);
            }
        }
        Matrix tree{};
        for(int x=0;x<n;++x)tree[x]=bit(x);
        for(int x=0;x<n;++x){
            assert(adjacent[x]);
            for(int y=0;y<x;++y)if(adjacent[x]&bit(y)){
                Mask both=adjacent[x]&adjacent[y];
                if(both){
                    assert(has_single_bit(both));
                    if(both<bit(y))triples.push_back(both|bit(x)|bit(y));
                }else{
                    if(tree[x]&bit(y))return false;
                    Mask joined=tree[x]|tree[y];
                    for(int t=0;t<n;++t)if(joined&bit(t))tree[t]=joined;
                    forest[x]|=bit(y);
                    forest[y]|=bit(x);
                }
            }
        }
        return true;
    }

    // Reject if taking all the interiors in just one octant works.
    bool label(){
        Mask present[4]{};
        for(int x=0;x<n;++x)present[colour[x]]|=bit(x);
        Mask absent=0;
        for(Mask t:triples)for(int c=0;c<4;++c)
            if(!(present[c]&t))absent|=bit(c);
        for(int i=1;i<=3;++i){
            paired[i].fill(0);
            edges[i].clear();
        }
        for(int x=0;x<n;++x)for(int y=0;y<x;++y)if(forest[x]&bit(y)){
            int i=colour[x]^colour[y];
            assert(i && !paired[i][x] && !paired[i][y]);
            paired[i][x]=bit(y);
            paired[i][y]=bit(x);
            edges[i].push_back(bit(x)|bit(y));
        }
        for(int c=0;c<4;++c)if(!(absent&bit(c))){
            for(int i=1;i<=3;++i){
                bool hits=true;
                for(Mask e:edges[i])if(!(e&present[c]))hits=false;
                if(hits)return false;
            }
        }
        return true;
    }

#if KS_INTERIORS > 11
    // Any subset of automorphisms suffices for this optional speedup.
    using Map = array<int,Limit>;
    vector<Map> automorphisms;
    void enumerate(int x,Mask available,Map& image){
        if(automorphisms.size()>=4096)return;
        if(x==n){
            automorphisms.push_back(image);
            return;
        }
        for(Mask u=available;u;u&=u-1){
            int y=countr_zero(u);
            if(popcount(adjacent[x])!=popcount(adjacent[y]))continue;
            bool ok=true;
            for(int z=0;z<x;++z)
                if(bool(adjacent[x]&bit(z))!=bool(adjacent[y]&bit(image[z])))ok=false;
            if(ok){
                image[x]=y;
                enumerate(x+1,available^bit(y),image);
            }
        }
    }

#ifdef KS_SIGNED_ORDERS
    // Sort isolated edge colours, allowing octant permutations.
    unordered_set<unsigned> patterns;
    bool unique(){
        vector<int> pairs,others;
        for(int i=0;i<n;++i){
            if(popcount(adjacent[i])==1){
                int j=countr_zero(adjacent[i]);
                if(popcount(adjacent[j])==1){
                    if(i<j){
                        if(colour[i]>colour[j])return false;
                        pairs.push_back(4*colour[i]+colour[j]);
                    }
                    continue;
                }
            }
            others.push_back(colour[i]);
        }
        array<int,4> permutation{0,1,2,3};
        unsigned best=~0u;
        do{
            unsigned key=0;
            for(int x:others)key=key*4+permutation[x];
            if((key<<(pairs.size()*4))>=best)continue;
            array<int,7> codes;
            int k=0;
            for(int c:pairs){
                int a=permutation[c/4],b=permutation[c%4];
                codes[k++]=4*min(a,b)+max(a,b);
            }
            sort(codes.begin(),codes.begin()+k);
            for(int j=0;j<k;j++)key=key*16+codes[j];
            best=min(best,key);
        }while(next_permutation(permutation.begin(),permutation.end()));
        return patterns.insert(best).second;
    }
#endif
    bool first(){
        if(automorphisms.empty()){
            Map image{};
            enumerate(0,bit(n)-1,image);
        }
        for(const auto& f:automorphisms){
            int rank[4]={-1,-1,-1,-1}, next=0;
            for(int x=0;x<n;++x){
                int& c=rank[colour[f[x]]];
                if(c==-1)c=next++;
                if(c<colour[x])return false;
                if(c>colour[x])break;
            }
        }
        return true;
    }
#endif
#ifdef KS_SIGNED_ORDERS
    vector<Mask> sets;
    bool initial = true;
    void independents(Mask chosen,Mask free){
        for(Mask t:triples)if(!(t&chosen)){
            for(Mask u=t&free;u;u&=u-1){
                int v=countr_zero(u);
                independents(chosen|bit(v),free&~adjacent[v]&~bit(v));
            }
            return;
        }
        sets.push_back(chosen);
        for(;free;free&=free-1){
            int v=countr_zero(free);
            independents(chosen|bit(v),(free&(free-1))&~adjacent[v]);
        }
    }
#endif
    void solve();
    void assign(int x,int largest){
        if(x==n){
            if(label())solve();
            return;
        }
        // Proper colouring, with different labels on incident forest edges.
        Mask blocked=adjacent[x];
        for(int y=0;y<n;++y)if(forest[x]&bit(y))blocked|=forest[y];
        for(int c=0;c<=min(3,largest+1);++c){
            bool ok=true;
            for(int y=0;y<x;++y)if((blocked&bit(y))&&colour[y]==c)ok=false;
            if(ok){
                colour[x]=c;
                assign(x+1,max(largest,c));
            }
        }
    }
};

// Type 0 means perpendicular.
// Type i>0 means equality of the signed log v_i.
#if KS_INTERIORS > 11
using Word = __uint128_t;
inline int popcount(Word w){
    return std::popcount(uint64_t(w))+std::popcount(uint64_t(w>>64));
}
inline int countr_zero(Word w){
    return uint64_t(w) ? std::countr_zero(uint64_t(w)) : 64+std::countr_zero(uint64_t(w>>64));
}
string decimal(Word w){
    string s;
    do{
        s.push_back(char('0'+w%10));
        w/=10;
    }while(w);
    reverse(s.begin(),s.end());
    return s;
}
#else
using Word = uint64_t;
Word decimal(Word w){return w;}
#endif
constexpr int Bits = 8*sizeof(Word);
static_assert(Limit*(Limit-1)/2<=Bits);
struct Relation {int type,x,y;};
Relation lookup[4*Bits];
int index_of(int i,int x,int y){
    if(x<y)swap(x,y);
    assert(x!=y);
    return Bits*i+x*(x-1)/2+y;
}
struct Set {
    Word w[4]{};
    bool empty()const{return !(w[0]|w[1]|w[2]|w[3]);}
    int size()const{return popcount(w[0])+popcount(w[1])+popcount(w[2])+popcount(w[3]);}
    bool has(int e)const{return (w[e/Bits]>>(e%Bits))&1;}
    void add(int e){w[e/Bits]|=Word(1)<<(e%Bits);}
    void drop(int e){w[e/Bits]&=~(Word(1)<<(e%Bits));}
    bool subset(Set other)const{
        for(int i=0;i<4;++i)if(w[i]&~other.w[i])return false;
        return true;
    }
    Set operator&(Set other)const{
        for(int i=0;i<4;++i)other.w[i]&=w[i];
        return other;
    }
    int take(){
        for(int i=0;i<4;++i)if(w[i]){
            int k=countr_zero(w[i]);
            w[i]&=w[i]-1;
            return Bits*i+k;
        }
        assert(false);
        return -1;
    }
};

#ifdef KS_SIGNED_ORDERS
#include "log_order.hpp"
#endif
struct State {
#ifdef KS_SIGNED_ORDERS
    LogOrder logs;
    bool start(const Pattern& p){
        logs.fill();
        for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(adjacent[x]&bit(y)){
            int d=p.colour[x]^p.colour[y];
            logs.edge(d,x,y);
            if(p.forest[x]&bit(y))logs.merge(d,d,x,y);
        }
        return logs.ok();
    }
#endif
    Matrix adjacent{}, same[4]{}, less[4]{};
    Set used, free;

    // Add v_i(x) < v_i(y) and close under transitivity.
    bool order(int i,int x,int y){
        if((less[i][y]|same[i][y])&bit(x))return false;
        for(int a=0;a<n;++a)if((less[i][a]|same[i][a])&bit(x))
            less[i][a]|=less[i][y]|same[i][y];
        return true;
    }

    bool orthogonal(const Pattern& p,int x,int y){
        int i=p.colour[x]^p.colour[y];
        assert(i);
        int j=cyclic(i), k=cyclic(j);
        adjacent[x]|=bit(y);
        adjacent[y]|=bit(x);
        return (p.positive(x,j)?order(j,x,y):order(j,y,x)) &&
               (p.positive(x,k)?order(k,y,x):order(k,x,y));
    }

    bool allowed(const Pattern& p,int e)const{
        auto [i,x,y]=lookup[e];
        int d=p.colour[x]^p.colour[y];
        if(adjacent[x]&bit(y))return false;
#ifdef KS_SIGNED_ORDERS
        if(!logs.allowed(i,d,x,y))return false;
#endif
        if(!i){
            // A new edge must create neither a triangle, a square
            // nor an additional labelled edge of the forest.
            if(!d || (adjacent[x]&adjacent[y]) || (same[d][x]&bit(y)))return false;
            for(Mask u=adjacent[x];u;u&=u-1)
                if(adjacent[countr_zero(u)]&adjacent[y])return false;
            int j=cyclic(d), k=cyclic(j);
            if(p.positive(x,j)?(less[j][y]|same[j][y])&bit(x)
                              :(less[j][x]|same[j][x])&bit(y))return false;
            if(p.positive(x,k)?(less[k][x]|same[k][x])&bit(y)
                              :(less[k][y]|same[k][y])&bit(x))return false;
        }else{
            if((less[i][x]&bit(y)) || (less[i][y]&bit(x)))return false;
            if(!d || d==i){
                // Parallel projections give a common normal in the plane.
                if(adjacent[x]&adjacent[y])return false;
                int j=cyclic(i), k=cyclic(j);
                if(!d && ((same[j][x]|same[k][x])&bit(y)))return false;
            }
        }
        return true;
    }

    bool select(const Pattern& p,int e){
        auto [i,x,y]=lookup[e];
        if(!i){
            free.drop(e);
            used.add(e);
#ifdef KS_SIGNED_ORDERS
            logs.edge(p.colour[x]^p.colour[y],x,y);
            if(!logs.ok())return false;
#endif
            return orthogonal(p,x,y);
        }
#ifdef KS_SIGNED_ORDERS
        logs.merge(i,p.colour[x]^p.colour[y],x,y);
#endif
        // Merge the whole classes. A relation previously excluded
        // in this branch cannot be forced by the merge.
        for(Mask a=same[i][x];a;a&=a-1)for(Mask b=same[i][y];b;b&=b-1){
            int f=index_of(i,countr_zero(a),countr_zero(b));
            if(!free.has(f)||!allowed(p,f))return false;
            used.add(f);
            free.drop(f);
        }
#ifdef KS_SIGNED_ORDERS
        if(!logs.ok())return false;
#endif
        Mask group=same[i][x]|same[i][y];
        Mask after=less[i][x]|less[i][y];
        for(int z=0;z<n;++z){
            if(group&bit(z)){
                same[i][z]=group;
                less[i][z]=after;
            }else if(less[i][z]&group)less[i][z]|=group|after;
        }
        return true;
    }

    bool init(const Pattern& p){
        adjacent=p.adjacent;
        for(int i=1;i<=3;++i)for(int x=0;x<n;++x)
            same[i][x]=bit(x)|p.paired[i][x];
        for(int x=0;x<n;++x)for(int y=0;y<x;++y)
            if((adjacent[x]&bit(y))&&!orthogonal(p,x,y))return false;
#ifdef KS_SIGNED_ORDERS
        if(!start(p))return false;
#endif
        for(int i=0;i<4;++i)for(int x=0;x<n;++x)for(int y=0;y<x;++y){
            int e=index_of(i,x,y);
            lookup[e]={i,x,y};
            if((i?same[i][x]:adjacent[x])&bit(y))used.add(e);
            else if(allowed(p,e))free.add(e);
        }
        return true;
    }
};

// For each possible colouring, list the relations that could prevent it.
vector<Set> rows;
#ifdef KS_SIGNED_ORDERS
bool build_rows(Pattern& p,const State& root){
    if(p.initial){
        p.initial=false;
        p.independents(0,bit(n)-1);
        stable_sort(p.sets.begin(),p.sets.end(),[](Mask x,Mask y){return popcount(x)<popcount(y);});
    }
    rows.clear();
    for(Mask s:p.sets){
        Mask missed_edge[4]{};
        for(int i=1;i<=3;++i)
            for(Mask b:p.edges[i])if(!(s&b))missed_edge[i]|=b&-b;
        if(missed_edge[1] && missed_edge[2] && missed_edge[3])continue;
#else
bool build_rows(const Pattern& p,const State& root){
    rows.clear();
    for(Mask s=0;s<bit(n);++s){
        bool ok=true;
        for(Mask t:p.triples)if(!(t&s)){ok=false;break;}
        if(!ok)continue;
        for(Mask u=s;u;u&=u-1)if(p.adjacent[countr_zero(u)]&s){ok=false;break;}
        if(!ok)continue;
#endif
        Set blockers;
        for(Mask u=s;u;u&=u-1)for(Mask v=u&(u-1);v;v&=v-1)
            blockers.add(index_of(0,countr_zero(u),countr_zero(v)));
        bool eligible[4]{};
        for(int i=1;i<=3;++i){
#ifdef KS_SIGNED_ORDERS
            Mask missed=missed_edge[i];
#else
            Mask missed=0;
            for(Mask b:p.edges[i])if(!(s&b))missed|=bit(countr_zero(b));
#endif
            eligible[i]=!missed;
            // Each ray in s forces its plane normal to zero.
            // One endpoint per missed edge forces its normal to one.
            for(Mask u=s;u;u&=u-1)for(Mask v=missed;v;v&=v-1){
                int x=countr_zero(u), y=countr_zero(v);
                if(p.positive(x,i)==p.positive(y,i))blockers.add(index_of(i,x,y));
            }
            for(Mask choices:{s,missed}){
                for(Mask u=choices;u;u&=u-1)for(Mask v=u&(u-1);v;v&=v-1){
                    int x=countr_zero(u), y=countr_zero(v);
                    if(p.positive(x,i)!=p.positive(y,i))blockers.add(index_of(i,x,y));
                }
            }
        }
        for(int i=1;i<=3;++i)if(eligible[i]){
            Set r=blockers;
            r.w[i]=0; // Every normal in this plane has value zero.
            assert((r&root.used).empty());
            r=r&root.free;
            if(r.empty())return false;
            rows.push_back(r);
        }
    }
    stable_sort(rows.begin(),rows.end(),[](Set a,Set b){return a.size()<b.size();});
    size_t kept=0;
    for(Set r:rows){
        bool skip=false;
        for(size_t h=0;h<kept;++h)if(rows[h].subset(r)){skip=true;break;}
        if(!skip)rows[kept++]=r;
    }
    rows.resize(kept);
    return true;
}

void search(const Pattern& p, State state){
    ++totals[n].nodes;
#ifdef KS_PROGRESS
    if(totals[n].nodes % 1000000 == 0){
        auto t=totals[n];
        cerr<<"graphs "<<t.graphs<<" starts "<<t.starts<<" nodes "<<t.nodes
            <<" records "<<t.leaves<<'\n';
    }
#endif
    Set best;
    int count=4*Bits+1;
#ifdef KS_SIGNED_ORDERS
    // Test each geometric relation at most once per node.
    Set known;
    for(const Set& r:rows){
        if(!(r&state.used).empty())continue;
        Set options=r&state.free;
        if(options.empty())return;
        if((options&known).size()>=count)continue;
        Set check;
        for(int i=0;i<4;i++)check.w[i]=options.w[i]&~known.w[i];
        while(!check.empty()){
            int e=check.take();
            if(!state.allowed(p,e)){
                state.free.drop(e);
                options.drop(e);
            }else known.add(e);
        }
        if(options.empty())return;
        if(options.size()<count){
            best=options;
            count=options.size();
        }
    }
#else
    for(const Set& r:rows){
        if(!(r&state.used).empty())continue;
        Set options=r&state.free;
        if(options.empty())return;
        Set check=options;
        while(!check.empty()){
            int e=check.take();
            if(!state.allowed(p,e)){
                state.free.drop(e);
                options.drop(e);
            }
        }
        if(options.empty())return;
        if(options.size()<count){
            best=options;
            count=options.size();
        }
    }
#endif
    if(best.empty()){
        ++totals[n].leaves;
        cout<<p.code<<" ";
        for(int x=0;x<n;++x)cout<<p.colour[x];
        for(Word v:state.used.w)cout<<" "<<decimal(v);
        cout<<'\n';
        return;
    }
    while(!best.empty()){
        int e=best.take();
        State child=state;
        if(child.select(p,e))search(p,child);
        state.free.drop(e);
    }
}

void Pattern::solve(){
    ++totals[n].octants;
#if KS_INTERIORS > 11
    if(!first())return;
#ifdef KS_SIGNED_ORDERS
    if(automorphisms.size()==4096 && !unique())return;
#endif
#endif
    State root;
    if(!root.init(*this))return;
    ++totals[n].orders;
    if(!build_rows(*this,root))return;
    ++totals[n].starts;
    search(*this,root);
}

int main(){
    string s;
    while(cin>>s){
        Pattern p;
        if(p.read(s))p.assign(0,-1);
    }
    assert(cin.eof()&&cout.good());
    cerr<<"n graphs octants orders starts nodes leaves\n";
    for(int k=2;k<=Limit;++k){
        auto t=totals[k];
        cerr<<k<<' '<<t.graphs<<' '<<t.octants<<' '<<t.orders<<' '
            <<t.starts<<' '<<t.nodes<<' '<<t.leaves<<'\n';
    }
}

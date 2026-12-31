#ifndef KS_PENTAGON_LOOSE_HPP
#define KS_PENTAGON_LOOSE_HPP
// 056w. All graphs on the six loose bases, and their minimal blocking sets.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
constexpr Mask bit(int i) { return Mask(1)<<i; }
constexpr Mask loose = bit(18)-1;
int first(Mask s) { return __builtin_ctz(s); }
int count_bits(Mask s) { return __builtin_popcount(s); }

struct Graph {
    Mask g[30]{};

    bool square(int a,int b) const {
        for(Mask u=g[a];u;u&=u-1)
            if(g[b]&g[first(u)]) return true;
        return false;
    }
    void add(int a,int b) { g[a]|=bit(b); g[b]|=bit(a); }
    void drop(int a,int b) { g[a]^=bit(b); g[b]^=bit(a); }
    void triple(int a,int b,int c) { add(a,b); add(a,c); add(b,c); }
};

struct LooseGraphs {
    using Adjacency = std::array<Mask,6>;
    using Perm = std::array<int,6>;
    Graph graph;
    int low,high,limit,edges=0,excess=0;
    Adjacency adj{},key{};
    std::vector<Perm> aut;
    int slot[6][6]{},degree[6][3]{};

    LooseGraphs(int a,int b,int h) : low(a),high(b),limit(h) {
        for(int i=0;i<6;i++) graph.triple(3*i,3*i+1,3*i+2);
    }

    // Test the unlabelled graph of loose bases, keeping its automorphisms.
    bool canonical() {
        aut.clear();
        Perm p{};
        std::iota(p.begin(),p.end(),0);
        do {
            for(int i=0;i<6;i++) {
                Mask x=0;
                for(int j=0;j<6;j++) if(adj[p[i]]&bit(p[j])) x|=bit(j);
                if(x<adj[i]) return false;
                if(x>adj[i]) break;
                if(i==5) aut.push_back(p);
            }
        } while(std::next_permutation(p.begin(),p.end()));
        return true;
    }

    // At base p[i], each slot is specified by the set of neighbour labels
    // using it, in permuted order. Sort the three sets to forget slot names.
    Mask code(int i,const Perm& p) const {
        std::array<Mask,3> row{};
        for(Mask r=adj[i];r;r&=r-1) {
            int j=first(r);
            row[slot[p[i]][p[j]]]|=bit(j);
        }
        std::sort(row.begin(),row.end());
        return row[0]*4096+row[1]*64+row[2];
    }

    bool reject(int step) const {
        for(const auto& p:aut) {
            for(int i=0;i<step;i++) {
                if(p[i]>=step) break;
                Mask w=code(i,p);
                if(w<key[i]) return true;
                if(w>key[i]) break;
            }
        }
        return false;
    }

    template<class Callback>
    void slots(int i,Mask todo,int used,Callback& run) {
        if(!todo) {
            key[i]=code(i,{0,1,2,3,4,5});
            if(reject(i+1)) return;
            if(i==5) run(graph,edges,excess);
            else slots(i+1,adj[i+1],0,run);
            return;
        }
        int j=first(todo);
        for(int s=0;s<std::min(3,used+1);s++) {
            int over=degree[i][s]>=2;
            if(excess+over>limit) continue;
            int a=3*i+s,b=3*j+slot[j][i];
            if(j<i) {
                if(graph.square(a,b)) continue;
                graph.add(a,b);
            }
            degree[i][s]++;
            excess+=over;
            slot[i][j]=s;
            slots(i,todo&(todo-1),std::max(used,s+1),run);
            degree[i][s]--;
            excess-=over;
            if(j<i) graph.drop(a,b);
        }
    }

    template<class Callback>
    void all(Callback& run,int i=0,int j=0,int k=0) {
        if(k>high) return;
        if(i==6) {
            if(k<low || !canonical()) return;
            edges=k;
            slots(0,adj[0],0,run);
            return;
        }
        if(j==i) { all(run,i+1,0,k); return; }
        all(run,i,j+1,k);
        adj[i]|=bit(j);
        adj[j]|=bit(i);
        all(run,i,j+1,k+1);
        adj[i]^=bit(j);
        adj[j]^=bit(i);
    }
};

constexpr int cut_limit=6;

struct Cuts {
    Mask free_slots=0,twice=0,seen=0;
    int spare;
    std::vector<Mask> selections;
    std::vector<Mask> hits[cut_limit+1];

    void choose(const Graph& g,int i=0,Mask picked=0) {
        if(i==6) { selections.push_back(picked); return; }
        for(int a=3*i;a<3*i+3;a++)
            if(!(picked&g.g[a])) choose(g,i+1,picked|bit(a));
    }

    bool minimal(Mask h) const {
        for(Mask t=h;t;t&=t-1) {
            Mask x=h^bit(first(t));
            bool ok=false;
            for(Mask y:selections) if(!(x&y)) { ok=true; break; }
            if(!ok) return false;
        }
        return true;
    }

    // Each blocking set must hit the first remaining loose selection.
    // Branch on its first slot in that selection in increasing label order.
    void generate(Mask h=0,Mask block=0,int price=0,int size=0) {
        Mask choice=0;
        for(Mask y:selections) if(!(y&h)) { choice=y; break; }
        if(!choice) {
            if(minimal(h)) hits[size].push_back(h);
            return;
        }
        if(size>=cut_limit) return;
        choice&=~block;
        for(;choice;choice&=choice-1) {
            Mask a=bit(first(choice));
            int next=price+bool(a&twice);
            if(next<=spare && (a&(free_slots|twice)))
                generate(h|a,block,next,size+1);
            block|=a;
        }
    }

    Cuts(const Graph& g,int spare) : spare(spare) {
        choose(g);
        for(int i=0;i<18;i++) {
            int d=count_bits(g.g[i])-2;
            if(d) seen|=bit(i);
            if(d==2) twice|=bit(i);
            if(d<2) free_slots|=bit(i);
        }
        generate();
    }
};
#endif

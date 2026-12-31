// 057zzc. Generate parity supports at a pole.
// The full-graph key below is from 028b, with a larger vertex bound.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace std;
constexpr int active_limit = 24;
using Mask = uint32_t;
using Graph = array<Mask,active_limit>;
constexpr Mask bit(int i) { return Mask(1)<<i; }
int first(Mask x) { assert(x); return countr_zero(x); }
int size_of(Mask x) { return popcount(x); }

// Even if the refinement signatures tie, the final key is a full
// adjacency matrix after relabelling and sorting components.
Mask neighbours(const Graph& g,Mask t) {
    Mask z=0;
    for (; t; t&=t-1) z |= g[first(t)];
    return z;
}

Graph component(const Graph& g,vector<Mask> cells) {
    for (;;) {
        vector<Mask> next;
        for (Mask c : cells) {
            std::map<uint64_t,Mask> by_counts;
            for (Mask p=c; p; p&=p-1) {
                int i=first(p);
                uint64_t score=0;
                for (Mask d : cells) score=(score<<4)|size_of(d&g[i]);
                by_counts[score] |= bit(i);
            }
            for (auto [score,d] : by_counts) next.push_back(d);
        }
        if (next.size()==cells.size()) break;
        cells.swap(next);
    }
    Graph key{};
    for (size_t i=0; i<cells.size(); ++i) if (size_of(cells[i])>1) {
        key.fill(~Mask(0));
        for (Mask p=cells[i]; p; p&=p-1) {
            int x=first(p);
            auto child=cells;
            child[i] ^= bit(x);
            child.push_back(bit(x));
            key=std::min(key,component(g,child));
            // Skip vertices interchangeable with x by a transposition.
            for (Mask z=p&(p-1); z; z&=z-1) {
                int y=first(z);
                if (!((g[x]^g[y])&~(bit(x)|bit(y)))) p ^= bit(y);
            }
        }
        return key;
    }
    for (size_t i=0; i<cells.size(); ++i) for (size_t j=0; j<cells.size(); ++j)
        if (g[first(cells[i])]&cells[j]) key[i] |= bit(j);
    return key;
}

Graph key(const Graph& g,int n) {
    vector<pair<int,Graph>> ordered;
    Mask left=bit(n)-1;
    while (left) {
        Mask c=bit(first(left));
        while (neighbours(g,c)&~c) c |= neighbours(g,c);
        left ^= c;
        ordered.emplace_back(size_of(c),component(g,{c}));
    }
    std::sort(ordered.begin(),ordered.end());
    Graph z{};
    int p=0;
    for (auto [s,a] : ordered) {
        for (int i=0; i<s; ++i) z[p+i]=a[i]<<p;
        p+=s;
    }
    return z;
}

struct Enumerate {
    int n,k;
    long long nodes=0,all=0;
    set<Graph> seen;

    void emit(const Graph& g) {
        ++all;
        cout << n << ' ' << k;
        for (int i=0; i<n; i++) cout << ' ' << g[i];
        cout << '\n';
    }

    void visit(const Graph& g) {
        nodes++;
        Mask active=bit(n)-1, paired=bit(2*k)-1, left=paired;
        // A paired ray has larger squared projection on the pole
        // than every other neighbour of its mate.
        while (left) {
            Mask done=0;
            for (Mask t=left; t; t&=t-1) {
                int i=first(t);
                if (!(g[i^1]&left&~bit(i))) done|=bit(i);
            }
            if (!done) return;
            left^=done;
        }
        int need[active_limit],low[active_limit];
        for (int i=0; i<n; i++) {
            int p=i<2*k, d=popcount(g[i]);
            low[i]=max(4,4*((d+p+3)/4))-p;
            need[i]=low[i]-d;
        }
        Mask far[active_limit];
        int pivot=-1,score=1000;
        for (int i=0; i<n; i++) {
            // The paired neighbour and all vertices reached by
            // two-edge walks without backtracking are distinct.
            int use=1+(i<2*k)+2*need[i];
            for (Mask t=g[i]; t; t&=t-1) use+=low[first(t)]-1;
            if (use>n) return;
            Mask w=bit(i);
            for (int d=0; d<3; d++) w|=neighbours(g,w);
            far[i]=active&~w;
            if (need[i]) {
                if (popcount(far[i])<need[i] ||
                    use+need[i]-popcount(far[i]&paired)>n) return;
                int cnt=popcount(far[i]);
                if (cnt<score) { score=cnt; pivot=i; }
            }
        }
        if (!seen.insert(key(g,n)).second) return;
        if (pivot<0) return emit(g);

        // A deficient vertex must lie in at least one further triple.
        int i=pivot;
        for (Mask t=far[i]; t; t&=t-1) {
            int j=first(t);
            for (Mask f=t&far[j]; f; f&=f-1) {
                int r=first(f);
                Graph h=g;
                h[i]|=bit(j)|bit(r);
                h[j]|=bit(i)|bit(r);
                h[r]|=bit(i)|bit(j);
                visit(h);
            }
        }
    }
};

int main(int argc,char** argv) {
    assert(argc==3 || argc==4);
    int lo=stoi(argv[1]), hi=stoi(argv[2]);
    assert(1<=lo && lo<=hi && hi<=active_limit);
    for (int n=lo; n<=hi; n++) for (int k=1; k<=n/2; k+=2) {
        if (argc==4 && k!=stoi(argv[3])) continue;
        Graph g{};
        for (int i=0; i<2*k; i++) g[i]=bit(i^1);
        Enumerate p{n,k};
        p.visit(g);
        cerr << n << ' ' << k << ' ' << p.nodes << ' '
             << p.seen.size() << ' ' << p.all << '\n';
    }
}

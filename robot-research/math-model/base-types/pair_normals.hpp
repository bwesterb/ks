// Extra necessary conditions for two marked horizontal normals.
// Included after Graph, bit(), size_of() in the 028b context generator.
#include "squared_intervals.hpp"

struct Groups {
    Mask adjacent[9];
    int degree[9];
    int total = 0;
    int k;

    Groups(const Graph& g, int pairs) : k(pairs) {
        for (int i=0; i<k; ++i) {
            int u=2*i, v=u+1;
            adjacent[i]=g[u]|g[v];
            degree[i]=std::max(2,size_of(g[u]))+std::max(2,size_of(g[v]));
            total+=degree[i];
        }
    }

    bool possible(Mask side, int n) const {
        Mask L=0,R=0;
        int w=0;
        for (int i=0; i<k; ++i) {
            Mask& seen=(side&bit(i)) ? L : R;
            if (seen & adjacent[i]) return false;
            seen |= adjacent[i];
            if (side&bit(i)) w+=degree[i];
        }
        return w<=n && total-w<=n;
    }
};

bool two_groups(const Graph& g, int n, int k) {
    Groups p(g,k);
    if (p.total>2*n) return false;
    for (Mask side=1; side<bit(k-1); ++side)
        if (p.possible(side,n)) return true;
    return false;
}

struct TrialKey {
    using Row = std::array<cosine::Mask,22>;
    std::set<Row> seen;

    bool fresh(const cosine::Mask* g, int n) {
        assert(n<=22);
        std::array<int,22> order{};
        std::iota(order.begin(),order.end(),0);
        std::array<uint64_t,22> label{}, next{};
        for (int i=0; i<n; ++i) label[i]=std::popcount(g[i]);
        for (int pass=0; pass<6; ++pass) {
            for (int i=0; i<n; ++i) {
                uint64_t s=label[i]*31;
                for (auto m=g[i]; m; m&=m-1) {
                    uint64_t h=label[std::countr_zero(m)];
                    s+=(h+17)*(h+31);
                }
                next[i]=s;
            }
            label=next;
        }
        std::sort(order.begin(),order.begin()+n,[&](int i,int j) {
            return std::pair(label[i],i)<std::pair(label[j],j);
        });
        // Even a collision or a tie in the ordering above cannot merge
        // different graphs. Store every adjacency after this permutation.
        int rank[22];
        for (int i=0; i<n; ++i) rank[order[i]]=i;
        Row key{};
        for (int i=0; i<n; ++i)
            for (auto m=g[order[i]]; m; m&=m-1)
                key[i]|=1u<<rank[std::countr_zero(m)];
        return seen.insert(key).second;
    }
};

uint64_t group_tests=0, unique_trials=0;

bool two_normals(const Graph& g, int n, int k) {
    static cosine::Test test;
    static TrialKey keys;
    Groups p(g,k);
    for (Mask side=1; side<bit(k-1); ++side) if (p.possible(side,n)) {
        ++group_tests;
        cosine::Mask q[cosine::Max] = {};
        std::copy_n(g.begin(),n,q);
        for (int i=0; i<2*k; ++i) {
            int x=n+int((side&bit(i/2))!=0);
            q[i] |= bit(x);
            q[x] |= bit(i);
        }
        if (!keys.fresh(q,n+2)) continue;
        ++unique_trials;
        if (!test.refuted(n+2,q,1)) return true;
    }
    return false;
}

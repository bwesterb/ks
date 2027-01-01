    int group[19]{};
    Set destination[19][2],incident[19],invalidate[edge_limit];
    void partitions(const Set& all) {
        Groups p(g,k);
        for (Mask side=1; side<bit(k-1); ++side) if (p.possible(side,n)) {
            for (int i=0; i<2*k; ++i) group[i]=(side>>(i/2))&1;
            for (int i=0; i<n; ++i)
                for (auto& x : destination[i]) x.reset();
            for (size_t j=0; j<edge.size(); ++j) {
                auto [x,y]=edge[j];
                if (y<2*k) destination[x][group[y]].set(j);
                if (x<2*k) destination[y][group[x]].set(j);
                incident[x].set(j);incident[y].set(j);
            }
            Set initial=all;
            for (int i=0; i<2*k; ++i)
                for (Mask s=g[i]; s; s&=s-1)
                    initial&=~destination[first(s)][group[i]];
            for (size_t j=0; j<edge.size(); ++j) {
                auto [x,y]=edge[j];
                invalidate[j].reset();
                if (y<2*k) invalidate[j]|=destination[x][group[y]];
                if (x<2*k) invalidate[j]|=destination[y][group[x]];
            }
            visit(initial,Set{});
        }
    }
    bool survive() const {
        static cosine::Test test;
        static TrialKey keys;
        cosine::Mask q[cosine::Max] = {};
        std::copy_n(g.begin(),n,q);
        for (int i=0; i<2*k; ++i) {
            int x=n+group[i];
            q[i]|=bit(x);
            q[x]|=bit(i);
        }
        int pole=n+2;
        q[pole]=bit(pole);
        for (int j=n; j<pole; ++j) {
            q[j]|=bit(pole);
            q[pole]|=bit(j);
        }
        if(keys.seen.size()>=200000)keys.seen.clear();
        if (!keys.fresh(q,pole+1)) return false;
        q[pole]^=bit(pole);
        ++unique_trials;
        return !test.refuted(pole+1,q,2);
    }

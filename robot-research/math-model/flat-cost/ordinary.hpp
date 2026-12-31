// 056av. On a flat twelve-base list with a fully shared triple B,
// at least three ordinary rays at n=29, one at n=30, must be
// nonorthogonal to all three axes. Each candidate ordinary ray
// sees at most one axis. A pair with a different axis would form
// an unlisted triangle. With at most seven ordinary rays the cap
// on new contacts is never larger than two.
if ((realRules & 2) && s.m==12 && (n==29 || n==30)
        && *std::max_element(s.deg,s.deg+n)<=2) {
    for (int i=0;i<s.m;++i) {
        mask b=s.b[i], touched=b;
        bool full=true;
        for (mask m=b;m;m&=m-1) {
            int x=__builtin_ctz(m);
            if (s.deg[x]!=2) full=false;
            touched|=adj[x];
        }
        if (!full) continue;
        int slack=-(n==29 ? 3 : 1);
        std::vector<int> ban;
        for (int y=0;y<n;++y) if (s.deg[y]==2 && !(touched>>y&1)) {
            ++slack;
            for (mask m=b;m;m&=m-1) {
                int v=var[y][__builtin_ctz(m)];
                if (v) ban.push_back(-v);
            }
        }
        if (slack<0) sol.clause(std::vector<int>{});
        if (slack>2) continue;
        for (int a=0;a<(int)ban.size();++a) {
            if (slack==0) sol.clause(ban[a]);
            for (int p=0;p<a;++p) {
                if (slack==1) sol.clause(ban[a],ban[p]);
                if (slack==2) for (int q=0;q<p;++q) sol.clause(ban[a],ban[p],ban[q]);
            }
        }
    }
}

// 046f, 066e, 066g, 066j. All uses here are on the full geometric list.
if ((realRules & 28) && n==29 && s.m==12
        && *std::max_element(s.deg,s.deg+n)<=2) {
    mask shared=0;
    for (int v=0;v<n;++v) if (s.deg[v]==2) shared |= (1u<<v);
    int z[MAXV] = {};
    for (int v=0;v<n;++v) z[v]=__builtin_popcount(adj[v]&shared);
    for (int v=0;v<n;++v) if (s.deg[v]==2) {
        if (realRules & 16) {
            for (int w=v+1;w<n;++w)
                if (s.deg[w]==2 && var[v][w]) sol.clause(-var[v][w]);
        }
        if ((realRules & 4) && z[v]) {
            for (int w=v+1;w<n;++w) if (s.deg[w]==2 && z[w] && var[v][w]) {
                // Both ordinary endpoints have an ordinary mate.
                int lit=-var[v][w];
                if (z[v]>1 || z[w]>1) sol.clause(lit);
                else for (int x=0;x<n;++x) if (x!=v && x!=w) {
                    if (var[v][x]) sol.clause(lit,-var[v][x]);
                    if (var[w][x]) sol.clause(lit,-var[w][x]);
                }
            }
        }
        if ((realRules & 8) && z[v]<=1) {
            // At least one extra neighbour, or at least two at z=0.
            std::vector<int> choices;
            for (int w=0;w<n;++w) if (var[v][w]) choices.push_back(var[v][w]);
            if (z[v] || choices.empty()) sol.clause(choices);
            else for (int k:choices) {
                std::vector<int> others;
                for (int x:choices) if (x!=k) others.push_back(x);
                sol.clause(others);
            }
        }
    }
}

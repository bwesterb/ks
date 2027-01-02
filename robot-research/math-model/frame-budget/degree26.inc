    assert(n==26 && s.m>=13 && s.m<=24 && *std::max_element(s.deg,s.deg+n)<=3);
    mask hi=0,oo[32]={};
    for(int i=0;i<n;++i)if(s.deg[i]>=2)hi|=1u<<i;
    for(int x=0;x<n;++x){
        std::vector<int> live;
        for(int i=0;i<n;i++)if(var[x][i])live.push_back(var[x][i]);
        int z=__builtin_popcount(hi&adj[x]);
        if(s.deg[x]==2&&z==1)sol.clause(live);
        if((s.deg[x]==1&&z<2)||(s.deg[x]==2&&z==0)){
            if(live.size()<2)sol.clause(std::vector<int>{});
            for(int e:live){
                std::vector<int> lits;
                for(int v:live)if(v!=e)lits.push_back(v);
                sol.clause(lits);
            }
        }
    }

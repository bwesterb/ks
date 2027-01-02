    // Thirteen geometric bases, flat and no extra ordinary pairs.
    assert((n==29 || n==30) && s.m==13 && *std::max_element(s.deg,s.deg+n)==2);
    mask hi=0;
    for(int i=0;i<n;i++)if(s.deg[i]==2)hi|=1u<<i;
    assert(__builtin_popcount(hi)==39-n);
    {
        const int limit=atoi(getenv("BOUNDARY"));
        assert(limit>=0 && limit<=8);
        int aux=nvars+cardAux, truth=++aux;
        sol.clause(truth);
        // level[i][j] indicates k(i)>=j for ordinary i.
        // On private rays count all ordinary neighbours instead.
        int level[32][10]{};
        for(int i=0;i<n;i++){
            int z=__builtin_popcount(adj[i]&hi);
            int cap=(s.deg[i]==2)?5:(limit>=4 ? 2+int(z>0) : 3+int(z==2));
            int *a=level[i];
            for(int j=0;j<=9;j++)a[j]=j<=z?truth:-truth;
            for(int j=0;j<n;j++)if(var[i][j]){
                const int v=var[i][j];
                if(s.deg[i]==s.deg[j]){
                    if(i<j && s.deg[i]==2)sol.clause(-v);
                    continue;
                }
                sol.clause(-a[cap],-v);
                for(int l=cap;l>z;l--){
                    int old=a[l],prev=a[l-1],w=++aux;
                    a[l]=w;
                    sol.clause(-old,w);
                    sol.clause(-prev,-v,w);
                    sol.clause(-w,old,prev);
                    sol.clause(-w,old,v);
                }
            }
            if(s.deg[i]==2)sol.clause(a[2]);
        }
        // A lower bound on k(x)+k(y), optionally conditional.
        auto require=[&](int x,int y,int bound,int a,int b){
            for(int i=1;i<=5;i++){
                int f=level[x][i+1],g=level[y][bound-i];
                if(f==truth || g==truth)continue;
                sol.clause(std::vector<int>{f,g,-a,-b});
            }
        };
        for(int x=0;x<n;x++)if(s.deg[x]==2)
            for(int y=0;y<x;y++)if(s.deg[y]==2 && !(adj[x]>>y&1)){
                mask common=adj[x]&adj[y];
                int zsum=__builtin_popcount(hi&adj[x])+__builtin_popcount(hi&adj[y]);
                if(zsum-int(bool(common))>limit)continue;
                require(x,y,6+(common?2:0),truth,truth);
                if(common)continue;
                for(int p=0;p<n;p++)if(s.deg[p]==1){
                    int a=adj[x]>>p&1?truth:var[x][p];
                    int b=adj[y]>>p&1?truth:var[y][p];
                    if(a&&b)require(x,y,7,a,b);
                }
            }
        cardAux=aux-nvars;
    }

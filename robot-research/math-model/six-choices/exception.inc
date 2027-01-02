    // 097k. Designate an isolated basis F with three private cubic axes.
    mask F=0;
    for(int i=0;i<s.m;i++)if(!(s.b[i]&hi)){ F=s.b[i];break; }
    assert(__builtin_popcount(F)==3);
    for(mask w=F;w;w&=w-1){
        int x=__builtin_ctz(w);
        for(int i=0;i<n;++i)if(var[x][i]){
            // Minimum degree already gives one contact per axis.
            if(!(hi>>i&1))sol.clause(-var[x][i]);
            for(int j=0;j<i;++j)if(var[x][j])
                sol.clause(-var[x][i],-var[x][j]);
            // Different axes must have different, compatible contacts.
            for(mask v=w&(w-1);v;v&=v-1){
                int y=__builtin_ctz(v);
                for(int j=0;j<n;++j)if(var[y][j]){
                    if(i==j || (adj[i]>>j&1))sol.clause(-var[x][i],-var[y][j]);
                    else if(var[i][j])sol.clause(-var[x][i],-var[y][j],-var[i][j]);
                }
            }
        }
    }

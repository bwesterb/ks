    // Only for the covered 29-ray flat case, thirteen actual bases.
    assert(n==29 && s.m==13 && *std::max_element(s.deg,s.deg+n)==2);
    mask hi=0, oo[32]={};int zi[32]{};
    for(int i=0;i<n;i++)if(s.deg[i]==2)hi|=1u<<i;
    assert(__builtin_popcount(hi)==10);
    for(int i=0;i<n;i++)zi[i]=__builtin_popcount(adj[i]&hi);
    const char* filtered=getenv("ORDINARY");
    // -2 omits the three new rules. Levels below 3 are conditional.
    int level=getenv("LEVEL")?atoi(getenv("LEVEL")):3;
    if(filtered){
        const char* p=filtered;
        while(*p){
            int x,y,l;
            assert(sscanf(p,"%d-%d%n",&x,&y,&l)==2 && var[x][y] && s.deg[x]==2 && s.deg[y]==2);
            p+=l;
            if(*p==',')++p;
            oo[x]|=1u<<y;oo[y]|=1u<<x;
        }
    }
    for(int i=0;i<n;i++)if(hi>>i&1){
        std::vector<int> live;
        for(int j=0;j<n;j++)if(var[i][j]){
            int k=var[i][j];
            live.push_back(k);
            if(i<j && s.deg[j]==2){
                if(filtered) sol.clause(oo[i]>>j&1?k:-k);
                if(level>=-1 && (zi[i]+zi[j]>level || std::max(zi[i],zi[j])>2))sol.clause(-k);
            }
        }
        if(level>=-1 && zi[i]<=1){
            sol.clause(live);
            if(zi[i]==0)for(int j=0;j<(int)live.size();j++){
                std::vector<int>w=live;
                w.erase(w.begin()+j);
                sol.clause(w);
            }
        }
    }
    if(level>=-1)for(mask a=hi;a;a=(a-1)&hi)if(__builtin_popcount(a)==6){
        std::vector<int> lits;
        bool clash=false;
        for(mask u=a;u;u&=u-1){
            int i=__builtin_ctz(u);
            if(adj[i]&a){clash=true;break;}
            for(mask v=u&(u-1);v;v&=v-1){
                int j=__builtin_ctz(v);
                if(var[i][j])lits.push_back(var[i][j]);
            }
        }
        if(!clash)sol.clause(lits);
    }

    // Experiment under the additional hypothesis that every selected
    // partial cover of this kind contains a perpendicular pair.
    if(getenv("C7")){
        auto add=[&](mask M){
            std::vector<int> lits;
            for(mask u=M;u;u&=u-1){
                int i=__builtin_ctz(u);
                for(mask v=(u-1)&u;v;v&=v-1){
                    int j=__builtin_ctz(v);
                    if(var[i][j])lits.push_back(var[i][j]);
                }
            }
            if(lits.empty()){sol.clause(lits);return;}
            clauses.push_back(lits);
        };
        int mode=atoi(getenv("C7"));
        if(mode==16){
            // Four ordinary choices together with four private choices.
            for(mask m=hi;m;m=(m-1)&hi)if(__builtin_popcount(m)==4){
                mask w[5];int nf=0;
                for(int j=0;j<13;j++){
                    if(m&s.b[j])continue;
                    if(nf==5){nf++;break;}
                    w[nf++]=s.b[j]&~hi;
                }
                if(nf!=5)continue;
                for(int j=0;j<5;j++)
                    for(mask a=w[(j+1)%5];a;a&=a-1)
                    for(mask b=w[(j+2)%5];b;b&=b-1)
                    for(mask c=w[(j+3)%5];c;c&=c-1)
                    for(mask d=w[(j+4)%5];d;d&=d-1)
                        add(m|(a&-a)|(b&-b)|(c&-c)|(d&-d));
            }
        }
        for(mask m=hi;m;m=(m-1)&hi)if(__builtin_popcount(m)==5){
            mask w[3];int nf=0;
            for(int j=0;j<13;j++){
                if(m&s.b[j])continue;
                if(nf==3){nf++;break;}
                w[nf++]=s.b[j]&~hi;
            }
            if(nf!=3)continue;
            if(mode==-1){
                for(auto p:w)for(mask u=p;u;u&=u-1)add(m|(u&-u));
                continue;
            }
            for(int j=0;j<3;j++){
                if(!(mode&(1<<__builtin_popcount(w[j]))))continue;
                for(mask u=w[(j+1)%3];u;u&=u-1)for(mask v=w[(j+2)%3];v;v&=v-1)add(m|(u&-u)|(v&-v));
            }
        }
    }

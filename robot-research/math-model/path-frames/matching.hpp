    // 087e. Every matching of at least two ordinary rays is independent
    // by 066j. The unhit bases need three surviving neighbours, supplied
    // by at least two different selections by 090.
    RaySet ord=0;
    for(int i=0;i<N;i++)if(r[i]==2)ord|=rbit(i);
    for(RaySet a=ord;a;a=(a-1)&ord){
        int num=popcount(a);
        if(num<2)continue;
        RaySet hit=0;
        for(RaySet v=a;v;v&=v-1)hit|=homes[countr_zero(v)];
        if(popcount(hit)!=2*num)continue;
        RaySet rem=0;
        for(int i=0;i<12;i++)if(!(hit&rbit(i)))rem|=bases[i];
        RaySet marked=0,origins=0;
        for(RaySet v=a;v;v&=v-1){
            int x=countr_zero(v);
            if(h.adj[x]&rem){marked|=h.adj[x]&rem;origins|=rbit(x);}
        }
        int count=3-popcount(marked);
        if(count>0 || popcount(origins)<2){
            Row use{};
            for(RaySet b=rem&~marked&~ord;b;b&=b-1){
                int y=countr_zero(b);
                for(RaySet v=a;v;v&=v-1){
                    int x=countr_zero(v),j=idx[x][y];
                    if(j>=0 && h.open.has(j))use.add(j);
                }
            }
            if(count>0){
                if(use.size()<count){rows.push_back(Row{});return;}
                if(count==1)rows.push_back(use);
                else if(count==2&&use.size()<=16)for(Row t=use;!t.empty();){
                    Row u=use;u.drop(t.take());rows.push_back(u);
                }
            }
        }
        if(popcount(origins)<2){
            for(RaySet z=(origins?origins:a);z;z&=z-1){
                Row other{};
                for(RaySet v=a&~rbit(countr_zero(z));v;v&=v-1){
                    int x=countr_zero(v);
                    for(RaySet b=rem&~ord;b;b&=b-1){
                        int j=idx[x][countr_zero(b)];
                        if(j>=0&&h.open.has(j))other.add(j);
                    }
                }
                rows.push_back(other);
            }
        }
    }

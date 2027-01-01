    // x an actual axis. Its full adjacency is fixed by the input.
    // Couple the choice x=1 with one more compatible ray.
    bool bridge() {
        for(int x=start_axes;x<N;x++) {
            RaySet others=(rbit(N)-1)&~(rbit(x)|adj[x]);
            if(r[x]==NT-10 && popcount(others)<19+(k[x]<=2))return false;
            RaySet residual=rbit(NT)-1-homes[x],U=0;
            for(RaySet b=residual;b;b&=b-1)U|=bases[countr_zero(b)];
            RaySet H=U&adj[x];
            if(r[x]==NT-10 && popcount(U)<=25 && popcount(H)<2)return false;
            for(RaySet a=others;a;a&=a-1) {
                int v=countr_zero(a), t=NT-r[x]-r[v];
                if(t>9)continue;
                RaySet V=0;
                for(RaySet b=residual&~homes[v];b;b&=b-1)V|=bases[countr_zero(b)];
                if(t==9 && popcount(V)>22)continue;
                if(!(V&H&~adj[v]))return false;
                int q=3-popcount(V&(H|(adj[v]&~added[v])));
                if(q>need[v]){
                    k[v]+=max<int>(q,m[v])-max<int>(need[v],m[v]);
                    need[v]=q;
                    if(k[v]>cap[v])return false;
                    if(v>=start_axes && m[v]<q)return false;
                }
            }
        }
        return true;
    }

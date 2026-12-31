// 057zk. Directed-contact tests at either threefold ray, at twelve bases.
struct Pole{
    int center=-1;
    RaySet live=0,wing=0;
    int mandatory[30]{}, nc=0;
    Row choices[30]{};
    RaySet cuts[4]{};
    int direct[30]{};
    void init(int x,const State& h){
        center=x;
        live=(rbit(N)-1)&~(h.adj[x]|rbit(x));
        wing=h.adj[x]&~h.added[x];
        RaySet shared=0;
        for(int i=0;i<N;i++)if(r[i]>1)shared|=rbit(i);
        nc=0;
        for(auto b:bases)if((b&live)&&(b&h.adj[x])){
            assert(nc<3);
            cuts[nc++]=b&live;
        }
        for(RaySet t=live;t;t&=t-1){
            int i=countr_zero(t);
            mandatory[i]=0;choices[i]={};
            for(RaySet k=homes[i];k;k&=k-1){
                auto b=bases[countr_zero(k)];
                auto c=h.adj[i]&~h.added[i]&live&shared&~b;
                if(!c)mandatory[i]=1;
                if(b&h.adj[x])direct[i]=popcount(c);
            }
            if(h.added[i]&live)mandatory[i]=0;
            if(mandatory[i]){
                Row part;
                for(RaySet k=live;k;k&=k-1){
                    int j=idx[i][countr_zero(k)];
                    if(j>=0)part.add(j);
                }
                rows.push_back(part);
            }
            for(RaySet k=wing;k;k&=k-1){
                int j=idx[i][countr_zero(k)];
                if(j>=0)choices[i].add(j);
            }
        }
        assert(2<=nc&&nc<=3);
    }
    template<class Filter> bool update(const State& h,Filter filter)const{
        for(RaySet t=live;t;t&=t-1){
            int i=countr_zero(t);
            if(r[i]+h.k[i]<6)continue;
            RaySet a=h.adj[i]&h.adj[center];
            if(!a){
                if(!filter(choices[i]&h.open))return false;
                continue;
            }
            int u=countr_zero(a);
            if(h.added[i]&a){
                if(!(a&wing)||h.k[u]>r[i]+2)return false;
            }else if(!(a&wing)){
                int j=countr_zero(h.adj[u]&h.adj[i]);
                if(h.k[u]>r[i]+r[j]+2||h.k[j]>r[i]+r[u]||r[u]+r[i]+r[j]>4)return false;
            }
        }
        int low=-1;
        for(int b=0;b<nc;b++)for(RaySet t=cuts[b];t;t&=t-1){
            int x=countr_zero(t),d=direct[x]+h.m[x];
            if(d>=2)continue;
            if(d+(incidence[x]&h.open).size()>=2 &&
               d+h.cap[x]-h.k[x]+max<int>(0,need[x]-h.m[x])>=2)continue;
            if(low>=0&&low!=b)return false;
            low=b;
        }
        if(low>=0)for(int b=0;b<nc;b++)if(low!=b)for(RaySet t=cuts[b];t;t&=t-1){
            int x=countr_zero(t);
            if(direct[x]+h.m[x]<2&&!filter(incidence[x]&h.open))return false;
        }
        return true;
    }
};
Pole poles[2];

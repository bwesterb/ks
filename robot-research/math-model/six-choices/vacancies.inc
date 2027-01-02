RaySet forbid7[30], ties7, fullO;
int best7;
unsigned long long exits7=0,steps7=0;
struct Mark7{RaySet set; int basis;};
bool directed7;
// Begin state methods

    // When the maximum number of blockers is three, every such
    // selection has exactly one blocker per axis. Then it can move.
    bool prep7(){
        ties7=fullO=best7=0;
        for(int i=0;i<N;i++){forbid7[i]=0; if(r[i]==2)fullO|=rbit(i);}
        if(kind!=4)return true;
        RaySet F=bases[NT-1];
        int q=popcount(F&fullO);
        for(RaySet t=F;t;t&=t-1)best7+=k[countr_zero(t)];
        Mark7 list[512]; int todo=1;
        list[0]={((rbit(7-kind)-1)<<n)|(rbit(kind)-1),NT-1};
        for(int it=0;it<todo;it++){
            auto [s,b]=list[it]; ++steps7;
            RaySet f=bases[b];
            int a=popcount(f&fullO);
            if(a>q)return false;
            if(a==q && b!=NT-1)ties7|=rbit(b);
            assert(!(s&f) && popcount(s&fullO)==5 && popcount(s)==7);
            for(RaySet t=s;t;t&=t-1){
                int y=countr_zero(t);
                if(adj[y]&s)return false;
                forbid7[y]|=s;
            }
            for(RaySet t=f;t;t&=t-1){
                int x=countr_zero(t);
                RaySet u=adj[x]&s;
                if(!u)continue;
                if(!has_single_bit(u))return false;
                forbid7[x]|=s;
                int y=countr_zero(u);
                if(r[x]!=r[y])continue;
                RaySet g=homes[y]&~homes[x];
                assert(has_single_bit(g));
                RaySet ns=(s^u)|rbit(x);
                bool present=false;
                for(int l=0;l<todo;l++)if(list[l].set==ns){present=true;break;}
                if(!present){
                    assert(todo<512);
                    list[todo++]={ns,countr_zero(g)};
                }
            }
        }
        return true;
    }
    bool check7()const{
        for(auto f=ties7;f;f&=f-1){
            auto a=context[countr_zero(f)].slot;
            if(k[a[0]]+k[a[1]]+k[a[2]]>best7)return false;
        }
        return true;
    }

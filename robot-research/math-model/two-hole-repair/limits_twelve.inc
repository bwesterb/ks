int r[31];
Mask ordinary;
bool limits(){
    int k[31];
    for(int i=0;i<30;i++){
        k[i]=popcount(g[i])+popcount(g[i]&ordinary)-2*r[i];
        if(k[i]+r[i]>6)return false;
    }
    for(int i=0;i<30;i++){
        for(Mask u=g[i]&(bit(i)-1)&~paired[i];u;u&=u-1){
            int j=first(u);
            if(r[i]+r[j]>3||k[i]+k[j]>8)return false;
        }
    }
    return true;
}
bool mandatory(){
    ordinary=0;
    for(int i=0;i<30;i++){
        r[i]=popcount(hits[i]);
        if(r[i]==2)ordinary|=bit(i);
        else assert(r[i]==1);
    }
    for(int s=0;s<12;s++)if((ordinary&base[s])==base[s]){
        Mask others=ordinary&~base[s];
        for(Mask u=base[s];u;u&=u-1)others&=~g[first(u)];
        if(!others)return false;
    }
    return limits();
}
struct Pick {
    Graph option{};
    int best=500;
    Mask witness=0;
    // Minimise the number of still possible contacts internal to the choice.
    void visit(Mask req,Mask available,Mask chosen,int cost){
        if(cost>=best)return;
        if(!req){
            best=cost;witness=chosen;
            return;
        }
        int k=4;
        Mask opts=0;
        for(Mask t=req;t;t&=t-1){
            Mask b=base[first(t)]&available;
            int r=popcount(b);
            if(!r)return;
            if(r<k)k=r,opts=b;
        }
        for(Mask s=opts;s&&best;s&=s-1){
            int i=first(s);
            visit(req&~hits[i],available&~g[i],chosen|bit(i),cost+popcount(chosen&option[i]));
        }
    }
    void run(const Graph& forbidden){
        for(int i=0;i<28;i++){
            Mask m=active&(bit(i)-1)&~g[i]&~forbidden[i];
            if(i<h)continue;
            for(Mask s=g[i];s&&m;s&=s-1){
                int u=first(s);
                m&=~g[u];
                for(Mask v=g[u];v&&m;v&=v-1)m&=~g[first(v)];
            }
            for(Mask t=m;t;t&=t-1){
                int j=first(t);
                g[i]|=bit(j);g[j]|=bit(i);
                if(!limits())m^=bit(j);
                g[i]^=bit(j);g[j]^=bit(i);
            }
            option[i]=m;
            for(Mask s=m;s;s&=s-1)option[first(s)]|=bit(i);
        }
        visit(bit(12)-1,active,0,0);
    }
};

bool search(Stats &s,Graph forbidden,int depth){
    ++s.nodes;
    if(!Linear().reduce(g,n))return false;
    if(depth==0)++s.sign;
    Pick p;
    p.run(forbidden);
    if(!p.best)return false;

    if(depth==0)++s.robust;
    if(!p.witness){
        ++s.interval;
        if(ct.refuted(n,g.data(),4))return false;
        return true;
    }
    for(Mask x=p.witness;x;x&=x-1){
        int i=first(x);
        for(Mask y=p.option[i]&p.witness&(bit(i)-1);y;y&=y-1){
            int j=first(y);
            g[i]|=bit(j);g[j]|=bit(i);
            if(search(s,forbidden,depth+1))return true;
            g[i]^=bit(j);g[j]^=bit(i);
            forbidden[i]|=bit(j);forbidden[j]|=bit(i);
        }
    }
    return false;
}

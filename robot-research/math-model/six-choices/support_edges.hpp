// At a node e[i] lists possible new neighbours of i.
// Each live row is a disjunction of possible new edges.
struct Find {
    Mask e[31]{};
    int best=500;
    Mask x=0,ones=0,ys=0;
    // Find an independent transversal minimizing the number of
    // potential extra edges inside it. A known shorter row suffices.
    void sat(Mask left,Mask ban,Mask take,int cost){
        if(cost>=best)return;
        if(!left){best=cost;ones=take;return;}
        int cnt=4;Mask options=0;
        for(Mask q=left;q;q&=q-1){
            auto p=bs[low(q)]&~ban;
            if(!p)return;
            int k=wt(p);
            if(k<cnt){options=p;cnt=k;}
        }
        for(;options;options&=options-1){
            int i=low(options);
            sat(left&~home[i],ban|g[i],take|bit(i),cost+wt(take&e[i]));
            if(cost>=best)return;
        }
    }
    void require(int i,Mask p){
        if(wt(p)<best){x=bit(i);ys=p;best=wt(p);}
    }
    bool work(array<Mask,31> forbidden,int depth){
        ++nodes;
        int d[31];
        for(int i=0;i<n;i++)d[i]=max(wt(g[i]),need[i]);
        for(int a=0;a<T;a++){
            int sum=0;
            for(Mask q=bs[a];q;q&=q-1)sum+=d[low(q)];
            if(sum>n-12)return false;
        }
        for(int i=0;i<n;i++){
            e[i]=(bit(n)-1)&~(banned(i)|(i<6?chosen:0u)|forbidden[i]);
            for(Mask q=e[i];q;q&=q-1){
                int j=low(q);
                if(max(d[i],wt(g[i])+1)+max(d[j],wt(g[j])+1)>n-15)e[i]^=bit(j);
            }
            int loss=need[i]-wt(g[i]);
            if(loss>0){
                if(wt(e[i])<loss)return false;
                require(i,e[i]);
            }
        }
        // Each axis needs a blocker. A sole blocker would need
        // both mates blocked on at least one of its bases.
        for(Mask q=frame;q;q&=q-1){
            int i=low(q);
            auto z=g[i]&chosen;
            if(!z)require(i,e[i]&chosen);
            else if(has_single_bit(z)){
                int c=low(z);
                bool hit=false;
                for(Mask t=home[c];t;t&=t-1){
                    auto pair=bs[low(t)]&~z;
                    bool allowed=true;
                    for(Mask f=pair;f;f&=f-1){
                        int j=low(f);
                        if(!((g[j]|e[j])&chosen&~z))allowed=false;
                    }
                    if(allowed){hit=true;break;}
                }
                if(!hit)require(i,e[i]&chosen);
            }
        }
        if(!best)return false;
        sat(bit(T)-1,0,0,0);
        if(!best)return false;
        if(!x&&!ones){
            ++terminal;
            static cosine::Test ct;
            if(ct.refuted(n,g,8))return false;
            return true;
        }
        // A transversal (ones) if found, otherwise a row of
        // candidate neighbours ys at x. Exclude earlier options.
        ++rows;
        for(Mask a=ones?ones:x;a;a&=a-1){
            int i=low(a);
            for(Mask b=ones?e[i]&a:ys;b;b&=b-1){
                int j=low(b);
                auto point=signs.p;
                bool valid=signs.extend(i,j);
#ifdef CROSS
                edge(i,j);
                assert(valid==paths<30>());
                edge(i,j);
#endif
                if(valid){
                    edge(i,j);
                    Find w;
                    if(w.work(forbidden,depth+1))return true;
                    edge(i,j);
                }
                signs.rollback(point);
                forbidden[i]|=bit(j);forbidden[j]|=bit(i);
            }
        }
        return false;
    }
};

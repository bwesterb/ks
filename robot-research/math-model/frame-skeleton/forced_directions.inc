    // If edge xy of the forest points to the parent of x, x has
    // squared coordinate >= 1/2 in its label. Other edges at x point
    // toward x. A perpendicular vertex in another context cannot
    // have the same dominant coordinate.
    int lead[Limit]{};
    bool prescribe(){
        Mask todo=0;
        fill(lead,lead+n,0);
        auto set=[&](int x,int i){
            if(lead[x])return lead[x]==i;
            lead[x]=i;todo|=bit(x);return true;
        };
        for(int x=0;x<n;x++)if(h.needs[x])
            set(x,colour[x]^colour[countr_zero(h.needs[x])]);
        while(todo){
            int x=countr_zero(todo);todo&=todo-1;
            int i=lead[x];
            for(Mask q=forest[x]&~paired[i][x];q;q&=q-1){
                int y=countr_zero(q);
                if(!set(y,colour[x]^colour[y]))return false;
            }
            for(Mask q=adjacent[x]&~forest[x];q;q&=q-1){
                int y=countr_zero(q);
                if(lead[y]==i)return false;
                if(paired[i][y]&&!set(countr_zero(paired[i][y]),i))return false;
            }
        }
        return true;
    }
    bool acyclic()const{
        Mask classes[4]{};
        for(int x=0;x<n;x++)classes[colour[x]]|=bit(x);
        for(int i=1;i<=3;i++){
            int p=cyclic(i),q=cyclic(p);
            Mask incoming[Limit];
            for(int x=0;x<n;x++){
                int y=positive(x,i)?p:q;
                incoming[x]=adjacent[x]&classes[colour[x]^y];
            }
            for(int x=0;x<n;x++)if(paired[i][x]){
                int y=countr_zero(paired[i][x]);
                if(y<x)continue;
                incoming[x]=incoming[y]=incoming[x]|incoming[y];
            }
            Mask left=bit(n)-1;
            while(left){
                Mask stay=0;
                for(Mask v=left;v;v&=v-1){
                    int j=countr_zero(v);
                    if(incoming[j]&left)stay|=bit(j);
                }
                if(stay==left)return false;
                left=stay;
            }
        }
        return true;
    }

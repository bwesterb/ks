    // A private ray with just one extra y can restore its own
    // basis when selecting a high neighbour of y. Apply 091w.
    bool second(int z,int y)const{
        for(auto u=adj[y]&tens;u;u&=u-1){
            int x=countr_zero(u);
            int p=single[z];
            if(2*r[x]+max<int>(m[x],need[x])+p>N-21)return true;
            if(1+2*r[x]-old[x]+p>N-23)return true;
            int extra=k0[x]-old[x];
            for(auto b=added[x];b;b&=b-1)extra+=r[countr_zero(b)]-1;
            if(extra>=2)return true;
        }
        return false;
    }

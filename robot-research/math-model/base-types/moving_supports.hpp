// 056bp42. The free vertices are old pairs about a single pole.
// Their coordinates vary, and a ray with just two old supporters,
// exactly one moving, is initially undetermined as well.
    bool extend(m done,S* opts){
        XYZ h[31];
        m adj[31]{};
        m known=(bit(nold)-1)&~freeOld,total=bit(nold+n)-1;
        for(int i=0;i<nold;i++){
            h[i]=field[i];
            adj[i]=old[i];
        }
        each(i,U){
            int p=i+nold;
            adj[p]=g[i]<<nold;
            if(done&bit(i)){
                int a=id[i];
                adj[p]|=support[a];
                each(j,support[a])adj[j]|=bit(p);
                if(fixed_id(a)){
                    h[p]=field[a];
                    known|=bit(p);
                }
            }
        }
        // Every inferred vector represents a genuine normal up
        // to scale. A zero reduction supplies no inference.
        bool change=true;
        while(change){
            change=false;
            each(i,total^known){
                m a=adj[i]&known;
                if(popcount(a)<2)continue;
                int u=countr_zero(a);
                a&=a-1;
                int v=countr_zero(a);
                XYZ x=h[u].norm(h[v]);
                if(!x.ok())continue;
                each(j,a)if(!x.per(h[j]))return false;
                h[i]=x;
                known|=bit(i);
                change=true;
            }
        }
        // Check already assigned edges with two given vectors.
        each(i,done)if(fixed_id(id[i])){
            int p=nold+i;
            each(j,adj[p]&known)if(!h[p].per(h[j]))return false;
        }
        each(i,U)if(known&bit(nold+i)){
            if((done&bit(i))&&(!mix[i]||id[i]!=nold))continue;
            m p=0;
            for(int j=0;j<nold;j++)if(!(known&bit(j))||h[j].per(h[nold+i]))p|=bit(j);
            if(!(done&bit(i))&&(opts[i]&=supports(p)).none())return false;
            if(mix[i]&&!p)return false;
        }
        return true;
    }

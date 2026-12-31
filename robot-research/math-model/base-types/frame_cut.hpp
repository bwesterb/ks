    // mside is the multiplicity of the missing label of a pair.
    int fixedK[20]{}, mside[4]{};
    // With three labels use bits 1..k-1 for the first endpoint
    // directions relative to their lines, bit 0 for the sign between
    // the two lines not labelled zero.
    uint64_t polar[12][12]{};
    void frame_initialise() {
        if(labels==3){
            for(int i=0;i<2*k;i++)for(int j=0;j<i;j++){
                uint64_t v=0;
                if(group[i]!=group[j])for(int d=0;d<(1<<k);d++){
                    int a=(i&1)^(i<2?0:((d>>(i/2))&1));
                    int b=(j&1)^(j<2?0:((d>>(j/2))&1));
                    int t=(group[i]&&group[j]) ? (d&1) : 0;
                    if(a^b^t)v|=uint64_t(1)<<d;
                }
                polar[i][j]=polar[j][i]=v;
            }
        }
        for(int h=0;h<labels;h++)mside[h]=0;
        for(int i=0;i<2*k;i+=2)++mside[group[i]];
        for(int i=0;i<n;++i){
            fixedK[i]=i<2*k ? mside[group[i]]-1 : 0;
            for(Mask s=bare[i];s;s&=s-1)fixedK[i]+=r[first(s)]-1;
        }
    }

    bool frame_cut(Set& free)const{
        uint64_t live=~uint64_t(0);
        if(labels==3){
            for(int i=0;i<2*k;++i)
                for(Mask s=g[i]&(bit(i)-1)&~bit(i^1);s;s&=s-1)
                    live &= polar[i][first(s)];
            if(!live)return false;
        }
        int K[20],reserved[20],limit[20];
        for(int i=0;i<n;i++){
            int z=fixedK[i];
            for(Mask s=g[i]&~bare[i];s;s&=s-1)z+=r[first(s)];
            limit[i]=7-r[i];
            K[i]=z;
            reserved[i]=z+int((mandatory&bit(i))&&g[i]==bare[i]);
            if(reserved[i]>limit[i])return false;
        }
        for(int i=0;i<n;i++)for(Mask s=g[i]&~bare[i]&(bit(i)-1);s;s&=s-1){
            int j=first(s);
            if(reserved[i]+reserved[j]>8)return false;
            limit[i]=std::min(limit[i],8-reserved[j]);
            limit[j]=std::min(limit[j],8-reserved[i]);
        }
        for(size_t e=0;e<edge.size();++e)if(free[e]){
            auto [i,j]=edge[e];
            if((labels==3 && i<2*k && j<2*k && !(live&polar[i][j])) ||
               K[i]+r[j]>limit[i] || K[j]+r[i]>limit[j] ||
               K[i]+K[j]+r[i]+r[j]>8)free.reset(e);
        }
        return true;
    }

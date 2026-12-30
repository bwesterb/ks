// Alternative score for 025d. Included from transport.cpp with KS_SHORT_CAP.
// The azimuth of each cut is allowed to vary inside its certified interval.
struct Placement {
    Triple center, error;
    const Angles* half[3];

    int mode(int n,const Triple& o,const Triple& h,int d,int l) const {
        Transfer T[3];
        int size=W,cost=0;
        for(int i=0;i<n;i++){
            int j=(i+1)%n;
            int delta=(j?center[j]:W)-center[i];
            int e=error[i]+error[j];
            // Lower bound on the actual spacing. Two positive-width
            // excluded arcs cannot overlap, by Pythagoras.
            int lo=delta-e;
            if(o[i] && o[j])lo=max(lo,o[i]+o[j]);
            if(h[i] && h[j])lo=max(lo,h[i]+h[j]);
            if(lo<o[i]+o[j] || lo<h[i]+h[j])return W;

            T[i]=transport({o[i],lo-o[j]},{h[i],lo-h[j]},d,l);
            // Every additional unit of spacing extends both intervals
            // on the right. Extend a nonempty transfer by that length
            // at both right endpoints. This keeps both margins and the
            // discarded length constant. For an empty transfer, keep
            // the old margins and pay the maximum new interval length.
            if(T[i].cost==lo-h[i]-h[j])T[i].cost=delta+e-h[i]-h[j];
            size-=2*o[i];
            cost+=T[i].cost;
        }

        auto gain=[&](int t){return max(0,t-2*d);};
        int dp[2]={gain(T[0].choice[0].left),gain(T[0].choice[1].left)};
        for(int i=1;i<n;i++){
            int next[2]={0,0};
            for(int j=0;j<2;j++)for(int k=0;k<2;k++){
                int a=T[i-1].choice[j].right,b=T[i].choice[k].left;
                int e=o[i]?gain(a)+gain(b):gain(a+b);
                next[k]=max(next[k],dp[j]+e);
            }
            dp[0]=next[0];dp[1]=next[1];
        }
        int e=max(dp[0]+gain(T[n-1].choice[0].right),dp[1]+gain(T[n-1].choice[1].right));
        assert(e<=size);
        return (size*l+20*(cost-e)+l-1)/l;
    }

    int price(const Rule& u) const {
        Triple o,h;
        for(int i=0;i<3;i++)o[i]=(*half[i])[u.r];
        if(!u.s)return max(0,W-2*(o[0]+o[1]+o[2]));
        for(int i=0;i<3;i++)h[i]=(*half[i])[u.s];

        // A second option is to keep only the first old excluded arc,
        // discard all the new gap, and trim the single unused interval.
        int size=W-2*o[0], k=W-2*(h[0]+h[1]+h[2]);
        assert(size>=0 && k>=0);
        int e=max(0,size-2*u.d);
        int val=min(W,(size*u.l+20*(k-e)+u.l-1)/u.l);
        // Keep n cuts on both circles. The last old cut can also be
        // reduced to zero width. This gives four more choices.
        for(int n=2;n<=3;n++){
            val=min(val,mode(n,o,h,u.d,u.l));
            Triple a=o;
            a[n-1]=0;
            val=min(val,mode(n,a,h,u.d,u.l));
        }
        return val;
    }
};

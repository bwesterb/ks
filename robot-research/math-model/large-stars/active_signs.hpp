#pragma once
// Linear sign equations for oriented active projections.
// Bit 0 indexes the constant term. Other bits index variables.
struct Binary{
    using V=__uint128_t;
    struct Line{
        V lo=0,hi=0;
        void add(int i){
            assert(i>=0&&i<256);
            if(i<128)lo^=V(1)<<i;
            else hi^=V(1)<<(i-128);
        }
        bool check()const{return hi||lo>1;}
        int first()const{return lo?lidx(lo):128+lidx(hi);}
        Line operator^(Line p)const{return {lo^p.lo,hi^p.hi};}
    };
    Line lin[256]{},seen[256]{};
#if NUM == 11 || defined(KS_EXTERNAL)
    int rows=0;
    Line reduce(Line t){
        Line extra{};
        while(t.check()){
            Line q=t;
            q.lo&=~V(1);
            int i=q.first();
            if(lin[i].check())t=t^lin[i];
            else {extra.add(i);t.add(i);}
        }
        return t^extra;
    }
    // Enforce a or b when linear reduction leaves a unit equation.
    bool either(Line a,Line b){
        a=reduce(a);
        if(!a.check()&&a.lo)return true;
        b=reduce(b);
        if(!b.check()&&b.lo)return true;
        if(!a.check()){b.add(0);return add(b);}
        if(!b.check()||!(a^b).check()){
            if(b.check()&&(a^b).lo)return true;
            a.add(0);return add(a);
        }
        return true;
    }
    bool nae(Line a,Line b,Line c){
        return either(a^b,a^c);
    }
#endif
    bool add(Line t){
        while(t.check()){
            int u=t.first();
            if(!u){
                Line q=t;
                q.lo^=1;
                u=q.first();
            }
#if NUM == 11 || defined(KS_EXTERNAL)
            if(!lin[u].check()){lin[u]=t;++rows;return true;}
#else
            if(!lin[u].check()){lin[u]=t;return true;}
#endif
            t=t^lin[u];
        }
        return !t.lo;
    }
    bool check(int k,B *adj,B *mate,B *maybe){
        int representative[32]{};
        bool neg[32]{};
        int r=0;
        auto id=[](int i,int j){if(j<i)swap(i,j);return j*(j-1)/2+i+1;};
        for(int i=0;i<k;i++){
            int u=mate[i]?low(mate[i]):i;
            if(u<i){representative[i]=representative[u];neg[i]=true;}
            else representative[i]=r++;
        }
        auto dir=[&](int i,int j){
            int a=representative[i],b=representative[j];assert(a!=b);
            Line t;t.add(id(a,b));
            if(neg[i]^neg[j]^(b<a))t.add(0);
            return t;
        };
        for(int i=0;i<k;i++)for(B f=adj[i]&~(bit(i+1)-1);f;f&=f-1){
            int j=low(f);
            if(adj[i]&adj[j]){
                int t=low(adj[i]&adj[j]);
                if(t>j){
                    if(!add(dir(i,j)^dir(j,t))||!add(dir(i,j)^dir(t,i)))return false;
                }
            }
            for(B a=adj[i]^bit(j);a;a&=a-1){
                int u=low(a);
                for(B b=adj[j]^bit(i);b;b&=b-1){
                    int v=low(b);
                    if(u==v||maybe[u]&bit(j)||maybe[v]&bit(i))continue;
                    Line t=dir(u,j)^dir(i,v);
                    int z=id(u,v);
#ifdef KS_EXTERNAL
                    // The last vertex represents X, oriented towards Y.
                    // A known weight fixes the sign of X dot the F ray.
                    if(max(u,v)==k-1&&min(u,v)<n&&w[min(u,v)]){
                        Line e=t;
                        if(w[min(u,v)]<0)e.add(0);
                        if(!add(e))return false;
                    }
#endif
                    if((mate[u]&adj[v])||(mate[v]&adj[u])){
                        if(!add(t))return false;
                    }else if(seen[z].check()){
                        if(!add(t^seen[z]))return false;
                    }else seen[z]=t;
#if NUM == 11 || defined(KS_EXTERNAL)
                }
            }
        }
        // Orders in neighbour semicircles.
        int last=0;
        for(int iter=0;iter<6&&last!=rows;iter++){
            last=rows;
            for(int i=0;i<k;i++)for(B f=adj[i];f;f&=f-1){
                int j=low(f);
                if(j>=k||j==i)continue;
                for(B g=(f&(f-1))&~maybe[j];g;g&=g-1){
                    int a=low(g);
                    if(a>=k||a==i)continue;
                    Line d=dir(j,a);
                    if(!(mate[i]&(bit(j)|bit(a)))){
                        // j,a lie near -i. D(i,j)>0>D(i,a) implies D(j,a)>0.
                        if(!nae(dir(i,j),dir(a,i),dir(a,j)))return false;
                        Line s=seen[id(j,a)];
                        if(s.check()){
                            // j dot a < 0 implies the same cyclic order.
                            s.add(0);
                            Line h=dir(i,j)^d;
                            h.add(0);
                            if(!either(s,h))return false;
                            h=dir(a,i)^d;
                            h.add(0);
                            if(!either(s,h))return false;
                        }
                    }
                    for(B t=g&(g-1)&~maybe[a];t;t&=t-1)
                        if(!nae(d,dir(a,low(t)),dir(low(t),j)))return false;
                }
            }
            for(int i=0;i<k;i++)if(mate[i]&&low(mate[i])>i){
                int j=low(mate[i]);
                for(int q=0;q<k;q++)if(q!=i&&q!=j){
                    Line a=seen[id(i,q)],b=seen[id(j,q)];
                    if(a.check()&&b.check()){
                        a.add(0);b.add(0);
                        if(!either(a,b))return false;
                    }
#endif
                }
            }
        }
        return true;
    }
};

// Necessary homogeneous log conditions on a signed arrangement.
// The ambient code supplies T, Matrix, forms, and C++ standard headers.
struct Positives {
    static constexpr int size=1<<15, height=10000, width=225;
    int data[height][width],factor[height],index[size];
    unsigned stamp=1,used[size]{};
    int count=0;
    void clear() {
        count=0;
        if(++stamp==0) {fill_n(used,size,0u); ++stamp;}
    }
    // Return 1 or -1 on a known strict sign, 0 when unknown, -2 for zero.
    int query(int* x,int n,bool write=false) {
        int hi=0,lo=0;
        for(int i=0;i<n;i++) {hi=max(hi,x[i]); lo=min(lo,x[i]);}
        if(!hi) return lo ? -1 : -2;
        if(!lo) return 1;
        int g=0,sign=0;
        for(int i=0;i<n&&g!=1;i++) g=gcd(g,x[i]);
        unsigned h=0;
        for(int i=0;i<n;i++) {
            if(!sign && x[i]) sign=x[i]>0?1:-1;
            x[i]=sign*(g==1?x[i]:x[i]/g);
            h=100003*h+unsigned(x[i]);
        }
        int p=(h^(h>>16))&(size-1);
        while(used[p]==stamp) {
            int k=index[p];
            if(equal(x,x+n,data[k])) return factor[k]*sign;
            p=(p+1)&(size-1);
        }
        if(!write) return 0;
        assert(count<height);
        used[p]=stamp; index[p]=count;
        factor[count]=sign; copy_n(x,n,data[count++]);
        return 1;
    }
} positive;

struct Projection {
    static constexpr int D=225, bound=12000;
    using Grid=int[T][T];
    struct Cost {
        int x,y;
        bool present() const {return x>=0;}
    } W[T][T][3][3];
    struct Equation {
        int a[8],len=0;
        void add(Cost c,int sign) {
            assert(c.present());
            a[len++]=sign*(c.x+1);
            if(c.y>=0) a[len++]=sign*(c.y+1);
        }
    };
    vector<Equation> equations;
    int d,c,dim,Q[D][D];
    int row[T][T][3][3][D];
    int zero[D]{};

    void setup(int n,const Grid& a) {
        d=0;
        for(int missing=0;missing<2;missing++) {
            if(missing) c=d;
            for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
                int p=a[i][j],q=a[j][i];
                if((p<0)!=missing) continue;
                auto& R=W[i][j];
                if(missing) {
                    for(auto& u : R) for(auto& v : u) v={d++,-1};
                } else {
                    R[p][q]={-1,-1};
                    int r[2]={(p+1)%3,(p+2)%3},s[2]={(q+1)%3,(q+2)%3};
                    for(int u=0;u<2;u++) {
                        R[r[u]][q]={d+u,-1};
                        R[p][s[u]]={d+2+u,-1};
                        for(int v=0;v<2;v++) R[r[u]][s[v]]={d+1-u,d+3-v};
                    }
                    d+=4;
                }
                for(int u=0;u<3;u++) for(int v=0;v<3;v++) W[j][i][v][u]=R[u][v];
            }
        }
        assert(d<=D);
        equations.clear();
        // L R = U with exactly two nonzero terms after rearrangement.
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j)
          for(int k=i+1;k<n;k++) if(j!=k) {
            auto &L=W[i][j],&R=W[j][k],&U=W[i][k];
            for(int u=0;u<3;u++) for(int v=0;v<3;v++) {
                int terms=U[u][v].present();
                for(int l=0;l<3;l++) terms+=L[u][l].present()&&R[l][v].present();
                if(terms!=2) continue;
                Equation eq;
                int sign=1;
                if(U[u][v].present()) {eq.add(U[u][v],sign); sign=-sign;}
                for(int l=0;l<3;l++) if(L[u][l].present() && R[l][v].present()) {
                    eq.add(L[u][l],sign); eq.add(R[l][v],sign); sign=-sign;
                }
                equations.push_back(eq);
            }
          }
    }

    template<class Z,Z cap> struct Elimination {
        Z pivot[D][D];
        bool seen[D];
        int free_col[D];
        static void normalize(Z* x,int n) {
            Z g=0;
            for(int i=0;i<n && g!=1;i++) g=gcd(g,x[i]);
            if(g>1) for(int i=0;i<n;i++) x[i]/=g;
        }
        static bool impossible(const Z* x,int n) {
            Z lo=0,hi=0;
            for(int i=0;i<n;i++) {lo=min(lo,x[i]); hi=max(hi,x[i]);}
            return (lo<0)!=(hi>0);
        }
        static bool eliminate(Z* x,const Z* p,int j,int n) {
            Z a=x[j],b=p[j],mx=0;
            for(int k=0;k<n;k++) mx=max(mx,abs(x[k]=b*x[k]-a*p[k]));
            if(mx<=cap) return true;
            normalize(x,n);
            for(int k=0;k<n;k++) if(abs(x[k])>cap) return false;
            return true;
        }
        bool insert(Z* x,int d) {
            for(int i=d-1;i>=0;i--) if(x[i]) {
                if(!seen[i]) {
                    if(impossible(x,i+1)) return false;
                    normalize(x,i+1);
                    seen[i]=true; copy_n(x,d,pivot[i]);
                    return true;
                }
                if(!eliminate(x,pivot[i],i,i+1)) return true;
            }
            return true;
        }
        bool compute(Projection& p,bool rev) {
            int d=p.d;
            p.dim=-1; fill_n(seen,d,false);
            for(auto& e : p.equations) {
                Z x[D]; fill_n(x,d,Z(0));
                for(int l=0;l<e.len;l++) {
                    int h=e.a[l],j=abs(h)-1;
                    x[rev?d-1-j:j]+=(h>0?1:-1);
                }
                if(!insert(x,d)) return false;
            }
            Z scale=1;
            int m=0;
            for(int i=0;i<d;i++) {
                if(!seen[i]) {free_col[m++]=i; continue;}
                Z* x=pivot[i];
                for(int j=0;j<i;j++) if(seen[j] && x[j]) {
                    if(!eliminate(x,pivot[j],j,i+1)) return true;
                    if(abs(pivot[j][j])!=1) normalize(x,i+1);
                }
                if(impossible(x,i+1)) return false;
                normalize(x,i+1);
                scale=lcm(scale,abs(x[i]));
                if(scale>bound) return true;
            }
            for(int i=0;i<d;i++) {
                Z z=seen[i]?-(scale/pivot[i][i]):0;
                for(int j=0;j<m;j++) {
                    Z value=seen[i]?z*pivot[i][free_col[j]]:scale*(free_col[j]==i);
                    if(abs(value)>bound) return true;
                    p.Q[rev?d-1-i:i][j]=int(value);
                }
            }
            p.dim=m;
            return true;
        }
    };
    Elimination<int,16383> small;
    Elimination<long long,1000000000> large;

    bool signs(int n,const Grid& M) {
        positive.clear();
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++)
          for(int u=0;u<3;u++) for(int v=0;v<3;v++) {
            Cost t=W[i][j][u][v];
            if(!t.present()) continue;
            const int* a=Q[t.x];
            const int* b=t.y>=0?Q[t.y]:zero;
            auto h=row[i][j][u][v],k=row[j][i][v][u];
            for(int l=0;l<dim;l++) k[l]=h[l]=a[l]+b[l];
          }
        int x[D];
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j)
          for(int k=i+1;k<n;k++) if(j!=k) {
            auto &A=forms[M[i][j]],&B=forms[M[j][k]],&C=forms[M[i][k]];
            for(int u=0;u<3;u++) for(int v=0;v<3;v++) {
                int sign[4],sum=-C.a[u][v];
                sign[3]=sum;
                for(int l=0;l<3;l++) sum+=(sign[l]=A.a[u][l]*B.a[l][v]);
                if(!sum) continue;
                int s=sum>0?1:-1,one=0;
                while(one<4 && sign[one]!=-s) one++;
                assert(one<4);
                const int* a=one<3?row[i][j][u][one]:row[i][k][u][v];
                const int* b=one<3?row[j][k][one][v]:zero;
                for(int h=0;h<4;h++) if(sign[h]==s) {
                    const int* f=h<3?row[i][j][u][h]:row[i][k][u][v];
                    const int* g=h<3?row[j][k][h][v]:zero;
                    for(int l=0;l<dim;l++) x[l]=f[l]+g[l]-a[l]-b[l];
                    if(positive.query(x,dim,true)<0) return false;
                }
            }
          }
        if(c<=128) {
            using Mask=__uint128_t;
            Mask adj[128]{};
            for(int i=0;i<c;i++) for(int j=0;j<i;j++) {
                for(int l=0;l<dim;l++) x[l]=Q[i][l]-Q[j][l];
                int v=positive.query(x,dim);
                if(v==-2 || v==0) continue;
                int a=v>0?i:j,b=v>0?j:i;
                adj[a]|=Mask(1)<<b; adj[b^1]|=Mask(1)<<(a^1);
            }
            for(int i=0;i<c;i++) {
                for(int j=0;j<c;j++) if((adj[j]>>i)&1) adj[j]|=adj[i];
                if((adj[i]>>i)&1) return false;
            }
        }
        return true;
    }

    bool project(int n,const Grid& M,bool rev) {
        for(int loop=0;loop<6;loop++) {
            if(n>=9 ? !large.compute(*this,rev) : !small.compute(*this,rev))
                return false;
            if(dim<0) return true;
            bool added=false;
            for(int i=0;i<c;i++) for(int j=0;j<i;j++)
                if(equal(Q[i],Q[i]+dim,Q[j]) && !equal(Q[i^1],Q[i^1]+dim,Q[j^1])) {
                    equations.push_back(Equation{{(i^1)+1,-((j^1)+1)},2});
                    added=true;
                }
            if(!added) return signs(n,M);
        }
        dim=-1;
        return true;
    }

    bool pass(int n,const Grid& a,const Grid& M) {
        setup(n,a);
        return project(n,M,false)&&project(n,M,true);
    }
} projection;

// Additional sign test at selected seven-base prefixes. A coordinate can
// be replaced by any positive form in the coordinates with a positive
// coefficient there. The saved rows include the old coordinate.
struct PositiveBasis {
    static constexpr int limit=40,cap=100000000,height=10300;
    int rows[height][limit+1],objective[limit+1];
    int m,n;

    void assign(const int* x,int s=1) {
        assert(m<height);
        int* y=rows[m++];
        for(int i=0;i<n;i++) y[i]=s*x[i];
        y[n]=1;
    }

    bool replace(int* y,const int* x,int i) {
        if(!y[i]) return true;
        long long a[limit+1];
        long long z=x[i],g=z*y[n],mx=g;
        a[n]=g;
        for(int j=0;j<n;j++) {
            a[j]=j==i ? 1LL*y[i]*x[n] : z*y[j]-1LL*y[i]*x[j];
            mx=max(mx,abs(a[j]));
        }
        for(int j=0;j<n && g!=1;j++) g=gcd(g,a[j]);
        if(g==0) return true;
        if(mx/g>cap) return false;
        for(int j=0;j<=n;j++) y[j]=int(a[j]/g);
        return true;
    }

    bool pass() {
        m=0; n=projection.dim;
        if(n<0 || n>limit) return true;
        for(int i=0;i<projection.d;i++) assign(projection.Q[i]);
        for(int i=0;i<positive.count;i++) assign(positive.data[i],positive.factor[i]);
        fill_n(objective,n,1);
        objective[n]=0; // guide only
        for(int r=0;r<100;r++) {
            int chosen=-1;
            long long lo=1,denom=1;
            for(int i=0;i<m;i++) {
                auto a=rows[i];
                long long sum=accumulate(a,a+n,0LL);
                if(sum*denom<lo*a[n]) {chosen=i; lo=sum; denom=a[n];}
            }
            if(chosen<0) return true;
            int pivot=-1;
            auto a=rows[chosen];
            for(int j=0;j<n;j++) if(a[j]>0) {
                if(pivot<0 || 1LL*objective[j]*a[pivot]<1LL*objective[pivot]*a[j])
                    pivot=j;
            }
            if(pivot<0) return false;
            int x[limit+1];
            copy_n(a,n+1,x);
            fill_n(a,n,0);
            a[pivot]=a[n]=1;
            if(!replace(objective,x,pivot)) return true;
            for(int i=0;i<m;i++) if(!replace(rows[i],x,pivot)) return true;
        }
        return true;
    }
} basis_test;

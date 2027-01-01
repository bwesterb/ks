// 077e. Verify the local inequalities for all circles of neighbours.
// Generate input with all_thirty.py. No floating-point decision is used.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <cstdint>
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <vector>
#include <cassert>
#include <bit>
#include <utility>
#include <string>
using namespace std;
static_assert(sizeof(int)==4);
constexpr int MAXD=9;
constexpr int k=200,K=90*k,phi=39*k*128;
using Vec=vector<int>;
void read(int &v){cin.read(reinterpret_cast<char*>(&v),4);}
void read(Vec &v){v.resize(K+1);cin.read(reinterpret_cast<char*>(v.data()),4*v.size());}
template<class T,size_t n>void read(T(&m)[n]){for(auto &u:m)read(u);}
struct RMQ {
    vector<Vec> m;
    void read(){
        Vec a;::read(a);set(a);
    }
    void set(Vec a){
        m.push_back(a);
        for(int p=1;p<=K;p*=2) {
            for(int i=0;i+p<=K;i++)a[i]=min(a[i],a[i+p]);
            m.push_back(a);
        }
    }
    int operator()(int i,int j)const{
        assert(0<=i&&i<=j&&j<=K);
        int u=31-countl_zero(unsigned(j+1-i));
        return min(m[u][i],m[u][j+1-(1<<u)]);
    }
};
int inc,R90,G[3],A[2][9][9],skip[2],goal[10];
Vec bonus[2][3],pen[2][3];
RMQ U[2],V[2],R,F[10];
// Necessary lower costs for a comparison A>B across a right angle.
// All interval operations here use floor and ceiling at scale Z.
using Wide=std::int64_t;
constexpr Wide Z=100000000;
Wide ceil_div(Wide a,Wide b){assert(a>=0&&b>0);return (a+b-1)/b;}
Wide up(Wide a,Wide b){return ceil_div(a*b,Z);}
Wide down(Wide a,Wide b){assert(a>=0&&b>=0);return a*b/Z;}
Wide root(Wide a){
    Wide t=a*Z;
    Wide y=std::sqrt(double(t));
    while(y*y>t)--y;
    while((y+1)*(y+1)<=t)++y;
    return y;
}
int four_pi,tau_lo,tau_hi,E5,T5;
struct Small {int sin_lo,cos_hi,half_hi;};

int price(int limit,const Small &p) {
    // Triangle t between W + h/s and U - h*lambda.
    Wide s=p.sin_lo;
    if(!s)return 0;
    Wide W=max(tau_hi,p.half_hi);
    Wide U=min<Wide>(limit,(s+tau_lo)*Z/p.cos_hi);
    if(U<=W)return 0;
    Wide lambda=ceil_div(Z*Z-U*U,2*U);
    Wide dl=(U-W)*s/(Z+up(s,lambda));
    if(!dl)return 0;
    Wide du=ceil_div((U-W)*s,Z+down(s,lambda));
    Wide m=U-down(dl,lambda);
    assert(m<=U&&W<=m&&du<Z);
    Wide J=2*Z+ceil_div(4*du+up(du,du)+up(U,U)+up(W,W)+up(m,m)
                          +up(U,m)+up(U,W)+up(m,W),6);
    Wide avg=Z*Z/up(J,root(J)+1);
    // h < sec(5)-1+t*tan(5). Clipping above D removes an
    // upper triangle whose relative area is at most w^2.
    if(s>T5){
        Wide D=(E5+down(W,T5))*s/(s-T5);
        if(D<du){
            Wide J0=2*Z+2*D+down(W,W);
            Wide loss=ceil_div(Z*Z,down(J0,root(J0)));
            Wide w=Z-D*Z/du;
            avg-=up(up(w,w),loss);
        }
    }
    if(avg<=0)return 0;
    return down(down(U-W,dl),avg)*1000000000/four_pi;
}

void comparison(){
    read(four_pi);read(tau_lo);read(tau_hi);read(E5);read(T5);
    const int t=39*k,b=55*k;
    Vec angles(b-t+1);
    for(int &v:angles)read(v);
    vector<Small> small(t);
    for(auto &p:small){read(p.sin_lo);read(p.cos_hi);read(p.half_hi);}
    Vec seed[2];
    Vec u[2],v[2];
    for(int p=0;p<2;p++){
        int z[39];read(z);
        for(int i=0;i<t;i++){
            int j=i/k;
            if(!j)seed[p].push_back(z[0]);
            else seed[p].push_back(z[j-1]+(z[j]-z[j-1])*(i%k)/k);
        }
        // Seed values may be arbitrary. The two minima below
        // ensure U[i]+V[j] <= price(i,j) for every comparison.
        skip[p]=-*max_element(seed[p].begin(),seed[p].end());
        u[p].assign(K+1,skip[p]);
        v[p].assign(K+1,-skip[p]);
    }
    Vec costs(t);
    for(int i=t;i<=b;i++){
        for(int j=0;j<t;j++)costs[j]=price(angles[i-t],small[j]);
        for(int p=0;p<2;p++){
            int a=1000000000;
            for(int j=0;j<t;j++)a=min(a,costs[j]-seed[p][j]);
            u[p][i]=a;
            assert(a>=skip[p]);
            for(int j=0;j<t;j++)v[p][j]=min(v[p][j],costs[j]-a);
        }
    }
    for(int p=0;p<2;p++){
        fill(u[p].begin()+b,u[p].end(),u[p][b]);
        fill(v[p].begin()+t,v[p].end(),v[p][t-1]);
        U[p].set(u[p]);V[p].set(v[p]);
    }
}

void input(){
    read(inc);read(R90);read(G);read(A);read(bonus);read(pen);
    comparison();
    R.read();
    for(int i=0;i<=9;i++){read(goal[i]);F[i].read();}
    assert(cin.good()&&cin.peek()==char_traits<char>::eof());
}
// The two half circles have a,b gaps. Fold both onto [0,90)
// and merge their positions. idx maps the positions on the original
// circle to the merged indices, pa marks the paired positions.
using MTx=array<array<int,MAXD>,MAXD>;
int d,a,b,h,cls,r,idx[MAXD],pa[MAXD];
constexpr int Q=128;
struct Range{
    int l,u;
    int lo()const{return l/Q;}
    int hi()const{return (u+Q-1)/Q;}
};
struct Node{
    MTx M;
    Range range(int i,int j)const{return {-M[i][j],M[j][i]};}
    // M[i][j] bounds T_i-T_j in units of 1/Q of a tick after
    // ranking the fractional parts. Propagate a new bound c.
    bool up(int i,int j,int c){
        if(c>=M[i][j])return true;
        if(c+M[j][i]<0)return false;
        for(int s=0;s<h;s++)if(M[s][i]+c<M[s][j]){
            int y=M[s][i]+c;
            for(int t=0;t<h;t++)M[s][t]=min(M[s][t],y+M[j][t]);
        }
        return true;
    }
    Range dist(int i,int j)const{
        if(i>j)swap(i,j);
        Range x=range(min(idx[i],idx[j]),max(idx[i],idx[j]));
        if((i<a)!=(j<a))return {K*Q-x.u,K*Q-x.l};
        return x;
    }
    Range gap(int i)const{
        if(i==a-1||i==d-1)return{K*Q-M[idx[i]][0],K*Q+M[0][idx[i]]};
        return range(idx[i],idx[i+1]);
    }
};
// All possible long/short designations here and all nine classes
// at the opposite end of the edge. A u entry pays once for each
// short gap there and a v entry once for each long gap.
int value(int p,int cl,int b0,int far,Range u,Range v){
    int cost=2000000000;
    for(int l=0;l<=1;l++)if(l ? u.u>phi : u.l<=phi)
        for(int j=0;j<=1;j++) if(j ? v.u>phi : v.l<=phi){
            int n=cl*3+l+j;
            int up=0,vp=0;
            auto add=[&](int t,Range x,Range y){
                if(t)up+=y.l<5*k*Q?skip[p]:U[p](max(39*k,x.lo()),x.hi());
                else vp+=V[p](x.lo(),min(39*k,x.hi()));
            };
            add(l,u,v);add(j,v,u);
            for(int m=0;m<3;m++){
                int tmp=b0*G[m]+bonus[p][m][far];
                for(int s=0;s<3;s++)cost=min(cost,tmp+(2-s)*up+s*vp+A[p][n][3*m+s]);
            }
        }
    return cost-pen[p][cl][min(u.lo(),v.lo())];
}
// An affine lower bound per position when there are at least
// nine gaps. Use only one-step and two-step pairs in the kernel.
std::uint64_t big_tests=0;
void high(int a,int b,int x,int y){
    ++big_tests;
    int basic=R90+F[0](a,b)+F[0](x,y);
    if(b+y<K)basic+=R(a+x,b+y);
    else if(a+x>K)basic+=R(2*K-b-y,2*K-a-x);
    int last=1000000000;
    for(int p=0;p<2;p++){
        int count=max(1-p,int(2*b<K)+int(2*y<K));
        last=min(last,value(p,2,count,K,{a*Q,b*Q},{x*Q,y*Q}));
    }
    if(basic+last>=930000+15000*(b+y)/k)return;
    if(b-a>=y-x&&b-a>1){
        int r=(a+b)/2;
        high(a,r,x,y);
        high(r,b,x,y);
    }else if(y-x>1){
        int r=(x+y)/2;
        high(a,b,x,r);
        high(a,b,r,y);
    }else{
        cerr<<"high residual "<<a<<" "<<b<<" "<<x<<" "<<y<<" "<<basic+last<<endl;
        assert(false);
    }
}

// A position in the other half with identical index is its mate.
// F already includes the incident kernel term on consecutive gaps.
int bound(const Node &z){
    Range g[MAXD];
    int bb[MAXD],far[MAXD];
    int m=inc-goal[a]-goal[b]+d*R90-8*G[cls];
    for(int i=0;i<d;i++){
        g[i]=z.gap(i);
        m+=F[i<a?a:b](g[i].lo(),g[i].hi());
        bb[i]=r-pa[i];far[i]=K;
    }
    for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(idx[i]!=idx[j]){
        Range s=z.dist(i,j);
        int e=s.hi();
        if(j!=i+1&&(i||j!=d-1))m+=R(s.lo(),e);
        auto touch=[&](int v){if(2*s.u<=K*Q)bb[v]++;else far[v]=min(far[v],e);};
        if(!pa[i])touch(j);
        if(!pa[j])touch(i);
    }
    for(int i=0;i<d;i++)m+=value(pa[i],cls,bb[i],far[i],g[i],g[i?i-1:d-1]);
    return m;
}
uint64_t nodes=0,words=0;

void solve(const Node &z){
    ++nodes;
    if(bound(z)>=0)return;

    auto branch=[&](int i,int j,int cut){
        assert(-z.M[i][j]<=cut&&cut<z.M[j][i]);
        Node x=z,y=z;
        if(x.up(j,i,cut))solve(x);
        if(y.up(i,j,-cut-1))solve(y);
    };

    // Halve a longest interval until each coordinate lies within
    // one tick, then fix comparisons of differences to whole ticks.
    int longest=0,lo=0,hi=0;
    for(int j=1;j<h;j++){
        auto u=z.range(0,j);
        if(u.u-u.l>hi-lo){longest=j;lo=u.l;hi=u.u;}
    }
    if(hi-lo>Q){
        int mid=(lo+hi)/(2*Q)*Q;
        if(mid<=lo||mid>=hi)mid=(lo+hi)/2;
        return branch(0,longest,mid);
    }
    for(int j=1;j<h;j++)for(int i=0;i<j;i++){
        auto u=z.range(i,j);
        int tick=(u.l+Q-1)/Q*Q;
        if(tick>u.l&&tick<=u.u)return branch(i,j,tick-1);
        if(tick==u.l&&tick<u.u)return branch(i,j,tick);
    }
    assert(false && "Unresolved circle");
}

void check(string t){
    h=t.size()+1;r=1;
    idx[0]=idx[a]=0;pa[0]=pa[a]=1;
    int f=1,s=a+1;
    for(int i=1;i<h;i++){
        int z=t[i-1];
        if(z=='C')r++;
        if(z!='B'){idx[f]=i;pa[f++]=z=='C';}
        if(z!='A'){idx[s]=i;pa[s++]=z=='C';}
    }
    assert(f==a&&s==d);
    Node root{};
    for(int i=0;i<h;i++)for(int j=0;j<h;j++)
        root.M[i][j]=(i>j?K*Q:0);
    ++words;
    solve(root);
}
void subsets(string t,int x,int y){
    if(!x&&!y){check(t);return;}
    if(x&&y)subsets(t+"C",x-1,y-1);
    if(x)subsets(t+"A",x-1,y);
    if(y)subsets(t+"B",x,y-1);
}
int main(){
    ios::sync_with_stdio(false);
    input();
    // Require a margin of 5000 billionths at every vertex.
    inc-=5000;
    high(0,K,0,K);
    assert(707106782LL*707106782LL>500000000000000000LL);
    int excess=inc-707106782-8*G[2]+9*930000+360*15000;
    assert(excess>=0);
    cout<<"High degrees "<<big_tests<<" boxes, excess "<<excess<<endl;
    for(d=2;d<=8;d++){
        nodes=words=0;
        for(a=1;a<=d/2;a++){
            b=d-a;
            cls=(a>2)+(b>2);
            subsets("",a-1,b-1);
        }
        cout<<"Degree "<<d<<" words "<<words<<" boxes "<<nodes<<endl;
    }
}

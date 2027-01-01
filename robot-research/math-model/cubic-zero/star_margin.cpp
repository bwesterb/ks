// 091l. X-height maximum followed by two further orthogonal frames.
// Directed integer bounds only. Assertions must stay enabled.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

using namespace std;
using Long=int64_t;
using Wide=__int128_t;
constexpr int N=2048,Q=1<<20;
constexpr Long Q2=Long(Q)*Q;
constexpr int denominator=30;
struct Range {int lo,hi;};
Range operator+(Range x,Range y){return{x.lo+y.lo,x.hi+y.hi};}
Range operator-(Range x,Range y){return{x.lo-y.hi,x.hi-y.lo};}
Range operator-(Range x){return{-x.hi,-x.lo};}

Range cosines[N+1];
int height_low[N+1],height_high[N+1],ratio[Q+1];
constexpr Long sq(int t){return Long(t)*t;}
void initialise(){
    for(int i=0;i<=N;i++){
        auto& [l,h]=cosines[i];
        if(!(cin>>l>>h))throw 1;
        assert(0<=l&&l<=h&&h<=Q);
        height_low[i]=Long(N+2*i)*Q/(3*N);
        height_high[i]=(Long(N+2*i)*Q+3*N-1)/(3*N);
    }
    for(int h=0;h<Q;h++){
        Long a=Long(h)*Q2/(Q-h);
        int l=0,r=1<<30;
        while(r-l>1){
            int m=l+(r-l)/2;
            if(sq(m)<=a)l=m;
            else r=m;
        }
        assert(sq(l)<=a&&sq(r)>a);
        ratio[h]=l;
    }
    ratio[Q]=1<<30;
}

// N ticks per quarter turn, 4N per circle.
Range at(int j){
    j=abs(j)%(4*N);
    if(j>2*N)j=4*N-j;
    return j<=N?cosines[j]:-cosines[2*N-j];
}
Range cosine(Range t){
    assert(t.lo<=t.hi);
    auto a=at(t.lo),b=at(t.hi);
    int l=min(a.lo,b.lo),h=max(a.hi,b.hi);
    int d=t.hi-t.lo,u=(t.lo%(4*N)+4*N)%(4*N);
    if(u==0||u+d>=4*N)h=Q;
    if((u<=2*N&&u+d>=2*N)||u+d>=6*N)l=-Q;
    return {l,h};
}

// Bound atan(sqrt(h) tan(beta)), in ticks. The height is indexed
// by k, with h = (N+2k)/(3N). Compare nonnegative squared products.
struct Entry{uint16_t l,h; bool valid;};
Entry cache[N+1][N+1];
Range tilt(int k,int beta){
    assert(0<=k&&k<=N&&0<=beta&&beta<=N);
    Entry& old=cache[k][beta];
    if(old.valid)return{old.l,old.h};
    int a=0,b=N;
    while(b-a>1){
        int m=(a+b)/2;
        if(Wide(Q)*sq(cosines[N-m].hi)*sq(cosines[beta].hi)<=
           Wide(height_low[k])*sq(cosines[m].lo)*sq(cosines[N-beta].lo))a=m;
        else b=m;
    }
    int l=a;
    a=0;b=N;
    while(b-a>1){
        int m=(a+b)/2;
        if(Wide(Q)*sq(cosines[N-m].lo)*sq(cosines[beta].lo)>=
           Wide(height_high[k])*sq(cosines[m].hi)*sq(cosines[N-beta].hi))b=m;
        else a=m;
    }
    assert(l<=b);
    old={uint16_t(l),uint16_t(b),true};
    return{l,b};
}

// Upper bound on the positive part of -xy.
Long neg(Range x,Range y){
    return max({Long(0),-Long(x.lo)*y.hi,-Long(x.hi)*y.lo});
}
struct Slot{Range phi,u,v; int w;};
struct Context{
    Range theta;
    int p;
    Slot slot(int h,Range phi)const{
        return{phi,cosine(phi+theta),cosine(phi-theta),ratio[h]};
    }
    bool pair(const Slot&x,const Slot&y)const{
        Long m=Long(x.w)*y.w;
        if(m>Q2)return true;
        if(max(neg(x.u,y.u),neg(x.v,y.v))>=m)return false;
        if(p*max(neg(x.u,y.v),neg(x.v,y.u))>=Q*m)return false;
        return -Long(Q)*cosine(x.phi-y.phi).lo<m;
    }
    bool self(const Slot& x)const{
        return x.w>Q || Q*sq(x.w)>p*neg(x.u,x.v);
    }
    int frame(Range k,Range beta,Range phi,const Slot&f,Slot*out)const{
        int u=height_high[k.hi];
        int h1=Long(Q-u)*sq(cosines[beta.hi].lo)/Q2;
        int h2=Long(Q-u)*sq(cosines[N-beta.lo].lo)/Q2;
        if(h1>u||h2>u)return -1;
        int n=0;
        auto add=[&](int h,Range pos){
            if(h*denominator<=Q)return;
            Slot r=slot(h,pos);
            if(self(r)&&pair(f,r))out[n++]=r;
        };
        add(height_low[k.lo],phi);
        if(h1*denominator>Q)add(h1,phi+Range{
            N+tilt(k.lo,N-beta.hi).lo,N+tilt(k.hi,N-beta.lo).hi});
        if(h2*denominator>Q)add(h2,phi-Range{
            N+tilt(k.lo,beta.lo).lo,N+tilt(k.hi,beta.hi).hi});
        return n;
    }
};

using State=array<Range,9>;
uint64_t nodes=0,passed=0,pruned=0;
int maximum=0;
void check(State& t,int depth){
    ++nodes;
    maximum=max(maximum,depth);
    Range F=t[0],G=t[3],H=t[6];
    F.lo=max({F.lo,G.lo,H.lo});
    G.lo=max(G.lo,H.lo);
    H.hi=min({H.hi,F.hi,G.hi});
    G.hi=min(G.hi,F.hi);
    if(F.lo>F.hi||G.lo>G.hi||H.lo>H.hi){++pruned;return;}
    Context c{t[1],cosines[2*t[1].lo].hi};
    Slot f=c.slot(height_low[F.lo],t[2]),x[3],y[3];
    int n=c.frame(G,t[4],t[5],f,x),m=c.frame(H,t[7],t[8],f,y);
    if(m<0||n<0){++pruned;return;}
    for(int i=0;i<n;i++)for(int j=0;j<m;j++)if(c.pair(x[i],y[j])){
        ++passed;return;
    }
    int best=0,k=-1;
    for(int i=0;i<9;i++){
        int a=(i%3==0?4:3)*(t[i].hi-t[i].lo);
        if(a>best)best=a,k=i;
    }
    if(k<0 || t[k].hi-t[k].lo<=1){
        cerr<<"Inconclusive at node "<<nodes<<'\n';
        for(auto z:t)cerr<<z.lo<<"-"<<z.hi<<" ";
        cerr<<endl;throw 1;
    }
    Range old=t[k];
    int mid=(old.lo+old.hi)/2;
    t[k].hi=mid;check(t,depth+1);
    t[k]={mid,old.hi};check(t,depth+1);
    t[k]=old;
}
int main(){
    initialise();
    State t{Range{0,N},Range{0,N/2},Range{0,N},Range{0,N},Range{0,N},
            Range{0,4*N},Range{0,N},Range{0,N},Range{0,4*N}};
    check(t,0);
    assert(nodes+1==2*(passed+pruned));
    cout<<"nodes "<<nodes<<" passed "<<passed<<" pruned "<<pruned<<" depth "<<maximum<<endl;
}

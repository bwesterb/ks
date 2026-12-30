// Check the seven-base cap certificate in 025b. Use C++17 with __int128.
// Compile with assertions enabled and read transport-weights.txt on stdin.
// The supplementary tests in 025c use --margin with the same input,
// or --radii with radii-weights.txt.
// For the smaller check in 025d use -DKS_SHORT_CAP and short-weights.txt.
//
// Angular units are pi/M. A period has W=2*M units. Vertical squared
// cosines are subdivided on the simplex in steps down to 1/N.
// Cosine and square root enclosures use S as fixed-point denominator.
//
// Bounds on intermediates for the supplied data
// * width and angle numerators use signed 128-bit arithmetic, at most
//   max(3*S^3, N^2*S^2) < 2^127.
// * Angle lengths <= W, density numerators <= 120. Degree conversion
//   uses at most M*900+900. All these intermediates fit in signed int.
// * The final comparison uses at most 7*W*10^9, well within int64_t.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using i128 = __int128;
using i64 = int64_t;
#ifdef KS_SHORT_CAP
constexpr int M=1<<14, N=1<<18;
#else
constexpr int M=1<<20, N=1<<25;
#endif
constexpr i64 S=100000000000LL;
constexpr int W=2*M;
// The main certificate uses 7 bases and a threshold of cos(pi/4).
// The supplementary tests in 025c use smaller radii.
int bases=7, threshold=M/4;
bool radii=false;
struct Bounds { i64 lo, hi; };
Bounds C[M+1];
i64 neg_lo[M+1], neg_hi[M+1];

// sqrtl gives a starting guess only. The integer postcondition is checked.
i64 root(i128 t) {
    assert(t>=0 && t<=i128(S)*S);
    i64 q=(i64)sqrtl((long double)t);
    while(i128(q)*q>t)--q;
    while(i128(q+1)*(q+1)<=t)++q;
    assert(0<=q && q<=S && i128(q)*q<=t && t<i128(q+1)*(q+1));
    return q;
}
// Positive half-angle square roots with reflection about pi/2.
void make_table() {
    C[0]={S,S}; C[M/2]={0,0}; C[M]={-S,-S};
    for(int k=M/4;k;k/=2)for(int j=k;j<M/2;j+=2*k) {
        auto [a,b]=C[2*j];
        i64 l=root(i128(S+a)*S/2), h=min(S,root(i128(S+b)*S/2)+1);
        C[j]={l,h}; C[M-j]={-h,-l};
    }
    // Weaken the endpoints if necessary to enforce monotonicity.
    for(int j=1;j<=M;j++)C[j].lo=min(C[j].lo,C[j-1].lo);
    for(int j=M-1;j>=0;j--)C[j].hi=max(C[j].hi,C[j+1].hi);
    for(int j=0;j<=M;j++){neg_lo[j]=-C[j].lo; neg_hi[j]=-C[j].hi;}
}

// Lower bounds on excluded half widths at a given squared height q/N.
using Angles = array<int,91>;
unordered_map<int,Angles> cache;
int radius(int r) {
    if(radii)return M*r/360;
    return min(threshold,(M*r+180)/360);
}
const Angles& widths(int q) {
    auto [it,inserted]=cache.try_emplace(q);
    auto& a=it->second;
    if(inserted){
        assert(0<=q && q<N);
        i64 p=root(i128(q)*S*S/N), v=root(i128(N-q)*S*S/N);
        for(int r=1;r<=90;r++) {
            int k=radius(r);
            // Lower bound for S times (cos(r) sqrt(x) - cos(threshold))
            // divided by (sin(r) sqrt(1-x)). At every angle k with
            // neg_lo[k] <= h the corresponding open arc extends at
            // least as far as k, possibly excluding the endpoint k.
            i128 diff=(i128(C[k].lo)*p-i128(C[threshold].hi)*S)*S;
            auto [s,u]=C[M/2-k];
            i128 den=diff>=0?i128(u)*(v+1):i128(s)*v;
            assert(den>0);
            i128 h=diff>=0 ? diff/den : (diff-den+1)/den;
            if(h>=S)a[r]=M;
            else if(h<=-S)a[r]=0;
            else a[r]=int(upper_bound(neg_lo,neg_lo+M+1,i64(h))-neg_lo)-1;
            assert(0<=a[r] && a[r]<=M);
        }
    }
    return a;
}
struct Range {int lo,hi;};
// The angle between horizontal projections of rays a,b is in
// [pi/2,pi], with negative cosine sqrt(ab/(ab+c)).
Range delta(Range a, Range b, Range c) {
    i64 p=i64(a.lo)*b.lo, q=i64(a.hi)*b.hi;
    i64 z=p+i64(N)*c.hi, w=q+i64(N)*c.lo;
    int l=M/2,h=M;
    if(z) {
        i64 s=root(i128(p)*S*S/z);
        l=int(upper_bound(neg_lo+M/2,neg_lo+M+1,s)-neg_lo)-1;
    }
    if(w) {
        i64 t=min(S,root(i128(q)*S*S/w)+1);
        h=int(lower_bound(neg_hi+M/2,neg_hi+M+1,t)-neg_hi);
    }
    assert(M/2<=l && l<=h && h<=M);
    return {l,h};
}

struct Rule { int r,s,d,l; i64 weight; };
vector<Rule> rules;
i64 total=0;
struct Gap {int a,b;};
struct Plan {int left,right;};

// Map a subinterval of the current gap to the old one.
// The returned margins are lengths left unused on the two ends of the old gap.
struct Transfer {Plan choice[2]; int cost;};
Transfer transport(Gap H, Gap K,int d,int l) {
    int a=H.a,b=H.b,x=max(a-d,K.a),y=min(b+d,K.b),t=b-a,u=K.b-K.a;
    assert(t>=0 && u>=0);
    // Current points in [x,y] have some old target within distance d.
    // Send m units by an affine map, choosing either end of [x,y].
    int m=max(0,min(y-x,t*l/20));
    if(!m)return {{{0,t},{t,0}},u};
    // [x,x+m] -> [p,q], or [y-m,y] -> [v,z]. The four endpoint
    // inequalities imply displacement <= d on the entire segment.
    int n=(20*m+l-1)/l;
    int p=max(a,x-d),q=max(p+n,x+m-d);
    int z=min(b,y+d),v=min(z-n,y-m+d);
    assert(a<=p && p<q && q<=b && a<=v && v<z && z<=b);
    assert(abs(p-x)<=d && abs(q-(x+m))<=d);
    assert(abs(z-y)<=d && abs(v-(y-m))<=d);
    assert(l*(q-p)>=20*m && l*(z-v)>=20*m);
    return {{{p-a,b-q},{v-a,b-z}},u-m};
}
using Triple=array<int,3>;
#ifdef KS_SHORT_CAP
#include "short-score.hpp"
#else
struct Placement {
    Triple center, error;
    const Angles* half[3];
    // Fix each centre at the midpoint of its allowed interval and
    // narrow the excluded half width by the maximum centre error.
    Triple inner(int r) const {
        Triple out;
        for(int i=0;i<3;i++)out[i]=max(0,(*half[i])[r]-error[i]);
        return out;
    }
    // Remove the first open arc, centred on 0, to unwrap the circle.
    // Clip the other cuts to the surviving arc. Zero half widths give
    // artificial cuts, with no length removed.
    array<Gap,3> intervals(const Triple& h,int n) const {
        array<Gap,3> out{};
        int a=h[0],b=W-a, x=a;
        for(int i=1;i<n;i++){
            int y=clamp(center[i]-h[i],a,b);
            out[i-1]={x,y};
            x=clamp(center[i]+h[i],a,b);
        }
        out[n-1]={x,b};
        return out;
    }
    int mode(int n, Triple o, Triple h,int d,int l) const {
        auto A=intervals(o,n), B=intervals(h,n);
        Transfer T[3]; int size=0,cost=0;
        for(int i=0;i<n;i++){
            // A whole circle is always a valid upper bound. There
            // is no need to rely on disjointness of invalid cuts.
            if(A[i].a>A[i].b || B[i].a>B[i].b)return W;
            T[i]=transport(A[i],B[i],d,l);
            size+=A[i].b-A[i].a;
            cost+=T[i].cost;
        }
        auto gain=[&](int t){return max(0,t-2*d);};
        // For each consecutive pair, join unused margins at a common cut.
        int dp[2]={gain(T[0].choice[0].left),gain(T[0].choice[1].left)};
        for(int i=1;i<n;i++){
            int next[2]={0,0};
            for(int j=0;j<2;j++)for(int k=0;k<2;k++){
                int a=T[i-1].choice[j].right,b=T[i].choice[k].left;
                int e=(A[i-1].b==A[i].a)?gain(a+b):gain(a)+gain(b);
                next[k]=max(next[k],dp[j]+e);
            }
            dp[0]=next[0];dp[1]=next[1];
        }
        int e=max(dp[0]+gain(T[n-1].choice[0].right),dp[1]+gain(T[n-1].choice[1].right));
        // e units of trimmed unused length, cost units were not mapped.
        // Round the effective length up to an integer.
        assert(e<=size);
        return (size*l+20*(cost-e)+l-1)/l;
    }
    int price(const Rule& u) const {
        if(!u.s) {
            int z=W;
            for(int i=0;i<3;i++)z-=2*(*half[i])[u.r];
            return max(0,z);
        }
        auto o=inner(u.r),h=inner(u.s);
        // Keep only the first n excluded arcs in the second circle
        // and first m <= n in the first. Each choice enlarges both
        // gaps, so a different choice is allowed for each base.
        int val=W;
        for(int n=3;n>=1;n--){
            Triple a=o;
            for(int m=n;m>=1;m--){
                val=min(val,mode(n,a,h,u.d,u.l));
                a[m-1]=0;
            }
        }
        return val;
    }
};
#endif
long long nodes=0,passed=0,dist[30]={};
i64 worst=0;
void visit(int x,int y,int z,int step,int depth) {
    if(x<y || y<z)return;
    nodes++;
    Range a{x,x+step},b{y,y+step},c{z,z+step};
    auto p=delta(a,b,c),q=delta(a,c,b);
    int i=(p.lo+p.hi)/2, j=(q.lo+q.hi)/2;
    Placement P{{0,i,W-j},{0,p.hi-i,q.hi-j},{&widths(x),&widths(y),&widths(z)}};
    i64 bound=0;
    for(const Rule& r:rules)bound+=r.weight*P.price(r);
    if(bases*bound<total*W){
        dist[depth]++; passed++;worst=max(worst,bound);return;
    }
    if(step==1){
        printf("FAIL %d %d %d %d %.10f\n",x,y,z,step,double(bound)*bases/(total*W));fflush(stdout);
        exit(1);
    }
    // Only the four children of positive relative area in the plane
    // x+y+z=N are needed. Their closed triangles include all boundaries.
    int sum=(N-x-y-z)/step;assert(sum==1||sum==2);
    int h=step/2;
    if(sum==1) {
        visit(x,y,z,h,depth+1);
        visit(x+h,y,z,h,depth+1);
        visit(x,y+h,z,h,depth+1);
        visit(x,y,z+h,h,depth+1);
    }else{
        visit(x+h,y+h,z+h,h,depth+1);
        visit(x,y+h,z+h,h,depth+1);
        visit(x+h,y,z+h,h,depth+1);
        visit(x+h,y+h,z,h,depth+1);
    }
}
void check(int limit,int rows){
    int r,s,d,l;long long w;
    rules.clear();
    total=0;worst=0;passed=0;nodes=0;
    for(auto& n:dist)n=0;
    for(int k=0;k<rows;k++){
        if(scanf("%d %d %d %d %lld",&r,&s,&d,&l,&w)!=5)exit(1);
        assert(0<r && r<=limit && 0<w && w<=100000000);
        assert(!s || (r<s && s<=limit && 0<=d && d<=900 && 20<=l && l<=120));
        rules.push_back({r,s,(M*d+900)/1800,l,w});
        total+=w;
        assert(total<1000000000);
    }
    if(!radii)assert(total==703488960);
    visit(0,0,0,N,0);
    if(!radii)for(int i=0;i<30;i++)if(dist[i])printf("depth %d: %lld\n",i,dist[i]);
    printf("%lld nodes, %lld passed, %zu cached coordinates\n",nodes,passed,cache.size());
    printf("%d * %lld < %lld\n",bases,(long long)worst,(long long)(total*W));
    assert(bases*worst<total*W);
}
int main(int argc,char** argv){
    make_table();
#ifdef KS_SHORT_CAP
    (void)argv;
    assert(argc==1);
    check(90,37);
#else
    if(argc==2 && !strcmp(argv[1],"--radii")){
        radii=true;
        const int maxr[]={0,0,31,40,48,57,66,84};
        for(bases=2;bases<=7;bases++){
            int b,rows;
            if(scanf("%d %d",&b,&rows)!=2)exit(1);
            assert(b==bases && 0<rows && rows<=100);
            check(maxr[b],rows);
        }
    }else{
        if(argc==2 && !strcmp(argv[1],"--margin")){
            threshold-=60;
            i128 h=C[threshold].lo;
            assert(h>0 && 100000*h*h>i128(50017)*S*S);
        }
        else assert(argc==1);
        check(90,55);
    }
#endif
    char extra;
    assert(scanf(" %c",&extra)==EOF);
}

// Angular records in 056ak and 056aq (-DSIXTEEN). No input, exact integer arithmetic.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>

namespace {
using namespace std;
using Z = long long;
using Big = __int128;
using Triple = array<int,3>;
#ifdef SIXTEEN
constexpr int B = 16;
#else
constexpr int B = 15;
#endif
constexpr int H = 1000000, A = 1000000, pi = 3141592;
constexpr Z C = 1000000000;
using Row = array<int,B+1>;

// Upper bound on C*cos(x/A) for 0 <= x/A <= 1.571.
Z cosine(int x) {
    assert(0 <= x && x <= 1571000);
    Z lo = C, hi = C, y = C;
    for (int j = 1; j <= 4; ++j) {
        Z d = Z(A)*A*(2*j)*(2*j-1);
        lo = Big(lo)*x*x/d;
        hi = (Big(hi)*x*x+d-1)/d;
        y += (j%2 ? -lo : hi);
    }
    return clamp<Z>(y,0,C);
}
Z power(Z c, int k) {
    Z y = C;
    for (int i = 0; i < k; ++i) y = (y*c+C-1)/C;
    return y;
}
// Upper bound on A*acos((p/q)^(1/k)). Only the upper endpoint
// needs a certificate. On an inconclusive test keep that endpoint.
int angle(Z p, Z q, int k) {
    assert(0 < p && p < q && q <= Z(H)*H && 0 < k && k <= 2*B);
    int l = 0, u = 1570800;
    while (u-l > 1) {
        int x = (u+l)/2;
        if (Big(power(cosine(x),k))*q < Big(C)*p) u=x;
        else l=x;
    }
    return u;
}
int heightCap(int m) {
    Z p = power(cosine(pi/(m+1)),m+1);
    return int((H*p+C+p-1)/(C+p));
}
struct Arm {
    int m;
    bool possible(int j) const {
        return lower[j]<=upper[j] && lower[m-j]<=upper[m-j];
    }
    Row upper{},lower{};
    void build(int count,int h) {
        assert(0<h && h<H/2);
        m = count;
        for (int j=1; j<=m; ++j) {
            upper[j]=j*angle(h,H-h,2*j);
            int k=m+1-j;
            lower[j]=max(0,pi-k*angle(h,H-h,k));
            if constexpr (B==15) continue;
            // The first j increments and the remaining k angles
            // of (1) together must still meet the cosine product.
            auto impossible=[&](int t){
                int f=t/j,g=(pi-t)/k;
                if(f>1570800||g>1570800)return true;
                Z u=power(cosine(f),j),v=power(cosine(g),k);
                return Big(u)*v*(H-h)<Big(C)*C*h;
            };
            int middle=(j*pi)/(m+1);
            if(lower[j]<middle){
                int l=lower[j],r=middle;
                while(l+1<r){
                    int t=(l+r)/2;
                    if(impossible(t))l=t;
                    else r=t;
                }
                lower[j]=l;
            }
            if(upper[j]>middle+1&&upper[j]<pi){
                int l=middle+1,r=upper[j];
                while(l+1<r){
                    int t=(l+r)/2;
                    if(impossible(t))r=t;
                    else l=t;
                }
                upper[j]=r;
            }
        }
        // Enforce the known increase with record index.
        for (int j=2; j<=m; ++j) lower[j]=max(lower[j],lower[j-1]);
    }
};

// With equal signs, a match in which the first root is ahead by
// at least gap requires upper[i] >= gap + lower[j].
Row ahead(const Arm &a,const Arm &b,int gap) {
    Row count{};
    for (int i=1; i<=a.m; ++i) {
        int k=count[i-1];
        count[i]=k+(k<b.m && a.upper[i]>=gap+b.lower[k+1]);
    }
    return count;
}
struct Common {
    Row cap[B+1]{};
    void build(const Arm &a,const Arm &b,int la,int lb,int ua,int ub) {
        // Positive short turn from a to b. Lower bounds on both
        // possible angular separations, in units of 1/A radians.
        int d=pi-angle(Z(la)*lb,Z(H-la)*(H-lb),2);
        Z q=Z(H-ua)*(H-ub);
        int e=3*pi/2-angle(q-Z(ua)*ub,q,2);
        auto p=ahead(a,b,d), r=ahead(b,a,e);
        auto s=ahead(b,a,d), t=ahead(a,b,e);
        for (int i=0; i<=a.m; ++i) for (int j=0; j<=b.m; ++j) {
            int u=a.m-i,v=b.m-j;
            int bothPlus=min(j,p[i])+min(i,r[j]);
            int bothMinus=min(u,s[v])+min(v,t[u]);
            int shortArc=i && v && a.upper[i]+b.upper[v]>=d;
            int longArc=u && j && a.upper[u]+b.upper[j]>=e;
            cap[i][j]=bothPlus+bothMinus+shortArc+longArc;
        }
    }
};
bool possible(Triple m,Triple h) {
    Triple lo;
    Arm a[3];
    for (int i=0; i<3; ++i) {
        lo[i]=H-h[(i+1)%3]-h[(i+2)%3];
        a[i].build(m[i],lo[i]);
    }
    Common pair[3];
    for (int i=0; i<3; ++i) {
        int j=(i+1)%3;
        pair[i].build(a[i],a[j],lo[i],lo[j],h[i],h[j]);
    }
    for (int x=0; x<=m[0]; ++x) for (int y=0; y<=m[1]; ++y) {
        if (B==16 && (!a[0].possible(x) || !a[1].possible(y))) continue;
        int u=pair[0].cap[x][y];
        if (u<m[0]+m[1]-B) continue;
        for (int z=0; z<=m[2]; ++z) {
            if (B==16 && !a[2].possible(z)) continue;
            int v=pair[1].cap[y][z], w=pair[2].cap[z][x];
            if (v>=m[1]+m[2]-B && w>=m[2]+m[0]-B &&
                u+v+w>=m[0]+m[1]+m[2]-B) return true;
        }
    }
    return false;
}
int nodes,depth;
void test(Triple m,Triple h,int level=0) {
    int excess=h[0]+h[1]+h[2]-H;
    if (excess<0) return;
    ++nodes;
    depth=max(depth,level);
    if (!possible(m,h)) return;
    assert(level<20 && excess>=3);
    for (int i=0; i<3; ++i) {
        Triple child=h;
        child[i]-=excess/3;
        test(m,child,level+1);
    }
}
}
int main() {
    Row h{};
    for (int i=2; i<=B; ++i) {
        h[i]=heightCap(i);
        assert(h[i]<(B==15 ? 424000 : 428000));
    }
    for (int a=2; a<=B; ++a) for (int b=a; b<=B; ++b)
        for (int c=b; c<=B; ++c) test({a,b,c},{h[a],h[b],h[c]});
    if (B==15) assert(nodes==10464 && depth==6);
    else assert(nodes==77989 && depth==15);
    printf("boxes %d deepest %d\n",nodes,depth);
}

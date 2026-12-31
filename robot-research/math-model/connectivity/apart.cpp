// Separated repeats in 051r. No input and no floating point.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using namespace std;
using Z=long long;
using Big=__int128;
constexpr Z M=10000000000LL, bound=100000000*M;

Z down(Big n,Z d) {
    assert(d>0 && -Big(bound)*d<n && n<Big(bound)*d);
    return Z(n/d)-(n%d<0);
}
struct I {
    Z lo,hi;
    I(Z l,Z h):lo(l),hi(h) { assert(-bound<lo && lo<=hi && hi<bound); }
    I(int v=0):I(M*v,M*v) {}
    I half(bool right) const {
        Z m=(lo+hi)/2;
        assert(lo<m && m<hi);
        return right ? I(m,hi) : I(lo,m);
    }
};
I operator-(I a) { return {-a.hi,-a.lo}; }
I operator+(I a,I b) { return {a.lo+b.lo,a.hi+b.hi}; }
I operator-(I a,I b) { return a+(-b); }
I operator*(I a,I b) {
    Big ll=Big(a.lo)*b.lo, lh=Big(a.lo)*b.hi, hl=Big(a.hi)*b.lo, hh=Big(a.hi)*b.hi;
    return {down(min({ll,lh,hl,hh}),M),-down(-max({ll,lh,hl,hh}),M)};
}
I operator/(I a,I b) {
    if (b.hi<0) return -a/(-b);
    assert(b.lo>0);
    return a*I(down(Big(M)*M,b.hi),-down(-Big(M)*M,b.lo));
}
I squareRoot(I a) {
    assert(a.lo>=0);
    auto floorRoot=[](Big n){
        Z l=0,h=bound;
        while (h-l>1) {
            Z m=(l+h)/2;
            if (Big(m)*m<=n) l=m;
            else h=m;
        }
        return l;
    };
    return {floorRoot(Big(a.lo)*M),floorRoot(Big(a.hi)*M)+1};
}
bool same(I a,I b) { return a.lo<=b.hi && b.lo<=a.hi; }

// Homogeneous tests for P=H/J, including boxes meeting H=0 or J=0.
bool third(I x,I y,I d,I W,I H,I J) {
    I q=1;
    for (int k=0;k<=3;++k,q=q*W) {
        I a=(d-x*q)*H, b=y*q*J, c=(d-y*q)*J, e=x*q*H;
        if (same(a,b)||same(W*c,e)||(k<3 && (same(c,e)||same(a,W*b)))) return true;
    }
    return false;
}
int fourth(I t,I x,I f,I W,I L,I H,I J,int cap) {
    if (same(H,J)||same(t*x,1)) return 0;
    I q=1;
    for (int m=0;m<=cap;++m) {
        I v=m%2 ? q*L : q;
        if ((m%2 && same(H,v*J)) || same((1-f*q)*H,v*J) ||
            same(W*J*(1-t*x*q),x*v*H)) return m;
        if (m%2) q=v;
    }
    return 99;
}

// V holds the components of A times a slope, with the second
// component also multiplied by D. The dot product divides by d.
struct V { I x,y; };
V operator*(I a,V u) { return {a*u.x,a*u.y}; }
bool same(V a,V b) { return same(a.x,b.x) && same(a.y,b.y); }
// Root indices in increasing order. X, Y, I, O use 0..3, 4..7,
// 8,9 and 10..12 respectively. The O order is O2,O3,O0.
struct Choice { int i,j; array<int,5> roots; };
constexpr Choice R5{1,1,{3,5,7,8,-1}}, R6{1,0,{1,4,8,10,12}}, R7{1,0,{3,6,9,10,12}},
                 R8{1,0,{1,4,6,10,12}}, R9{0,0,{0,4,9,10,-1}}, RA{0,0,{2,4,6,9,12}},
                 RB{1,1,{3,7,8,12,-1}}, RC{1,1,{1,3,5,8,10}}, RD{0,0,{0,2,9,11,-1}},
                 RE{1,1,{1,3,8,10,12}};
struct Conflict {
    int r,s,line,m;
    bool operator==(const Conflict&) const=default;
};
// Check the direct dot products and the alternating projections
// between the two available primary lines.
struct Check {
    I d,a;
    V z[13];
    int cap;
    Check(I t,I x,I d,I P,int cap):d(d),a(t*P),z{
        {1,0},{0,t},{-t,0},{0,-d/x},
        {x*a,x*a},{-a,d*a},{-a,-a},{P,-d*P},
        {-a,d*(a+1)},{-d*P-t,-d*P},{P,P+t},{-(x*a/d+1/x),x*a},{-a,-a-1}
    },cap(cap) {}
    I dot(V x,V y) const { return x.x*y.x+x.y*y.y/d; }
    array<V,2> lines(Choice b) const {
        return {b.i ? V{0,1} : V{1,0}, b.j ? V{1,-d} : V{1,1}};
    }
    // A reduced projection word for a conflict, other than the optional exception.
    bool hit(Choice b,Conflict skip={-1,-1,-1,-1}) const {
        auto u=lines(b);
        I inv[]={1/dot(u[0],u[0]),1/dot(u[1],u[1])};
        I step=dot(u[0],u[1]);
        for (int r:b.roots) for (int s:b.roots) if (0<=r && r<s) {
            if (same(-dot(z[r],z[s]),a)) return true;
            for (int k:{0,1}) {
                if (r<8 && r/4==k) continue;
                I q=-dot(z[r],u[k]);
                for (int m=1;m<=cap;++m) {
                    int j=(k+m-1)%2;
                    q=q*inv[j];
                    if ((s>=8||s/4!=j) && same(q*dot(z[s],u[j]),a)
                        && Conflict{r,s,k,m}!=skip) return true;
                    q=q*step;
                }
            }
        }
        return false;
    }

    // With two extra pairs on h we can afford only nine new primary rays.
    bool expensive() const {
        Conflict first{3,8,1,3}, second{6,10,0,2};
        if (hit(R5,first)||hit(R7,second)) return false;
        vector<V> used(z,z+8);
        for (auto [b,word]:{pair{R5,first},pair{R7,second}}) {
            auto u=lines(b);
            V w=z[word.r];
            for (int k=0;k<word.m;++k) {
                V v=u[(word.line+k)%2];
                I c=dot(w,v);
                if (same(c,0)) return false;
                w=(c/dot(v,v))*v;
                for (V option:{w,(-a/c)*v}) {
                    for (V old:used) if (same(option,old)) return false;
                    used.push_back(option);
                }
            }
        }
        return true;
    }
};

enum Case { Inner, End, Middle };
using Box=array<I,3>;
long long visited,counts[31],extra;
bool possible(Case type,bool small,Box box) {
    auto [t,h,x]=box;
    I f,d,y;
    if (type==Inner) {
        x=y=1/t-1;
        f=x*x;
        d=t*f;
        if (d.hi<=(t*t).lo) return false;
    } else {
        f=1+t;
        d=t*f;
        if (type==End) {
            y=(d+squareRoot(d*d+4*d))/2;
            x=f/y;
        } else y=f/x;
        if (min((x*x).hi,(y*y).hi)<=d.lo) return false;
    }
    I W=1/(1+d), L=1-W;
    if (type!=Middle) {
        I H=small?h:I(1), J=small?I(1):h;
        if (!third(x,y,d,W,H,J) || fourth(t,x,f,W,L,H,J,6)>6) return false;
        if (type==End && fourth(t,y,f,W,L,W*J,H,6)>6) return false;
        if (h.lo==0 || 2*d.lo<d.hi || 2*x.lo<x.hi) return true;
        Check q(t,x,d,H/J,6);
        if (type==End) return q.hit(RD);
        return q.hit(R7) && q.hit(R8);
    }

    if ((h*h).lo>W.hi) return false;
    // If direct contacts fail on both sides and the two replacements
    // are distinct, h needs two pairs away from the core.
    bool two=!same(x,y) && !same(x*x,d*(x+1)) && !same(y*y,d*(y+1));
    int cap=two?5:6;
    if (fourth(t,x,f,W,L,h,1,cap)+fourth(t,y,f,W,L,W,h,cap)>cap) return false;
    if (2*d.lo<d.hi || 2*x.lo<x.hi) return true;
    Check q(t,x,d,h,cap);
    for (Choice r:{R9,RA,RB,RC,R6,R7,RE}) if (!q.hit(r)) return false;
    if (two && q.expensive()) {++extra;return false;}
    return true;
}
void solve(Case type,bool small,Box box,int depth=0) {
    assert(depth<30);
    ++visited;
    ++counts[depth];
    if (!possible(type,small,box)) return;
    for (int k=0;k<(type==Middle?8:4);++k) {
        Box child=box;
        for (int j=0;j<(type==Middle?3:2);++j) child[j]=box[j].half(k>>j&1);
        solve(type,small,child,depth+1);
    }
}
}
int main() {
    for (Case type:{Inner,End,Middle}) {
        visited=extra=0;
        fill_n(counts,31,0);
        if (type==Middle) solve(type,true,{I(M/5,M),I(M/400,M),I(4*M/10,25*M/10)});
        else for (bool small:{true,false})
            solve(type,small,{type==Inner?I(M/10,6*M/10):I(M/5,M),I(0,M),I(0)});
        int depth=0;
        while (counts[depth+1]) ++depth;
        printf("case %d boxes %lld depth %d path exclusions %lld\n",type,visited,depth,extra);
        constexpr long long expected[]={43026,2938,130697}, last[]={15,16,18};
        assert(visited==expected[type] && depth==last[type]);
        assert(extra==(type==Middle?122:0));
    }
}

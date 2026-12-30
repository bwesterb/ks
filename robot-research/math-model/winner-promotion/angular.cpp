// Angular bounds for 043. Integer arithmetic, C++17 with __int128.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using Z = int64_t;
using Wide = __int128;
using Row = vector<Z>;
constexpr Z S = 100000000;
Z up(Z a, Z b) { assert(a >= 0 && b > 0); return (a+b-1)/b; }
struct I { Z lo,hi; };

template<class Predicate>
Z greatest(Predicate test) {
    Z lo=0, hi=S+1;
    while (lo+1<hi) {
        Z x=(lo+hi)/2;
        if (test(x)) lo=x; else hi=x;
    }
    return lo;
}

// S*cos(pi*k/(2*n)), with n a power of two.
I cosine(int k,int n) {
    assert(k>=0 && k<=2*n && !(n&(n-1)));
    if (!k) return {S,S};
    if (k==n) return {0,0};
    if (k>n) { I a=cosine(2*n-k,n); return {-a.hi,-a.lo}; }
    I a=cosine(2*k,n);
    auto root=[](Z c) {
        return greatest([=](Z x){return 2*x*x<=(S+c)*S;});
    };
    return {root(a.lo),min(S,root(a.hi)+1)};
}

Z scaled(Z x,Z a,Z b) {
    // All products fit. The largest is < 2 * 219^2 * S^4.
    assert(x>=0 && x<=S && a>0 && a<=219 && b>0 && b<=219);
    Wide u=Wide(a)*a*x*x;
    Wide v=u+Wide(b)*b*S*S;
    return greatest([=](Z y){return v*y*y<=u*S*S;});
}

// Four copies of a projective azimuth circle.
Row table(int n,int a,int b,bool ceiling) {
    Row q(8*n);
    for (int j=0;j<=n;j++) {
        I c=cosine(j,n);
        q[j]=ceiling?scaled(c.hi,a,b)+1:scaled(c.lo,a,b);
    }
    for (int j=n+1;j<8*n;j++) q[j]=q[min(j%(2*n),2*n-j%(2*n))];
    return q;
}

Z result(string label,Z total,int n,bool shared=false) {
    Z sample=up(total,2*n);
    Z error=up(10*S,(shared?3:4)*n*n);
    cout<<label<<" n="<<n<<"  "<<sample<<" + "<<error<<" = "<<sample+error<<'\n';
    return sample+error;
}

struct Private {
    int n;
    Row floor,plain,boost;
    Private(int m,bool wing): n(m), floor(2*n) {
        auto mate=table(n,1,1,false);
        auto axis=wing?table(n,200,189,false):mate;
        for (int k=0;k<2*n;k++)
            floor[k]=max(axis[k],mate[k+n]);
        plain=table(n,1,1,true);
        boost=table(n,219,200,true);
    }
    Row event(int i,bool boosted=false) const {
        Row q(2*n);
        auto &h=boosted?boost:plain;
        for (int k=0;k<2*n;k++) q[k]=max(Z(0),h[k+2*n-2*i]-floor[k]);
        return q;
    }
    Z single(bool boosted,Z target=0) const {
        Z best=0;
        for (int i=0;i<=n/2;i++) {
            Z sum=0;
            for (Z x:event(i,boosted)) sum+=x;
            if (target) {
                I t=cosine(2*i,n);
                Z p=t.lo*t.lo/S,q=up(t.hi*t.hi,S);
                Z d=max(target-p,q-target);
                sum+=up(d*d,50*S)*(2*n);
            }
            best=max(best,sum);
        }
        return best;
    }
    Z ordinaryPair() const {
        vector<Row> a;
        for (int i=0;i<=n/2;i++) a.push_back(event(i));
        Z best=0;
        for (int i=0;i<=n/2;i++) for (int j=0;j<=i;j++) {
            Z x=0;
            for (int k=0;k<2*n;k++) x+=max(a[i][k],a[j][k]);
            best=max(best,x);
        }
        return best;
    }
    Z opposite() const {
        // One boosted blocker, one ordinary blocker in each quarter.
        vector<Row> a;
        for (int i=0;i<=n;i++) a.push_back(event(i));
        Z best=0;
        for (int i=0;i<=n/2;i++) {
            auto h=event(i,true);
            Z tot=0;
            for (int j=0;j<2;j++) {
                Z opt=0;
                for (int k=j*n/2;k<=(j+1)*n/2;k++) {
                    Z x=0;
                    for (int u=j*n;u<(j+1)*n;u++) x+=max(h[u],a[k][u]);
                    opt=max(opt,x);
                }
                tot+=opt;
            }
            best=max(best,tot);
        }
        return best;
    }
};

struct Centre {
    int n;
    Row mate,plain,special;
    Centre(int m): n(m) {
        Row q=table(n,189,200,false);
        for (int k=0;k<6*n;k++) mate.push_back(max(q[k],q[k+n]));
        plain=table(n,200,219,true);
        special=table(n,1,1,true);
    }
    Z pair(bool mixed) const {
        Z best=0;
        for (int d=0;d<=n/4;d++) {
            Z first=0,second=0;
            for (int i=0;i<n/2;i++) {
                Z a=0,b=0;
                for (int k=0;k<2*n;k++) {
                    Z x=min(mate[k+n],mate[k+n-2*d]);
                    a+=max(Z(0),plain[k+n-2*i]-x);
                    b+=max(Z(0),special[k+n-2*i]-x);
                }
                first=max(first,a);second=max(second,b);
            }
            best=max(best,first+(mixed?second:first));
        }
        return best;
    }
    Z triple(bool mixed) const {
        vector<Row> p(n,Row(4*n+1));
        vector<Row> cost(n,Row(n)),rev(n,Row(n));
        Z best=0;
        Row win(4*n);
        for (int d=0;d<=n/4;d++) {
          for (int h=0;h<(mixed?n/2:1);h++) {
            Z init=0;
            for (int k=0;k<4*n;k++) {
                Z z=min(mate[k+n],mate[k+n-2*d]);
                win[k]=mixed?max(z,special[k+n-2*h]):z;
                if (k<2*n) init+=win[k]-z;
            }
            for (int i=0;i<n;i++) {
                for (int k=0;k<4*n;k++)
                    p[i][k+1]=p[i][k]+max(Z(0),plain[k+2*n-2*i]-win[k]);
            }
            for (int i=0;i<n;i++) for (int j=0;j<n;j++) {
                int t=j+n*(j<=i), mid=i+t;
                cost[i][j]=rev[j][i]=p[i][mid]-p[i][2*i]+p[j][2*t]-p[j][mid];
            }
            if (mixed) {
                for (int i=0;i<n;i++) for (int j=i+1;j<n;j++)
                    best=max(best,init+cost[i][j]+cost[j][i]);
            } else {
                for (int i=0;i<n-2;i++) for (int j=i+1;j<n-1;j++) {
                    Z v=cost[i][j];
                    for (int k=j+1;k<n;k++)
                        best=max(best,v+cost[j][k]+rev[i][k]);
                }
            }
          }
        }
        return best;
    }
};

int main() {
    Private wing(2048,true),loose(2048,false);
    assert(result("W single",wing.single(false,43800000),2048) <= 1312090);
    assert(result("W boosted",wing.single(true,41300000),2048) <= 2155910);
    assert(result("L boosted",loose.single(true),2048) <= 2462420);
    assert(result("W ordinary pair",Private(1024,true).ordinaryPair(),1024) <= 1507310);
    assert(result("W opposite",Private(512,true).opposite(),512) <= 3663220);
    assert(result("L opposite",Private(512,false).opposite(),512) <= 4280060);
    Centre small(128);
    assert(result("C pair",small.pair(false),128,true) <= 3972300);
    assert(result("C mixed pair",small.pair(true),128,true) <= 5096000);
    assert(result("C mixed triple",small.triple(true),128,true) <= 5682100);
    assert(result("C triple",Centre(512).triple(false),512,true) <= 4497330);
}

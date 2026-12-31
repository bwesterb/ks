// Directed bounds for 056t. Run through pentagon_prices.py with assertions on.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using namespace std;
using ll = long long;
using wide = __int128;
constexpr int S = 1000000000, unit = 10000000;
ll sq(ll x) { return x*x; }
ll ceildiv(ll x,ll y) { return x>0 ? (x+y-1)/y : x/y; }
ll curve(ll f) { return f+sq(f)/(3LL*S); }

// Sum of functions q min(cap, (g-s)_+) on g=0,...,n.
struct Ramp {
    vector<ll> diff;
    ll base = 0;
    int n;
    explicit Ramp(int n) : diff(n+1), n(n) {}

    void more(int s,ll q) {
        if(s>n) return;
        if(s<0) { base-=s*q; s=0; }
        diff[s]+=q;
    }
    void add(int s,int cap,ll q) {
        if(cap<=0) return;
        more(s,q);
        more(s+cap,-q);
    }
    void finish() {
        ll slope=0,p=base;
        for(ll &a:diff) { p+=slope; slope+=a; a=p; }
    }
};

struct Marker {
    int n;
    vector<ll> c,C,d,D,u,gaplow,gaphigh,sine;
    vector<vector<int>> pos,other;
    vector<int> leaf;

    ll low(int i) const {
        return curve(sq(c[2*i])/S);
    }
    ll high(int i) const {
        ll f=ceildiv(sq(C[2*i]),S);
        return f+ceildiv(sq(f),3LL*S);
    }

    // Upper tick for clipped arcsine at azimuth endpoint a and angle b.
    int arc(int a,int b) const {
        ll num=S*C[a]-u[a]*c[b];
        ll den=num>=0 ? c[2*n-b] : C[2*n-b];
        assert(den>0);
        ll k=ceildiv(num,den);
        return min(2*n,int(lower_bound(sine.begin(),sine.end(),k)-sine.begin())-2*n);
    }

    void init() {
        cin>>n;
        assert(cin && n==2048);
        c.resize(2*n+1); C=c; d=c; D=c;
        u.resize(n+1); gaplow=u; gaphigh=u;
        for(int i=0;i<=2*n;i++) cin>>c[i]>>C[i]>>d[i]>>D[i];
        for(int i=0;i<=n;i++) cin>>u[i]>>gaplow[i]>>gaphigh[i];
        assert(cin);
        for(int i=-2*n;i<=2*n;i++) sine.push_back(i<0 ? -C[2*n+i] : c[2*n-i]);
        assert(is_sorted(sine.begin(),sine.end()));
        assert(is_sorted(d.rbegin(),d.rend()) && is_sorted(D.rbegin(),D.rend()));

        Ramp mass(n);
        for(int i=0;i<n;i++) mass.add(0,2*min(i,n-1-i),gaplow[i]);
        mass.finish();
        vector<array<int,2>> top(2*n+1);
        pos.resize(2*n+1);
        other.resize(2*n+1);
        leaf.assign(2*n+1,unit);
        ll den=16LL*n*S;
        for(int b=1;b<=2*n;b++) {
            Ramp plus(n),minus(n);
            int q=arc(0,b);
            for(int i=0;i<n;i++) {
                int w=arc(i+1,b),r=max(q,w);
                q=w;
                if(r>=0) {
                    int z=min(i+1,r);
                    plus.add(i-z,min(2*z,2*(n-i)),gaphigh[i]);
                } else {
                    int z=min(i,-r);
                    minus.add(i+1-z,min(2*z,2*(n-i-1)),gaplow[i]);
                }
            }
            plus.finish();
            minus.finish();
            pos[b].resize(n+1);
            other[b].resize(n+1);
            for(int i=0;i<=n;i++) {
                pos[b][i]=int((wide(plus.diff[i])*unit+den-1)/den);
                other[b][i]=int(wide(mass.diff[i]+minus.diff[i])*unit/den);
            }
            top[b].fill(-unit);
            for(int i=1;i<=n;i++) {
                int h=max(0,other[b][i-1]-pos[b][i]);
                int y=2*(pos[b][i]-int(wide(minus.diff[i-1])*unit/den));
                top[b][0]=max(top[b][0],y);
                top[b][1]=max(top[b][1],y+int(ceildiv(12000*high(i-1),S)));
                leaf[b]=min(leaf[b],h+int(127500*low(i)/S));
            }
        }
        for(int k: {0,1}) {
            int v=unit;
            for(int b=1;b<=n;b++) {
                int sum=2*122963-top[b][k]-top[2*n+1-b][k];
                assert(sum>=0);
                v=min(v,sum/2+int(63750*k*low(b)/S));
            }
            cout<<"Paired marker credit "<<k<<" "<<v<<"\n";
            assert(v>=(k ? 63800 : 61000));
        }
    }
} m;

struct Box {
    ll lo,hi;
    Box(ll a,ll b) : lo(a),hi(b) { assert(0<=a && a<=b && b<=S); }

    // Lower and upper angle ticks for acos(sqrt(t)).
    int bottom(ll t) const {
        return int(upper_bound(m.d.begin(),m.d.end(),t,greater<ll>())-m.d.begin())-1;
    }
    int top(ll t) const {
        return min(2*m.n,int(lower_bound(m.D.begin(),m.D.end(),t,greater<ll>())-m.D.begin()));
    }
    pair<int,int> fold() const {
        int g=max(0,min(m.n,bottom(max(hi,S-lo))));
        int a=min(m.n,top(max(lo,S-hi)));
        assert(g<=a);
        return {g,a};
    }
    ll G() const {
        return curve(sq(max({0LL,S-2*hi,2*lo-S}))/S);
    }
};

using Ring = array<Box,5>;

ll ratio_of(ll x,ll a,bool hi) {
    ll b=S*a+x;
    if(!b) return hi ? S : 0;
    return ll((wide(S)*x+(hi ? b-1 : 0))/b);
}

Ring ring(int i,int j,int n) {
    ll a=ll(i)*S/n,A=ceildiv(ll(i+1)*S,n);
    ll b=ll(j)*S/n,B=ceildiv(ll(j+1)*S,n);
    Box z{ratio_of(b*(S-A),A,false),ratio_of(B*(S-a),a,true)};
    Box w{ratio_of(a*(S-B),B,false),ratio_of(A*(S-b),b,true)};
    return {Box{a,A},Box{b,B},z,Box{(S-A)*(S-B)/S,ceildiv((S-a)*(S-b),S)},w};
}

// H from a ring centre and H plus a raw deduction from a leaf.
int fee(const Box& y,const Box& x) {
    int b=max(1,x.top(S-x.hi));
    auto [g,a]=y.fold();
    return max(0,m.other[b][g]-m.pos[b][a]);
}
int pendant(const Box& x) {
    return m.leaf[max(1,x.top(x.lo))];
}
int chain(int c,const Ring &R) {
    int cost=fee(R[4],R[0])+fee(R[2],R[1]);
    if(c==1) cost+=fee(R[3],R[4])+fee(R[1],R[0])+2*pendant(R[0]);
    if(c==2) cost+=fee(R[1],R[2])+fee(R[4],R[3]);
    return cost;
}

using Row = array<int,17>;
vector<Row> rows;
array<int,9> seen;
int caseid;

void visit(const vector<int>& ids,int u,int v,int depth) {
    assert(depth<int(seen.size()));
    ++seen[depth];
    Ring r=ring(u,v,1<<depth);
    int h=chain(caseid,r);
    ll f[5];
    for(int i=0;i<5;i++) f[i]=r[i].G();
    vector<int> left;
    for(int j:ids) {
        auto &q=rows[j];
        ll win=0,marker=h;
        for(int i=0;i<5;i++) {
            win+=max(0LL,q[2+i]*f[i]/S-q[7+i]);
            marker+=q[12+i]*f[i]/S;
        }
        if(win>q[0] || (q[1]>=0 && 17*win+8*marker>q[1])) continue;
        left.push_back(j);
    }
    if(left.empty()) return;
    for(int a:{0,1}) for(int b:{0,1}) visit(left,2*u+a,2*v+b,depth+1);
}

#ifndef KS_PENTAGON_LIBRARY
int main() {
    m.init();
    for(int c:{1,2}) {
        int k;
        cin>>caseid>>k;
        assert(cin && c==caseid && k==(c==1 ? 410 : 126));
        rows.resize(k);
        for(auto &r:rows) for(auto &x:r) cin>>x;
        assert(cin);
        vector<int> ids(k);
        iota(ids.begin(),ids.end(),0);
        seen.fill(0);
        visit(ids,0,0,0);
        cout<<"Case "<<c<<" boxes at each depth";
        for(int i:seen) if(i) cout<<" "<<i;
        cout<<"\n";
        assert(accumulate(seen.begin(),seen.end(),0)==(c==1 ? 497 : 25));
    }
}
#endif

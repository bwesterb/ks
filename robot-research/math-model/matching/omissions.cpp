// The simultaneous omission check in 041c. Use run_omissions.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>

int qcount;
#include "omission_intervals.hpp"
using namespace std;
using namespace cosine;

namespace {
int R, K, n;  // R = |Q|, K = number of loose bases, n = loose and terminal rays
int first(int i) { return R+1+3*i; }
int terminals() { return bit(R+1)-1; }
struct Type { int a,b; };
vector<Type> types;
int label[32], candidate[5], skip;
Mask g[32], banned[32];
Test test;
long long starts, nodes, failures, representatives, placements, checks[3];

void edge(int x,int y) { g[x]|=bit(y); g[y]|=bit(x); }
void erase_edge(int x,int y) { g[x]^=bit(y); g[y]^=bit(x); }
bool makes_square(int x,int y) {
    for (Mask a=g[x];a;a&=a-1)
        if (g[__builtin_ctz(a)]&g[y]) return true;
    return false;
}

// A transversal can use options hitting one common Q at most, and none hitting h.
bool find_choices(int i, Mask used, int hits) {
    if (i==K) return true;
    if (i==skip) return find_choices(i+1,used,hits);
    for (int u=first(i);u<first(i+1);u++) {
        int a=hits|label[u];
        if ((a&1) || (a&(a-1)) || (g[u]&used)) continue;
        candidate[i]=u;
        if (find_choices(i+1,used|bit(u),a)) return true;
    }
    return false;
}

// A bit set indexed by subsets of Q. Combine bounds with disjoint supports.
unsigned disjoint(unsigned a,unsigned b) {
    unsigned v=0;
    for (;a;a&=a-1) for (unsigned t=b;t;t&=t-1) {
        int i=__builtin_ctz(a),j=__builtin_ctz(t);
        if (!(i&j)) v|=1u<<(i|j);
    }
    return v;
}

bool support_test() {
    unsigned bounds[32]={};
    for (int i=first(0);i<n;i++) {
        if (label[i]&1) bounds[i]=1;
        else for (int j=0;j<R;j++) if (label[i]&(2<<j))
            bounds[i]|=1u<<(1<<j);
    }
    // With R=2 we also check the general version without a strict bound.
    unsigned reject=~0u;
    if (R==2) reject^=1u<<((1<<R)-1);
    bool changed;
    do {
        changed=false;
        for (int a=first(0);a<n;a+=3) for (int j=0;j<3;j++) {
            int x=a+j;
            unsigned u=disjoint(bounds[a+(j+1)%3],bounds[a+(j+2)%3]);
            if (disjoint(u,bounds[x])&reject) return true;
            Mask outside=g[x] & ~(Mask(7)<<a) & ~Mask(terminals());
            for (;outside;outside&=outside-1) {
                int y=__builtin_ctz(outside);
                if (u&~bounds[y]) { bounds[y]|=u; changed=true; }
            }
        }
    } while (changed);
    return false;
}

// If x,y,z form a triple, the six remaining slots of their bases have
// total squared height 2. Try to cover them by at most two uses of each Q.
bool triangle_test() {
    for (int i=0;i<K;i++) for (int j=0;j<i;j++) for (int k=0;k<j;k++)
    for (int x=first(i);x<first(i+1);x++)
    for (int y=first(j);y<first(j+1);y++) if (g[x]&bit(y))
    for (int z=first(k);z<first(k+1);z++) if (g[x]&g[y]&bit(z)) {
        int q[6], count=0;
        for (int a:{x,y,z}) {
            int u=a-(a-R-1)%3;
            for (int b=u;b<u+3;b++) if (a!=b && !(label[b]&1)) q[count++]=label[b];
        }
        auto ok=[&](auto &recurse,int i,int once,int twice)->bool {
            if (i==count) return true;
            for (int m=q[i]&~twice;m;m&=m-1) {
                int c=m&-m;
                if (recurse(recurse,i+1,once|c,twice|(c&once))) return true;
            }
            return false;
        };
        if (ok(ok,0,0,0)) return true;
    }
    return false;
}

// Encode each option by the terminals and loose bases it hits.
// Two loose bases have at most one contact, so this loses no information.
using Key=array<unsigned char,12>;
set<Key> seen;
bool novel() {
    Key best;
    best.fill(255);
    int order[4],p[4],code[32];
    for (int i=0;i<R;i++) p[i]=i;
    code[0]=1;
    do {
        for (int j=0;j<R;j++) code[1+j]=1<<(1+p[j]);
        for (int i=0;i<K;i++) order[i]=i;
        do {
            for (int i=0;i<K;i++) for (int j=0;j<3;j++)
                code[first(order[i])+j]=1<<(R+1+i);
            Key key{};
            for (int i=0;i<K;i++) {
                for (int j=0;j<3;j++) {
                    int x=first(order[i])+j;
                    for (Mask t=g[x];t;t&=t-1) key[3*i+j]|=code[__builtin_ctz(t)];
                }
                sort(key.begin()+3*i,key.begin()+3*i+3);
            }
            best=min(best,key);
        } while (next_permutation(order,order+K));
    } while (next_permutation(p,p+R));
    return seen.insert(best).second;
}

void refute(int size) {
    ++placements;
    for (int d:{1,3,35}) {
        ++checks[d==1 ? 0 : d==3 ? 1 : 2];
        if (test.refuted(size,g,d)) return;
    }
    cerr<<"Unresolved R="<<R<<" K="<<K<<" masks";
    for (int j=0;j<size;j++) cerr<<' '<<g[j];
    cerr<<endl;
    exit(1);
}

void triple(int i,int j,int k) { edge(i,j); edge(i,k); edge(j,k); }

// The unique form with x=2, l=8-t. The first unmarked X vertex
// meets the two leaves carrying Q_i,Q_j. Use 1-based Q indices.
void attach(int i,int j) {
    Mask backup[32];
    copy(g,g+n,backup);
    int m=n;
    auto fresh=[&](){ g[m]=0; return m++; };
    auto marked=[&](){
        int a=fresh(),b=fresh();
        triple(0,a,b);
        return a;
    };
    int left=fresh(),right=fresh();
    triple(left,right,marked());
    vector<int> l,r;
    for (int q=1;q<=R;q++) {
        int v=fresh();
        triple(q,v,marked());
        (q==i||q==j ? l : r).push_back(v);
    }
    if (r.size()==1) r.push_back(fresh());
    assert(l.size()==2 && r.size()==2 && m==30);
    triple(left,l[0],l[1]);
    triple(right,r[0],r[1]);
    bool square=false;
    for (int u=0;u<m;u++) for (int v=0;v<u;v++)
        if (__builtin_popcount(g[u]&g[v])>1) square=true;
    if (!square) refute(m);
    copy(backup,backup+n,g);
}

void examine_failure() {
    // Smaller residual problems have already been excluded.
    for (skip=0;skip<K;skip++) if (!find_choices(0,0,0)) { skip=-1; return; }
    skip=-1;
    // Keep minimal interbase edge sets for the fixed terminal labels.
    for (int a=first(0);a<n;a++) for (int b=first(0);b<first((a-R-1)/3);b++)
    if (g[a]&bit(b)) {
        erase_edge(a,b);
        bool ok=find_choices(0,0,0);
        edge(a,b);
        if (!ok) return;
    }
    ++failures;
    if (support_test() || (R>=3 && triangle_test()) || !novel()) return;
    ++representatives;
    if (R+K<7) refute(n);
    else {
        for (int i=1;i<=R;i++) for (int j=i+1;j<=R;j++)
            if (R==3 || i==1) attach(i,j);
    }
}

void solve() {
    ++nodes;
    if (!find_choices(0,0,0)) { examine_failure(); return; }
    int c[4];
    copy(candidate,candidate+K,c);
    pair<int,int> back[6];
    int count=0;
    for (int i=1;i<K;i++) for (int j=0;j<i;j++) {
        int u=c[i],v=c[j];
        if ((banned[u]&bit(v)) || makes_square(u,v)) continue;
        edge(u,v);
        solve();
        erase_edge(u,v);
        banned[u]|=bit(v);
        back[count++]={u,v};
    }
    while (count>0) {
        auto [u,v]=back[--count];
        banned[u]^=bit(v);
    }
}

void cases(int i,int last) {
    if (i==K) { ++starts; solve(); return; }
    int u=first(i);
    for (int t=last;t<(int)types.size();t++) {
        auto [a,b]=types[t];
        label[u+1]=a;
        label[u+2]=b;
        bool ok=true;
        for (int v:{u+1,u+2}) for (int w=0;w<=R;w++) if (label[v]>>w&1) {
            if (makes_square(v,w)) ok=false;
            edge(v,w);
        }
        if (ok) cases(i+1,t);
        for (int v:{u+1,u+2}) for (int w=0;w<=R;w++) if (label[v]>>w&1)
            erase_edge(v,w);
    }
}

void run(int r,int k) {
    R=qcount=r;
    K=k;
    assert(K<=4 && R<=4 && R+K<=7);
    types.clear();
    for (int a=0;a<=terminals();a++) for (int b=a;b<=terminals();b++)
        if (!(a&b)) types.push_back({a,b});
    seen.clear();
    n=first(K);
    fill(g,g+32,0);
    fill(label,label+32,0);
    fill(banned,banned+32,0);
    for (int i=first(0);i<n;i+=3) triple(i,i+1,i+2);
    starts=nodes=failures=representatives=placements=0;
    fill(checks,checks+3,0);
    skip=-1;
    cases(0,0);
    cout<<R<<' '<<K<<' '<<starts<<' '<<nodes<<' '<<failures<<' '
        <<representatives<<' '<<placements<<' '<<checks[1]<<' '<<checks[2]<<endl;
}
}

int main() {
    cout<<"R l starts nodes minimal representatives checks depth3 depth35\n";
    for (int r=2;r<=4;r++) for (int k=2;k<=4 && r+k<=7;k++) run(r,k);
}

// Line 6, lower bound on E. See 031b. GCC or Clang with C++17.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;

using Mask = uint32_t;
constexpr Mask bit(int i) { return Mask(1)<<i; }
int pop(Mask mask) { return __builtin_popcount(mask); }
#define LOOP(x,S) for (Mask tmp_##x=(S),x; tmp_##x && (x=__builtin_ctz(tmp_##x),true); tmp_##x&=tmp_##x-1)
constexpr int n=29, groups=11;
constexpr Mask C=15, P=bit(n)-16;
constexpr int A=155524, B=26240, D=A-B, unit=10000000;
int E, deficit, increases, W; // extra pair limit, bounds on d,h, sum of centre costs
int z[n], m[n], q[n], k[n], loc[n];
Mask ba[groups], pv[groups], bg[n], G[n], equiv[n];
long long centres=0, prefixes=0, nodes=0, forced=0, strict=0, signs=0;

void initialise() {
    // Shared rays 0 and 1 are in the first base. 2 and 3 have two wings each.
    ba[0]=bit(0)|bit(1)|bit(4);
    for (int i=1;i<=6;i++) ba[i]=bit(i<3 ? i-1 : (i-3)/2+2)|(3u<<(2*i+3));
    for (int i=7;i<=10;i++) ba[i]=7u<<(3*i-4);
    for (int j=0;j<groups;j++) {
        pv[j]=ba[j]&P;
        LOOP(x,ba[j]) {
            bg[x]|=ba[j]^bit(x);
            loc[x]=j;
        }
    }
    for (int x=0;x<n;x++) {
        G[x]=bg[x];
        z[x]=pop(bg[x]&C);
    }
}
void add(int a,int b) { G[a]|=bit(b); G[b]|=bit(a); }
void erase_pair(int a,int b) { G[a]^=bit(b); G[b]^=bit(a); }

// An additional edge must make no triangle and no square.
bool possible(int i,int j) {
    if ((G[i]&bit(j)) || (G[i]&G[j])) return false;
    LOOP(x,G[i]) if (G[x]&G[j]) return false;
    return true;
}

#include "geometry.hpp"

struct State {
    Mask open[n];     // available private-private pairs
    uint8_t cap[n];   // upper bounds on final m
};
void deny(State &s,int x,Mask y) {
    y&=s.open[x];
    s.open[x]^=y;
    LOOP(i,y) s.open[i]^=bit(x);
}
void drop(State &s,Mask a,Mask b) {
    LOOP(x,a) s.open[x]&=~b;
    LOOP(x,b) s.open[x]&=~a;
}

// Number of different private groups represented in x.
int contacts(Mask x) {
    constexpr Mask pairs=bit(5)|bit(7)|bit(9)|bit(11)|bit(13)|bit(15);
    constexpr Mask triples=bit(17)|bit(20)|bit(23)|bit(26);
    Mask first=(x|(x>>1))&(pairs|triples);
    return pop((x&bit(4))|first|((x>>2)&triples));
}

// Return 0 for impossible, 1 for ordinary branching, 2 for a forced pair.
int bounds(State &s,int &a,int &b) {
    int d=0,h=0,missing[groups],want[groups];
    for (int j=0;j<groups;j++) {
        Mask targets=0;
        int need=0,prior=d;
        LOOP(x,pv[j]) {
            h+=max(0,m[x]-2);
            int cap=min(int(s.cap[x]),m[x]+contacts(s.open[x]));
            d+=max(0,2-cap);
            need+=max(0,2-m[x]);
            targets|=s.open[x];
        }
        // Each pair of different bases has at most one private contact.
        d=max(d,prior+need-contacts(targets));
        missing[j]=d-prior;
        want[j]=need;
        if (h>increases || d>deficit) return 0;
    }
    if (h==increases)
        for (int x=4;x<n;x++) if (m[x]>=2 && s.open[x]) deny(s,x,s.open[x]);

    if (d==deficit) {
        for (int j=0;j<groups;j++) {
            if (!want[j] || missing[j]) continue;
            // Each slot in this group needs final m at least two.
            LOOP(x,pv[j]) if (m[x]<2) {
                Mask t=s.open[x];
                int count=contacts(t), need=2-m[x];
                if (count<need) return 0;
                if (count!=need) continue;
                LOOP(y,t) {
                    Mask g=pv[loc[y]];
                    if (pop(g&t)==1) {
                        a=x; b=y;
                        return 2;
                    }
                    // x must use this target group. Its mates cannot use it.
                    drop(s,pv[j]^bit(x),g);
                }
            }
        }
    }
    return 1;
}

// After a new pair at a, check and propagate k(a)+k(x) <= 7.
bool update(State &s,int a) {
    if (m[a]>s.cap[a]) return false;
    LOOP(x,G[a]&P&~bg[a]) {
        int upper=7-k[a]-z[x]-q[x];
        if (m[x]>upper) return false;
        s.cap[x]=min(upper,int(s.cap[x]));
        s.cap[a]=min(7-k[x]-z[a]-q[a],int(s.cap[a]));
        if (m[x]==s.cap[x]) deny(s,x,s.open[x]);
    }
    if (s.cap[a]==m[a]) {
        deny(s,a,s.open[a]);
    } else {
        LOOP(x,s.open[a]) if (k[a]+k[x]+2>7) deny(s,a,bit(x));
    }
    return true;
}
void restrict_pairs(State &s,int a,int b) {
    Mask near=G[a];
    LOOP(x,G[a]) near|=G[x];
    deny(s,b,near);
}

// Fix the centres assigned 1, then choose one eligible private slot
// from each remaining base, in increasing order of domain size.
struct Choice { Mask w[groups]; int count; };
vector<Choice> order;
Mask colour(const Choice &c,int i,Mask no,Mask yes) {
    if (i==c.count) return yes;
    LOOP(x,c.w[i]&~no)
        if (Mask sol=colour(c,i+1,no|G[x],yes|bit(x))) return sol;
    return 0;
}
void prepare_choices() {
    vector<pair<int,Choice>> choices;
    for (int sub=15;sub>=0;--sub) {
        Mask no=0;
        LOOP(x,sub) no|=G[x];
        if (no&sub) continue;
        Choice c{};
        int r=1;
        for (int j=0;j<groups;j++) if (!(ba[j]&sub)) {
            c.w[c.count++]=pv[j]&~no;
            r*=pop(pv[j]&~no);
        }
        if (!r) continue;
        stable_sort(c.w,c.w+c.count,[](auto x,auto y) { return pop(x)<pop(y); });
        choices.emplace_back(10000*c.count+r,c);
    }
    stable_sort(choices.begin(),choices.end(),[](auto &a,auto &b) { return a.first<b.first; });
    order.clear();
    for (const auto &c:choices) order.push_back(c.second);
}
void visit(State &s,Mask unused,size_t first);
void select_pair(State &s,Mask unused,size_t first,int a,int b) {
    ++m[a]; ++m[b]; ++k[a]; ++k[b];
    // Forbid paths of length two or three using the new edge.
    restrict_pairs(s,a,b);
    restrict_pairs(s,b,a);
    drop(s,G[a]&P,G[b]&P);
    add(a,b);
    if (update(s,a) && update(s,b)) visit(s,unused&~bit(a)&~bit(b),first);
    erase_pair(a,b);
    --m[a]; --m[b]; --k[a]; --k[b];
}
void visit(State &s,Mask unused,size_t first) {
    ++nodes;
    int a,b;
    int status=bounds(s,a,b);
    if (!status) return;
    if (status==2) {
        ++forced;
        select_pair(s,unused,first,a,b);
        return;
    }
    Mask yes=0;
    while (first<order.size() && !(yes=colour(order[first],0,0,0))) ++first;
    if (!yes) {
        if (cycle_root()>=0) { ++strict; return; }
        if (sign_contradiction()) { ++signs; return; }
        cerr<<"Unresolved partial graph";
        for (Mask v:G) cerr<<' '<<v;
        cerr<<'\n';
        exit(1);
    }
    // A colouring survives unless some open pair in yes is selected.
    for (Mask rest=yes;rest;rest&=rest-1) {
        int x=__builtin_ctz(rest);
        LOOP(y,rest&s.open[x]) {
            State child=s;
            Mask xx=(unused&bit(x)) ? equiv[x]&unused : bit(x);
            Mask yy=(unused&bit(y)) ? equiv[y]&unused : bit(y);
            // Later choices can exclude every equivalent pair.
            drop(s,xx,yy);
            select_pair(child,unused,first,x,y);
        }
    }
}

// Fixed centre degrees and all pairs incident to a centre. Prepare
// the private search and check the winner bound with endpoint prices.
void solve() {
    ++centres;
    State s{};
    int d=0;
    for (int x=4;x<n;x++) {
        m[x]=q[x];
        k[x]=z[x]+2*q[x];
        int cap=5-z[x]-q[x];
        LOOP(c,G[x]&C&~bg[x]) cap=min(cap,7-k[c]-z[x]-q[x]);
        if (cap<q[x]) return;
        s.cap[x]=cap;
        d+=max(0,2-cap);
    }
    if (d>deficit) return;
    for (int x=4;x<n;x++) {
        int extra=0;
        for (int y=4;y<n;y++)
            if (x!=y && k[x]+k[y]+2<=7 && possible(x,y) && s.cap[y]>q[y]) ++extra;
        s.cap[x]=min(int(s.cap[x]),q[x]+extra);
    }
    for (int rate=0;rate<=14;rate++) {
        int budget=W+50*A-unit;
        for (int x=4;x<n;x++) {
            int best=-unit;
            for (int t=q[x];t<=s.cap[x];t++) {
                int price=(2*(z[x]+q[x]+t)-7)*rate*500;
                best=max(best,(t-2)*B-D*max(0,2-t)-(t-q[x])*price);
            }
            budget+=best;
        }
        if (budget<0) return;
    }
    ++prefixes;
    for (int x=4;x<n;x++) {
        equiv[x]=0;
        for (int y=4;y<n;y++) {
            if (x!=y && k[x]+k[y]+2<=7 && possible(x,y) &&
                s.cap[x]>q[x] && s.cap[y]>q[y]) s.open[x]|=bit(y);
            if (loc[x]==loc[y] && (G[x]&C)==(G[y]&C)) equiv[x]|=bit(y);
        }
    }
    if (!deficit) {
        for (int x=4;x<n;x++) {
            if (s.cap[x]<2) return;
            int lo=max(m[x]+1,2)+z[x]+q[x];
            LOOP(y,s.open[x]) if (lo+max(m[y]+1,2)+z[y]+q[y]>7) deny(s,x,bit(y));
        }
    }
    prepare_choices();
    visit(s,P,0);
}

// Interchangeable groups in descending lexicographic order, comparing
// first by centre and then by private slot. Centres are added in order.
bool ordered(int x) {
    int b=loc[x];
    if (!(b==4 || b==6 || b>=8)) return true;
    for (int c=0;c<4;c++) {
        int y=__builtin_ctz(pv[b-1]);
        LOOP(t,pv[b]) {
            int u=G[t]&bit(c),v=G[y]&bit(c);
            if (u!=v) return v>u;
            ++y;
        }
    }
    return true;
}
void assign(int i,int remaining,int start) {
    if (!remaining) {
        if (i==3) solve();
        else assign(i+1,m[i+1]-q[i+1],4);
        return;
    }
    for (int j=start;j<n;j++) {
        if (j>4 && loc[j]==loc[j-1] && (G[j]&C)==(G[j-1]&C)) continue;
        if (k[i]+z[j]+2*q[j]+2>7 || !possible(i,j)) continue;
        add(i,j);
        ++q[j];
        if (ordered(j)) assign(i,remaining-1,j+1);
        --q[j];
        erase_pair(i,j);
    }
}
int cost(int i) {
    constexpr int ordinary[2][5]={
        {0,234938,454320,540480,622096},
        {155524,371660,530500,622096,0}
    };
    if (q[i]) {
        if (z[i]==0 && m[i]==2) return q[i]==1 ? 460200 : 469875;
        if (z[i]==0 && m[i]==3) return 562925;
        if (z[i]==1 && m[i]==1) return 382500;
        if (z[i]==1 && m[i]==2) return 546500;
    }
    return ordinary[z[i]][m[i]];
}
void degrees(int i) {
    if (i<4) {
        for (m[i]=q[i]; (k[i]=m[i]+q[i]+z[i])<=4; ++m[i]) degrees(i+1);
        return;
    }
    if (m[0]>m[1] || m[2]>m[3]) return;
    for (int x=0;x<4;x++) LOOP(y,G[x]&C&~bg[x]) if (k[x]+k[y]>7) return;
    W=0;
    for (int x=0;x<4;x++) W+=cost(x);
    int extra=2*E-50-m[0]-m[1]-m[2]-m[3];
    int budget=W+50*A+extra*B-unit;
    if (budget<max(-extra,0)*D) return;
    deficit=budget/D;
    increases=extra+deficit;
    assign(0,m[0]-q[0],4);
}
void centre_pairs(int i,int j) {
    if (i==3) { degrees(0); return; }
    int a=(j==3 ? i+1 : i),b=(j==3 ? a+1 : j+1);
    centre_pairs(a,b);
    if (possible(i,j)) {
        ++q[i]; ++q[j];
        add(i,j);
        centre_pairs(a,b);
        erase_pair(i,j);
        --q[i]; --q[j];
    }
}
int main(int argc,char **argv) {
    if (argc!=2 || (E=atoi(argv[1]))<31 || E>32) {
        cerr<<"Usage: search 31 or search 32\n";
        return 2;
    }
    initialise();
    centre_pairs(0,1);
    cout<<"E <= "<<E<<" centres "<<centres<<" prefixes "<<prefixes<<"\n";
    cout<<"nodes "<<nodes<<" forced "<<forced<<" strict "<<strict<<" signs "<<signs<<"\n";
}

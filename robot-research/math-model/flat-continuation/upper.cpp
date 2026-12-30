// Complete a flat eleven-base incidence type at a specified E. See 031c and 031g.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

using Mask=uint32_t;
constexpr Mask bit(int i) { return Mask(1)<<i; }
int pop(Mask mask) { return __builtin_popcount(mask); }
#define LOOP(x,S) for (Mask tmp_##x=(S),x; tmp_##x && (x=__builtin_ctz(tmp_##x),true); tmp_##x&=tmp_##x-1)
constexpr int n=29, groups=11;
constexpr Mask C=15, P=bit(n)-16;
int E, z[n], m[n], q[n], k[n], loc[n], last[groups];
Mask ba[groups], pv[groups], bg[n], G[n];
Mask starts[4]; // first slot of each group, indexed by group size
vector<array<int,4>> symmetries;
long long placements=0, prefixes=0, profiles=0, nodes=0;
long long cycles=0, coloured=0, signs=0;

// Optionally cap private deficits using the 031b charge budget on line 6.
bool charges=false;
int deficit, min_deficit[n+1];
constexpr int A=155524, B=26240, D=A-B, unit=10000000;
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

void initialise(int line) {
    string row;
    for (int i=0;i<line;i++) {
        if (!getline(cin,row)) { cerr<<"Missing incidence row\n"; exit(2); }
    }
    replace(row.begin(),row.end(),',',' ');
    istringstream input(row);
    int deg[n]={}, label[n], data[groups][3];
    for (auto &triple:data) for (int &x:triple) {
        if (!(input>>x) || x<0 || x>=n) exit(2);
        ++deg[x];
    }
    int ct=0;
    for (int i=0;i<n;i++) {
        assert(deg[i]==1 || deg[i]==2);
        label[i]=(deg[i]==2 ? ct++ : -1);
    }
    assert(ct==4);
    // Centres first, then private slots grouped by the centre set of the base.
    Mask type[groups]={};
    for (int j=0;j<groups;j++)
        for (int x:data[j]) if (label[x]>=0) type[j]|=bit(label[x]);
    sort(type,type+groups,[](Mask a,Mask b) {
        return pop(a)==pop(b) ? a<b : pop(a)>pop(b);
    });
    int pos=4;
    for (int j=0;j<groups;j++) {
        int h=3-pop(type[j]);
        if (h) starts[h]|=bit(pos);
        pv[j]=(bit(h)-1)<<pos;
        ba[j]=type[j]|pv[j];
        pos+=h;
        last[j]=pos-1;
        LOOP(x,ba[j]) {
            bg[x]|=ba[j]^bit(x);
            loc[x]=j;
        }
    }
    assert(pos==n);
    for (int i=0;i<n;i++) {
        G[i]=bg[i];
        z[i]=pop(bg[i]&C);
    }
    array<int,4> p={0,1,2,3};
    do {
        int counts[16]={};
        for (Mask t:type) {
            Mask image=0;
            LOOP(i,t) image|=bit(p[i]);
            ++counts[image];
            --counts[t];
        }
        if (all_of(counts,counts+16,[](int a){return a==0;})) symmetries.push_back(p);
    } while (next_permutation(p.begin(),p.end()));
}
int contacts(Mask x) {
    Mask first=(x|(x>>1))&(starts[2]|starts[3]);
    return pop((x&starts[1])|first|((x>>2)&starts[3]));
}
void add(int a,int b) { G[a]|=bit(b); G[b]|=bit(a); }
void erase_pair(int a,int b) { G[a]^=bit(b); G[b]^=bit(a); }
bool possible(int a,int b) {
    if ((G[a]&bit(b)) || (G[a]&G[b])) return false;
    LOOP(x,G[a]) if (G[x]&G[b]) return false;
    return true;
}

#include "geometry.hpp"

// Rules B and V, applied when all degrees in a base or at a centre are known.
bool base_bound(int j) {
    int d=pop(ba[j]&C), untouched=10+d, zeros=0, small=0;
    LOOP(x,ba[j]) {
        untouched-=k[x];
        int side=m[x]+z[x]-d+(x<4);
        zeros+=(side==0);
        small+=(side<=1);
    }
    return untouched >= (zeros ? 4 : small>=2 ? 3 : small ? 2 : 0);
}
Mask missing[n];
bool can_cover(int x,Mask options) {
    LOOP(c,missing[x]) if (!(options&bg[c])) return false;
    return true;
}

struct State { Mask open[n]; };
void deny(State &s,int x,Mask y) {
    y&=s.open[x];
    s.open[x]^=y;
    LOOP(i,y) s.open[i]^=bit(x);
}
void drop(State &s,Mask a,Mask b) {
    LOOP(x,a) s.open[x]&=~b;
    LOOP(x,b) s.open[x]&=~a;
}
void restrict_pairs(State &s,int a,int b) {
    Mask near=G[a];
    LOOP(x,G[a]) near|=G[x];
    deny(s,b,near);
}
bool colouring(Mask yes=0,Mask no=0) {
    for (Mask b:ba) if (!(b&yes)) {
        LOOP(x,b&~no) if (colouring(yes|bit(x),no|G[x])) return true;
        return false;
    }
    return true;
}
void complete() {
    if (colouring()) { ++coloured; return; }
    if (cycle_root()>=0) { ++cycles; return; }
    if (sign_contradiction()) { ++signs; return; }
    cerr<<"Unresolved graph";
    for (Mask v:G) cerr<<' '<<v;
    cerr<<'\n';
    exit(1);
}

// Fit the private pairs with the degrees fixed.
Mask equiv[n], at_most_two, at_most_three, at_most_four;
int need[n];
void fit(State &s,Mask live,Mask unused,int low_pairs,int spare_two,int depth) {
    ++nodes;
#ifdef REPORT
    if (nodes%500000000==0)
        cerr<<nodes<<" nodes, "<<profiles<<" profiles, "<<prefixes<<" prefixes, "
            <<placements<<" placements, "<<cycles<<" cycles, "<<coloured<<" coloured, "
            <<signs<<" signs\n";
#endif
    if (!live) { complete(); return; }
    if (!low_pairs) drop(s,live&at_most_three,live&at_most_three);
    if (!spare_two) drop(s,live&at_most_two,live&at_most_four);

    int best=1000,a=-1;
    Mask choices=0;
    for (int g=groups-1;g>=0;--g) {
        int req=0;
        Mask targets=0;
        LOOP(x,live&pv[g]) {
            Mask t=s.open[x];
            int count=contacts(t);
            if (count<need[x]) return;
            req+=need[x];
            targets|=t;
            int score=10*(count-need[x])+pop(t);
            if (score<best) { best=score; a=x; choices=t; }
        }
        if (req>contacts(targets)) return;
    }
    if (!depth) {
        // Slots adjacent to the same centre require distinct new neighbours.
        for (int c=0;c<4;c++) {
            int req=0;
            Mask targets=0;
            LOOP(x,live&G[c]) { req+=need[x]; targets|=s.open[x]; }
            if (req>pop(targets)) return;
        }
    } else if (depth%4==0 && cycle_root()>=0) {
        ++cycles;
        return;
    }
    // Every completion uses at least one of the remaining pairs at a.
    assert(a>=4);
    LOOP(b,choices) {
        if (!(s.open[a]&bit(b))) continue;
        State child=s;
        Mask aa=(unused&bit(a)) ? equiv[a]&unused : bit(a);
        Mask bb=(unused&bit(b)) ? equiv[b]&unused : bit(b);
        drop(s,aa,bb);
        restrict_pairs(child,a,b);
        restrict_pairs(child,b,a);
        drop(child,G[a]&P,G[b]&P);
        Mask rest=live;
        if (!--need[a]) { rest^=bit(a); deny(child,a,child.open[a]); }
        if (!--need[b]) { rest^=bit(b); deny(child,b,child.open[b]); }
        add(a,b);
        int used_low=(k[a]<=3 && k[b]<=3);
        int used_two=(k[a]<=2)+(k[b]<=2)-(k[a]==5)-(k[b]==5);
        assert(used_low<=low_pairs && used_two<=spare_two);
        fit(child,rest,unused&~bit(a)&~bit(b),low_pairs-used_low,spare_two-used_two,depth+1);
        erase_pair(a,b);
        ++need[a]; ++need[b];
    }
}

State available;
void start_fit(int low_pairs,int spare_two) {
    ++profiles;
    Mask live=0;
    State s{};
    at_most_two=at_most_three=at_most_four=0;
    for (int x=4;x<n;x++) {
        if (need[x]) {
            live|=bit(x);
            LOOP(y,available.open[x]) if (need[y] && k[x]+k[y]<=7) s.open[x]|=bit(y);
            if (contacts(s.open[x])<need[x]) return;
            if (k[x]<=2) at_most_two|=bit(x);
            if (k[x]<=3) at_most_three|=bit(x);
            if (k[x]<=4) at_most_four|=bit(x);
            equiv[x]=0;
            LOOP(y,pv[loc[x]])
                if ((G[x]&C)==(G[y]&C) && m[x]==m[y]) equiv[x]|=bit(y);
        }
        if (k[x]==5 && !can_cover(x,s.open[x])) return;
    }
    fit(s,live,live,low_pairs,spare_two,0);
}

// A suffix needs sum w of private extra degrees. At most b of its
// private-private ends may have k >= 4. Maximise #ends(k<=2) - #ends(k=5).
// Every reachable value lies in [-78,78]. The empty suffix has value 0.
constexpr int impossible=-100;
int8_t suffix[n+1][79][40];
int hi[n], minimum[n+1], maximum[n+1], previous[n], total, pairs_needed;

void prepare_suffix() {
    int ww=0,ll=0,ql=0,first_loose=n;
    for (int j=0;j<groups;j++) {
        Mask options=0;
        LOOP(x,pv[j]) {
            options|=available.open[x];
            if (!z[x]) { ql+=q[x]; first_loose=min(first_loose,int(x)); }
        }
        for (int h=j+1;h<groups;h++) if (options&pv[h]) {
            ww+=bool(ba[j]&C) && bool(ba[h]&C);
            ll+=!(ba[j]&C) && !(ba[h]&C);
        }
    }
    for (int x=n-1;x>=4;--x) {
        for (int w=minimum[x];w<=min(maximum[x],total);w++) {
            int8_t *row=suffix[x][w];
            fill(row,row+pairs_needed+1,impossible);
            if (x==first_loose &&
                (w<ql+pairs_needed-ww || w>ql+pairs_needed+ll)) continue;
            int low=max(q[x],w-maximum[x+1]);
            int high=min(hi[x],w-minimum[x+1]);
            for (int t=low;t<=high;t++) {
                int ends=t-q[x],v=t+q[x]+z[x];
                int cost=ends*(v>=4),gain=ends*((v<=2)-(v==5));
                const int8_t *src=suffix[x+1][w-t];
                for (int b=cost;b<=pairs_needed;b++) {
                    int u=src[b-cost];
                    if (u!=impossible && u+gain>row[b]) row[b]=u+gain;
                }
            }
        }
    }
}
void degrees_private(int x,int w,int b,int spare_two,int d) {
    if (d<min_deficit[x]) return;
    if (b<0 || w<minimum[x] || w>maximum[x] || suffix[x][w][b]+spare_two<0) return;
    if (x==n) { start_fit(b,spare_two); return; }
    int cap=hi[x];
    // Order degrees among slots with identical centre contacts.
    if (x>4 && loc[x]==loc[x-1] && (G[x]&C)==(G[x-1]&C)) cap=min(cap,m[x-1]);
    // Do the same lexicographically in identical groups.
    if (previous[x]) {
        bool equal=true;
        for (int y=x-1;y>=4 && loc[y]==loc[x];--y)
            if (m[y]!=m[previous[y]]) equal=false;
        if (equal) cap=min(cap,m[previous[x]]);
    }
    for (int t=q[x];t<=cap;t++) {
        int v=t+q[x]+z[x], ends=t-q[x];
        m[x]=t; k[x]=v; need[x]=ends;
        if (last[loc[x]]==x && !base_bound(loc[x])) continue;
        degrees_private(x+1,w-t,b-ends*(v>=4),spare_two+ends*((v<=2)-(v==5)),d-max(0,2-t));
    }
}

void solve() {
    ++placements;
    for (int x=0;x<n;x++) {
        missing[x]=0;
        for (int c=0;c<4;c++)
            if (x!=c && !(G[x]&bit(c)) && !(G[x]&bg[c]) && !(bg[x]&G[c]))
                missing[x]|=bit(c);
        if (x<4 && k[x]==4 && missing[x]) return;
    }
    for (int j=0;j<groups;j++) {
        if (!pv[j]) { if (!base_bound(j)) return; continue; }
        bool same=(j && (ba[j]&C)==(ba[j-1]&C));
        int size=pop(pv[j]);
        if (same) LOOP(x,pv[j]) if ((G[x]&C)!=(G[x-size]&C)) same=false;
        LOOP(x,pv[j]) previous[x]=same ? x-size : 0;
    }

    total=2*E-m[0]-m[1]-m[2]-m[3];
    int pp_ends=total;
    for (int x=4;x<n;x++) {
        pp_ends-=q[x];
        hi[x]=5-z[x]-q[x];
        LOOP(c,G[x]&C&~bg[x]) hi[x]=min(hi[x],7-k[c]-z[x]-q[x]);
        if (hi[x]<q[x]) return;
    }
    if (pp_ends<0) return;
    assert(pp_ends%2==0);
    pairs_needed=pp_ends/2;
    int score=0;
    for (int x=n-1;x>=4;--x) {
        Mask options=0;
        for (int y=4;y<n;y++)
            if (x!=y && hi[y]>q[y] && z[x]+2*q[x]+z[y]+2*q[y]+2<=7 &&
                possible(x,y)) options|=bit(y);
        available.open[x]=options;
        hi[x]=min(hi[x],q[x]+contacts(options));
        if (z[x]+q[x]+hi[x]==5 && !can_cover(x,options)) --hi[x];
        if (hi[x]<q[x]) return;
        min_deficit[x]=min_deficit[x+1]+max(0,2-hi[x]);
        if (min_deficit[x]>deficit) return;
        minimum[x]=minimum[x+1]+q[x];
        maximum[x]=maximum[x+1]+hi[x];
        int best=-100;
        for (int t=q[x];t<=hi[x];t++)
            best=max(best,5*t-(t-q[x])*(2*(t+q[x]+z[x])-7));
        score+=best;
    }
    if (score<5*total || maximum[4]<total) return;
    if (cycle_root()>=0) { ++cycles; return; }
    ++prefixes;
    prepare_suffix();
    degrees_private(4,total,pairs_needed,0,deficit);
}

// Lexicographic order of identical groups, scanning by centre then slot.
bool ordered(int x) {
    int b=loc[x];
    if (!b || (ba[b]&C)!=(ba[b-1]&C)) return true;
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
void degrees_centres(int i) {
    if (i<4) {
        for (m[i]=q[i]; (k[i]=m[i]+q[i]+z[i])<=4; ++m[i]) degrees_centres(i+1);
        return;
    }
    for (auto p:symmetries) for (int j=0;j<4;j++) {
        if (m[p[j]]<m[j]) return;
        if (m[p[j]]>m[j]) break;
    }
    for (int x=0;x<4;x++) LOOP(y,G[x]&C&~bg[x]) if (k[x]+k[y]>7) return;
    deficit=50;
    if (charges) {
        int W=0;
        for (int x=0;x<4;x++) W+=cost(x);
        int extra=2*E-50-m[0]-m[1]-m[2]-m[3];
        int budget=W+50*A+extra*B-unit;
        if (budget<max(-extra,0)*D) return;
        deficit=budget/D;
    }
    assign(0,m[0]-q[0],4);
}
void centre_pairs(int i,int j) {
    if (i==3) { degrees_centres(0); return; }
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
    if (argc==4 && atoi(argv[1])==6 && string(argv[3])=="charges") charges=true;
    if (argc!=3+int(charges) || atoi(argv[1])<1 || atoi(argv[1])>7 || (E=atoi(argv[2]))<30 || E>39) {
        cerr<<"Usage: upper line E [charges] < ../flat-data/flat11.txt\n";
        return 2;
    }
    initialise(atoi(argv[1]));
    centre_pairs(0,1);
    cout<<"line "<<argv[1]<<" E "<<E<<" centres "<<placements<<" prefixes "<<prefixes
        <<" profiles "<<profiles<<" nodes "<<nodes<<" cycles "<<cycles
        <<" coloured "<<coloured<<" signs "<<signs<<'\n';
}

// Final contact placement for 031e, with only the pentagon filter.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using Mask = uint32_t;
constexpr Mask bit(int x) { return Mask(1)<<x; }
int pop(Mask x) { return __builtin_popcount(x); }
#define LOOP(x,S) for (Mask t_##x=(S),x; t_##x && (x=__builtin_ctz(t_##x),true); t_##x&=t_##x-1)
constexpr int n=29, groups=11;
constexpr Mask C=15, P=bit(n)-16;
Mask ba[groups], pv[groups], bg[n], G[n];
int loc[n], z[n], m[n], k[n], q[n], need[n], h;
bool same[groups];
long long placements, prefixes, paths, nodes;

void initialise() {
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
bool possible(int a,int b) {
    if ((G[a]&bit(b)) || (G[a]&G[b])) return false;
    LOOP(x,G[a]) if (G[x]&G[b]) return false;
    return true;
}
int contacts(Mask x) {
    Mask b=0;
    LOOP(y,x) b|=bit(loc[y]);
    return pop(b);
}

// Check all pentagons closed by the new extra pair ab.
bool forbidden(int a,int b,Mask low) {
    LOOP(u,G[a]) LOOP(w,G[b]) LOOP(v,G[u]&G[w]) {
        int x[]={a,int(u),int(v),int(w),b};
        bool F[5];
        for (int i=0;i<5;i++) {
            Mask next=bit(x[(i+1)%5])|bit(x[(i+4)%5]);
            F[i]=(low&bit(x[i])) && pop(bg[x[i]]&next)==1;
        }
        for (int i=0;i<5;i++)
            if (F[i] && F[(i+1)%5] && (low&bit(x[(i+3)%5]))) return true;
    }
    return false;
}

// Fill remaining exact degrees. Try a slot with few options,
// narrowing to a single compulsory target group whenever possible.
void fit(Mask high) {
    ++nodes;
    int a=-1;
    Mask options=0;
    for (int j=0;j<groups;j++) {
        Mask targets=0;
        int required=0;
        LOOP(x,pv[j]) if (need[x]) {
            required+=need[x];
            Mask t=0;
            for (int y=4;y<n;y++) {
                if (!need[y] || k[x]+k[y]>7) continue;
                if ((high&bit(x)) && (high&bit(y))) continue;
                if (possible(x,y) && !forbidden(x,y,P^high)) t|=bit(y);
            }
            targets|=t;
            int c=contacts(t);
            if (c<need[x]) return;
            if (c==need[x]) {
                Mask original=t;
                LOOP(y,original) {
                    Mask u=pv[loc[y]]&original;
                    if (pop(u)<pop(t)) t=u;
                }
            }
            if (a<0 || pop(t)<pop(options)) { a=x; options=t; }
        }
        if (required>contacts(targets)) return;
    }
    if (a<0) {
        cerr<<"Unresolved graph\n";
        for (Mask x:G) cerr<<x<<' ';
        cerr<<'\n';
        exit(1);
    }
    LOOP(b,options) {
        add(a,b); --need[a]; --need[b];
        fit(high);
        erase_pair(a,b); ++need[a]; ++need[b];
    }
}

void path(int last,Mask high,Mask avail) {
    if (pop(high)==h) {
        ++paths;
        for (int j=0;j<groups;j++) {
            int u=10+pop(ba[j]&C);
            LOOP(x,ba[j]) u-=k[x];
            if (u<0) return;
        }
        for (int x=4;x<n;x++) {
            need[x]=m[x]-q[x]-pop(G[x]&P&~bg[x]);
            if (need[x]<0) return;
        }
        fit(high);
        return;
    }
    LOOP(x,avail) {
        int g=loc[x];
        if (same[g] && !(pv[g-1]&high)) continue;
        if (x>4 && g==loc[x-1] && (G[x]&C)==(G[x-1]&C)) continue;
        if (last>=0) {
            if (k[x]+1+k[last]>7 || !possible(x,last)) continue;
            add(x,last);
        }
        ++m[x]; ++k[x];
        path(x,high|bit(x),avail&~pv[g]);
        --m[x]; --k[x];
        if (last>=0) erase_pair(x,last);
    }
}

void prepare() {
    ++placements;
    for (int c=0;c<4;c++) if (k[c]==4) {
        for (int y=0;y<4;y++) if (c!=y && !(G[c]&bit(y))
                && !(G[c]&bg[y]) && !(bg[c]&G[y])) return;
    }
    // With h=3, one wing target of a k=4 centre has m=1.
    int d=0;
    Mask eligible=0;
    for (int x=4;x<n;x++) {
        int cap=5-z[x]-q[x];
        LOOP(c,G[x]&C&~bg[x]) cap=min(cap,7-k[c]-z[x]-q[x]);
        m[x]=min(2,cap);
        if (q[x]>m[x]) return;
        d+=2-m[x];
        k[x]=z[x]+m[x]+q[x];
        if (cap>=3 && z[x]+q[x]<=1) eligible|=bit(x);
    }
    if (d!=4-h) return;
    for (int g=0;g<groups;g++) {
        int required=0;
        Mask targets=0;
        LOOP(x,pv[g]) {
            Mask t=0;
            for (int y=4;y<n;y++)
                if (m[y]>q[y] && k[x]+k[y]<=7 && possible(x,y)) t|=bit(y);
            if (contacts(t)<m[x]-q[x]) return;
            targets|=t;
            required+=m[x]-q[x];
        }
        if (contacts(targets)<required) return;
        same[g]=g && (ba[g]&C)==(ba[g-1]&C);
        if (same[g]) LOOP(x,pv[g])
            if ((G[x]&C)!=(G[x-pop(pv[g])]&C)) same[g]=false;
    }
    ++prefixes;
    path(-1,0,eligible);
}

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
void assign(int i,int rem,int start) {
    if (!rem) {
        if (i==3) prepare();
        else assign(i+1,m[i+1],4);
        return;
    }
    for (int x=start;x<n;x++) {
        if (x>4 && loc[x]==loc[x-1] && (G[x]&C)==(G[x-1]&C)) continue;
        if (k[i]+z[x]+2*q[x]+2>7 || !possible(i,x)) continue;
        add(i,x); ++q[x];
        if (ordered(x)) assign(i,rem-1,x+1);
        erase_pair(i,x); --q[x];
    }
}
int main() {
    initialise();
    for (h=4;h>=3;h--) {
        placements=prefixes=paths=nodes=0;
        m[0]=2; m[1]=6-h; m[2]=3; m[3]=7-h;
        for (int i=0;i<4;i++) k[i]=m[i]+z[i];
        assign(0,2,4);
        cout<<"h "<<h<<" placements "<<placements<<" prefixes "<<prefixes
            <<" paths "<<paths<<" nodes "<<nodes<<'\n';
    }
}

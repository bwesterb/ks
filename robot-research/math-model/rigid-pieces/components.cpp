// Read square-free graphs of minimum degree two, orders 3..15, in graph6.
// See 072g, 072h, 072j and 072l. Each outside neighbour of a vertex in U is in R.
// A mark is on its endpoint in U. Several marks can have one outside ray.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using Mask = unsigned;
#ifndef KS_COMPONENTS
#define KS_COMPONENTS 12
#endif
constexpr int N = KS_COMPONENTS;
static_assert(N<=15);
constexpr Mask bit(int i) { return 1u << i; }
#define FOR(i,m) for (Mask t_##i=(m), i; t_##i && (i=countr_zero(t_##i),true); t_##i&=t_##i-1)

struct Counts {
    int64_t graphs{}, matching{}, marks{}, essential{}, passed{}, generated[2*N+1]{};
} count_at[N+1];

struct Component {
    int n;
    Mask all, low, covered;
    Mask g[N], extra[N];
    string shape;
    vector<Mask> triples, pairs, pair_masks;
    vector<Mask> bad;

    // Solve the part inside U after a colouring of R. A blocked crossing
    // pair needs neither slot. At deletion, omit every basis using the label.
    bool extend(Mask yes, Mask no, Mask blocked, Mask omit) const {
        Mask u=0;
        for (Mask b:triples) if (!(b&(yes|omit))) {
            Mask available=b&~no;
            if (!available) return false;
            if (!u || popcount(available)<popcount(u)) u=available;
        }
        for (Mask b:pairs) if (!(b&(yes|omit|blocked))) {
            Mask available=b&~no;
            if (!available) return false;
            if (!u || popcount(available)<popcount(u)) u=available;
        }
        if (!u) return true;
        FOR(i,u) if (extend(yes|bit(i),no|g[i],blocked,omit)) return true;
        return false;
    }

    // Cache by blocked mask within one fixed graph and matching.
    int id=0, last[bit(N)]{};
    Mask repaired[bit(N)]{};
    bool good(Mask mask) {
        if (last[mask]==id) return !repaired[mask];
        last[mask]=id;
        if (extend(0,mask,mask,0)) {
            repaired[mask]=0;
            return true;
        }
        // Top sentinel distinguishes a failure with no single repair.
        Mask w=bit(n);
        FOR(i,all) if (extend(0,mask|bit(i),mask,bit(i))) w|=bit(i);
        repaired[mask]=w;
        return false;
    }

    // Degree of a one-parameter construction. Start with one marked
    // vertex, then take common perpendiculars as cheaply as possible.
    // 100 denotes unknown. A mark already supplies a degree-zero normal.
    int bound(Mask b) const {
        int best=100;
        FOR(s,b) {
            int d[N];
            fill_n(d,n,100);
            d[s]=1;
            bool changed=true;
            while (changed) {
                changed=false;
                FOR(i,all) {
                    int x=(bit(i)&b)?0:100, y=100;
                    FOR(j,g[i]) {
                        if (d[j]<x) { y=x; x=d[j]; }
                        else y=min(y,d[j]);
                    }
                    if (d[i]>x+y) { d[i]=x+y; changed=true; }
                }
            }
            int top=0;
            FOR(i,all) FOR(j,g[i]) top=max(top,d[i]+d[j]);
            best=min(best,top);
        }
        return best;
    }

    // Contract each crossing pair to a group, and keep each single mark.
    // A triangle here supplies a quadratic reduction on at least five rays.
    bool triangle(Mask singles) const {
        Mask groups[N], near[N];
        int k=0;
        for (Mask p:pairs) groups[k++]=p;
        FOR(i,singles) groups[k++]=bit(i);
        for (int i=0;i<k;++i) {
            Mask neighbours=0;
            FOR(j,groups[i]) neighbours|=g[j];
            near[i]=0;
            for (int j=0;j<i;++j) if (neighbours&groups[j]) {
                if (near[i]&near[j]) return true;
                near[i]|=bit(j);
            }
        }
        return false;
    }

    bool one_mark_fails(Mask b) const {
        // If a mark generates the whole component there is no motion.
        Mask todo=b;
        while(todo) {
            Mask z=todo&-todo, scanned=0,one=b;
            while (z!=scanned) {
                Mask t=z&~scanned;
                scanned=z;
                FOR(i,t) {
                    z|=one&g[i];
                    one|=g[i];
                }
            }
            if(z==all) return false;
            todo&=todo-1;
        }
        return true;
    }

    bool three() const {
        for(Mask z:bad)if(!z)return true;
        for(int i=0;i<int(bad.size());++i)
          for(int j=0;j<i;++j) if(!(bad[i]&bad[j]))
             for(int k=0;k<j;++k) if(!((bad[i]|bad[j])&bad[k]))return true;
        return false;
    }

    void inspect(Mask b, Mask cross) {
        if (n==15 && !cross && popcount(b)<9) return;

        Mask conics=0;
        for (Mask h:triples) {
            Mask deep=h&~b;
            if (!deep) return;
            if (n>=13 && has_single_bit(deep)) {
                // Two wings at one axis, 072f.
                if (conics&deep) return;
                conics|=deep;
            }
        }
        if (n>=13 && triangle(b^cross)) return;
        if (n==15 && !one_mark_fails(b)) return;
        auto& c=count_at[n];
        ++c.marks;
        // Outside a crossing pair, blocking more marks can only hurt.
        // Quickly reject when no mask is bad, or one pair must be blocked.
        Mask singles=b^cross;
        Mask common=all;
        bad.clear();
        for (Mask z:pair_masks) if (!good(z|singles)) {
            bad.push_back(z|singles);
            common&=z;
        }
        if (bad.empty() || (n>=8 && common)) return;
        Mask essential=0;
        for (Mask w=singles;;w=(w-1)&singles) {
            for (Mask z:pair_masks) if (!good(z|w)) {
                if (w!=singles) bad.push_back(z|w);
                essential|=repaired[z|w];
            }
            if (!w) break;
        }
        if ((essential&all)!=all) return;
        ++c.essential;

        Mask seen=0, forced=all, either[N]{};
        for (Mask z:bad) { seen|=z; forced&=z; }
        if (n>=8 && forced) return;
        if (n>=12 && (b&~seen)) return;
        if (n>=11) FOR(i,b) {
            // either[i] comprises j such that all bad masks hit {i,j}.
            either[i]=b;
            for (Mask z:bad) if (!(z&bit(i))) either[i]&=z;
            if (n>=12 && either[i]) return;
        }
        if (n==11) FOR(i,b) FOR(j,b&(bit(i)-1)) if (g[i]&g[j]) {
            // Their outside neighbours are necessarily distinct.
            if (!(seen&(bit(i)|bit(j)))) return;
            if (either[i]&either[j]) return;
        }
        if (n==15 && !three()) return;
        ++c.passed;
        int d=bound(b);
        if (n==15) assert(d==100);
        if (d<=2*N) { ++c.generated[d]; return; }
        cout<<n<<" "<<shape<<" "<<b;
        for (auto p:pairs) cout<<" "<<p;
        cout<<" |";
        for (auto t:bad) cout<<" "<<t;
        cout<<"\n";
    }

    void mark(Mask cross) {
        Mask forced=cross|low;
        if (popcount(forced)>n-2) return;
        if (n==15) {
            // Further marks can only enlarge the generated set.
            for (Mask h:triples) if (!(h&~forced)) return;
            if (triangle(forced^cross)) return;
            if (!one_mark_fails(forced)) return;
        }
        ++count_at[n].matching;
        ++id;
        pair_masks={0};
        for (Mask b:pairs) {
            int k=pair_masks.size();
            for (int i=0;i<k;++i) pair_masks.push_back(pair_masks[i]|b);
        }
        for (Mask free=all^forced, q=free;; q=(q-1)&free) {
            Mask b=q|forced;
            if (popcount(b)>=3 && popcount(b)<=n-2) inspect(b,cross);
            if (!q) break;
        }
    }

    void match(Mask left, Mask used) {
        if (popcount(used|low)>n-2) return;
        if (!left) { mark(used); return; }
        Mask need=left&~covered;
        int i=countr_zero(need?need:left);
        left^=bit(i);
        if (!need) match(left,used);
        FOR(j,left&extra[i]) {
            Mask b=bit(i)|bit(j);
            pairs.push_back(b);
            match(left^bit(j),used|b);
            pairs.pop_back();
        }
    }

    void read(const string& s) {
        shape=s;
        n=s[0]-63;
        assert(3<=n && n<=N && int(s.size())==1+(n*(n-1)/2+5)/6);
        ++count_at[n].graphs;
        all=bit(n)-1;
        int p=0;
        fill_n(g,n,0);
        for (int i=0;i<n;++i) for (int j=0;j<i;++j,++p)
            if ((s[1+p/6]-63)>>(5-p%6)&1) {
                g[i]|=bit(j); g[j]|=bit(i);
            }
        Mask seen=1;
        for (Mask old=0;old!=seen;) { old=seen; FOR(i,old) seen|=g[i]; }
        if (seen!=all) return;
        triples.clear();
        low=covered=0;
        for (int i=0;i<n;++i) {
            assert(popcount(g[i])>=2);
            if (popcount(g[i])==2) low|=bit(i);
            extra[i]=0;
            FOR(j,g[i]) {
                Mask m=g[i]&g[j];
                assert(popcount(m)<=1);
                if (!m) extra[i]|=bit(j);
                else if (int(j)<i && m<bit(j)) {
                    Mask b=m|bit(i)|bit(j);
                    triples.push_back(b); covered|=b;
                }
            }
        }
        if (triples.empty() || popcount(low)>n-2) return;
        match(all,0);
    }
};

int main() {
    Component test;
    string s;
    while (cin>>s) test.read(s);
    assert(cin.eof());
    for (int n=3;n<=N;++n) {
        auto c=count_at[n];
        cerr<<n<<" "<<c.graphs<<" "<<c.matching<<" "<<c.marks<<" "
            <<c.essential<<" "<<c.passed;
        for (int d=0;d<=2*N;++d) if (c.generated[d])
            cerr<<" "<<d<<"="<<c.generated[d];
        cerr<<"\n";
    }
}

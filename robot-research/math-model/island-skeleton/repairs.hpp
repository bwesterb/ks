// 064e and 064g. Impose contacts that block every proposed repair.
// With three marked axes (064e), use positivity of the selected rays.
// With none (064g), every outside ray belongs to a disjoint pair
// and the signs among selected rays are unconstrained.
#ifndef KS_ISLAND_REPAIRS_HPP
#define KS_ISLAND_REPAIRS_HPP
#include "supports.hpp"
#include <cstdlib>

namespace {
constexpr int maxOrder=31;
using Full=array<Mask,maxOrder>;
void insertEdge(Full& g,int x,int y) { g[x]|=bit(y); g[y]|=bit(x); }
void eraseEdge(Full& g,int x,int y) { g[x]&=~bit(y); g[y]&=~bit(x); }
Mask neighbours(const Full& g,Mask z) {
    Mask p=0;
    FOR(i,z) p|=g[i];
    return p;
}

// A determinant det(center,x,y) with x and y perpendicular to center
// is indexed by x and y alone. A second center would give a square.
// Use x<y as the stored order. Bit zero denotes a minus sign.
struct SignTest {
    static constexpr int pairs=maxOrder*(maxOrder-1)/2;
    static constexpr int width=1+2*pairs;
    static constexpr int blocks=(width+63)/64;
    static int index(int x,int y) {
        if (x>y) swap(x,y);
        assert(x!=y);
        return y*(y-1)/2+x+1;
    }
    struct Row {
        uint64_t bits[blocks];
        void flip(int k) { bits[k/64]^=uint64_t(1)<<(k%64); }
    };
    Row pivot[width];
    bool live[width]{};

    bool add(Row r) {
        for (int k=blocks-1; k>=0; --k) while (r.bits[k]) {
            int p=64*k+63-countl_zero(r.bits[k]);
            if (p==0) return false;
            if (!live[p]) {
                live[p]=true;
                for (int i=0; i<=k; ++i) pivot[p].bits[i]=r.bits[i];
                return true;
            }
            for (int i=0; i<=k; ++i) r.bits[i]^=pivot[p].bits[i];
        }
        return true;
    }

    bool test(const Full& g,int size,Mask selected) {
        for (int i=0; i<size; ++i) FOR(j,g[i]&(bit(i)-1))
            FOR(x,g[i]^bit(j)) FOR(y,g[j]^bit(i)) {
                Row r{};
                // sign(x.y) = -sign det(i,j,x) sign det(j,i,y)
                if (x!=y && !((bit(x)&selected)&&(bit(y)&selected)))
                    r.flip(index(x,y));
                r.flip(pairs+index(j,x));
                r.flip(pairs+index(i,y));
                if (1^(j>x)^(i>int(y))) r.flip(0);
                if (!add(r)) return false;
            }
        return true;
    }
};
bool consistent(const Full& g,int size,Mask selected) {
    SignTest test;
    return test.test(g,size,selected);
}

struct Counts {
    uint64_t assignments=0, tests=0, nodes=0, leaves=0;
};
Counts countBySize[maxOrder+1];

// Index the rays of R first, then the three axes of F, their
// matched partners, and finally the pairs disjoint from F.
struct Outside {
    int r,m;
    Mask selected,axes,paired,vertices;
    Full g,axis{},mate{},freePairs{},pairVertex{},twin{},plane{};
    vector<Mask> rows;
    Counts& counts;

    Outside(int r,int m,Mask s,Mask a,Mask paired,const Full& base,
            const Full& nums,const vector<Mask>& losses)
      :r(r),m(m),selected(s),axes(a),paired(paired),vertices(bit(r+m)-bit(r)),
       g(base),counts(countBySize[m]) {
        ++counts.tests;
        int next=r;
        FOR(i,axes) { axis[i]=bit(next++); }
        FOR(i,paired) {
            mate[i]=bit(next);
            insertEdge(g,i,next);
            insertEdge(g,countr_zero(axis[i]),next++);
        }
        int q=0;
        FOR(i,selected) {
            Mask group=0;
            for (Mask t=bool(paired&bit(i)); t<nums[i]; ++t) {
                insertEdge(g,i,next); insertEdge(g,i,next+1);
                insertEdge(g,next,next+1);
                freePairs[i]|=bit(q);
                pairVertex[q++]=bit(next)|bit(next+1);
                group|=bit(next)|bit(next+1);
                twin[next]=bit(next+1);
                twin[next+1]=bit(next);
                next+=2;
            }
            FOR(j,group) plane[j]=group;
        }
        assert(next==r+m);
        for (Mask c:losses) {
            Mask forced=0,active=0;
            FOR(i,c) { forced|=mate[i]; active|=freePairs[i]; }
            if (!axes) expand(0,active);
            FOR(i,c&axes) expand(axis[i]|(forced&~mate[i]),active);
        }
        sort(rows.begin(),rows.end(),[](Mask i,Mask j){
            return popcount(i)==popcount(j) ? i<j : popcount(i)<popcount(j);
        });
        rows.erase(unique(rows.begin(),rows.end()),rows.end());
        Full allow{};
        FOR(i,vertices) {
            Mask z=bit(i);
            for (int j=0; j<3; ++j) z|=neighbours(g,z);
            allow[i]=vertices&~z;
        }
        search(allow,0);
    }

    void expand(Mask fixed,Mask pairs) {
        if (!pairs) { rows.push_back(fixed); return; }
        FOR(i,pairVertex[countr_zero(pairs)]) expand(fixed|bit(i),pairs&(pairs-1));
    }

    // All endpoints of as yet untouched free pairs at the same
    // normal are interchangeable. Each pair can be flipped too.
    Mask orbit(int i) const {
#ifdef KS_NO_ORBITS
        return bit(i);
#else
        if (!twin[i] || popcount(g[i])>2 || popcount(g[countr_zero(twin[i])])>2)
            return bit(i);
        Mask z=0;
        FOR(j,plane[i])
            if (popcount(g[j])==2 && popcount(g[countr_zero(twin[j])])==2) z|=bit(j);
        assert(z&bit(i));
        return z;
#endif
    }

    void search(Full allow,int depth) {
        ++counts.nodes;
        if ((depth==5 || depth==8 || depth==11) && !consistent(g,r+m,axes ? selected : 0)) return;
        // Among unblocked rows take one with fewest possible blocking edges.
        int best=1000;
        Mask chosen=0;
        for (Mask row:rows) {
            int sum=0;
            for (Mask h=row; h;) {
                int i=countr_zero(h);
                h&=h-1;
                if (g[i]&h) { sum=1000; break; }
                sum+=popcount(allow[i]&h);
                if (sum>=best) break;
            }
            if (!sum) return;
            if (sum<best) { best=sum; chosen=row; }
        }
        if (!chosen) {
            ++counts.leaves;
            if (consistent(g,r+m,axes ? selected : 0)) {
                cerr << "Unresolved " << r << ' ' << m << ' ' << selected;
                for (int i=0; i<r+m; ++i) cerr << ' ' << g[i];
                cerr << endl;
                abort();
            }
            return;
        }
        FOR(i,chosen) FOR(j,allow[i]&chosen&(bit(i)-1)) {
            if (!(allow[i]&bit(j))) continue;
            Full updated=allow;
            // Later branches exclude this entire orbit of edges. Only
            // the selected edge itself is installed in this branch.
            FOR(x,orbit(i)) FOR(y,orbit(j)) {
                assert(allow[x]&bit(y));
                eraseEdge(allow,x,y);
            }
            eraseEdge(updated,i,j);
            // Remove pairs at new distance <=3 via the inserted edge.
            FOR(x,(g[i]|neighbours(g,g[i]))&updated[j]) eraseEdge(updated,x,j);
            FOR(x,(g[j]|neighbours(g,g[j]))&updated[i]) eraseEdge(updated,x,i);
            FOR(x,g[i]&vertices) FOR(y,g[j]&updated[x]) eraseEdge(updated,x,y);
            insertEdge(g,i,j);
            search(updated,depth+1);
            eraseEdge(g,i,j);
        }
    }
};
}
#endif

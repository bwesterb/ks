// 064e. For each small R, impose only enough extra pairs in O to
// obstruct all colourings. Use with low_degree_mates --list 15.
#include "supports.hpp"
#include <cstdlib>

namespace {
constexpr int total=30;
using Full=array<Mask,total>;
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
    static constexpr int pairs=total*(total-1)/2;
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
Counts countBySize[total+1];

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
        if ((depth==5 || depth==8 || depth==11) && !consistent(g,r+m,selected)) return;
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
            if (consistent(g,r+m,selected)) {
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


struct Large : SupportGenerator {
    // At most fifteen rays in R. There are at least four members
    // of S and six pairs in O. Since k >= 3, q <= 10.
    Large() : SupportGenerator(15,4,6,10) {}
    uint64_t after[total+1]{}, before[total+1]{};
    int r,m;
    Mask s,paired;
    Full base, multiplicity, minimum, maximum, nums;
    vector<Mask> losses;

    void finish(int p) override {
        r=n+p;
        if (r<8 || 2*p>total-r-3) return;
        ++supports;
        s=selection|((bit(p)-1)<<n);
        losses.clear();
        Mask seen=0;
        for (Mask c:colours) if ((c&axes)!=axes) {
            Mask lost=selection&~c;
            for (int j=0; j<p; ++j) if (more[j]&c) lost|=bit(n+j);
            assert(popcount(lost)>=3);
            losses.push_back(lost);
            seen|=s^lost;
        }
        // Every member of S can be selected in R with F present.
        if (seen!=s) return;
        ++before[r];
        base={}; multiplicity={};
        for (int i=0; i<n; ++i) base[i]=g[i];
        for (int j=0; j<p; ++j) FOR(x,more[j]) insertEdge(base,x,n+j);
        for (Mask t:bases) FOR(i,t) ++multiplicity[i];
        Mask frame=7u<<r;
        int j=r;
        FOR(i,axes) {
            base[j]=frame^bit(j);
            insertEdge(base,j,i);
            ++j;
        }
        if (!consistent(base,r+3,s)) return;
        ++after[r];
        sort(losses.begin(),losses.end(),[](Mask x,Mask y){return popcount(x)<popcount(y);});
        vector<Mask> minimal;
        for (Mask c:losses) {
            bool keep=true;
            for (Mask d:minimal)
                if ((d&axes)==(c&axes) && !(d&~c)) { keep=false; break; }
            if (keep) minimal.push_back(c);
        }
        losses.swap(minimal);
        for (m=15; m+r<=total; ++m) {
            for (paired=axes;;paired=(paired-1)&axes) {
                int twice=m-3+popcount(paired);
                if (twice%2==0 && k+twice/2<=13) allocate(twice/2);
                if (!paired) break;
            }
        }
    }

    void allocate(int q) {
        int left=q;
        FOR(i,s) {
            // Each pair contributes two neighbours. For a matched axis
            // this already counts the axis itself, so subtract it first.
            int d=popcount(base[i])-int(bool(paired&bit(i)));
            int lo=max({0,(4-d)/2,int(bool(paired&bit(i))),int(i>=unsigned(n))});
            int hi=k+q+1-9-int(multiplicity[i]);
            if (hi<lo) return;
            minimum[i]=lo;
            maximum[i]=hi;
            left-=lo;
        }
        if (left>=0) place(s,left);
    }

    void place(Mask rest,int left) {
        if (rest) {
            int i=countr_zero(rest);
            for (int j=0; j<=left && j<=int(maximum[i]-minimum[i]); ++j) {
                nums[i]=minimum[i]+j;
                place(rest^bit(i),left-j);
            }
            return;
        }
        if (left) return;
        ++countBySize[m].assignments;
        Mask labels=axes;
        FOR(i,s) if (nums[i]) labels|=bit(i);
        for (Mask c:losses) {
            if (popcount(c&labels)<3) return;
            if (popcount(c&axes)>=2) {
                int number=0;
                FOR(i,c) number+=nums[i];
                if (number<4) return;
            }
        }
        Outside(r,m,s,axes,paired,base,nums,losses);
    }
};
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Large solve;
    while (solve.read()) solve.prepare();
    assert(cin.eof());
    assert(solve.graphs==63061 && solve.supports==742646);
    cout << "cores " << solve.graphs << " supports " << solve.supports << '\n';
    for (int i=8; i<=15; ++i)
        cout << i << ' ' << solve.before[i] << ' ' << solve.after[i] << '\n';
    for (int m=15; m<=22; ++m) {
        auto [a,b,c,d]=countBySize[m];
        cout << m << ' ' << a << ' ' << b << ' ' << c << ' ' << d << '\n';
    }
}

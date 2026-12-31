// 064e. For each small R, impose only enough extra pairs in O to
// obstruct all colourings. Use with low_degree_mates --list 15.
#include "repairs.hpp"

namespace {
constexpr int total=30;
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

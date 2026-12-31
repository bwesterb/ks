// 064g. Use the covered graphs of low_degree_mates --list 17.
// No symmetry reductions in the search for additional contacts.
#define KS_NO_ORBITS
#include "repairs.hpp"

namespace {
struct Totals {
    uint64_t marked=0, extended=0, supported=0, weights=0, signs=0;
};
Totals totals[18];

struct Test : SupportGenerator {
    Test():SupportGenerator(17,4,0,7) {}
    Mask failed,must;
    int r,p;
    vector<Mask> sets, hits;

    // n = size of the part H covered by bases of R, r = size of R.
    // The q new members of R are selected, outside H. All must
    // be used as normals of some of the p outside pairs.
    void finish(int q) override {
        auto& t=totals[r];
        ++t.extended;
        Full h{};
        copy_n(g.begin(),n,h.begin());
        Mask s=selection|(bit(r)-bit(n));
        for (int j=0; j<q; ++j) FOR(i,more[j]) insertEdge(h,i,n+j);
        hits.clear();
        Mask seen=0;
        for (Mask c:colours) {
            Mask ok=c&selection;
            for (int j=0; j<q; ++j) if (!(c&more[j])) ok|=bit(n+j);
            if (popcount(ok&must)>p-5) return;
            hits.push_back(ok);
            seen|=ok;
        }
        if (seen!=s) return;
        ++t.supported;
        Full w{};
        assign(s,w,p,0,h);
    }

    // w records how many pairs use each normal. A whole colouring
    // of R must leave at least five pairs at three or more normals.
    void assign(Mask left,Full& w,int remain,Mask used,const Full& h) {
        if (remain<popcount(must&left) || remain>popcount(left)*(p-5)) return;
        for (Mask ok:hits) {
            if (popcount((used|left)&~ok)<3) return;
            int k=remain;
            FOR(i,used&~ok) k+=w[i];
            if (k<5) return;
        }
        if (!left) {
            assert(!remain);
            ++totals[r].weights;
            if (!consistent(h,r,0)) return;
            ++totals[r].signs;
            vector<Mask> loss;
            for (Mask ok:hits) loss.push_back(used&~ok);
            sort(loss.begin(),loss.end(),[](Mask x,Mask y){return popcount(x)<popcount(y);});
            vector<Mask> minimal;
            for (Mask c:loss) {
                bool keep=true;
                for (Mask d:minimal) if (!(d&~c)) { keep=false; break; }
                if (keep) minimal.push_back(c);
            }
            Outside(r,31-r,selection|(bit(r)-bit(n)),0,0,h,w,minimal);
            return;
        }
        int i=countr_zero(left);
        for (int a=(must>>i&1); a<=min(remain,p-5); ++a) {
            w[i]=a;
            assign(left^bit(i),w,remain-a,used|(a?bit(i):0),h);
        }
        w[i]=0;
    }

    // S intersected with H blocks each axis of F and hits every
    // other basis of H. Every selected member belongs to some basis.
    void mark(Mask chosen,Mask forbidden) {
        Mask u=0;
        for (Mask a:bases) if (a!=failed && !(a&chosen)) {
            Mask b=a&~forbidden;
            if (!b) return;
            if (!u || popcount(b)<popcount(u)) u=b;
        }
        if (u) {
            FOR(i,u) mark(chosen|bit(i),forbidden|g[i]);
            return;
        }
        if (popcount(chosen)<3 || popcount(chosen)+17-n<4) return;
        FOR(i,failed) if (!(g[i]&chosen)) return;
        if (n==17 && (low&~chosen)) return;
        sets.push_back(chosen);
    }

    void solve() {
        if (n<10) return;
        vertices=bit(n)-1;
        bases.clear(); colours.clear(); low=0;
        for (int i=0; i<n; ++i) {
            if (popcount(g[i])==2) low|=bit(i);
            Mask t=bit(i)|g[i];
            FOR(j,g[i]) {
                t|=g[j];
                if (int(j)<i) FOR(h,g[i]&g[j]&(bit(j)-1))
                    bases.push_back(bit(i)|bit(j)|bit(h));
            }
            far[i]=vertices^t;
        }
        k=bases.size();
        if (k<4) return;
        for (Mask f:bases) {
            failed=f;
            sets.clear();
            mark(0,f);
            if (sets.empty()) continue;
            if (colours.empty()) {
                colour(0,0);
                Mask seen=0;
                for (Mask x:colours) seen|=x;
                if (seen!=vertices) return;
            }
            for (Mask s:sets) for (r=11; r<=17; r+=2) {
                if (r<n || popcount(s)+r-n<4) continue;
                selection=s;
                rest=vertices^s;
                if (r==n && (rest&low)) continue;
                p=(31-r)/2;
                if (k+p<11) continue;
                must=(s&low)|(bit(r)-bit(n));
                if (popcount(must)>p) continue;
                ++totals[r].marked;
                need.clear();
                FOR(i,low&rest) need.emplace_back(1,bit(i));
                bool ok=true;
                for (Mask c:colours) {
                    int d=3-popcount(s&~c);
                    if (d>r-n || popcount(c&must)>p-5) { ok=false; break; }
                    if (d>0) need.emplace_back(d,c&rest);
                }
                if (!ok) continue;
                candidates.clear();
                if (r>n) descriptions(rest,0);
                add(0,r-n,0);
            }
        }
    }
};
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Test a;
    while (a.read()) { ++a.graphs; a.solve(); }
    assert(cin.eof() && a.graphs==5783223);
    cout<<"r marked extended supported weights signs nodes leaves\n";
    for (int r=11; r<=17; r+=2) {
        auto [b,c,d,e,f]=totals[r];
        auto stats=countBySize[31-r];
        assert(stats.tests==f && !stats.leaves);
        cout<<r<<' '<<b<<' '<<c<<' '<<d<<' '<<e<<' '<<f<<' '
            <<stats.nodes<<' '<<stats.leaves<<'\n';
    }
}

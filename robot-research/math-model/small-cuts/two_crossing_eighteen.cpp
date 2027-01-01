// 057zzbu. Restore the uncovered part of A at order sixteen,
// then add both centres as copies. Read --list 16 on standard input.
#include "two_crossing.hpp"

namespace {
constexpr int K=2, N=16;
struct Pattern {
    array<Mask,8> graph{}, less{};
    array<int,8> order{};
};
vector<Pattern> shapes[9];

void patterns(int u) {
    assert(u>=0 && u<=4);
    if (!u) {
        shapes[0].push_back({});
        return;
    }
    set<Mask> done;
    for (auto& prev:shapes[u-1]) for (Mask nb=0; nb<bit(u-1); ++nb) {
        Pattern P;
        auto& adj=P.graph;
        adj=prev.graph;
        adj[u-1]=nb;
        bool ok=true;
        for (Mask q=nb; q; q&=q-1) adj[first(q)]|=bit(u-1);
        for (int j=0; j<u-1; ++j) {
            Mask z=adj[j]&nb;
            if (popcount(z)>1 || (z && (nb&bit(j)))) ok=false;
        }
        if (!ok) continue;
        // Minimum number of pieces of size one or adjacent size two.
        auto cover=[&](auto&& self, Mask left)->int {
            if (!left) return 0;
            int t=first(left);
            left&=left-1;
            int best=1+self(self, left);
            for (Mask q=left&adj[t]; q; q&=q-1)
                best=min(best,1+self(self, left^bit(first(q))));
            return best;
        };
        if (cover(cover, bit(u)-1)>2) continue;
        iota(P.order.begin(), P.order.end(),0);
        stable_sort(P.order.begin(), P.order.begin()+u,[&](int i, int j) {
            return popcount(adj[i])<popcount(adj[j]);
        });
        Mask best=~Mask(0);
        array<int,8> perm{};
        // Canonical key and the first moved vertex of each automorphism.
        auto rec=[&](auto&& self, int i, Mask left, Mask code)->void {
            assert(0<=i && i<=u && i<=4);
            if (i==u) {
                best=min(best, code);
                bool iso=true;
                for (int j=1; j<u && iso; ++j) for (int k=0; k<j; ++k)
                    if (bool(adj[P.order[j]]&bit(P.order[k]))!=
                        bool(adj[perm[j]]&bit(perm[k]))) iso=false;
                if (iso) for (int j=0; j<u; ++j) if (perm[j]!=P.order[j]) {
                    P.less[perm[j]]|=bit(P.order[j]);
                    break;
                }
                return;
            }
            for (Mask p=left; p; p&=p-1) {
                int v=first(p);
                if (popcount(adj[v])!=popcount(adj[P.order[i]])) continue;
                perm[i]=v;
                Mask z=code;
                for (int j=0; j<i; ++j) if (adj[v]&bit(perm[j]))
                    z|=bit(i*(i-1)/2+j);
                self(self, i+1, left^bit(v), z);
            }
        };
        rec(rec,0, bit(u)-1,0);
        if (done.insert(best).second) shapes[u].push_back(P);
    }
}

struct Search {
    int m, u;
    Mask core, missing;
    uint64_t count[9][9]{};
    vector<Mask> avail[3];
    Mask nb[65536]{}, contacts[8];
    const Pattern* curr;
    vector<Mask> old, fixed, edges, indep[256], whole;
    Mask ep[4], must;
    bool grown, checked, bad;

    // The two centres are the added vertices 16,17.
    vector<Raw> records;
    unsigned order[65536];
    Mask inter[4];
    int seen=0;
    bool added=false, impossible=false;
    // A lower bound on the number of extras needed at each
    // of three opposite colour classes.
    bool pay(Mask y) {
        int cost[4];
        for (int i=0; i<4; i++) cost[i]=!(seen&bit(i))?0:inter[i]&y?1:2;
        return cost[0]+cost[1]+cost[2]<=4 ||
               2*cost[0]+min({cost[0], cost[1], cost[2], cost[3]})<=4;
    }
    // Add mate pairs with their copied centres before checking
    // deletions. The core colouring list is reused across pairs.
    void build() {
        if (added) return;
        added=true;
        if (!checked) {
            for (int i=0; i<u; ++i) {
                g[m+i]=(curr->graph[i]<<m)|contacts[i];
                for (Mask q=contacts[i]; q; q&=q-1) g[first(q)]|=bit(m+i);
            }
            n=N;
            bad=!paths<16>();
            checked=true;
        }
        if (bad) return;
        for (int i=0; i<2; i++) {
            g[N+i]=ep[i];
            original.push_back(ep[i]|bit(N+i));
            for (Mask q=ep[i]; q; q&=q-1) g[first(q)]|=bit(N+i);
        }
        n=18; all=bit(18)-1; ready=0;
        impossible=!paths<18>();
    }
    void release() {
        if (!records.empty()) {
            count[u][8]+=records.size();
            output_raw(records);
            records.clear();
        }
        if (added&&!bad) {
            n=N;
            for (int j=0; j<N; j++) g[j]&=bit(N)-1;
            original.pop_back(); original.pop_back();
        }
    }
    void test(Mask y) {
        ++count[u][3];
        if (!pay(y)) return;
        ++count[u][4];
        W t=0;
        int j=0;
        for (Mask h:whole) {
            int w=order[j++]+project(h, y);
            if (!w) return;
            t|=flag(w);
        }
        ++count[u][5];
        int s=popcount(y);
        constexpr W off[4]={0x5555555555555555LL,0x3333333333333333LL,0x0f0f0f0f0f0f0f0fLL,0x00ff00ff00ff00ffLL};
        for (int i=0; i<s; i++) t|=(t&off[i])<<bit(i);
        for (int i=0; i<s; i++) if (!((t>>bit(i))&~t&off[i])) return;
        if (s==4&&!check(t)) return;
        const auto& data=extend_type(s+2, t);
        if (data.empty()) return;
        ++count[u][6];
        build();
        if (bad||impossible) return;
        for (int i=0; i<N; i++) {
            if (!(ready&bit(i))) deletions(i);
            bool ok=false;
            for (Mask h:gone[i]) if (!(t&flag(project(h, y)+16*(h>>16)))) {ok=true; break;}
            if (!ok) return;
        }
        ++count[u][7];
        int list[4]; j=0;
        for (Mask q=y; q; q&=q-1) list[j++]=first(q);
        for (auto&blk:data) if (blk.v[3]<s) {
            Slots r{16,17};
            for (int i=0; i<4; i++) r[i+2]=list[blk.v[i]];
            records.push_back({blk.t, r,8,0});
        }
    }
    void choose(Mask a, Mask q, int k) {
        if (k<=1) test(a);
        if (k>0) for (; q&&!bad&&!impossible; q&=q-1) choose(a|bit(first(q)), q&(q-1), k-1);
    }
    void probe() {
        fill_n(inter,4, bit(16)-1);
        seen=0;
        int v=0;
        for (Mask h:whole) {
            int j=int(!(ep[0]&h))+2*int(!(ep[1]&h));
            inter[j]&=h;
            seen|=bit(j); order[v++]=16*j;
        }
        if (!(seen&1)||popcount(unsigned(seen))<3||!pay(bit(16)-1)) return;
        ++count[u][2];
        impossible=added=false;
        choose(must,(bit(16)-1)^must,4-popcount(must));
        release();
    }
    void extend_all() {
        if (grown) return;
        whole.clear();
        for (Mask h:colourings) {
            Mask open=0;
            for (int i=0; i<u; ++i) if (!(h&contacts[i])) open|=bit(i);
            for (Mask z:indep[open]) whole.push_back(z|h);
        }
        grown=true;
    }

    void select_edges(int j, int start, Mask demand) {
        if (j==K) {
            ++count[u][1];
            assert(!demand);
            extend_all();
            probe(); return;
        }
        for (int idx=start; idx<=int(edges.size())-(K-j) && !bad; ++idx) {
            Mask d=demand&~edges[idx];
            if (popcount(d)>2*(K-j-1)) continue;
            ep[j]=edges[idx];
            select_edges(j+1, idx+1, d);
        }
    }

    void inspect(Mask y) {
        ++count[u][0];
        edges=fixed;
        for (int i=0; i<u; ++i) for (Mask q=contacts[i]; q; q&=q-1)
            edges.push_back(bit(m+i)|bit(first(q)));
        grown=checked=bad=false;
        must=y;
        select_edges(0,0, missing);
        if (checked) {
            n=m;
            for (int i=0; i<n; ++i) g[i]&=core;
        }
    }

    // Attach vertices in the degree order of the pattern. All
    // old neighbours lie at distance at least three in the core.
    void recurse(int j, Mask need) {
        assert(0<=j && j<=u && u<=4);
        if (popcount(need)>(u-j)*(m/3)+4) return;
        if (j==u) {
            inspect(need);
            return;
        }
        auto& P=*curr;
        int i=P.order[j];
        Mask lower=0;
        for (Mask q=P.less[i]; q; q&=q-1) lower=max(lower, contacts[first(q)]);
        Mask exclude=0, dist2=0, distant=0;
        for (int k=0; k<j; ++k) {
            int a=P.order[k];
            if (P.graph[i]&bit(a)) exclude|=contacts[a]|nb[contacts[a]];
            else if (P.graph[i]&P.graph[a]) dist2|=contacts[a];
            else distant|=bit(a);
        }
        int degree=popcount(P.graph[i]);
        constexpr int d=2;
        for (Mask v:avail[max(0, d-degree)]) {
            if (v<lower || (v&(exclude|dist2))) continue;
            bool good=true;
            for (Mask p=distant; p; p&=p-1)
            if (popcount(v&contacts[first(p)])>1) { good=false; break; }
            if (!good) continue;
            contacts[i]=v;
            Mask w=need&~v;

            recurse(j+1, w);
        }
    }

    void solve() {
        m=n;
        u=N-m;
        assert(u>=0 && u<=4);
        core=bit(m)-1;
        missing=(bit(N)-1)^core;
        low=0;
        for (int i=0; i<n; ++i) {
            if (popcount(g[i])<3) low|=bit(i);
            far[i]=core&~(g[i]|bit(i));
            for (Mask q=g[i]; q; q&=q-1) far[i]&=~g[first(q)];
        }
        if (popcount(low)>4+u*(m/3)) return;
        old.clear();
        bases.clear();
        for (int i=1; i<m; ++i) for (Mask p=g[i]&(bit(i)-1); p; p&=p-1) {
            int j=first(p);
            Mask z=g[i]&g[j];
            if (!z) old.push_back(bit(i)|bit(j));
            if (z&(bit(j)-1)) bases.push_back(bit(i)|bit(j)|z);
        }
        colourings.clear();
        visit(0,0); original=bases;
        sets.clear();
        pack(0, core);
        for (auto& q:avail) q.clear();
        avail[0].push_back(0);
        for (Mask p:sets) {
            Mask z=0;
            for (Mask q=p; q; q&=q-1) z|=g[first(q)];
            nb[p]=z;
            for (int k=0; k<=2; ++k) if (popcount(p)>=k) avail[k].push_back(p);
        }
        for (const Pattern& h:shapes[u]) {
            curr=&h;
            fixed=old;
            for (int i=0; i<u; ++i) for (Mask q=h.graph[i]&(bit(i)-1); q; q&=q-1)
            fixed.push_back(bit(m+i)|bit(m+first(q)));
            for (Mask q=0; q<bit(u); ++q) {
                indep[q].clear();
                for (Mask p=q; ; p=(p-1)&q) {
                    bool good=true;
                    for (Mask w=p; w; w&=w-1) if (h.graph[first(w)]&p) good=false;
                    if (good) indep[q].push_back(p<<m);
                    if (!p) break;
                }
            }
            recurse(0, low);
        }
    }

    void show() {
        for (int i=0; i<=4; ++i) if (count[i][0]) {
            cerr<<K<<" "<<N<<" "<<i;
            for (uint64_t v:count[i]) cerr<<" "<<v;
            cerr<<"\n";
        }
        cerr<<"t="<<clock()*1.0/CLOCKS_PER_SEC<<"\n";
    }
};
} // namespace

int main() {
    start_expansion();
    static Search x;
    for (int u=0; u<=4; u++) patterns(u);
    char q[4096];
    int taken[17]{};
    while (fgets(q, sizeof q, stdin)) {
        n=0;
        for (char*y=q; *y; ) {if (*y<=32) {++y; continue;}g[n++]=strtoul(y,&y,10);}
        if (n>16) break;
        if (n<12) continue;
        taken[n]++;
        x.solve();
    }
    int expected[]={263,1279,7176,54227,488458};
    for (int i=12; i<=16; i++) assert(taken[i]==expected[i-12]);
    x.show();
    assert(!fflush(stdout));
}

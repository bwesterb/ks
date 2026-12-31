// 057zzbt. Rebuild A, add copied centres and find candidates
// with compatible B records. Args K N BFILE. Input from --list 16.
// Use N=0 to process orders 7..15.
#define KS_FOUR_HELPERS
#include "four_sides.cpp"
#include <fstream>
#include <map>
#include <numeric>
#include <set>

namespace {
int K, N;

using W=uint64_t;
// Each of the eight centre words has one of six upward
// closed sets of extra bits. Pack them into a base-six index.
struct Index {
    static constexpr int O=1296, M=1679616;
    Mask safe[32]{}, drop[2][32]{}, on[5]{}, oddtest[32]{};
    int ids[65536]{}; Mask value[O]{};
    bool alive[M]{};
    bool early[65536]{}, one[65536]{};
    Mask both[65536][8]{};
    bool has(Mask v) const{return alive[id(v)];}
    int id(Mask v) const {
#ifdef __BMI2__
        return ids[_pext_u32(v,0x0f0f0f0f)]+O*ids[_pext_u32(v,0xf0f0f0f0)];
#else
        int i=0, k=1;
        for (int j=0; j<8; ++j) {
            int t=(v>>j&1)|((v>>(j+8)&1)<<1)|((v>>(j+16)&1)<<2)|((v>>(j+24)&1)<<3);
            int f[16]={0,0,0,0,0,0,0,0,1,0,2,0,3,0,4,5};
            i+=k*f[t]; k*=6;
        }
        return i;
#endif
    }
    Mask mask(int code) const{return value[code%O]|value[code/O]<<4;}
    void init() {
        for (int i=0; i<32; i++) {
            for (int j=0; j<5; j++) if (i&bit(j)) on[j]|=bit(i);
            for (int v=i&7; v<32; v+=8) {
                Mask t=(i&v)>>3;
                if (!t) safe[i]|=bit(v);
                if (has_single_bit(t)) drop[first(t)][i]|=bit(v);
            }
            for (int j=1; j<32; j++) if (!(popcount(((~i)&31u)&j)&1)) oddtest[j]|=bit(i);
        }
        for (int i=0; i<O; i++) {
            Mask v=0, t=0;
            int q=i;
            for (int j=0; j<4; j++) {
                int g[6]={0,8,10,12,14,15};
                int a=g[q%6]; q/=6;
                for (int k=0; k<4; k++) if (a&bit(k)) {
                    v|=bit(8*k+j); t|=bit(4*k+j);
                }
            }
            ids[t]=i; value[i]=v;
        }
    }
    bool legal(Mask t) {
        for (int i=0; i<5; i++) {
            if (!(t&on[i])) return false;
            for (int j=0; j<i; j++) if (!(t&~(on[i]|on[j]))) return false;
        }
        for (int i=1; i<32; i++) if (!(t&oddtest[i])) return false;
        return true;
    }
    bool ranks(Mask d) {
        Mask a=(d|d>>8)&0x00ff00ff, b=(d|d>>16)&65535;
        for (int j=0; j<3; j++) {
            if (popcount((a&~on[j])|((a&on[j])>>bit(j)))<4) return false;
            if (popcount((b&~on[j])|((b&on[j])>>bit(j)))<4) return false;
        }
        return true;
    }
    void install(Mask d) {
        assert(d==mask(id(d))); alive[id(d)]=true;
    }
    void fill() {
        cerr<<"input thresholds "<<count(alive,alive+M,true)<<"\n";
        // Downward closure under inclusion of upward types.
        for (int h=1; h<M; h*=6) for (int j=0; j<M; j+=6*h) for (int i=j; i<j+h; i++) {
            alive[i+4*h]|=alive[i+5*h];
            alive[i+3*h]|=alive[i+4*h];
            alive[i+2*h]|=alive[i+4*h];
            alive[i+h]|=alive[i+2*h]||alive[i+3*h];
            alive[i]|=alive[i+h];
        }
        int sizes[9]{}, weak[9]{};
        for (int i=0; i<M; i++) if (alive[i]) {
            Mask t=mask(i), d=~Mask(0);
            for (Mask q=t; q; q&=q-1) d&=~safe[first(q)];
            if (!legal(t)||!legal(d)||!ranks(t)) {alive[i]=false; continue;}
            bool ok=true;
            for (int k=0; k<2; k++) {
                bool hit=false;
                for (Mask p=t; p; p&=p-1) if (d&drop[k][first(p)]) hit=true;
                if (!hit) ok=false;
            }
            if (!ok) {alive[i]=false; continue;}
            Mask u=t>>24, a=u&~(t>>16), b=u&~(t>>8);
            ++sizes[popcount(u)];
            if (!(a|b))++weak[popcount(u)];
            one[u*256+a]=true;
            both[u*256+a][b>>5]|=bit(b&31);
            Mask left=u&~(a|b);
            for (Mask r=left; ; r=(r-1)&left) {
                early[u*256+(a|b|r)]=true;
                if (!r) break;
            }
        }
        cerr<<"possible "<<count(alive,alive+M,true)<<" early "<<count(early,early+65536,true)<<" one "<<count(one,one+65536,true)<<"\n";
        for (int i=0;i<=8;i++)cerr<<i<<" "<<sizes[i]<<" "<<weak[i]<<"\n";
    }
    void read(const char* file, int K) {
        init();
        ifstream f(file); int m;
        while (f>>m) {
            int u, x, y; Mask C, copies, t, d;
            f>>u>>C>>x>>y>>copies>>t>>d; assert(f);
            for (int i=0; i<m; i++) {int v; f>>v;}
            int p[3]={0,1,2};
            do {
                int a[3], k=0;
                for (Mask q=C; q; q&=q-1) a[k++]=first(q);
                bool ok=true;
                for (int j=K; j<3; j++) if (!(copies&bit(a[p[j]]))) ok=false;
                if (!ok) continue;
                Mask v=0;
                for (Mask q=d; q; q&=q-1) {
                    int a=first(q);
                    v|=bit((a&24)|((a>>p[0])&1)|(((a>>p[1])&1)<<1)|(((a>>p[2])&1)<<2));
                }
                install(v);
                install((v&0xff0000ffu)|((v&65280)<<8)|((v>>8)&65280));
            }while (next_permutation(p, p+3));
        }
        assert(f.eof());
        fill();
    }
};
Index idx;

struct Pattern {
    array<Mask,8> graph{}, less{};
    array<int,8> order{};
};
vector<Pattern> shapes[9];

void patterns(int u) {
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
        if (cover(cover, bit(u)-1)>3) continue;
        iota(P.order.begin(), P.order.end(),0);
        stable_sort(P.order.begin(), P.order.begin()+u,[&](int i, int j) {
            return popcount(adj[i])<popcount(adj[j]);
        });
        Mask best=~Mask(0);
        array<int,8> perm{};
        // Canonical key and the first moved vertex of each automorphism.
        auto rec=[&](auto&& self, int i, Mask left, Mask code)->void {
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
    Mask ep[4], must, deg[16];
    bool grown, checked, bad;

    // If even one deletion outside the centres produces no new
    // word outside the upward closure, the cut was colourable.
    bool critical(Mask z, int x, int y, Mask T) {
        // free[i] records all centre copies whose bases disappear
        // on deleting i. Try every subset of optional ones.
        Mask free[16]{};
        for (int j=0; j<K; j++) for (Mask t=ep[j]; t; t&=t-1) free[first(t)]|=bit(j);
        Mask rest=all^z;
        for (int stage=0; stage<2; stage++) for (Mask d=rest; d; d&=d-1) {
            int i=first(d); if (bool(free[i])!=bool(stage)) continue;
            if (!(ready&bit(i))) deletions(i);
            bool ok=false;
            Mask a=ep[0], b=K>=2?ep[1]:(z&-z), c=K==3?ep[2]:(K==2?z:z&(z-1));
            for (Mask h:gone[i]) {
                Mask w=int(!(h&a))+2*int(K>=2?!(h&b):bool(h&b))+4*int(K==3?!(h&c):bool(h&c))
                +8*int(h>>x&1)+16*int(h>>y&1);
                Mask p=w&free[i];
                if (!(T&bit(w))) {ok=true; break;}
                for (Mask q=p; q; q=(q-1)&p) if (!(T&bit(w^q))) {ok=true; break;}
                if (ok) break;
            }
            if (!ok) return false;
        }
        return true;
    }
    Mask pick[16], ord[65536];
    void add(Mask v, int x, int y, Mask T) {
        auto& stats=count[u];
        ++stats[6];
        if (!checked) {
            for (int i=0; i<u; ++i) {
                g[m+i]=(curr->graph[i]<<m)|contacts[i];
                for (Mask q=contacts[i]; q; q&=q-1) g[first(q)]|=bit(m+i);
            }
            n=N; all=bit(N)-1; ready=0;
            bad=!paths<16>();
            checked=true;
        }
        if (bad) return;
        ++stats[7];
        if (!augmented) {
            for (int j=0; j<K; j++) {
                g[N+j]=ep[j];
                for (Mask q=ep[j]; q; q&=q-1) g[first(q)]|=bit(N+j);
            }
            n=N+K;
            impossible=!paths<19>();
            augmented=true;
            n=N;
            for (int i=0; i<N; i++) g[i]&=bit(N)-1;
        }
        if (impossible) return;
        if (!critical(v, x, y, T)) return;
        ++stats[8];
        {
            cout<<N<<" "<<K<<" "<<u<<" "<<v<<" "<<x<<" "<<y<<" "<<T;
            for (int i=0;i<K;i++)cout<<" "<<ep[i];
            for (int i=0;i<N;i++)cout<<" "<<g[i];
            cout<<"\n";
        }
    }

    bool augmented, impossible;
    // Original A centres have bit mask v. For each centre word
    // record the intersection of selections attaining it.
    void probe(Mask v) {
        auto& stats=count[u]; ++stats[2];
        Mask inner[8];
        fill_n(inner,8, bit(N)-1);
        Mask occ=0, c1=ep[0], c2=K>=2?ep[1]:(v&-v), c3=K==3?ep[2]:(K==2?v:v&(v-1));
        int hcount=0;
        for (Mask h:whole) {
            int j=int(!(h&c1))+2*int(K>=2?!(h&c2):bool(h&c2))+4*int(K==3?!(h&c3):bool(h&c3));
            occ|=bit(j); if (occ==255) return;
            inner[j]&=h;
            ord[hcount++]=bit(j);
        }
        ++stats[3];
        // Each of x,y is an A endpoint of an extra. These are
        // y_1,y_2 in the note, outside the original centres.
        Mask need=must&~v;
        if (popcount(need)>2) return;
        Mask avail=popcount(need)==2?need:(bit(N)-1);
        avail&=~v;
        Mask forced=0;
        for (int i=0; i<8; i++) if (inner[i]&avail) forced|=bit(i);
        forced&=occ;
        if (!idx.early[occ*256+forced]) return;
        ++stats[4];
        fill_n(pick,16,0);
        for (Mask q=forced; q; q&=q-1) {
            int i=first(q);
            for (Mask r=inner[i]&avail; r; r&=r-1) pick[first(r)]|=bit(i);
        }
        Mask possible=0;
        for (Mask q=avail; q; q&=q-1) if (idx.one[occ*256+pick[first(q)]]) possible|=bit(first(q));
        if (need&~possible) return;
        for (Mask q=possible; q; q&=q-1) {
            int x=first(q);
            Mask ys=(K==3&&N==16)?q:q&(q-1);
            if (need&~bit(x)) ys&=need&~bit(x);
            Mask a=pick[x];
            const auto& group=idx.both[occ*256+a];
            for (Mask r=ys; r; r&=r-1) {
                int y=first(r);
                Mask b=pick[y];
                if (!(group[b>>5]&bit(b&31))) continue;
                stats[5]++;
                // From high byte to low, both extras, y only,
                // x only, neither. Determine the last byte directly.
                Mask T=(occ<<24)|((occ^a)<<16)|((occ^b)<<8), z=bit(x)|bit(y);
                int k=0;
                for (Mask h:whole) {
                    if (!(h&z)) T|=ord[k];
                    ++k;
                }
                if (idx.has(T)) add(v, x, y, T);
                if (bad||impossible) return;
            }
        }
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
            augmented=impossible=false;
            if (K==3) {assert(!demand); extend_all(); probe(0); return;}
            if (popcount(demand)>3-K) return;
            Mask V=0;
            for (int i=0; i<N; i++) {
                unsigned k=2;
                for (int s=0; s<K; s++) if (ep[s]&bit(i))++k;
                if (deg[i]>=k) V|=bit(i);
            }
            if (demand&~V) return;
            if (popcount(must)==5-K) V&=must;
            extend_all();
            for (Mask p=V; p&&!bad&&!impossible; p&=p-1) {
                Mask a=p&-p;
                if (K==2) {if (!(demand&~a)) probe(a); continue;}
                for (Mask q=p&(p-1); q&&!bad&&!impossible; q&=q-1) {
                    Mask z=a|(q&-q);
                    if (!(demand&~z)) probe(z);
                }
            }
            return;
        }
        for (int idx=start; idx<=int(edges.size())-(K-j) && !bad; ++idx) {
            Mask d=demand&~edges[idx];
            if (popcount(d)>2*(K-j-1)+3-K) continue;
            ep[j]=edges[idx];
            select_edges(j+1, idx+1, d);
        }
    }

    void inspect(Mask y) {
        ++count[u][0];
        edges=fixed;
        for (int i=0; i<u; ++i) for (Mask q=contacts[i]; q; q&=q-1)
        edges.push_back(bit(m+i)|bit(first(q)));
        if (K<3) {
            for (int i=0; i<m; ++i) deg[i]=popcount(g[i]);
            for (int i=0; i<u; ++i) {
                deg[m+i]=popcount(curr->graph[i])+popcount(contacts[i]);
                for (Mask q=contacts[i]; q; q&=q-1) ++deg[first(q)];
            }
        }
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
        if (popcount(need)>(u-j)*(m/3)+5-K) return;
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
        // In the pure row with B possibly of size 16 a member
        // of U can have degree one. It must then be an endpoint.
        int d=(N<16 && K==3)?1:2;
        for (Mask v:avail[max(0, d-degree)]) {
            if (v<lower || (v&(exclude|dist2))) continue;
            bool good=true;
            for (Mask p=distant; p; p&=p-1)
            if (popcount(v&contacts[first(p)])>1) { good=false; break; }
            if (!good) continue;
            contacts[i]=v;
            Mask w=need&~v;
            if (degree+popcount(v)==1) w|=bit(m+i);
            recurse(j+1, w);
        }
    }

    void solve() {
        m=n;
        u=N-m;
        assert(u>=0 && u<=3+K);
        core=bit(m)-1;
        missing=(bit(N)-1)^core;
        low=0;
        for (int i=0; i<n; ++i) {
            if (popcount(g[i])<3) low|=bit(i);
            far[i]=core&~(g[i]|bit(i));
            for (Mask q=g[i]; q; q&=q-1) far[i]&=~g[first(q)];
        }
        if (popcount(low)>5-K+u*(m/3)) return;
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
        for (int i=0; i<=3+K; ++i) if (count[i][0]) {
            cerr<<K<<" "<<N<<" "<<i;
            for (uint64_t v:count[i]) cerr<<" "<<v;
            cerr<<"\n";
        }
        cerr<<"t="<<clock()*1.0/CLOCKS_PER_SEC<<"\n";
    }
};
} // namespace

int main(int argc, char**argv) {
    assert(argc==4);
    ios::sync_with_stdio(false);
    K=atoi(argv[1]);
    int order=atoi(argv[2]);
    assert(K>=1 && K<=3 && (order==16 || (order==0 && K>=2)));
    idx.read(argv[3], K);
    static Search x;
    for (int u=0; u<=K+3; u++) patterns(u);
    char q[4096];
    int taken[17]{};
    int hi=order?order:15, lo=order?order:7;
    while (fgets(q, sizeof q, stdin)) {
        n=0;
        for (char*y=q; *y; ) {if (*y<=32) {++y; continue;}g[n++]=strtoul(y,&y,10);}
        if (n>hi) break;
        taken[n]++;
        for (N=max(n, lo); N<=min(hi, n+K+3); N++) x.solve();
    }
    int expected[]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,7176,54227,488458};
    for (int i=3; i<=hi; i++) assert(taken[i]==expected[i]);
    N=order;
    x.show();
}

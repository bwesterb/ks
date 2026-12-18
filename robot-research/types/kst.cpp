// Structure-first search for Kochen-Specker graphs, after Li and Ganesh
// (arXiv:2611.35799).
//
// A KS graph G on n vertices is split as G = G_B + X where G_B is the union
// of the triangles ("bases") of G and X are the other edges.
//
//  Stage 1 enumerates, up to isomorphism, all "basis structures": linear
//  3-uniform hypergraphs on n vertices, covering every vertex, whose
//  collinearity graph is squarefree.  (McKay's canonical augmentation, with
//  nauty.)
//
//  Stage 2 decides for each structure whether there is an X that adds no
//  triangle and no 4-cycle, gives every vertex degree >= 3, kills all
//  010-colourings, and does not contain a known unembeddable subgraph.
//
// Usage: ks <n> [options]
//   -p ID/P     only handle part ID of P (split on subtrees at depth -s)
//   -s DEPTH    split depth (number of bases), default 6
//   -l FILE     obstruction library ("nv ne a-b a-b ..." per line); repeatable
//   -e          stage 1 only: count structures
//   -a          enumerate all models (prints graph6 of every solution)
//   -S          no symmetry breaking
//   -c LIMIT    conflict limit per SAT call; structures exceeding it are
//               printed as "HARD n m a,b,c ..." and skipped
//   -f FILE     instead of enumerating, read structures (in HARD format)
#define WORDSIZE 64
#define MAXN WORDSIZE
#include <nauty/nauty.h>
#include <cadical.hpp>

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <string>
#include <vector>

typedef uint32_t mask;
static const int MAXV = 32, MAXB = 30;

static int N;                      // target order
static int partId = 0, partCnt = 1, splitDepth = 6;
static bool enumOnly = false, allModels = false, symBreak = true;
static long conflictLimit = 0;   // per SAT call; 0 = none
static const char* structFile = nullptr;
static bool verbose = false;
// boundary: K ordered boundary vertices, adjacency pattern adjPat (bit 0: pair
// 01, bit 1: pair 02, bit 2: pair 12), Fmask: set of forbidden boundary
// patterns (bit p, p = sum c(v_i) << i).
static int K = 0, adjPat = 0, extraV = 0;
static unsigned Fmask = 0;
static long candCap = 0;
static bool capped = false;
static inline int pairBit(int i, int j) { return i == 0 ? (j == 1 ? 0 : 1) : 2; }

struct Structure {
    int nv = 0, m = 0;
    mask b[MAXB];      // bases as vertex masks
    mask adj[MAXV];    // collinearity graph
    int deg[MAXV];     // number of bases through a vertex
};

// --------------------------------------------------------------------------
// Obstruction library and subgraph matching
// --------------------------------------------------------------------------
struct Pattern {
    int nv;
    std::vector<int> pdeg;                 // degree, in matching order
    std::vector<std::vector<int>> back;    // earlier neighbours, in order
    std::vector<std::pair<int,int>> edges; // edges, in matching positions
};
static std::vector<Pattern> lib;

static void loadLib(const char* fn) {
    FILE* f = fopen(fn, "r");
    if (!f) { perror(fn); exit(1); }
    int nv, ne;
    while (fscanf(f, "%d %d", &nv, &ne) == 2) {
        std::vector<mask> a(nv, 0);
        for (int i = 0; i < ne; i++) {
            int u, v;
            if (fscanf(f, "%d-%d", &u, &v) != 2) { fprintf(stderr, "bad lib\n"); exit(1); }
            a[u] |= 1u << v; a[v] |= 1u << u;
        }
        // matching order: start at max degree, then most back-neighbours
        std::vector<int> order; mask done = 0;
        for (int i = 0; i < nv; i++) {
            int best = -1, bb = -1, bd = -1;
            for (int v = 0; v < nv; v++) if (!(done >> v & 1)) {
                int bk = __builtin_popcount(a[v] & done), d = __builtin_popcount(a[v]);
                if (bk > bb || (bk == bb && d > bd)) { best = v; bb = bk; bd = d; }
            }
            order.push_back(best); done |= 1u << best;
        }
        std::vector<int> pos(nv);
        for (int i = 0; i < nv; i++) pos[order[i]] = i;
        Pattern p; p.nv = nv; p.pdeg.resize(nv); p.back.resize(nv);
        for (int i = 0; i < nv; i++) {
            int v = order[i];
            p.pdeg[i] = __builtin_popcount(a[v]);
            for (int w = 0; w < nv; w++) if ((a[v] >> w & 1) && pos[w] < i) {
                p.back[i].push_back(pos[w]);
                p.edges.push_back({pos[w], i});
            }
        }
        lib.push_back(p);
    }
    fclose(f);
}

struct Matcher {
    const mask* adj; int n; int gdeg[MAXV]; int img[MAXV]; const Pattern* p;
    bool rec(int i, mask used) {
        if (i == p->nv) return true;
        mask cand = ~used & ((n == 32) ? ~0u : ((1u << n) - 1));
        for (int j : p->back[i]) cand &= adj[img[j]];
        while (cand) {
            int v = __builtin_ctz(cand); cand &= cand - 1;
            if (gdeg[v] < p->pdeg[i]) continue;
            img[i] = v;
            if (rec(i + 1, used | (1u << v))) return true;
        }
        return false;
    }
    // Returns index of a library graph contained in the graph, or -1.
    int find(const mask* a, int nn, int ne) {
        adj = a; n = nn;
        for (int v = 0; v < n; v++) gdeg[v] = __builtin_popcount(a[v]);
        static std::vector<int> mtf;  // move-to-front order
        if (mtf.size() != lib.size()) { mtf.resize(lib.size()); for (size_t i = 0; i < lib.size(); i++) mtf[i] = i; }
        for (size_t k = 0; k < mtf.size(); k++) {
            p = &lib[mtf[k]];
            if (p->nv > n || (int)p->edges.size() > ne) continue;
            if (rec(0, 0)) {
                int idx = mtf[k];
                if (k > 0) { mtf.erase(mtf.begin() + k); mtf.insert(mtf.begin(), idx); }
                return idx;
            }
        }
        return -1;
    }
};
static Matcher matcher;

// --------------------------------------------------------------------------
// Stage 2
// --------------------------------------------------------------------------
static unsigned long long nStruct = 0, nPre = 0, nSatCalls = 0, nObsClauses = 0,
    nCand = 0, nLibDead = 0, nModels = 0, nSolved = 0, nHard = 0;

static void printStructure(const char* tag, const struct Structure& s);

static void printG6(const mask* a, int n) {
    std::string s; s += (char)(63 + n);
    int k = 0, x = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        x = (x << 1) | ((a[i] >> j) & 1);
        if (++k == 6) { s += (char)(63 + x); k = 0; x = 0; }
    }
    if (k) s += (char)(63 + (x << (6 - k)));
    puts(s.c_str());
}

// Generators of Aut of the structure (on vectors), collected from nauty.
static std::vector<std::array<int8_t, MAXV>> gens;
static int gensNv;
static void storeGen(int, int* perm, int*, int, int, int) {
    std::array<int8_t, MAXV> g;
    for (int i = 0; i < gensNv; i++) g[i] = perm[i];
    gens.push_back(g);
}

static void process(const Structure& s0) {
    nStruct++;
    if (enumOnly || capped) return;
    Structure s = s0;
    for (int e = 0; e < extraV; e++) { s.adj[s.nv] = 0; s.deg[s.nv] = 0; s.nv++; }
    int n = s.nv;
    const mask* adj = s.adj;
    // Allowed X-edges: non-adjacent, no common neighbour, no path of length 3.
    mask n2[MAXV];
    for (int u = 0; u < n; u++) {
        mask r = 0;
        for (mask t = adj[u]; t; t &= t - 1) r |= adj[__builtin_ctz(t)];
        n2[u] = r;
    }
    static int var[MAXV][MAXV];
    int nvars = 0;
    std::vector<std::pair<int,int>> vp(1);
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
        bool ok = !(adj[u] >> v & 1) && !(adj[u] & adj[v]) && !(n2[u] & adj[v]);
        var[u][v] = var[v][u] = ok ? ++nvars : 0;
        if (ok) vp.push_back({u, v});
    }
    for (int u = 0; u < n; u++) var[u][u] = 0;
    auto SV = [&](int i, int v) { return nvars + 1 + i * n + v; };

    // Colourings are exactly the exact transversals of the bases.
    std::vector<std::vector<int>> clauses;
    bool dead = false;
    {
        // iterative backtracking
        struct Fr { int bi; mask T; mask opts; };
        std::vector<Fr> st;
        auto nextBasis = [&](int from, mask T) {
            int i = from;
            while (i < s.m && (s.b[i] & T)) i++;
            return i;
        };
        auto optsFor = [&](int bi, mask T) {
            mask o = 0;
            for (mask t = s.b[bi]; t; t &= t - 1) {
                int v = __builtin_ctz(t);
                if (!(adj[v] & T)) o |= 1u << v;
            }
            return o;
        };
        int b0 = nextBasis(0, 0);
        st.push_back({b0, 0, b0 < s.m ? optsFor(b0, 0) : 0});
        while (!st.empty() && !dead) {
            Fr& f = st.back();
            if (f.bi == s.m) {
                for (unsigned U = 0; U < (1u << extraV); U++) {
                    mask T = f.T | ((mask)U << (n - extraV));
                    std::vector<int> c;
                    for (mask t = T; t; t &= t - 1) {
                        int u = __builtin_ctz(t);
                        for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1) {
                            int v = __builtin_ctz(t2);
                            if (var[u][v]) c.push_back(var[u][v]);
                        }
                    }
                    for (unsigned p = 0; p < (1u << K); p++) if (Fmask >> p & 1) {
                        std::vector<int> c2 = c;
                        for (int i = 0; i < K; i++)
                            for (int v = 0; v < n; v++)
                                if (((T >> v) & 1) != ((p >> i) & 1)) c2.push_back(SV(i, v));
                        clauses.push_back(c2);
                    }
                }
                st.pop_back();
                continue;
            }
            if (!f.opts) { st.pop_back(); continue; }
            int v = __builtin_ctz(f.opts); f.opts &= f.opts - 1;
            mask T = f.T | (1u << v);
            int nb = nextBasis(f.bi + 1, T);
            st.push_back({nb, T, nb < s.m ? optsFor(nb, T) : 0});
        }
    }
    // Minimum degree three
    // non-boundary vertices: in a triangle and of degree at least three
    for (int v = 0; v < n && !dead; v++) if (s.deg[v] <= 1) {
        std::vector<int> c;
        for (int i = 0; i < K; i++) c.push_back(SV(i, v));
        if (s.deg[v] == 1)
            for (int w = 0; w < n; w++) if (var[v][w]) c.push_back(var[v][w]);
        clauses.push_back(c);
    }
    // boundary selection: exactly one vertex per index, all distinct
    for (int i = 0; i < K; i++) {
        std::vector<int> c;
        for (int v = 0; v < n; v++) c.push_back(SV(i, v));
        clauses.push_back(c);
        for (int v = 0; v < n; v++) for (int w = v + 1; w < n; w++)
            clauses.push_back({-SV(i, v), -SV(i, w)});
        for (int j = i + 1; j < K; j++) for (int v = 0; v < n; v++)
            clauses.push_back({-SV(i, v), -SV(j, v)});
    }
    // boundary adjacency pattern
    for (int i = 0; i < K; i++) for (int j = i + 1; j < K; j++) {
        bool want = adjPat >> pairBit(i, j) & 1;
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (u != v) {
            bool inB = adj[u] >> v & 1;
            int x = var[u][v];
            if (want) {
                if (inB) continue;
                if (x) clauses.push_back({-SV(i, u), -SV(j, v), x});
                else clauses.push_back({-SV(i, u), -SV(j, v)});
            } else {
                if (inB) clauses.push_back({-SV(i, u), -SV(j, v)});
                else if (x) clauses.push_back({-SV(i, u), -SV(j, v), -x});
            }
        }
    }

    CaDiCaL::Solver sol;
    sol.set("quiet", 1);
    for (auto& c : clauses) sol.clause(c);
    // No triangle and no 4-cycle may use an X-edge.
    auto st = [&](int u, int v) { return (adj[u] >> v & 1) ? -1 : var[u][v]; };  // -1: G_B, 0: forbidden
    int c[4];
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
        int a = st(u, v); if (!a) continue;
        for (int w = v + 1; w < n; w++) {
            int b = st(u, w), d = st(v, w);
            if (!b || !d) continue;
            int k = 0;
            if (a > 0) c[k++] = -a;
            if (b > 0) c[k++] = -b;
            if (d > 0) c[k++] = -d;
            if (k) sol.clause(c, k);
        }
    }
    // 4-cycles u-v-w-x-u with u smallest and v < x.
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
        int a = st(u, v); if (!a) continue;
        for (int w = u + 1; w < n; w++) if (w != v) {
            int b = st(v, w); if (!b) continue;
            for (int x = v + 1; x < n; x++) if (x != w) {
                int d = st(w, x); if (!d) continue;
                int e = st(x, u); if (!e) continue;
                int k = 0;
                if (a > 0) c[k++] = -a;
                if (b > 0) c[k++] = -b;
                if (d > 0) c[k++] = -d;
                if (e > 0) c[k++] = -e;
                if (k) sol.clause(c, k);
            }
        }
    }
    // Symmetry breaking: lex-leader for generators of Aut(structure).
    if (symBreak) {
        graph g[MAXN]; int lab[MAXN], ptn[MAXN], orbits[MAXN];
        static DEFAULTOPTIONS_GRAPH(options); statsblk stats;
        int tot = n + s.m;
        EMPTYGRAPH(g, 1, tot);
        for (int i = 0; i < s.m; i++)
            for (mask t = s.b[i]; t; t &= t - 1) ADDONEEDGE(g, n + i, __builtin_ctz(t), 1);
        for (int i = 0; i < tot; i++) { lab[i] = i; ptn[i] = 1; }
        ptn[n - 1] = 0; ptn[tot - 1] = 0;
        options.getcanon = FALSE; options.defaultptn = FALSE;
        options.userautomproc = storeGen;
        gens.clear(); gensNv = n;
        densenauty(g, lab, ptn, orbits, &options, &stats, 1, tot, NULL);
        options.userautomproc = NULL;
        int aux = nvars + K * n;
        for (auto& gp : gens) {
            // x <=lex x^g, over variables in index order, chained encoding.
            // y_i = var i, z_i = var of image pair.
            std::vector<std::pair<int,int>> pr;
            for (int i = 0; i < K; i++) for (int v = 0; v < n; v++)
                if (gp[v] != v) pr.push_back({SV(i, v), SV(i, gp[v])});
            for (int i = 1; i <= nvars; i++) {
                int j = var[gp[vp[i].first]][gp[vp[i].second]];
                assert(j);
                if (j != i) pr.push_back({i, j});
            }
            // drop pairs after cycles close is an optimisation; keep simple
            int prev = 0;  // literal meaning "all earlier equal" (0 = true)
            size_t lim = std::min(pr.size(), (size_t)80);
            for (size_t k = 0; k < lim; k++) {
                int y = pr[k].first, z = pr[k].second;
                // prev -> (y <= z)   i.e.  prev -> (-y or z)
                if (prev) sol.clause(-prev, -y, z); else sol.clause(-y, z);
                if (k + 1 < lim) {
                    int e = ++aux;
                    // prev and (y == z) -> e
                    // (given y <= z, equality means y true or z false)
                    if (prev) { sol.clause(-prev, -y, e);  sol.clause(-prev, z, e); }
                    else { sol.clause(-y, e); sol.clause(z, e); }
                    prev = e;
                }
            }
        }
    }
    nSolved++;
    if (verbose) printStructure("STRUCT", s);
    mask ga[MAXV];
    for (;;) {
        nSatCalls++;
        if (conflictLimit) sol.limit("conflicts", conflictLimit);
        int r = sol.solve();
        if (r == 0) { nHard++; printStructure("HARD", s0); break; }
        if (r != 10) break;
        nModels++;
        if (verbose && nModels % 1000 == 0) { fprintf(stderr, "models=%llu obs=%llu cand=%llu\n", nModels, nObsClauses, nCand); }
        std::vector<int> xe;
        memcpy(ga, adj, sizeof(mask) * n);
        int ne = 3 * s.m;
        for (int i = 1; i <= nvars; i++) if (sol.val(i) > 0) {
            xe.push_back(i); ne++;
            ga[vp[i].first] |= 1u << vp[i].second; ga[vp[i].second] |= 1u << vp[i].first;
        }
        if (0) {
            printG6(ga, n);
            // block exactly this model
            std::vector<int> bl;
            for (int i = 1; i <= nvars; i++) bl.push_back(sol.val(i) > 0 ? -i : i);
            sol.clause(bl);
            continue;
        }
        int idx = lib.empty() ? -1 : matcher.find(ga, n, ne);
        if (idx >= 0) {
            const Pattern& p = lib[idx];
            std::vector<int> cl;
            for (auto& e : p.edges) {
                int u = matcher.img[e.first], v = matcher.img[e.second];
                if (u == v || !(ga[u] >> v & 1)) { fprintf(stderr, "matcher bug\n"); abort(); }
                if (var[u][v]) cl.push_back(-var[u][v]);
            }
            nObsClauses++;
            if (cl.empty()) { nLibDead++; break; }
            sol.clause(cl);
            // the same obstruction under the stored generators is NOT added:
            // lex-leader clauses are consistent with any solution-preserving
            // clause set only if that set is symmetric; see note below.
            continue;
        }
        // Not excluded by the library: candidate.  Supergraphs are blocked.
        nCand++;
        printf("CAND ");
        std::vector<int> bl;
        for (int i = 0; i < K; i++) for (int v = 0; v < n; v++) if (sol.val(SV(i, v)) > 0) {
            printf("%s%d", i ? "," : "", v);
            bl.push_back(-SV(i, v));
        }
        printf(" ");
        printG6(ga, n);
        fflush(stdout);
        for (int i : xe) bl.push_back(-i);
        if (candCap && (long)nCand >= candCap) { capped = true; break; }
        sol.clause(bl);
    }
}

static void printStructure(const char* tag, const Structure& s) {
    printf("%s %d %d", tag, s.nv, s.m);
    for (int i = 0; i < s.m; i++) {
        mask t = s.b[i];
        int a = __builtin_ctz(t); t &= t - 1;
        int b = __builtin_ctz(t); t &= t - 1;
        printf(" %d,%d,%d", a, b, __builtin_ctz(t));
    }
    printf("\n");
    fflush(stdout);
}

static void processFile(const char* fn) {
    FILE* f = fopen(fn, "r");
    if (!f) { perror(fn); exit(1); }
    char tag[64]; int nv, m;
    while (fscanf(f, "%63s %d %d", tag, &nv, &m) == 3) {
        Structure s; s.nv = nv; s.m = m;
        for (int v = 0; v < nv; v++) { s.adj[v] = 0; s.deg[v] = 0; }
        for (int i = 0; i < m; i++) {
            int a, b, c;
            if (fscanf(f, "%d,%d,%d", &a, &b, &c) != 3) { fprintf(stderr, "bad structure\n"); exit(1); }
            s.b[i] = 1u << a | 1u << b | 1u << c;
            for (int v : {a, b, c}) { s.adj[v] |= s.b[i] & ~(1u << v); s.deg[v]++; }
        }
        process(s);
    }
    fclose(f);
}

// --------------------------------------------------------------------------
// Stage 1: canonical augmentation
// --------------------------------------------------------------------------
static inline uint32_t basisInv(const Structure& s, mask b) {
    int d[3], k = 0;
    for (mask t = b; t; t &= t - 1) d[k++] = s.deg[__builtin_ctz(t)];
    std::sort(d, d + 3);
    return (uint32_t)(d[0] + d[1] + d[2]) << 24 | d[0] << 16 | d[1] << 8 | d[2];
}

static unsigned long long rootCounter = 0, nNauty = 0;

static void gen(const Structure& p);

static void tryChild(const Structure& p, mask nb, int k,
                     std::set<std::vector<uint64_t>>& seen) {
    Structure c = p;
    c.nv = p.nv + k;
    for (int v = p.nv; v < c.nv; v++) { c.adj[v] = 0; c.deg[v] = 0; }
    c.b[c.m++] = nb;
    for (mask t = nb; t; t &= t - 1) {
        int v = __builtin_ctz(t);
        c.adj[v] |= nb & ~(1u << v); c.deg[v]++;
    }
    // squarefree: pairs involving old vertices of the new basis
    for (mask t = nb; t; t &= t - 1) {
        int v = __builtin_ctz(t);
        if (v >= p.nv) continue;
        for (int w = 0; w < c.nv; w++) if (w != v)
            if (__builtin_popcount(c.adj[v] & c.adj[w]) > 1) return;
    }
    // cheap part of the canonical test: new basis has minimal invariant
    uint32_t inv = basisInv(c, nb);
    uint32_t invs[MAXB];
    for (int i = 0; i < c.m; i++) { invs[i] = basisInv(c, c.b[i]); if (invs[i] < inv) return; }
    // nauty
    graph g[MAXN], cg[MAXN]; int lab[MAXN], ptn[MAXN], orbits[MAXN];
    static DEFAULTOPTIONS_GRAPH(options); statsblk stats;
    int tot = c.nv + c.m;
    assert(tot <= MAXN);
    EMPTYGRAPH(g, 1, tot);
    for (int i = 0; i < c.m; i++)
        for (mask t = c.b[i]; t; t &= t - 1) ADDONEEDGE(g, c.nv + i, __builtin_ctz(t), 1);
    for (int i = 0; i < tot; i++) { lab[i] = i; ptn[i] = 1; }
    ptn[c.nv - 1] = 0; ptn[tot - 1] = 0;
    options.getcanon = TRUE; options.defaultptn = FALSE;
    nNauty++;
    densenauty(g, lab, ptn, orbits, &options, &stats, 1, tot, cg);
    int first = -1;
    for (int i = c.nv; i < tot; i++) if (invs[lab[i] - c.nv] == inv) { first = lab[i]; break; }
    if (orbits[first] != orbits[tot - 1]) return;
    std::vector<uint64_t> key(cg + c.nv, cg + tot);
    key.push_back(c.nv);
    if (!seen.insert(key).second) return;
    gen(c);
}

static void gen(const Structure& p) {
    if (p.m == splitDepth) {
        if ((int)(rootCounter++ % partCnt) != partId) return;
    }
    if (p.nv == N) { if (p.m >= splitDepth || partId == 0) process(p); }
    std::set<std::vector<uint64_t>> seen;
    int nv = p.nv;
    // compat[u]: vertices v > u that may share a new basis with u
    mask compat[MAXV];
    for (int u = 0; u < nv; u++) {
        mask r = 0;
        for (int v = u + 1; v < nv; v++)
            if (!(p.adj[u] >> v & 1) && !(p.adj[u] & p.adj[v])) r |= 1u << v;
        compat[u] = r;
    }
    if (p.m + 1 >= MAXB) { fprintf(stderr, "MAXB\n"); exit(1); }
    // 0 new vertices
    for (int u = 0; u < nv; u++)
        for (mask t = compat[u]; t; t &= t - 1) {
            int v = __builtin_ctz(t);
            for (mask t2 = compat[u] & compat[v]; t2; t2 &= t2 - 1) {
                int w = __builtin_ctz(t2);
                tryChild(p, 1u << u | 1u << v | 1u << w, 0, seen);
            }
        }
    if (nv + 1 <= N)
        for (int u = 0; u < nv; u++)
            for (mask t = compat[u]; t; t &= t - 1)
                tryChild(p, 1u << u | 1u << __builtin_ctz(t) | 1u << nv, 1, seen);
    if (nv + 2 <= N)
        for (int u = 0; u < nv; u++)
            tryChild(p, 1u << u | 3u << nv, 2, seen);
    if (nv + 3 <= N) tryChild(p, 7u << nv, 3, seen);
}

int main(int argc, char** argv) {
    if (argc < 2) { fprintf(stderr, "usage: ks n [-p id/P] [-s depth] [-l lib] [-e] [-a] [-S]\n"); return 1; }
    N = atoi(argv[1]);
    for (int i = 2; i < argc; i++) {
        std::string a = argv[i];
        if (a == "-p") sscanf(argv[++i], "%d/%d", &partId, &partCnt);
        else if (a == "-s") splitDepth = atoi(argv[++i]);
        else if (a == "-l") loadLib(argv[++i]);
        else if (a == "-e") enumOnly = true;
        else if (a == "-a") allModels = true;
        else if (a == "-S") symBreak = false;
        else if (a == "-v") verbose = true;
        else if (a == "-c") conflictLimit = atol(argv[++i]);
        else if (a == "-f") structFile = argv[++i];
        else if (a == "-k") K = atoi(argv[++i]);
        else if (a == "-A") adjPat = atoi(argv[++i]);
        else if (a == "-F") Fmask = strtoul(argv[++i], 0, 0);
        else if (a == "-m") candCap = atol(argv[++i]);
        else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 1; }
    }
    int NN = N;
    for (extraV = 0; extraV <= K && extraV <= NN; extraV++) {
        N = NN - extraV;
        Structure s;
        gen(s);
    }
    N = NN;
    fprintf(stderr, "n=%d part=%d/%d structures=%llu precheck=%llu solved=%llu satcalls=%llu "
            "models=%llu obsclauses=%llu libdead=%llu candidates=%llu hard=%llu nauty=%llu\n",
            N, partId, partCnt, nStruct, nPre, nSolved, nSatCalls, nModels, nObsClauses,
            nLibDead, nCand, nHard, nNauty);
    fprintf(stderr, "capped=%d\n", (int)capped);
    return 0;
}

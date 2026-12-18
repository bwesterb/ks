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
#include <unistd.h>

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <set>
#include <string>
#include <vector>

typedef uint64_t mask;
static const int MAXV = 40, MAXB = 40;

static int N;                      // target order
static int partId = 0, partCnt = 1, splitDepth = 6;
static bool enumOnly = false, allModels = false, symBreak = true;
static long conflictLimit = 0;   // per SAT call; 0 = none
static const char* structFile = nullptr;
static bool verbose = false;
static int P = 0, F = 0;           // prescribed automorphism: prime order, fixed points
static int gperm[MAXV];            // the automorphism (identity if P == 0)
static bool g6mode = false, bruteMode = false;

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

static bool addPattern(const char* line) {
    {
        int nv, ne, off = 0;
        if (sscanf(line, "%d %d%n", &nv, &ne, &off) != 2) return false;
        const char* q = line + off;
        std::vector<mask> a(nv, 0);
        for (int i = 0; i < ne; i++) {
            int u, v, o2 = 0;
            if (sscanf(q, "%d-%d%n", &u, &v, &o2) != 2) { fprintf(stderr, "bad lib\n"); exit(1); }
            q += o2;
            a[u] |= (mask)1 << v; a[v] |= (mask)1 << u;
        }
        // matching order: start at max degree, then most back-neighbours
        std::vector<int> order; mask done = 0;
        for (int i = 0; i < nv; i++) {
            int best = -1, bb = -1, bd = -1;
            for (int v = 0; v < nv; v++) if (!(done >> v & 1)) {
                int bk = __builtin_popcountll(a[v] & done), d = __builtin_popcountll(a[v]);
                if (bk > bb || (bk == bb && d > bd)) { best = v; bb = bk; bd = d; }
            }
            order.push_back(best); done |= (mask)1 << best;
        }
        std::vector<int> pos(nv);
        for (int i = 0; i < nv; i++) pos[order[i]] = i;
        Pattern p; p.nv = nv; p.pdeg.resize(nv); p.back.resize(nv);
        for (int i = 0; i < nv; i++) {
            int v = order[i];
            p.pdeg[i] = __builtin_popcountll(a[v]);
            for (int w = 0; w < nv; w++) if ((a[v] >> w & 1) && pos[w] < i) {
                p.back[i].push_back(pos[w]);
                p.edges.push_back({pos[w], i});
            }
        }
        lib.push_back(p);
    }
    return true;
}
static void loadLib(const char* fn) {
    FILE* f = fopen(fn, "r");
    if (!f) { perror(fn); exit(1); }
    static char buf[1 << 16];
    while (fgets(buf, sizeof buf, f)) addPattern(buf);
    fclose(f);
}
// Shared library file that oracle processes append to (-L): read what is new.
static const char* sharedLib = nullptr;
static long sharedOff = 0;
static void syncLib() {
    if (!sharedLib) return;
    FILE* f = fopen(sharedLib, "r");
    if (!f) return;
    fseek(f, sharedOff, SEEK_SET);
    static char buf[1 << 16];
    while (fgets(buf, sizeof buf, f)) {
        size_t l = strlen(buf);
        if (!l || buf[l - 1] != '\n') break;      // incomplete line: next time
        sharedOff += l;
        addPattern(buf);
    }
    fclose(f);
}
// Oracle coprocess (-X): gets a graph6 line, answers "OBS a-b a-b ..." (edges
// of an unembeddable subgraph, in the labels of the graph) or "NONE".
static const char* oracleCmd = nullptr;
static FILE *orIn = nullptr, *orOut = nullptr;
static unsigned long long nOracle = 0, nOracleObs = 0;
static void startOracle() {
    int a[2], b[2];
    if (pipe(a) || pipe(b)) { perror("pipe"); exit(1); }
    pid_t pid = fork();
    if (pid == 0) {
        dup2(a[0], 0); dup2(b[1], 1); close(a[0]); close(a[1]); close(b[0]); close(b[1]);
        execl("/bin/sh", "sh", "-c", oracleCmd, (char*)0);
        _exit(127);
    }
    close(a[0]); close(b[1]);
    orIn = fdopen(a[1], "w"); orOut = fdopen(b[0], "r");
}

struct Matcher {
    const mask* adj; int n; int gdeg[MAXV]; int img[MAXV]; const Pattern* p;
    bool rec(int i, mask used) {
        if (i == p->nv) return true;
        mask cand = ~used & ((((mask)1 << n) - 1));
        for (int j : p->back[i]) cand &= adj[img[j]];
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            if (gdeg[v] < p->pdeg[i]) continue;
            img[i] = v;
            if (rec(i + 1, used | ((mask)1 << v))) return true;
        }
        return false;
    }
    // Returns index of a library graph contained in the graph, or -1.
    int find(const mask* a, int nn, int ne) {
        adj = a; n = nn;
        for (int v = 0; v < n; v++) gdeg[v] = __builtin_popcountll(a[v]);
        static std::vector<int> mtf;  // move-to-front order
        while (mtf.size() < lib.size()) mtf.insert(mtf.begin(), (int)mtf.size());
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

static std::string strG6(const mask* a, int n) {
    std::string s; s += (char)(63 + n);
    int k = 0, x = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        x = (x << 1) | ((a[i] >> j) & 1);
        if (++k == 6) { s += (char)(63 + x); k = 0; x = 0; }
    }
    if (k) s += (char)(63 + (x << (6 - k)));
    return s;
}
static void printG6(const mask* a, int n) { puts(strG6(a, n).c_str()); }

// Generators of Aut of the structure (on vectors), collected from nauty.
static std::vector<std::array<int8_t, MAXV>> gens;
static int gensNv;
static void storeGen(int, int* perm, int*, int, int, int) {
    std::array<int8_t, MAXV> g;
    for (int i = 0; i < gensNv; i++) g[i] = perm[i];
    gens.push_back(g);
}

static void process(const Structure& s) {
    nStruct++;
    if (enumOnly) return;
    int n = s.nv;
    const mask* adj = s.adj;
    // Allowed X-edges: non-adjacent, no common neighbour, no path of length 3.
    mask n2[MAXV];
    for (int u = 0; u < n; u++) {
        mask r = 0;
        for (mask t = adj[u]; t; t &= t - 1) r |= adj[__builtin_ctzll(t)];
        n2[u] = r;
    }
    static int var[MAXV][MAXV];
    int nvars = 0;
    std::vector<std::pair<int,int>> vp(1);
    std::vector<std::vector<std::pair<int,int>>> orb(1);   // pairs of each variable
    for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) var[u][v] = 0;
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
        bool ok = !(adj[u] >> v & 1) && !(adj[u] & adj[v]) && !(n2[u] & adj[v]);
        if (!ok) { assert(!var[u][v]); continue; }
        if (var[u][v]) continue;
        ++nvars; vp.push_back({u, v}); orb.push_back({});
        int a = u, b = v;
        do {
            assert(!var[a][b]);
            var[a][b] = var[b][a] = nvars; orb.back().push_back({a, b});
            a = gperm[a]; b = gperm[b];
        } while (var[a][b] != nvars);
    }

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
                int v = __builtin_ctzll(t);
                if (!(adj[v] & T)) o |= (mask)1 << v;
            }
            return o;
        };
        int b0 = nextBasis(0, 0);
        st.push_back({b0, 0, b0 < s.m ? optsFor(b0, 0) : 0});
        while (!st.empty() && !dead) {
            Fr& f = st.back();
            if (f.bi == s.m) {
                std::vector<int> c;
                mask T = f.T;
                for (mask t = T; t; t &= t - 1) {
                    int u = __builtin_ctzll(t);
                    for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1) {
                        int v = __builtin_ctzll(t2);
                        if (var[u][v]) c.push_back(var[u][v]);
                    }
                }
                if (c.empty()) dead = true;
                clauses.push_back(c);
                st.pop_back();
                continue;
            }
            if (!f.opts) { st.pop_back(); continue; }
            int v = __builtin_ctzll(f.opts); f.opts &= f.opts - 1;
            mask T = f.T | ((mask)1 << v);
            int nb = nextBasis(f.bi + 1, T);
            st.push_back({nb, T, nb < s.m ? optsFor(nb, T) : 0});
        }
    }
    // Minimum degree three
    for (int v = 0; v < n && !dead; v++) if (s.deg[v] == 1) {
        std::vector<int> c;
        for (int w = 0; w < n; w++) if (var[v][w]) c.push_back(var[v][w]);
        if (c.empty()) dead = true;
        clauses.push_back(c);
    }
    if (dead) { nPre++; return; }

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
            for (mask t = s.b[i]; t; t &= t - 1) ADDONEEDGE(g, n + i, __builtin_ctzll(t), 1);
        for (int v = 0; v < n; v++) if (gperm[v] != v) ADDONEARC(g, v, gperm[v], 1);
        for (int i = 0; i < tot; i++) { lab[i] = i; ptn[i] = 1; }
        ptn[n - 1] = 0; ptn[tot - 1] = 0;
        options.getcanon = FALSE; options.defaultptn = FALSE; options.digraph = TRUE;
        options.userautomproc = storeGen;
        gens.clear(); gensNv = n;
        densenauty(g, lab, ptn, orbits, &options, &stats, 1, tot, NULL);
        options.userautomproc = NULL;
        int aux = nvars;
        for (auto& gp : gens) {
            // x <=lex x^g, over variables in index order, chained encoding.
            // y_i = var i, z_i = var of image pair.
            std::vector<std::pair<int,int>> pr;
            for (int i = 1; i <= nvars; i++) {
                int j = var[gp[vp[i].first]][gp[vp[i].second]];
                assert(j);
                if (j != i) pr.push_back({i, j});
            }
            // drop pairs after cycles close is an optimisation; keep simple
            int prev = 0;  // literal meaning "all earlier equal" (0 = true)
            size_t lim = std::min(pr.size(), (size_t)40);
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
    syncLib();
    if (verbose) printStructure("STRUCT", s);
    mask ga[MAXV];
    for (;;) {
        nSatCalls++;
        if (conflictLimit) sol.limit("conflicts", conflictLimit);
        int r = sol.solve();
        if (r == 0) { nHard++; printStructure("HARD", s); break; }
        if (r != 10) break;
        nModels++;
        if (verbose && nModels % 1000 == 0) { fprintf(stderr, "models=%llu obs=%llu cand=%llu\n", nModels, nObsClauses, nCand); }
        std::vector<int> xe;
        memcpy(ga, adj, sizeof(mask) * n);
        int ne = 3 * s.m;
        for (int i = 1; i <= nvars; i++) if (sol.val(i) > 0) {
            xe.push_back(i);
            for (auto& e : orb[i]) {
                ne++;
                ga[e.first] |= (mask)1 << e.second; ga[e.second] |= (mask)1 << e.first;
            }
        }
        if (allModels) {
            printG6(ga, n);
            // block exactly this model
            std::vector<int> bl;
            for (int i = 1; i <= nvars; i++) bl.push_back(sol.val(i) > 0 ? -i : i);
            sol.clause(bl);
            continue;
        }
        int idx = lib.empty() ? -1 : matcher.find(ga, n, ne);
        if (idx < 0 && oracleCmd) {
            // ask the oracle; "LIB" = it appended an obstruction contained in this graph to the shared library
            if (!orIn) startOracle();
            nOracle++;
            fprintf(orIn, "%s\n", strG6(ga, n).c_str()); fflush(orIn);
            static char rbuf[1 << 16];
            if (!fgets(rbuf, sizeof rbuf, orOut)) { fprintf(stderr, "oracle died\n"); exit(1); }
            if (!strncmp(rbuf, "LIB", 3)) {
                syncLib();
                idx = matcher.find(ga, n, ne);
                if (idx < 0) fprintf(stderr, "oracle: obstruction not found in graph\n");
                else nOracleObs++;
            }
        }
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
        printG6(ga, n);
        fflush(stdout);
        std::vector<int> bl;
        for (int i : xe) bl.push_back(-i);
        sol.clause(bl);
    }
}

static void printStructure(const char* tag, const Structure& s) {
    printf("%s %d %d", tag, s.nv, s.m);
    for (int i = 0; i < s.m; i++) {
        mask t = s.b[i];
        int a = __builtin_ctzll(t); t &= t - 1;
        int b = __builtin_ctzll(t); t &= t - 1;
        printf(" %d,%d,%d", a, b, __builtin_ctzll(t));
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
        if (!P) for (int v = 0; v < nv; v++) gperm[v] = v;
        for (int i = 0; i < m; i++) {
            int a, b, c;
            if (fscanf(f, "%d,%d,%d", &a, &b, &c) != 3) { fprintf(stderr, "bad structure\n"); exit(1); }
            s.b[i] = (mask)1 << a | (mask)1 << b | (mask)1 << c;
            for (int v : {a, b, c}) { s.adj[v] |= s.b[i] & ~((mask)1 << v); s.deg[v]++; }
        }
        process(s);
    }
    fclose(f);
}

// --------------------------------------------------------------------------
// Stage 1: canonical augmentation by orbits of bases under g
// --------------------------------------------------------------------------
// Objects are pairs (S, g): S a set of bases on the N points, closed under the
// fixed permutation g.  Isomorphisms are bijections that commute with g; nauty
// sees g as arcs v -> g(v) between the points (bases are a second colour
// class, so these arcs cannot be confused with incidences).
static inline uint32_t basisInv(const Structure& s, mask b) {
    int d[3], k = 0;
    mask gb = 0;
    for (mask t = b; t; t &= t - 1) { int v = __builtin_ctzll(t); d[k++] = s.deg[v]; gb |= (mask)1 << gperm[v]; }
    std::sort(d, d + 3);
    return (uint32_t)(d[0] + d[1] + d[2]) << 24 | d[0] << 17 | d[1] << 10 | d[2] << 3 | (gb == b);
}

static unsigned long long rootCounter = 0, nNauty = 0, nNodes = 0;

static void gen(const Structure& p, int depth);

static inline mask gimg(mask b) {
    mask r = 0;
    for (mask t = b; t; t &= t - 1) r |= (mask)1 << gperm[__builtin_ctzll(t)];
    return r;
}

static void tryChild(const Structure& p, mask nb, int depth,
                     std::set<std::vector<uint64_t>>& seen) {
    Structure c = p;
    int first_new = c.m;
    mask touched = 0;
    mask b = nb;
    do {
        if (c.m >= MAXB) { fprintf(stderr, "MAXB\n"); exit(1); }
        c.b[c.m++] = b;
        for (mask t = b; t; t &= t - 1) {
            int v = __builtin_ctzll(t);
            if (c.adj[v] & b) return;          // pair already in a basis
            c.adj[v] |= b & ~((mask)1 << v); c.deg[v]++;
        }
        touched |= b;
        b = gimg(b);
    } while (b != nb);
    // squarefree: pairs involving a vertex of a new basis
    for (mask t = touched; t; t &= t - 1) {
        int v = __builtin_ctzll(t);
        for (int w = 0; w < c.nv; w++) if (w != v)
            if (__builtin_popcountll(c.adj[v] & c.adj[w]) > 1) return;
    }
    // cheap part of the canonical test: new bases have minimal invariant
    uint32_t inv = basisInv(c, nb);
    uint32_t invs[MAXB];
    for (int i = 0; i < c.m; i++) { invs[i] = basisInv(c, c.b[i]); if (invs[i] < inv) return; }
    graph g[MAXN], cg[MAXN]; int lab[MAXN], ptn[MAXN], orbits[MAXN];
    static DEFAULTOPTIONS_GRAPH(options); statsblk stats;
    int tot = c.nv + c.m;
    if (tot > MAXN) { fprintf(stderr, "MAXN\n"); exit(1); }
    EMPTYGRAPH(g, 1, tot);
    for (int i = 0; i < c.m; i++)
        for (mask t = c.b[i]; t; t &= t - 1) ADDONEEDGE(g, c.nv + i, __builtin_ctzll(t), 1);
    for (int v = 0; v < c.nv; v++) if (gperm[v] != v) ADDONEARC(g, v, gperm[v], 1);
    for (int i = 0; i < tot; i++) { lab[i] = i; ptn[i] = 1; }
    ptn[c.nv - 1] = 0; ptn[tot - 1] = 0;
    options.getcanon = TRUE; options.defaultptn = FALSE; options.digraph = TRUE;
    nNauty++;
    densenauty(g, lab, ptn, orbits, &options, &stats, 1, tot, cg);
    int first = -1;
    for (int i = c.nv; i < tot; i++) if (invs[lab[i] - c.nv] == inv) { first = lab[i]; break; }
    if (orbits[first] != orbits[c.nv + first_new]) return;
    std::vector<uint64_t> key(cg, cg + tot);
    if (!seen.insert(key).second) return;
    gen(c, depth + 1);
}

static void gen(const Structure& p, int depth) {
    if (depth == splitDepth) {
        if ((int)(rootCounter++ % partCnt) != partId) return;
    }
    nNodes++;
    int nv = p.nv;
    {
        bool cov = true;
        for (int v = 0; v < nv; v++) if (!p.deg[v]) { cov = false; break; }
        if (cov && (depth >= splitDepth || partId == 0)) process(p);
    }
    std::set<std::vector<uint64_t>> seen;
    mask compat[MAXV];
    for (int u = 0; u < nv; u++) {
        mask r = 0;
        for (int v = u + 1; v < nv; v++)
            if (!(p.adj[u] >> v & 1) && !(p.adj[u] & p.adj[v])) r |= (mask)1 << v;
        compat[u] = r;
    }
    for (int u = 0; u < nv; u++)
        for (mask t = compat[u]; t; t &= t - 1) {
            int v = __builtin_ctzll(t);
            for (mask t2 = compat[u] & compat[v]; t2; t2 &= t2 - 1) {
                int w = __builtin_ctzll(t2);
                mask b = (mask)1 << u | (mask)1 << v | (mask)1 << w;
                // one representative per g-orbit of triples
                bool least = true;
                for (mask x = gimg(b); x != b; x = gimg(x)) if (x < b) { least = false; break; }
                if (least) tryChild(p, b, depth, seen);
            }
        }
}

// Brute force check of stage 1 (-B): all g-closed sets of bases, no isomorph
// rejection during the search; count distinct canonical forms of covered ones.
static std::vector<mask> bruteOrbs;
static std::set<std::vector<uint64_t>> bruteSeen;
static void brute(const Structure& p, size_t from) {
    bool cov = true;
    for (int v = 0; v < p.nv; v++) if (!p.deg[v]) { cov = false; break; }
    if (cov) {
        graph g[MAXN], cg[MAXN]; int lab[MAXN], ptn[MAXN], orbits[MAXN];
        static DEFAULTOPTIONS_GRAPH(options); statsblk stats;
        int tot = p.nv + p.m;
        EMPTYGRAPH(g, 1, tot);
        for (int i = 0; i < p.m; i++)
            for (mask t = p.b[i]; t; t &= t - 1) ADDONEEDGE(g, p.nv + i, __builtin_ctzll(t), 1);
        for (int v = 0; v < p.nv; v++) if (gperm[v] != v) ADDONEARC(g, v, gperm[v], 1);
        for (int i = 0; i < tot; i++) { lab[i] = i; ptn[i] = 1; }
        ptn[p.nv - 1] = 0; ptn[tot - 1] = 0;
        options.getcanon = TRUE; options.defaultptn = FALSE; options.digraph = TRUE;
        densenauty(g, lab, ptn, orbits, &options, &stats, 1, tot, cg);
        std::vector<uint64_t> key(cg, cg + tot); key.push_back(tot);
        bruteSeen.insert(key);
    }
    for (size_t k = from; k < bruteOrbs.size(); k++) {
        Structure c = p; bool ok = true; mask b = bruteOrbs[k];
        do {
            c.b[c.m++] = b;
            for (mask t = b; t; t &= t - 1) {
                int v = __builtin_ctzll(t);
                if (c.adj[v] & b) ok = false;
                c.adj[v] |= b & ~((mask)1 << v); c.deg[v]++;
            }
            b = gimg(b);
        } while (b != bruteOrbs[k]);
        for (int v = 0; v < c.nv && ok; v++) for (int w = v + 1; w < c.nv; w++)
            if (__builtin_popcountll(c.adj[v] & c.adj[w]) > 1) { ok = false; break; }
        if (ok) brute(c, k + 1);
    }
}
static void bruteMain(const Structure& s) {
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) for (int w = v + 1; w < N; w++) {
        mask b = (mask)1 << u | (mask)1 << v | (mask)1 << w;
        bool least = true;
        for (mask x = gimg(b); x != b; x = gimg(x)) if (x < b) { least = false; break; }
        if (least) bruteOrbs.push_back(b);
    }
    brute(s, 0);
    printf("brute n=%d P=%d F=%d structures=%zu\n", N, P, F, bruteSeen.size());
}

// graph6 input: take the triangles of each graph as structure and, for every
// generator h of Aut(G) whose order is a multiple of P, the power of h of
// order P as g.
static std::vector<std::array<int, MAXV>> ggens;
static int ggensN;
static void storeGen2(int, int* perm, int*, int, int, int) {
    std::array<int, MAXV> g;
    for (int i = 0; i < ggensN; i++) g[i] = perm[i];
    ggens.push_back(g);
}
static void processG6() {
    char line[1024];
    while (fgets(line, sizeof line, stdin)) {
        char* q = line;
        if (!strncmp(q, "CAND ", 5)) q += 5;
        int n = q[0] - 63; q++;
        mask a[MAXV] = {0};
        int k = 0, x = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
            if (k == 0) { x = *q++ - 63; k = 6; }
            if (x >> --k & 1) { a[i] |= (mask)1 << j; a[j] |= (mask)1 << i; }
        }
        Structure s; s.nv = n; s.m = 0;
        for (int v = 0; v < n; v++) { s.adj[v] = 0; s.deg[v] = 0; }
        for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) if (a[u] >> v & 1)
            for (int w = v + 1; w < n; w++) if ((a[u] >> w & 1) && (a[v] >> w & 1)) {
                mask b = (mask)1 << u | (mask)1 << v | (mask)1 << w;
                s.b[s.m++] = b;
                for (int z : {u, v, w}) { s.adj[z] |= b & ~((mask)1 << z); s.deg[z]++; }
            }
        graph g[MAXN]; int lab[MAXN], ptn[MAXN], orbits[MAXN];
        static DEFAULTOPTIONS_GRAPH(options); statsblk stats;
        EMPTYGRAPH(g, 1, n);
        for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) if (a[u] >> v & 1) ADDONEEDGE(g, u, v, 1);
        options.userautomproc = storeGen2; ggens.clear(); ggensN = n;
        densenauty(g, lab, ptn, orbits, &options, &stats, 1, n, NULL);
        options.userautomproc = NULL;
        fprintf(stderr, "graph n=%d bases=%d generators=%zu grpsize=%.0f\n", n, s.m, ggens.size(), stats.grpsize1);
        auto gg = ggens;
        for (auto& h : gg) {
            int ord = 1; std::array<int, MAXV> cur = h;
            for (;;) { bool id = true; for (int i = 0; i < n; i++) if (cur[i] != i) id = false; if (id) break;
                       std::array<int, MAXV> nx; for (int i = 0; i < n; i++) nx[i] = h[cur[i]]; cur = nx; ord++; }
            if (!P) { for (int i = 0; i < n; i++) gperm[i] = i; }
            else {
                if (ord % P) continue;
                for (int i = 0; i < n; i++) { int z = i; for (int e = 0; e < ord / P; e++) z = h[z]; gperm[i] = z; }
            }
            int fx = 0; for (int i = 0; i < n; i++) fx += gperm[i] == i;
            fprintf(stderr, "generator of order %d: using power of order %d with %d fixed points\n", ord, P, fx);
            process(s);
            if (!P) break;
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 2) { fprintf(stderr, "usage: kssym n [-P p -F fixed] [-p id/P] [-s depth] [-l lib] [-e] [-a] [-S] [-G]\n"); return 1; }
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
        else if (a == "-P") P = atoi(argv[++i]);
        else if (a == "-F") F = atoi(argv[++i]);
        else if (a == "-G") g6mode = true;
        else if (a == "-B") bruteMode = true;
        else if (a == "-X") oracleCmd = argv[++i];
        else if (a == "-L") { sharedLib = argv[++i]; syncLib(); }
        else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 1; }
    }
    if (g6mode) processG6();
    else if (structFile) processFile(structFile);
    else {
        if (!P || (N - F) % P || F < 0 || F >= N) { fprintf(stderr, "need -P p -F f with p | n-f\n"); return 1; }
        for (int v = 0; v < N; v++)
            gperm[v] = v < F ? v : F + (v - F) / P * P + (v - F + 1) % P;
        Structure s; s.nv = N; s.m = 0;
        for (int v = 0; v < N; v++) { s.adj[v] = 0; s.deg[v] = 0; }
        if (bruteMode) bruteMain(s); else gen(s, 0);
    }
    fprintf(stderr, "n=%d P=%d F=%d part=%d/%d nodes=%llu structures=%llu precheck=%llu solved=%llu satcalls=%llu "
            "models=%llu obsclauses=%llu libdead=%llu candidates=%llu hard=%llu nauty=%llu oracle=%llu oracleobs=%llu lib=%zu cpu=%.1f\n",
            N, P, F, partId, partCnt, nNodes, nStruct, nPre, nSolved, nSatCalls, nModels, nObsClauses,
            nLibDead, nCand, nHard, nNauty, nOracle, nOracleObs, lib.size(), (double)clock() / CLOCKS_PER_SEC);
    return 0;
}

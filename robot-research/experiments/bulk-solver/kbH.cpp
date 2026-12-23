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
#include <csignal>
#include <unistd.h>
#include <set>
#include <string>
#include <vector>
#include <x86intrin.h>
#include <time.h>
static unsigned long long TM[12][32], NS[32], NC[32]; static int curT=0;
struct Tm{int k;unsigned long long t;Tm(int k):k(k),t(__rdtsc()){} ~Tm(){TM[k][curT]+=__rdtsc()-t;}};

#include "mini.h"
typedef uint32_t mask;
static Mini mini; static unsigned long long miniLimit=3000, nFall=0, nBareDead=0, nConf=0, nPruned=0; static std::vector<int> patIdx; static int lexOrder=0, lexTrunc=40; static bool posBits=true, bareCheck=false, countAll=false; static int pruneK=0, partK=0; static Trie trie, trieX; static bool genPrune=false;
static const int MAXV = 32, MAXB = 30;

static int N;                      // target order
static int partId = 0, partCnt = 1, splitDepth = 6;
static bool enumOnly = false, allModels = false, symBreak = true;
static long conflictLimit = 0;   // per SAT call; 0 = none
static const char* structFile = nullptr;
static bool verbose = false;
static int useTab = 0;
static const int provedK[18] = {0,0,0,0,0,0,0,0,0,0,39,31,26,24,22,20,19,18};  // bases T: min E'+S2 (Lean)
static int exactM = -1, minX = 0, dumpStruct = 0, bndK = 0, skipSmall = 0;
static unsigned long long nCardDead = 0;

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

static void printStructure(const char* tag, const struct Structure& s);
static void process(const Structure& s) {
    if (exactM >= 0 && s.m != exactM) return;
    nStruct++;
    if (dumpStruct) printStructure("S", s);
    if (enumOnly) return;
    curT=s.m; Tm tt(0); NS[curT]++;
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
    int vs[MAXV]; for (int i = 0; i < n; i++) vs[i] = i;
    if (lexOrder) std::stable_sort(vs, vs + n, [&](int a, int b) { return s.deg[a] > s.deg[b]; });
    for (int iu = 0; iu < n; iu++) for (int iv = iu + 1; iv < n; iv++) {
        int u = std::min(vs[iu], vs[iv]), v = std::max(vs[iu], vs[iv]);
        bool ok = !(adj[u] >> v & 1) && !(adj[u] & adj[v]) && !(n2[u] & adj[v]);
        var[u][v] = var[v][u] = ok ? ++nvars : 0;
        if (ok) vp.push_back({u, v});
    }
    for (int u = 0; u < n; u++) var[u][u] = 0;

    // Colourings are exactly the exact transversals of the bases.
    unsigned long long q0=__rdtsc();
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
                std::vector<int> c;
                mask T = f.T;
                for (mask t = T; t; t &= t - 1) {
                    int u = __builtin_ctz(t);
                    for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1) {
                        int v = __builtin_ctz(t2);
                        if (var[u][v]) c.push_back(var[u][v]);
                    }
                }
                if (c.empty()) dead = true;
                clauses.push_back(c);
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
    for (int v = 0; v < n && !dead; v++) if (s.deg[v] == 1) {
        std::vector<int> c;
        for (int w = 0; w < n; w++) if (var[v][w]) c.push_back(var[v][w]);
        if (c.empty()) dead = true;
        clauses.push_back(c);
    }
    TM[1][curT]+=__rdtsc()-q0;
    if (dead) { nPre++; return; }
    if (bareCheck && !lib.empty()) { Tm t(9); if (matcher.find(adj, n, 3 * s.m) >= 0) { nBareDead++; return; } }

    unsigned long long q1=__rdtsc();
    struct Sink { std::vector<int> a; void clause(const std::vector<int>& c) { a.insert(a.end(), c.begin(), c.end()); a.push_back(0); }
        void clause(int x) { a.push_back(x); a.push_back(0); } void clause(int x, int y) { a.push_back(x); clause(y); }
        void clause(int x, int y, int z) { a.push_back(x); clause(y, z); } };
    static Sink sol; sol.a.clear();
    int cardAux = 0;
    {
        // Cap inequality: (number of X-edges) + S >= bndK, where S is the sum
        // over the vertices in at least two bases of their number of bases.
        int need = minX;
        int bndK = ::bndK;
        if (useTab) { if (s.m <= 9) { nCardDead++; return; } if (s.m <= 17) bndK = provedK[s.m]; }
        if (bndK > 0) {
            int S = 0;
            for (int v = 0; v < n; v++) if (s.deg[v] >= 2) S += s.deg[v];
            need = std::max(need, bndK - S);
        }
        if (need > 0) {
            // X-edges only join disjoint bases, at most one per pair (triangle
            // and 4-cycle clauses).  With D disjoint pairs, at least `need`
            // edges means at most D - need pairs are not joined.
            // Each variable is given to the first pair of disjoint bases that
            // contains it, so the number of pairs holding a true variable is
            // exactly the number of X-edges (two edges between the same two
            // bases are excluded by the triangle and 4-cycle clauses).
            std::vector<std::vector<int>> pc;
            std::vector<char> seen(nvars + 1, 0);
            for (int i = 0; i < s.m; i++) for (int j = i + 1; j < s.m; j++) if (!(s.b[i] & s.b[j])) {
                std::vector<int> c;
                for (mask t = s.b[i]; t; t &= t - 1) for (mask t2 = s.b[j]; t2; t2 &= t2 - 1) {
                    int x = var[__builtin_ctz(t)][__builtin_ctz(t2)];
                    if (x && !seen[x]) { c.push_back(x); seen[x] = 1; }
                }
                pc.push_back(c);
            }
            for (int i = 1; i <= nvars; i++) if (!seen[i]) { fprintf(stderr, "variable outside pairs\n"); abort(); }
            int L = pc.size(), k = L - need;      // at most k pairs unjoined
            if (verbose) fprintf(stderr, "disjoint pairs %d, need %d, slack %d\n", L, need, k);
            if (k < 0) { nCardDead++; return; }
            if (k == 0) { for (auto& c : pc) sol.clause(c); }
            else {
                // u_i true if pair i is unjoined: (u_i or edges of pair i);
                // sequential counter: at most k of the u_i.
                int aux = nvars;
                std::vector<int> u(L + 1);
                for (int i = 1; i <= L; i++) { u[i] = ++aux; std::vector<int> c = pc[i - 1]; c.push_back(u[i]); sol.clause(c); }
                std::vector<std::vector<int>> cn(L + 1, std::vector<int>(k + 2, 0));
                for (int i = 1; i <= L; i++) for (int j = 1; j <= k + 1 && j <= i; j++) cn[i][j] = ++aux;
                for (int i = 1; i <= L; i++) for (int j = 1; j <= k + 1 && j <= i; j++) {
                    int c = cn[i][j], a = cn[i - 1][j], b = j > 1 ? cn[i - 1][j - 1] : -1;
                    if (a) sol.clause(-a, c);
                    if (b == -1) sol.clause(-u[i], c); else if (b) sol.clause(-u[i], -b, c);
                }
                if (L >= k + 1) sol.clause(-cn[L][k + 1]);
                cardAux = aux - nvars;
            }
        }
    }
    TM[2][curT]+=__rdtsc()-q1; q1=__rdtsc();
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
        int aux = nvars + cardAux;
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
            size_t lim = std::min(pr.size(), (size_t)lexTrunc);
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
    TM[3][curT]+=__rdtsc()-q1; q1=__rdtsc();
    int extraVars = 0; for (int x : sol.a) extraVars = std::max(extraVars, std::abs(x));
    nSolved++;
    mask ga[MAXV];
    std::vector<int> cl, blk;            // blk: clauses learnt from the library, 0-terminated
    int r = 0;
    auto model = [&](const mask* g) -> bool {      // fills cl (external literals); false: structure done
        nModels++;
        cl.clear();
        int ne = 0; for (int v = 0; v < n; v++) ne += __builtin_popcount(g[v]);
        ne /= 2;
        int idx = lib.empty() ? -1 : ({Tm t(6); matcher.find(g, n, ne);});
        if (idx >= 0) {
            for (auto& e : lib[idx].edges) {
                int u = matcher.img[e.first], v = matcher.img[e.second];
                if (u == v || !(g[u] >> v & 1)) { fprintf(stderr, "matcher bug\n"); abort(); }
                if (var[u][v]) cl.push_back(-var[u][v]);
            }
            nObsClauses++;
            if (cl.empty()) { nLibDead++; return false; }
        } else {
            nCand++;
            if (!countAll) { printf("CAND "); printG6(g, n); fflush(stdout); }
            for (int i = 1; i <= nvars; i++) {
                bool on = g[vp[i].first] >> vp[i].second & 1;
                if (on) cl.push_back(-i); else if (countAll) cl.push_back(i);
            }
        }
        blk.insert(blk.end(), cl.begin(), cl.end()); blk.push_back(0);
        return true;
    };
    if (miniLimit) {
        mini.init(n, adj, var, nvars); mini.ensure(std::max(nvars, extraVars));
        mini.nextRestart = mini.restartInt;
        std::vector<int> c;
        mini.tr = partK ? &trieX : nullptr; if (partK) trieX.setTri(s.deg, n);
        if (partK && (!genPrune || s.m < splitDepth)) {            // the bare structure itself
            Tm t(9); trie.setGraph(adj, n); trie.setTri(s.deg, n);
            for (int i = 0; i < s.m; i++) for (mask t = s.b[i]; t & (t - 1); t &= t - 1) for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1)
                if (trie.find(__builtin_ctz(t), __builtin_ctz(t2)) >= 0) { nBareDead++; return; }
        }
        if (posBits) { for (auto& k : clauses) mini.addPos(k); mini.setPos(); }
        else for (auto& k : clauses) { c.clear(); for (int x : k) c.push_back(Mini::lit(x)); mini.add(c); }
        c.clear();
        for (int x : sol.a) if (x) c.push_back(Mini::lit(x)); else { mini.add(c); c.clear(); }
        TM[2][curT]+=__rdtsc()-q1;
        Tm tm(4);
        for (;;) {
            r = mini.solve(miniLimit);
            nSatCalls++; NC[curT]++;
            if (r != 10) break;
            // sanity: the assignment is squarefree and blocks all colourings (cheap check of the mask state)
            if (!model(mini.G)) { r = 20; break; }
            c.clear(); for (int x : cl) c.push_back(Mini::lit(x));
            if (c.empty()) { r = 20; break; }
            if (!mini.addBlocking(c)) { r = 20; break; }
        }
        nConf += mini.conflicts; blk.insert(blk.end(), mini.blk.begin(), mini.blk.end());
        if (r == 20) return;
        nFall++;
    }
    // Hard structure (or mini solver off): CaDiCaL with the clauses found so far.
    Tm tm(5);
    CaDiCaL::Solver cad; cad.set("quiet", 1);
    for (auto& k : clauses) cad.clause(k);
    for (int x : sol.a) cad.add(x);
    for (int x : blk) cad.add(x);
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
            if (k) cad.clause(c, k);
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
                if (k) cad.clause(c, k);
            }
        }
    }

    for (;;) {
        nSatCalls++; NC[curT]++;
        if (cad.solve() != 10) break;
        memcpy(ga, adj, sizeof(mask) * n);
        for (int i = 1; i <= nvars; i++) if (cad.val(i) > 0) {
            ga[vp[i].first] |= 1u << vp[i].second; ga[vp[i].second] |= 1u << vp[i].first;
        }
        if (!model(ga)) break;
        cad.clause(cl);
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
    if (genPrune && c.m > splitDepth) {
        Tm t(10); trie.setGraph(c.adj, c.nv); trie.setTri(c.deg, c.nv);
        mask r = nb & (nb - 1); int x = __builtin_ctz(nb), y = __builtin_ctz(r), z = __builtin_ctz(r & (r - 1));
        if (trie.find(x, y) >= 0 || trie.find(x, z) >= 0 || trie.find(y, z) >= 0) { nPruned++; return; }
    }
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
    nNauty++; unsigned long long q=__rdtsc();
    densenauty(g, lab, ptn, orbits, &options, &stats, 1, tot, cg); TM[7][0]+=__rdtsc()-q;
    int first = -1;
    for (int i = c.nv; i < tot; i++) if (invs[lab[i] - c.nv] == inv) { first = lab[i]; break; }
    if (orbits[first] != orbits[tot - 1]) return;
    std::vector<uint64_t> key(cg + c.nv, cg + tot);
    key.push_back(c.nv);
    if (!seen.insert(key).second) return;
    gen(c);
}

// does the structure contain one of the patterns (all anchors)?
static bool contains(const Structure& s) {
    trie.setGraph(s.adj, s.nv); trie.setTri(s.deg, s.nv);
    for (int i = 0; i < s.m; i++) for (mask t = s.b[i]; t & (t - 1); t &= t - 1) for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1)
        if (trie.find(__builtin_ctz(t), __builtin_ctz(t2)) >= 0) return true;
    return false;
}

static void gen(const Structure& p) {
    if (p.m == splitDepth) {
        if ((int)(rootCounter++ % partCnt) != partId) return;
        if (genPrune && contains(p)) { nPruned++; return; }
    }
    if (p.nv == N) { if (p.m >= splitDepth || (partId == 0 && !skipSmall)) process(p); }
    if (exactM >= 0 && (p.m >= exactM || p.nv + 3 * (exactM - p.m) < N)) return;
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

static void onTerm(int) {
    fprintf(stderr, "TERMINATED n=%d structures=%llu precheck=%llu solved=%llu satcalls=%llu "
            "models=%llu obsclauses=%llu libdead=%llu candidates=%llu carddead=%llu\n",
            N, nStruct, nPre, nSolved, nSatCalls, nModels, nObsClauses, nLibDead, nCand, nCardDead);
    fflush(stdout); _exit(124);
}

int main(int argc, char** argv) {
    signal(SIGTERM, onTerm);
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
        else if (a == "-m") exactM = atoi(argv[++i]);
        else if (a == "-E") minX = atoi(argv[++i]);
        else if (a == "-K") bndK = atoi(argv[++i]);
        else if (a == "-T") useTab = 1;
        else if (a == "-n") skipSmall = 1;
        else if (a == "-M") miniLimit = atol(argv[++i]);
        else if (a == "-B") bareCheck = true;
        else if (a == "-A") countAll = true;
        else if (a == "-rf") mini.redFirst = atoi(argv[++i]);
        else if (a == "-ri") mini.redInc = atoi(argv[++i]);
        else if (a == "-rl") mini.keepLbd = atoi(argv[++i]);
        else if (a == "-rm") mini.keepMax = atoi(argv[++i]);
        else if (a == "-ia") mini.initAct = atof(argv[++i]);
        else if (a == "-is") mini.initSz = 1;
        else if (a == "-lo") lexOrder = atoi(argv[++i]);
        else if (a == "-lt") lexTrunc = atoi(argv[++i]);
        else if (a == "-sp") mini.saveP = 1;
        else if (a == "-w") posBits = false;
        else if (a == "-Q") partK = atoi(argv[++i]);
        else if (a == "-G") genPrune = true;
        else if (a == "-R") mini.restartInt = atol(argv[++i]);
        else if (a == "-D") mini.decay = atof(argv[++i]);
        else if (a == "-d") dumpStruct = 1;
        else if (a == "-c") { fprintf(stderr, "-c is not supported here (use -M, or a time limit)\n"); return 1; }
        else if (a == "-f") structFile = argv[++i];
        else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 1; }
    }
    unsigned long long w0=__rdtsc(); timespec c0,c1; clock_gettime(CLOCK_MONOTONIC,&c0);
    if (genPrune && !partK) { fprintf(stderr, "-G needs -Q\n"); return 1; }
    if (partK) {
        trieX.extraOnly = true;
        std::vector<int> top;
        if (getenv("PL")) { char* q = getenv("PL"); while (*q) { top.push_back(strtol(q, &q, 10)); if (*q) q++; } }
        else { top = {0,18,17,3,33,1,4,19,47,91,86,21,5,20,45,52,14,59,67,63,23,53,16}; if (partK < 23) top.resize(partK); }
        for (int k = 0; k < partK - 23; k++) if (std::find(top.begin(), top.end(), k) == top.end()) top.push_back(k);
        for (size_t k = 0; k < top.size(); k++) {
            if (top[k] < 0 || top[k] >= (int)lib.size()) { fprintf(stderr, "-Q: pattern %d is not in the library\n", top[k]); return 1; }
            const Pattern& p = lib[top[k]]; std::vector<uint32_t> a(p.nv, 0);
            for (auto& e : p.edges) { a[e.first] |= 1u << e.second; a[e.second] |= 1u << e.first; }
            trie.addPattern(a); trieX.addPattern(a); patIdx.push_back(top[k]);
        }
        trie.finish(); trieX.finish(); fprintf(stderr, "trieX: %zu programs, %zu nodes\n", trieX.pe.size(), trieX.fl.size()); fprintf(stderr, "trie: %zu programs, %zu nodes, min degree %d\n", trie.pe.size(), trie.fl.size(), trie.dmin);
    }
    Structure s;
    if (structFile) processFile(structFile); else gen(s);
    { unsigned long long w=__rdtsc()-w0; clock_gettime(CLOCK_MONOTONIC,&c1); double sec=c1.tv_sec-c0.tv_sec+1e-9*(c1.tv_nsec-c0.tv_nsec); double f=sec/w;
      const char* nm[11]={"process","colour","cnf","symbr","mini","fallback","match","nauty","-","bare","gprune"};
      fprintf(stderr,"PROF wall=%.2f",sec); double pr=0;
      for(int k=0;k<11;k++){double x=0; for(int t=0;t<32;t++)x+=TM[k][t]*f; if(!k)pr=x; fprintf(stderr," %s=%.2f",nm[k],x);} fprintf(stderr," tpat=%.2f",mini.tPat*f); fprintf(stderr," gen=%.2f conf=%llu fall=%llu baredead=%llu pruned=%llu patconf=%llu steps=%llu\n",sec-pr,nConf,nFall,nBareDead,nPruned,mini.nPat,trieX.steps);
      for(int t=0;t<32;t++) if(NS[t]) fprintf(stderr,"T%d n=%llu calls=%llu time=%.2f\n",t,NS[t],NC[t],TM[0][t]*f); }
    if (getenv("PH")) for (size_t k = 0; k < patIdx.size(); k++) fprintf(stderr, "PH %d %d %zu %ld\n", patIdx[k], lib[patIdx[k]].nv, lib[patIdx[k]].edges.size(), trieX.hits[k]);
    fprintf(stderr, "n=%d part=%d/%d structures=%llu precheck=%llu solved=%llu satcalls=%llu "
            "models=%llu obsclauses=%llu libdead=%llu candidates=%llu hard=%llu nauty=%llu carddead=%llu\n",
            N, partId, partCnt, nStruct, nPre, nSolved, nSatCalls, nModels, nObsClauses,
            nLibDead, nCand, nHard, nNauty, nCardDead);
    return 0;
}

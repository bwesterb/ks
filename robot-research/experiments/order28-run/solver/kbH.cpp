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
#include <cstdarg>
#include <cerrno>
#include <unistd.h>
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
#include "loc.h"
typedef uint32_t mask;
static Mini mini; static unsigned long long miniLimit=3000, nFall=0, nBareDead=0, nConf=0, nDec=0, nProp=0, nPruned=0; static std::vector<int> patIdx; static int lexOrder=0, lexTrunc=40; static bool posBits=true, bareCheck=false, countAll=false; static int pruneK=0, partK=0; static Trie trie, trieX; static bool genPrune=false; static bool tuned=false;
static const int MAXV = 32, MAXB = 30;

static int N;                      // target order
static int partId = 0, partCnt = 1, splitDepth = 6;
static bool enumOnly = false, allModels = false, symBreak = true;
static long conflictLimit = 0;   // per SAT call; 0 = none
static const char* structFile = nullptr;
static bool verbose = false;
static int useTab = 0;
static int locMax = 0, locBases = 12; static unsigned long long nLoc = 0;   // Theorem M: largest size of a set, for structures with at most locBases bases
static const int provedK[18] = {0,0,0,0,0,0,0,0,0,0,39,31,26,24,22,20,19,18};  // bases T: min E'+S2 (Lean)
static int exactM = -1, minX = 0, dumpStruct = 0, bndK = 0, skipSmall = 0;
static unsigned long long nCardDead = 0, nFourDead = 0;

// --------------------------------------------------------------------------
// V8 hardening: no failure with exit status 0.  Status 1 = bad input or option, 2 = output could not be written.
// --------------------------------------------------------------------------
static void die(const char* fmt, ...) __attribute__((noreturn, format(printf, 1, 2)));
static void die(const char* fmt, ...) { va_list ap; va_start(ap, fmt); fputs("ERROR: ", stderr); vfprintf(stderr, fmt, ap); fputc('\n', stderr); va_end(ap); exit(1); }
static void outCheck() { if (ferror(stdout) || fflush(stdout)) { fprintf(stderr, "ERROR: cannot write to stdout\n"); _exit(2); } }
static const char* arg(int argc, char** argv, int& i) { if (i + 1 >= argc) die("option %s needs a value", argv[i]); return argv[i += 1]; }
static long numOf(const char* s, const char* what) {      // a whole decimal number, nothing else
    char* e; errno = 0; long x = strtol(s, &e, 10);
    if (e == s || *e || errno) die("%s: '%s' is not a number", what, s);
    return x;
}
static long num(int argc, char** argv, int& i) { const char* o = argv[i]; return numOf(arg(argc, argv, i), o); }
static const unsigned long long FNV0 = 1469598103934665603ull;
static inline unsigned long long fnv(unsigned long long h, unsigned long long x) { for (int i = 0; i < 8; i++) { h ^= (x >> (8 * i)) & 255; h *= 1099511628211ull; } return h; }
static unsigned long long libDigest = FNV0, splitDigest = FNV0, fileDigest = FNV0, nFileLines = 0; static bool envOK = false;
// the rest of a line: groups of `per` numbers joined by the character sep, groups separated by blanks; false if anything else is there
static bool lineNums(const char* p, char sep, int per, std::vector<long>& x) {
    x.clear();
    for (;;) {
        while (*p == ' ') p++;
        if (*p == '\n') return p[1] == 0;
        for (int k = 0; k < per; k++) {
            if (k) { if (*p != sep) return false; p++; }
            if (*p < '0' || *p > '9') return false;
            long v = 0; int dg = 0; while (*p >= '0' && *p <= '9') { v = 10 * v + (*p++ - '0'); if (++dg > 6) return false; }
            x.push_back(v);
        }
        if (*p != ' ' && *p != '\n') return false;
    }
}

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
    std::vector<int> orig;                 // -cert: matching position -> vertex number in the library file
};
static std::vector<Pattern> lib;

static void loadLib(const char* fn) {
    FILE* f = fopen(fn, "r");
    if (!f) { perror(fn); exit(1); }
    int nv, ne; char* ln = nullptr; size_t cap = 0; ssize_t len; long lno = 0; std::vector<long> x; size_t lib0 = lib.size();
    while ((len = getline(&ln, &cap, f)) >= 0) {           // V8: "nv ne u-v ... u-v" and nothing else
        lno++;
        if (ln[len - 1] != '\n') die("%s line %ld: bad lib: no end of line (file cut?)", fn, lno);
        if ((size_t)len != strlen(ln)) die("%s line %ld: bad lib: NUL byte", fn, lno);
        char* h = ln; long a0 = 0, a1 = 0; int dg = 0;
        while (*h >= '0' && *h <= '9' && dg++ < 6) a0 = 10 * a0 + (*h++ - '0');
        if (h == ln || *h++ != ' ') die("%s line %ld: bad lib (header)", fn, lno);
        char* h1 = h; dg = 0; while (*h >= '0' && *h <= '9' && dg++ < 6) a1 = 10 * a1 + (*h++ - '0');
        if (h == h1 || *h != ' ') die("%s line %ld: bad lib (header)", fn, lno);
        if (a0 < 2 || a0 > MAXV || a1 < 1 || a1 > a0 * (a0 - 1) / 2) die("%s line %ld: bad lib (%ld vertices, %ld edges)", fn, lno, a0, a1);
        nv = (int)a0; ne = (int)a1;
        if (!lineNums(h, '-', 2, x) || (long)x.size() != 2 * a1) die("%s line %ld: bad lib (edges)", fn, lno);
        std::vector<mask> a(nv, 0);
        libDigest = fnv(libDigest, 0x10000ull | nv);
        for (int i = 0; i < ne; i++) {
            int u = (int)x[2 * i], v = (int)x[2 * i + 1];
            if (u >= nv || v >= nv || u == v || (a[u] >> v & 1)) die("%s line %ld: bad lib (edge %d-%d)", fn, lno, u, v);
            a[u] |= 1u << v; a[v] |= 1u << u;
            libDigest = fnv(libDigest, (unsigned long long)u << 8 | v);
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
        Pattern p; p.nv = nv; p.pdeg.resize(nv); p.back.resize(nv); p.orig = order;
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
    if (ferror(f)) die("%s: read error", fn);
    if (lib.size() == lib0) die("%s: empty library", fn);
    free(ln); fclose(f);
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

    if (mini.four) for (int r = 0; r < n; r++) {      // rule "four triangles", bases alone
        int k = s.m + s.deg[r] - 4 - (mini.four == 6 && s.deg[r] <= 2); for (mask t = adj[r]; t; t &= t - 1) k -= s.deg[__builtin_ctz(t)];
        if (k < 0) { nFourDead++; return; }
    }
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
    // Local reductions (loc.h, Theorem M): one of the rays of a forbidden set has a partner.
    if (locMax && s.m <= locBases && !dead) { Loc L(n, std::vector<uint64_t>(s.b, s.b + s.m));
        for (auto Z : L.sets(locMax)) { std::vector<int> c; for (int v = 0; v < n; v++) if (Z >> v & 1) for (int w = 0; w < n; w++) if (var[v][w]) c.push_back(var[v][w]);
            std::sort(c.begin(), c.end()); c.erase(std::unique(c.begin(), c.end()), c.end()); nLoc++; if (c.empty()) dead = true; clauses.push_back(c); } }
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
            if (!countAll || getenv("ALLP")) { printf("CAND "); printG6(g, n); outCheck(); }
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
        mini.nextRestart = mini.restartInt; mini.ringNext = 0; mini.reqNext = 0; if (mini.ring.fast) mini.ring.resetW(); mini.Bs = s.b; mini.nBs = s.m;
        std::vector<int> c;
        mini.tr = partK ? &trieX : nullptr; if (partK) trieX.setTri(s.deg, n);
        if (partK && (!genPrune || s.m < splitDepth)) {            // the bare structure itself
            Tm t(9); trie.setGraph(adj, n); trie.setTri(s.deg, n);
            for (int i = 0; i < s.m; i++) for (mask t = s.b[i]; t & (t - 1); t &= t - 1) for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1)
                if (trie.hasAny(__builtin_ctz(t), __builtin_ctz(t2))) { nBareDead++; return; }
        }
        if (posBits) { for (auto& k : clauses) mini.addPos(k); mini.setPos(); }
        else for (auto& k : clauses) { c.clear(); for (int x : k) c.push_back(Mini::lit(x)); mini.add(c); }
        if (mini.four) mini.setFour(s.deg, s.m);
        if (mini.four > 2) mini.setPairs(s.b, s.m);
        if (mini.four > 2 && mini.four != 5 && (mini.fw | mini.fb)) mini.fSet(s.b, s.m);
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
        nConf += mini.conflicts; nDec += mini.decisions; nProp += mini.props; blk.insert(blk.end(), mini.blk.begin(), mini.blk.end());
        if (r == 20) return;
        nFall++;
    }
    // Hard structure (or mini solver off): CaDiCaL with the clauses found so far.
    if (mini.four) { fprintf(stderr, "-4 is not in the fallback solver; use a larger -M\n"); exit(1); }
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
    outCheck();
}

static void processFile(const char* fn) {
    FILE* f = fopen(fn, "r");
    if (!f) { perror(fn); exit(1); }
    int nv, m; char* ln = nullptr; size_t cap = 0; ssize_t len; long lno = 0; std::vector<long> x, y;
    while ((len = getline(&ln, &cap, f)) >= 0) {           // V8: "tag nv m a,b,c ... a,b,c" and nothing else; the structure is checked
        lno++;
        if (ln[len - 1] != '\n') die("%s line %ld: bad structure: no end of line (file cut?)", fn, lno);
        if ((size_t)len != strlen(ln)) die("%s line %ld: bad structure: NUL byte", fn, lno);
        char* h = ln; while (*h > ' ' && *h < 127) h++;
        if (h == ln || h - ln > 63 || *h != ' ') die("%s line %ld: bad structure (tag)", fn, lno);
        char* h1 = ++h; long a0 = 0, a1 = 0; int dg = 0;
        while (*h >= '0' && *h <= '9' && dg++ < 6) a0 = 10 * a0 + (*h++ - '0');
        if (h == h1 || *h++ != ' ') die("%s line %ld: bad structure (header)", fn, lno);
        h1 = h; dg = 0; while (*h >= '0' && *h <= '9' && dg++ < 6) a1 = 10 * a1 + (*h++ - '0');
        if (h == h1 || *h != ' ') die("%s line %ld: bad structure (header)", fn, lno);
        if (a0 != N) die("%s line %ld: bad structure: %ld rays, but n = %d", fn, lno, a0, N);
        if (a1 < 1 || a1 >= MAXB) die("%s line %ld: bad structure: %ld bases (1 to %d allowed)", fn, lno, a1, MAXB - 1);
        nv = (int)a0; m = (int)a1;
        if (!lineNums(h, ',', 3, x) || (long)x.size() != 3 * a1) die("%s line %ld: bad structure (bases)", fn, lno);
        Structure s; s.nv = nv; s.m = m;
        for (int v = 0; v < nv; v++) { s.adj[v] = 0; s.deg[v] = 0; }
        fileDigest = fnv(fileDigest, 0x10000ull | nv << 8 | m);
        for (int i = 0; i < m; i++) {
            int a = (int)x[3 * i], b = (int)x[3 * i + 1], c = (int)x[3 * i + 2];
            if (a >= nv || b >= nv || c >= nv || a == b || a == c || b == c) die("%s line %ld: bad structure (base %d,%d,%d)", fn, lno, a, b, c);
            s.b[i] = 1u << a | 1u << b | 1u << c;
            if ((s.adj[a] | s.adj[b] | s.adj[c]) & s.b[i]) die("%s line %ld: bad structure: base %d,%d,%d shares two rays with an earlier base", fn, lno, a, b, c);
            for (int v : {a, b, c}) { s.adj[v] |= s.b[i] & ~(1u << v); s.deg[v]++; }
            fileDigest = fnv(fileDigest, s.b[i]);
        }
        for (int v = 0; v < nv; v++) for (int w = v + 1; w < nv; w++)
            if (__builtin_popcount(s.adj[v] & s.adj[w]) > 1) die("%s line %ld: bad structure: square through rays %d and %d", fn, lno, v, w);
        nFileLines++;
        process(s);
    }
    if (ferror(f)) die("%s: read error", fn);
    if (!nFileLines) die("%s: no structure", fn);
    free(ln); fclose(f);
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
// -chk (C2): every rejection of a child is checked without trust in nauty.  R2: a base of the child has a smaller f = (basisInv, refine);
// R3: a permutation onto an earlier accepted child of the same parent, verified by isoCheck.  Ties of f are accepted.
static bool chkRule = false; static unsigned long long nF2 = 0, nSib = 0, nTie = 0, dgSplit = 0, nSplit = 0, dgLeaf = 0, nLeafAll = 0;
static std::set<std::vector<uint64_t>> c2keys; static bool c2u = false;

static void gen(const Structure& p);

// -cert FILE (V20, needs -chk): one record for every rejection that the checker cannot make itself.  ord numbers the test points
// (every child that passes the square test and the basisInv test; every depth-s node of this part), the same in solver and checker.
//   record = varint(ord - ord of the previous record), type byte, payload
//   type 0 (pruned by -G): varint(index of the graph in the library file), n, n bytes: image of library vertex 0..n-1
//   type 1 (R3):           varint(index of the earlier accepted child among the accepted children), nv bytes: pi[0..nv-1]
//   type 2 (end):          varint(number of records of type 0), varint(of type 1); ord of this record = number of test points + 1
// -certpre FILE2: the records of the children with at most s bases (the same for all parts) go to FILE2, with their own numbering.
static FILE* certF = nullptr; static FILE* certG[2]; static int certCur = 0; static unsigned long long certOrd[2], certLast[2], nCertP[2], nCertS[2];
static void certFail() { fprintf(stderr, "CERT: write error\n"); exit(5); }
static void certVar(unsigned long long x) { FILE* f = certG[certCur]; do { int b = x & 127; x >>= 7; if (fputc(b | (x ? 128 : 0), f) == EOF) certFail(); } while (x); }
static void certHead(int type) { certVar(certOrd[certCur] - certLast[certCur]); certLast[certCur] = certOrd[certCur]; if (fputc(type, certG[certCur]) == EOF) certFail(); }
static void certBytes(const unsigned char* p, int n) { if (fwrite(p, 1, n, certG[certCur]) != (size_t)n) certFail(); }
#ifdef PLANT20   // test only: PLANT=kind,ord plants one error at the first chance from test point ord on
static int plantKind = 0, plantDone = 0; static unsigned long long plantAt = 0;
static bool plant(int kind) { if (plantKind != kind || plantDone || certOrd[0] < plantAt) return false; plantDone = 1; fprintf(stderr, "PLANTED %d at test point %llu\n", kind, certOrd[0]); return true; }
#endif
// is there a library graph through the edge uv of the graph set in trie?  With -cert its embedding is written.
static bool certPrune(int u, int v) {
    if (!trie.hasAny(u, v)) return false;
    if (certG[certCur]) {
        int r = trie.find(u, v); if (r < 0) { fprintf(stderr, "CERT: no embedding found for a pruned node\n"); exit(5); }
        const Pattern& p = lib[patIdx[trie.owner[r]]]; const std::vector<int>& o = trie.ord[r]; unsigned char im[32];
        for (int i = 0; i < p.nv; i++) im[p.orig[o[i]]] = trie.img[i];
        unsigned char nn = p.nv; certHead(0); certVar(patIdx[trie.owner[r]]); certBytes(&nn, 1); certBytes(im, p.nv); nCertP[certCur]++;
    }
    return true;
}

// The children of one parent accepted so far.  Two of them are compared by nauty only if an invariant agrees.
struct Kid { uint64_t h; mask nb; int k; std::vector<uint64_t> key; std::vector<int> lab; };

static inline uint64_t mix(uint64_t x) { x *= 0x9E3779B97F4A7C15ull; x ^= x >> 32; x *= 0xD6E8FEB86659FD93ull; return x ^ x >> 32; }
// invariant under renumbering of rays and bases (colour refinement, sums over neighbours)
static uint64_t invariant(const Structure& s) {
    uint64_t v[MAXV], w[MAXV], t = 0; for (int i = 0; i < s.nv; i++) v[i] = s.deg[i] + 1;
    for (int r = 0; r < 4; r++) {
        for (int i = 0; i < s.nv; i++) w[i] = 0;
        t = 0;
        for (int i = 0; i < s.m; i++) { int a = __builtin_ctz(s.b[i]); mask q = s.b[i] & (s.b[i] - 1); int b = __builtin_ctz(q), c = __builtin_ctz(q & (q - 1));
            uint64_t h = mix(mix(v[a]) + mix(v[b]) + mix(v[c])); w[a] += h; w[b] += h; w[c] += h; t += mix(h + 1); }
        for (int i = 0; i < s.nv; i++) v[i] = v[i] * 3 + mix(w[i]);
    }
    return mix(t + s.nv);
}

// TRUSTED (-chk): invariant of (structure, marked base e).  Only commutative sums over rays and bases.
static uint64_t refine(const Structure& s, mask e) {
    uint64_t v[MAXV], w[MAXV], t = 0;
    for (int i = 0; i < s.nv; i++) v[i] = s.deg[i] + 1 + ((e >> i & 1) ? 100 : 0);
    for (int r = 0; r < 4; r++) {
        for (int i = 0; i < s.nv; i++) w[i] = 0;
        t = 0;
        for (int i = 0; i < s.m; i++) { int a = __builtin_ctz(s.b[i]); mask q = s.b[i] & (s.b[i] - 1); int b = __builtin_ctz(q), c = __builtin_ctz(q & (q - 1));
            uint64_t h = mix(mix(v[a]) + mix(v[b]) + mix(v[c])); w[a] += h; w[b] += h; w[c] += h; t += mix(h + 1); }
        for (int i = 0; i < s.nv; i++) v[i] = v[i] * 3 + mix(w[i]);
    }
    uint64_t z = 0; for (int i = 0; i < s.nv; i++) z += mix(v[i] + 5);
    return mix(t + s.nv) + mix(z);
}
// TRUSTED (-chk): does the map la[i] -> lb[i] (i < nv) carry the bases of x onto the bases of y?
static bool isoCheck(const Structure& x, const int* la, const Structure& y, const int* lb) {
    if (x.nv != y.nv || x.m != y.m) return false;
    int pi[MAXV]; mask seenA = 0, seenB = 0;
    for (int i = 0; i < x.nv; i++) {
        int a = la[i], b = lb[i];
        if (a < 0 || a >= x.nv || b < 0 || b >= x.nv || (seenA >> a & 1) || (seenB >> b & 1)) return false;
        seenA |= 1u << a; seenB |= 1u << b; pi[a] = b;
    }
    mask u[MAXB], w[MAXB];
    for (int i = 0; i < x.m; i++) { mask r = 0; for (mask t = x.b[i]; t; t &= t - 1) r |= 1u << pi[__builtin_ctz(t)]; u[i] = r; w[i] = y.b[i]; }
    std::sort(u, u + x.m); std::sort(w, w + x.m);
    return !memcmp(u, w, x.m * sizeof(mask));
}
// order-dependent digest of a list of structures (for the parts: all parts must print the same digest of the depth-s nodes)
static inline void digest(unsigned long long& d, const Structure& s) { d = mix(d + s.nv); for (int i = 0; i < s.m; i++) d = mix(d + s.b[i]); }

// p with the basis nb, which has k new rays
static void extend(Structure& c, const Structure& p, mask nb, int k) {
    c.nv = p.nv + k; c.m = p.m;
    memcpy(c.b, p.b, p.m * sizeof(mask)); memcpy(c.adj, p.adj, p.nv * sizeof(mask)); memcpy(c.deg, p.deg, p.nv * sizeof(int));
    for (int v = p.nv; v < c.nv; v++) { c.adj[v] = 0; c.deg[v] = 0; }
    c.b[c.m++] = nb;
    for (mask t = nb; t; t &= t - 1) {
        int v = __builtin_ctz(t);
        c.adj[v] |= nb & ~(1u << v); c.deg[v]++;
    }
}

struct Canon { int lab[MAXN], orbits[MAXN]; std::vector<uint64_t> key; };
static void canon(const Structure& c, Canon& o) {
    graph g[MAXN], cg[MAXN]; int ptn[MAXN];
    static DEFAULTOPTIONS_GRAPH(options); statsblk stats;
    int tot = c.nv + c.m;
    assert(tot <= MAXN);
    EMPTYGRAPH(g, 1, tot);
    for (int i = 0; i < c.m; i++)
        for (mask t = c.b[i]; t; t &= t - 1) ADDONEEDGE(g, c.nv + i, __builtin_ctz(t), 1);
    for (int i = 0; i < tot; i++) { o.lab[i] = i; ptn[i] = 1; }
    ptn[c.nv - 1] = 0; ptn[tot - 1] = 0;
    options.getcanon = TRUE; options.defaultptn = FALSE;
    nNauty++; unsigned long long q=__rdtsc();
    densenauty(g, o.lab, ptn, o.orbits, &options, &stats, 1, tot, cg); TM[7][0]+=__rdtsc()-q;
    o.key.assign(cg + c.nv, cg + tot);
    o.key.push_back(c.nv);
}

// a vertex w != v with two or more neighbours in common with v?
static inline bool square(const Structure& c, int v) {
#if defined(__AVX512F__) && defined(__AVX512VPOPCNTDQ__)
    const __m512i a = _mm512_set1_epi32(c.adj[v]), one = _mm512_set1_epi32(1);
    uint32_t m = _mm512_cmpgt_epi32_mask(_mm512_popcnt_epi32(_mm512_and_si512(a, _mm512_loadu_si512(c.adj))), one)
        | (uint32_t)_mm512_cmpgt_epi32_mask(_mm512_popcnt_epi32(_mm512_and_si512(a, _mm512_loadu_si512(c.adj + 16))), one) << 16;
    return m & (c.nv == 32 ? ~0u : (1u << c.nv) - 1) & ~(1u << v);
#else
    for (int w = 0; w < c.nv; w++) if (w != v) { mask x = c.adj[v] & c.adj[w]; if (x & (x - 1)) return true; }
    return false;
#endif
}

static void tryChild(const Structure& p, mask nb, int k, std::vector<Kid>& seen) {
    Structure c;
    extend(c, p, nb, k);
    // squarefree: pairs involving old vertices of the new basis
    for (mask t = nb; t; t &= t - 1) {
        int v = __builtin_ctz(t);
        if (v < p.nv && square(c, v)) return;
    }
    // cheap part of the canonical test: new basis has minimal invariant
    uint32_t inv = basisInv(c, nb);
    uint32_t invs[MAXB]; int same = 0;
    for (int i = 0; i < c.m; i++) { invs[i] = basisInv(c, c.b[i]); if (invs[i] < inv) return; same += invs[i] == inv; }
    certCur = certG[1] && c.m <= splitDepth; certOrd[certCur]++;
    if (genPrune && c.m > splitDepth) {
        Tm t(10); trie.setGraph(c.adj, c.nv); trie.setTri(c.deg, c.nv);
        mask r = nb & (nb - 1); int x = __builtin_ctz(nb), y = __builtin_ctz(r), z = __builtin_ctz(r & (r - 1));
        if (certPrune(x, y) || certPrune(x, z) || certPrune(y, z)) { nPruned++; return; }
#ifdef PLANT20
        if (plant(1)) { const Pattern& q = lib[patIdx[0]]; unsigned char im[32], nn = q.nv; for (int i = 0; i < q.nv; i++) im[i] = i;   // false prune, with a record
            certHead(0); certVar(patIdx[0]); certBytes(&nn, 1); certBytes(im, q.nv); nCertP[0]++; nPruned++; return; }
        if (plant(2)) { nPruned++; return; }                                                                                          // false prune, no record
#endif
    }
    // canonical test: the new basis is in the orbit of the first one with this invariant in nauty's labelling; clear if it is the only one
    static Canon o; o.key.clear();
    if (same > 1 && chkRule) {
        uint64_t f = refine(c, nb); bool tie = false;
        for (int i = 0; i + 1 < c.m; i++) if (invs[i] == inv) { uint64_t g = refine(c, c.b[i]); 
#ifdef PLANT
            if (g <= f) { nF2++; return; }
#endif
            if (g < f) { nF2++; return; } tie |= g == f; }
        nTie += tie;
    } else if (same > 1) {
        canon(c, o); int tot = c.nv + c.m, first = -1;
        for (int i = c.nv; i < tot; i++) if (invs[o.lab[i] - c.nv] == inv) { first = o.lab[i]; break; }
        if (o.orbits[first] != o.orbits[tot - 1]) return;
    }
    Kid x; x.h = invariant(c); x.nb = nb; x.k = k; x.key = o.key;
    for (Kid& y : seen) if (y.h == x.h) {
        if (x.key.empty()) { canon(c, o); x.key = o.key; if (chkRule) x.lab.assign(o.lab, o.lab + c.nv); }
        if (y.key.empty()) { Structure d; extend(d, p, y.nb, y.k); canon(d, o); y.key = o.key; if (chkRule) y.lab.assign(o.lab, o.lab + d.nv); }
        if (x.key == y.key) {
            if (chkRule) { Structure d; extend(d, p, y.nb, y.k); nSib++;
                if (!isoCheck(c, x.lab.data(), d, y.lab.data())) { fprintf(stderr, "ORACLE GAVE A WRONG PERMUTATION\n"); exit(3); }
                certCur = certG[1] && c.m <= splitDepth;
                if (certG[certCur]) { unsigned char pi[32]; for (int i = 0; i < c.nv; i++) pi[x.lab[i]] = y.lab[i];
#ifdef PLANT20
                    if (plant(4)) std::swap(pi[0], pi[c.nv - 1]);                                                                     // wrong permutation
                    if (seen.size() > 1 && plant(5)) { certHead(1); certVar((&y - seen.data() + 1) % seen.size()); certBytes(pi, c.nv); nCertS[certCur]++; return; }   // wrong sibling
#endif
                    certHead(1); certVar(&y - seen.data()); certBytes(pi, c.nv); nCertS[certCur]++; } }
            return;
        }
    }
#ifdef PLANT20
    if (c.m > splitDepth && plant(3)) return;                                  // lost child
    if (c.m > splitDepth && plant(6)) { seen.push_back(std::move(x)); return; }   // lost subtree, the child stays a sibling
#endif
    seen.push_back(std::move(x));
    gen(c);
}

// does the structure contain one of the patterns (all anchors)?
static bool contains(const Structure& s) {
    trie.setGraph(s.adj, s.nv); trie.setTri(s.deg, s.nv);
    for (int i = 0; i < s.m; i++) for (mask t = s.b[i]; t & (t - 1); t &= t - 1) for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1)
        if (certPrune(__builtin_ctz(t), __builtin_ctz(t2))) return true;
    return false;
}

static void gen(const Structure& p) {
    if (p.m == splitDepth) {
        splitDigest = fnv(splitDigest, 0x10000ull | p.nv << 8 | p.m); for (int i = 0; i < p.m; i++) splitDigest = fnv(splitDigest, p.b[i]);   // V8
        if (chkRule) { digest(dgSplit, p); nSplit++; }
        if ((int)(rootCounter++ % partCnt) != partId) return;
        certCur = 0; certOrd[0]++;
        if (genPrune && contains(p)) { nPruned++; return; }
    }
    if (p.nv == N) { if (p.m >= splitDepth || (partId == 0 && !skipSmall)) {
        if (chkRule) { digest(dgLeaf, p); nLeafAll++; }
        if (c2u) { Canon o; canon(p, o); c2keys.insert(o.key); }   // test only (C2U=1): set of leaves up to isomorphism, by nauty
        process(p); } }
    if (exactM >= 0 && (p.m >= exactM || p.nv + 3 * (exactM - p.m) < N)) return;
    std::vector<Kid> seen;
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
    if (mini.four) { fprintf(stderr, "FOUR mode=%d dead=%llu dead0=%llu conflicts=%llu forced=%llu static2=%llu added:", mini.four, nFourDead, mini.nBd, mini.nB, mini.nBp, mini.nS2); for (int i = 0; i < 40; i++) if (mini.hB[i]) fprintf(stderr, " %d:%llu", i, mini.hB[i]); fputc('\n', stderr); }
    fprintf(stderr, "WORK conf=%llu dec=%llu props=%llu patconf=%llu\n", mini.conflicts, mini.decisions, mini.props, mini.nPat);
    if (mini.fw | mini.fb) fprintf(stderr, "FRAME w=%d b=%d prop=%d conflicts=%llu forbidden=%llu forced=%llu Bconflicts=%llu dead0=%llu tests=%llu Btests=%llu\n", mini.fw, mini.fb, mini.fprop, mini.nFW, mini.nFWp, mini.nFWq, mini.nFB, mini.nFW0, mini.nFWt, mini.nFBt);
    fflush(stdout); _exit(124);
}

int main(int argc, char** argv) {
    signal(SIGTERM, onTerm);
    if (argc < 2) { fprintf(stderr, "usage: ks n [-p id/P] [-s depth] [-l lib] [-e] [-a] [-S]\n"); return 1; }
    N = (int)numOf(argv[1], "n");
    if (N < 3 || N > MAXV) die("n = %d: only 3 to %d rays", N, MAXV);
    bool pGiven = false;
    for (int i = 2; i < argc; i++) {
        std::string a = argv[i];
        if (a == "-p") { const char* q = arg(argc, argv, i); char c = 0; pGiven = true;
            if (sscanf(q, "%9d/%9d%c", &partId, &partCnt, &c) != 2 || strspn(q, "0123456789/") != strlen(q) || partCnt < 1 || partId < 0 || partId >= partCnt)
                die("-p %s: must be ID/P with 0 <= ID < P", q); }
        else if (a == "-env") envOK = true;
        else if (a == "-s") { splitDepth = (int)num(argc, argv, i); if (splitDepth < 0 || splitDepth >= MAXB) die("-s %d: only 0 to %d", splitDepth, MAXB - 1); }
        else if (a == "-l") loadLib(arg(argc, argv, i));
        else if (a == "-e") enumOnly = true;
        else if (a == "-a") allModels = true;
        else if (a == "-S") symBreak = false;
        else if (a == "-v") verbose = true;
        else if (a == "-m") exactM = (int)num(argc, argv, i);
        else if (a == "-E") minX = (int)num(argc, argv, i);
        else if (a == "-K") bndK = (int)num(argc, argv, i);
        else if (a == "-T") useTab = 1;
        else if (a == "-n") skipSmall = 1;
        else if (a == "-M") miniLimit = num(argc, argv, i);
        else if (a == "-B") bareCheck = true;
        else if (a == "-A") countAll = true;
        else if (a == "-rf") mini.redFirst = (int)num(argc, argv, i);
        else if (a == "-ri") mini.redInc = (int)num(argc, argv, i);
        else if (a == "-rl") mini.keepLbd = (int)num(argc, argv, i);
        else if (a == "-rm") mini.keepMax = (int)num(argc, argv, i);
        else if (a == "-ia") mini.initAct = atof(arg(argc, argv, i));
        else if (a == "-is") mini.initSz = 1;
        else if (a == "-lo") lexOrder = (int)num(argc, argv, i);
        else if (a == "-lt") lexTrunc = (int)num(argc, argv, i);
        else if (a == "-sp") mini.saveP = 1;
        else if (a == "-w") posBits = false;
        else if (a == "-Q") partK = (int)num(argc, argv, i);
        else if (a == "-QT") { tuned = true; PLAN_TUNED = true; if (!partK) partK = 20; }   // the tuned list of library graphs on partial graphs, with the orders of plan2.h
        else if (a == "-G") genPrune = true;
        else if (a == "-chk") chkRule = true;
        else if (a == "-cert" && i + 1 < argc) { certF = certG[0] = fopen(arg(argc, argv, i), "wb"); if (!certF) { perror("-cert"); return 1; } }
        else if (a == "-certpre" && i + 1 < argc) { certG[1] = fopen(arg(argc, argv, i), "wb"); if (!certG[1]) { perror("-certpre"); return 1; } }
        else if (a == "-R") mini.restartInt = num(argc, argv, i);
        else if (a == "-D") mini.decay = atof(arg(argc, argv, i));
        else if (a == "-d") dumpStruct = 1;
        else if (a == "-ring") { int z = sscanf(arg(argc, argv, i), "%llu,%d,%llu", &mini.ringEvery, &mini.ringMin, &mini.ringAgain); if (z < 1) return 1; if (z < 3) mini.ringAgain = mini.ringEvery; }
        else if (a == "-reqf") { int z = sscanf(arg(argc, argv, i), "%d,%d,%ld,%d,%d,%d", &mini.ring.fast, &mini.reqPath, &mini.ring.LIMIT, &mini.ring.wbias, &mini.ring.wmax, &mini.ring.pmax); if (z < 1) return 1; }   // V5: fast search, path mode 0/1/2, node limit
        else if (a == "-req") { if (sscanf(arg(argc, argv, i), "%llu,%d,%d", &mini.reqEvery, &mini.reqMin, &mini.reqMax) < 3) return 1; }
        else if (a == "-pick") { mini.pickK = (int)num(argc, argv, i); if (mini.pickK < 0 || mini.pickK > 3) return 1; }
        else if (a == "-V") { if ((int)num(argc, argv, i)) mini.fw = 2; }                 // V4: rule V (full graphs)
        else if (a == "-W") { int m = (int)num(argc, argv, i); if (m != 0 && m != 2 && m != 4) return 1; if (mini.fw != 2) mini.fw = m; }   // rule W: 4 subgraphs, 2 = rule V
        else if (a == "-RB") mini.fb = (int)num(argc, argv, i) != 0;                      // rule B (full graphs)
        else if (a == "-fp") mini.fprop = (int)num(argc, argv, i);
        else if (a == "-mc") { if (sscanf(arg(argc, argv, i), "%d,%d", &locMax, &locBases) < 2) return 1; }
        else if (a == "-dump") mini.dumpEvery = num(argc, argv, i);
        else if (a == "-4") { mini.four = (int)num(argc, argv, i); if (mini.four < 0 || mini.four > 6) return 1; }
        else if (a == "-c") { fprintf(stderr, "-c is not supported here (use -M, or a time limit)\n"); return 1; }
        else if (a == "-f") structFile = arg(argc, argv, i);
        else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 1; }
    }
    if (structFile && pGiven) die("-p has no meaning with -f");
    for (const char* e : {"LAW", "SPL", "PL", "ALLP", "PH", "TD", "TDK", "PP", "V5STAT", "C2U", "PLANT"}) if (getenv(e)) {     // V8: these change the search path or the output
        if (!envOK) die("environment variable %s is set (it changes the run); unset it or give -env", e);
        fprintf(stderr, "ENV %s=%s\n", e, getenv(e));
    }
    unsigned long long w0=__rdtsc(); timespec c0,c1; clock_gettime(CLOCK_MONOTONIC,&c0);
#ifdef PLANT20
    if (getenv("PLANT")) sscanf(getenv("PLANT"), "%d,%llu", &plantKind, &plantAt);
#endif
    if ((certF || certG[1]) && !chkRule) { fprintf(stderr, "-cert needs -chk\n"); return 1; }
    if (certG[1] && !certF) { fprintf(stderr, "-certpre needs -cert\n"); return 1; }
    if (genPrune && !partK) { fprintf(stderr, "-G needs -Q\n"); return 1; }
    if (partK) {
        trieX.extraOnly = true;
        std::vector<int> top;
        if (getenv("PL")) { char* q = getenv("PL"); while (*q) { top.push_back(strtol(q, &q, 10)); if (*q) q++; } }
        else if (tuned) top = {0,18,33,3,1107,91,19,17,1480,1994,1806,86,851,4,21,47,52,2026,592,888,528,1008,554,362,20,5,23,14,56,154,850,324,389,59,964,87,51,45,90,461,598,431,49,16,2468,428,67,963,43,321,970,63,749,1,611,41,120,76,352,746};   // indices in final.txt, chosen by hit counts (wave2/V7)
        else { top = {0,18,17,3,33,1,4,19,47,91,86,21,5,20,45,52,14,59,67,63,23,53,16}; if (partK < 23) top.resize(partK); }
        for (int k = 0; !tuned && k < partK - 23; k++) if (std::find(top.begin(), top.end(), k) == top.end()) top.push_back(k);
        for (size_t k = 0; k < top.size(); k++) {
            if (top[k] < 0 || top[k] >= (int)lib.size()) { fprintf(stderr, "-Q: pattern %d is not in the library\n", top[k]); return 1; }
            const Pattern& p = lib[top[k]]; std::vector<uint32_t> a(p.nv, 0);
            for (auto& e : p.edges) { a[e.first] |= 1u << e.second; a[e.second] |= 1u << e.first; }
            if (getenv("PP")) { FILE* pf = fopen(getenv("PP"), "a"); if (pf) { fprintf(pf, "%d", p.nv); for (uint32_t x : a) fprintf(pf, " %u", x); fputc('\n', pf); fclose(pf); } }   // adjacency as plan.cpp reads it
            trie.addPattern(a); trieX.addPattern(a); patIdx.push_back(top[k]);
        }
        trie.finish(); trieX.finish(); fprintf(stderr, "trieX: %zu programs, %zu nodes\n", trieX.pe.size(), trieX.fl.size()); fprintf(stderr, "trie: %zu programs, %zu nodes, min degree %d\n", trie.pe.size(), trie.fl.size(), trie.dmin);
    }
    Structure s;
    c2u = getenv("C2U") != nullptr;
    if (structFile) processFile(structFile); else gen(s);
    { unsigned long long w=__rdtsc()-w0; clock_gettime(CLOCK_MONOTONIC,&c1); double sec=c1.tv_sec-c0.tv_sec+1e-9*(c1.tv_nsec-c0.tv_nsec); double f=sec/w;
      const char* nm[11]={"process","colour","cnf","symbr","mini","fallback","match","nauty","-","bare","gprune"};
      fprintf(stderr,"PROF wall=%.2f",sec); double pr=0;
      for(int k=0;k<11;k++){double x=0; for(int t=0;t<32;t++)x+=TM[k][t]*f; if(!k)pr=x; fprintf(stderr," %s=%.2f",nm[k],x);} fprintf(stderr," tpat=%.2f",mini.tPat*f); fprintf(stderr," gen=%.2f conf=%llu fall=%llu baredead=%llu pruned=%llu patconf=%llu steps=%llu\n",sec-pr,nConf,nFall,nBareDead,nPruned,mini.nPat,trieX.steps);
      for(int t=0;t<32;t++) if(NS[t]) fprintf(stderr,"T%d n=%llu calls=%llu time=%.2f\n",t,NS[t],NC[t],TM[0][t]*f); }
    if (mini.four) { fprintf(stderr, "FOUR mode=%d dead=%llu dead0=%llu conflicts=%llu forced=%llu static2=%llu added:", mini.four, nFourDead, mini.nBd, mini.nB, mini.nBp, mini.nS2); for (int i = 0; i < 40; i++) if (mini.hB[i]) fprintf(stderr, " %d:%llu", i, mini.hB[i]); fputc('\n', stderr); }
    fprintf(stderr, "WORK conf=%llu dec=%llu props=%llu\n", nConf, nDec, nProp);
    if (mini.fw | mini.fb) fprintf(stderr, "FRAME w=%d b=%d prop=%d conflicts=%llu forbidden=%llu forced=%llu Bconflicts=%llu dead0=%llu tests=%llu Btests=%llu\n", mini.fw, mini.fb, mini.fprop, mini.nFW, mini.nFWp, mini.nFWq, mini.nFB, mini.nFW0, mini.nFWt, mini.nFBt);
    if (mini.pickK || locMax) fprintf(stderr, "PICK %d used=%llu  LOC %d,%d sets=%llu\n", mini.pickK, mini.nPickPos, locMax, locBases, nLoc);
    if (mini.reqEvery) { unsigned long long h = 0; for (auto x : mini.reqHit) h += x;
        fprintf(stderr, "REQ calls=%llu refuted=%llu Gcycles=%.1f clause=%.1f at:", mini.nReq, h, mini.tReq * 1e-9, h ? double(mini.reqLen) / h : 0.);
        for (int i = 0; i < 40; i++) if (mini.reqHit[i]) fprintf(stderr, " %d:%llu", i, mini.reqHit[i]); fputc('\n', stderr); }
    if (mini.ring.fast) for (int p = 0; p < 2; p++) fprintf(stderr, "REQF %s: limit %llu/%llu dead %llu/%llu alive %llu/%llu (anchors/nodes)\n", p ? "shrink" : "find", mini.ring.st[p][0][0], mini.ring.st[p][0][1], mini.ring.st[p][1][0], mini.ring.st[p][1][1], mini.ring.st[p][2][0], mini.ring.st[p][2][1]);
    if (mini.ring.fast == 2) fprintf(stderr, "REQF check against the old search: same=%llu DIFFERENT=%llu undecided=%llu\n", mini.ring.chkSame, mini.ring.chkDiff, mini.ring.chkUnd);
    if (mini.ring.fast) fprintf(stderr, "REQF anchors=%llu nodes=%llu limit=%llu path=%llu\n", mini.ring.nW, mini.ring.nWnodes, mini.ring.nWlim, mini.ring.nQ2);
    if (mini.ringEvery) { unsigned long long h = 0; for (auto x : mini.ringHit) h += x; timespec c2; clock_gettime(CLOCK_MONOTONIC, &c2);
        double f = (c2.tv_sec - c0.tv_sec + 1e-9 * (c2.tv_nsec - c0.tv_nsec)) / (__rdtsc() - w0);
        fprintf(stderr, "ANCHORS shared=%llu searched=%llu\n", mini.ring.nShared, mini.ring.nFull); fprintf(stderr, "RING calls=%llu refuted=%llu time=%.2f pairs=%.1f clause=%.1f at:", mini.nRing, h, mini.tRing * f, h ? double(mini.ringIn) / h : 0., h ? double(mini.ringLen) / h : 0.);
        for (int i = 0; i < 40; i++) if (mini.ringHit[i]) fprintf(stderr, " %d:%llu", i, mini.ringHit[i]); fputc('\n', stderr); }
    if (getenv("PH")) for (size_t k = 0; k < patIdx.size(); k++) fprintf(stderr, "PH %d %d %zu %ld\n", patIdx[k], lib[patIdx[k]].nv, lib[patIdx[k]].edges.size(), trieX.hits[k]);
    if (chkRule) { fprintf(stderr, "CHK s=%d splitnodes=%llu splitdigest=%016llx leaves=%llu leafdigest=%016llx f2=%llu sib=%llu ties=%llu", splitDepth, nSplit, dgSplit, nLeafAll, dgLeaf, nF2, nSib, nTie);
        fputc('\n', stderr); }
    for (certCur = 0; certCur < 2; certCur++) if (certG[certCur]) { FILE* f = certG[certCur]; certOrd[certCur]++; certHead(2); certVar(nCertP[certCur]); certVar(nCertS[certCur]); long sz = ftell(f);
        if (fflush(f) || ferror(f) || fclose(f)) certFail();
        fprintf(stderr, "CERT%s tests=%llu pruned=%llu sib=%llu bytes=%ld\n", certCur ? "PRE" : "", certOrd[certCur] - 1, nCertP[certCur], nCertS[certCur], sz); }
    if (c2u) { unsigned long long z = 0; for (auto& k : c2keys) { unsigned long long d = 0; for (uint64_t x : k) d = mix(d + x); z += d; }
        fprintf(stderr, "KEYS distinct=%zu keysum=%016llx\n", c2keys.size(), z); }
    if (ferror(stdout) || fflush(stdout)) { fprintf(stderr, "ERROR: cannot write to stdout\n"); return 2; }
    if (!lib.empty()) fprintf(stderr, "LIB graphs=%zu digest=%016llx\n", lib.size(), libDigest);
    if (structFile) fprintf(stderr, "FILE structures=%llu digest=%016llx\n", nFileLines, fileDigest);
    else fprintf(stderr, "SPLIT depth=%d roots=%llu digest=%016llx\n", splitDepth, rootCounter, splitDigest);
    fprintf(stderr, "n=%d part=%d/%d structures=%llu precheck=%llu solved=%llu satcalls=%llu "
            "models=%llu obsclauses=%llu libdead=%llu candidates=%llu hard=%llu nauty=%llu carddead=%llu\n",
            N, partId, partCnt, nStruct, nPre, nSolved, nSatCalls, nModels, nObsClauses,
            nLibDead, nCand, nHard, nNauty, nCardDead);
    if (ferror(stderr) || fflush(stderr)) return 2;
    return 0;
}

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
#include <ctime>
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
static bool verbose = false, printModels = false;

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
static std::vector<Pattern> lib, plib, rlib;
static bool loadToP = false;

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
        (loadToP ? plib : lib).push_back(p);
        if (loadToP) {
            for (int x = 0; x < nv; x++) for (int y = 0; y < nv; y++) if (x != y && (a[x] >> y & 1) && !(a[x] & a[y])) {
                std::vector<int> ord{x, y}; mask dn = 1u << x | 1u << y;
                while ((int)ord.size() < nv) {
                    int best = -1, bb = -1, bd = -1;
                    for (int v = 0; v < nv; v++) if (!(dn >> v & 1)) {
                        int bk = __builtin_popcount(a[v] & dn), d = __builtin_popcount(a[v]);
                        if (bk > bb || (bk == bb && d > bd)) { best = v; bb = bk; bd = d; }
                    }
                    ord.push_back(best); dn |= 1u << best;
                }
                std::vector<int> ps(nv);
                for (int i = 0; i < nv; i++) ps[ord[i]] = i;
                Pattern q; q.nv = nv; q.pdeg.resize(nv); q.back.resize(nv);
                for (int i = 0; i < nv; i++) {
                    int v = ord[i];
                    q.pdeg[i] = __builtin_popcount(a[v]);
                    for (int w = 0; w < nv; w++) if ((a[v] >> w & 1) && ps[w] < i) { q.back[i].push_back(ps[w]); q.edges.push_back({ps[w], i}); }
                }
                rlib.push_back(q);
            }
        }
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
    int find(const mask* a, int nn, int ne, bool partial = false) {
        adj = a; n = nn;
        for (int v = 0; v < n; v++) gdeg[v] = __builtin_popcount(a[v]);
        static std::vector<int> mtf0, mtf1;  // move-to-front order
        std::vector<int>& mtf = partial ? mtf1 : mtf0;
        std::vector<Pattern>& lib = partial ? plib : ::lib;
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

// ---- sign test on partial assignments (ExternalPropagator) ----
#include "signenc.hpp"
#include <chrono>
#include <memory>
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static int pMode = 0;        // 0 off, 1 measure only (no clauses), 2 clauses from partial + final check, 3 final check only
static int pPeriod = 1, pMinTrue = 1, pCap = 300; static bool pMinim = false, pImages = false;
static bool pPer = false, pNoColour = false; static const char* pTarget = nullptr; static bool tgt[MAXV][MAXV]; static unsigned long long pBack = 0;
static unsigned long long pCalls = 0, pChk = 0, pChkUnsat = 0, pCacheSat = 0, pCacheUnsat = 0, pFinal = 0, pFinalUnsat = 0,
    pRounds = 0, pInst = 0, pSolves = 0, pClausesOut = 0, pLitsOut = 0;
static double tSign = 0, tSolveTot = 0;
static unsigned long long hTrueUnsat[400], hTrueSat[400], hCore[400], hFinalTrue[400];
struct SPath { int a, b, p; };
static void pathsOf(const mask* a, int n, std::vector<SPath>& out) {
    out.clear();
    for (int p = 0; p < n; p++)
        for (mask t = a[p]; t; t &= t - 1) for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1)
            out.push_back({__builtin_ctz(t), __builtin_ctz(t2), p});
}
static int addViolated(SignEnc& S, const std::vector<SPath>& ps, int cap) {
    S.readS();
    std::vector<int> kval(ps.size());
    for (size_t i = 0; i < ps.size(); i++) kval[i] = S.kval(ps[i].a, ps[i].b, ps[i].p);
    std::vector<std::pair<int,int>> viol;
    for (size_t i = 0; i < ps.size() && (!cap || (int)viol.size() < cap); i++)
        for (size_t j = i + 1; j < ps.size(); j++) {
            const SPath &x = ps[i], &y = ps[j];
            int sv = S.sval[x.p][y.p];
            int t1 = sv ? sv * kval[i] * kval[j] : 0;
            int t2 = -S.sval[x.a][y.a] * S.sval[x.b][y.b], t3 = S.sval[x.a][y.b] * S.sval[x.b][y.a];
            bool pos = t1 > 0 || t2 > 0 || t3 > 0, neg = t1 < 0 || t2 < 0 || t3 < 0;
            if (pos != neg) { viol.push_back({i, j}); if (cap && (int)viol.size() >= cap) break; }
        }
    for (auto& v : viol) S.addL(ps[v.first].a, ps[v.first].b, ps[v.first].p, ps[v.second].a, ps[v.second].b, ps[v.second].p);
    return viol.size();
}
struct SignProp : CaDiCaL::ExternalPropagator {
    int n, nvars; const mask* adj; const std::vector<std::pair<int,int>>* vp;
    CaDiCaL::Solver ss; SignEnc S;
    std::vector<int> trail; std::vector<size_t> lim;
    std::vector<std::vector<int>> pending; std::vector<int> cur; size_t curPos = 0;
    typedef std::array<uint64_t, 8> Bits;
    std::vector<Bits> satSets, unsatCores; size_t satPos = 0;
    unsigned long long calls = 0; size_t checkedUpTo = 0;
    const std::vector<std::array<int8_t, MAXV>>* gensP = nullptr; int (*varP)[MAXV] = nullptr; int (*varP2)[MAXV] = nullptr;
    SignProp(int n_, int nv, const mask* a, const std::vector<std::pair<int,int>>* vp_) : n(n_), nvars(nv), adj(a), vp(vp_) {
        if (pMode >= 5) return;
        ss.set("quiet", 1);
        S.init(&ss, n, nvars, false);
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (u != v) S.eg[u][v] = (adj[u] >> v & 1) ? SignEnc::T : SignEnc::F;
        for (int i = 1; i <= nvars; i++) { int u = (*vp)[i].first, v = (*vp)[i].second; S.eg[u][v] = S.eg[v][u] = i; }
        S.allocS();
        int ord[MAXV]; for (int i = 0; i < n; i++) ord[i] = i;
        S.gaugeLex(ord);
        std::vector<SPath> ps; pathsOf(adj, n, ps);
        if (!ps.empty()) { int l = S.k(ps[0].a, ps[0].b, ps[0].p); S.add(&l, 1); }
    }
    // sign test of G_B + on; true = refuted, core = failed edges
    bool test(const std::vector<char>& on, std::vector<int>* core) {
        mask gm[MAXV]; memcpy(gm, adj, sizeof(mask) * n);
        for (int i = 1; i <= nvars; i++) if (on[i]) { gm[(*vp)[i].first] |= 1u << (*vp)[i].second; gm[(*vp)[i].second] |= 1u << (*vp)[i].first; }
        std::vector<SPath> ps; pathsOf(gm, n, ps);
        for (;;) {
            for (int i = 1; i <= nvars; i++) ss.assume(on[i] ? i : -i);
            pSolves++;
            int r = ss.solve();
            if (r == 20) { if (core) { core->clear(); for (int i = 1; i <= nvars; i++) if (on[i] && ss.failed(i)) core->push_back(i); } return true; }
            pRounds++;
            int a = addViolated(S, ps, pCap); pInst += a;
            if (!a) return false;
        }
    }
    void minimise(std::vector<int>& core) {
        std::vector<char> on(nvars + 1, 0);
        for (int i : core) on[i] = 1;
        std::vector<int> c2;
        for (size_t k = 0; k < core.size(); k++) {
            int e = core[k]; if (!on[e]) continue;
            on[e] = 0;
            if (test(on, &c2)) { std::fill(on.begin(), on.end(), 0); for (int i : c2) on[i] = 1; }
            else on[e] = 1;
        }
        core.clear(); for (int i = 1; i <= nvars; i++) if (on[i]) core.push_back(i);
    }
    static Bits bitsOf(const std::vector<int>& v) { Bits b{}; for (int i : v) b[i >> 6] |= 1ull << (i & 63); return b; }
    static bool subset(const Bits& a, const Bits& b) { for (int i = 0; i < 8; i++) if (a[i] & ~b[i]) return false; return true; }
    void emit(std::vector<int> core) {
        if (pMinim) minimise(core);
        hCore[std::min<size_t>(core.size(), 399)]++;
        unsatCores.push_back(bitsOf(core));
        if (pMode == 1) return;
        std::vector<int> cl; for (int i : core) cl.push_back(-i);
        pending.push_back(cl); pClausesOut++; pLitsOut += cl.size();
        if (pImages && gensP) {
            // images under the generators (closure up to a small bound)
            std::set<std::vector<int>> seen; std::vector<int> c0 = core; std::sort(c0.begin(), c0.end()); seen.insert(c0);
            std::vector<std::vector<int>> q{c0};
            while (!q.empty() && seen.size() < 200) {
                std::vector<int> c = q.back(); q.pop_back();
                for (auto& g : *gensP) {
                    std::vector<int> d;
                    for (int i : c) d.push_back(varP[g[(*vp)[i].first]][g[(*vp)[i].second]]);
                    std::sort(d.begin(), d.end());
                    if (seen.insert(d).second) {
                        q.push_back(d);
                        std::vector<int> cl2; for (int i : d) cl2.push_back(-i);
                        pending.push_back(cl2); pClausesOut++; pLitsOut += cl2.size();
                    }
                }
            }
        }
    }
    void notify_assignment(const std::vector<int>& lits) override { for (int l : lits) if (l > 0 && l <= nvars) trail.push_back(l); }
    void notify_new_decision_level() override { lim.push_back(trail.size()); }
    void notify_backtrack(size_t lvl) override { pBack++; if (lvl < lim.size()) { trail.resize(lim[lvl]); lim.resize(lvl); } if (checkedUpTo > trail.size()) checkedUpTo = trail.size(); }
    bool cb_check_found_model(const std::vector<int>& model) override {
        if (pMode == 6 || pMode == 7) {
            mask gm[MAXV]; memcpy(gm, adj, sizeof(mask) * n); int ne = 0;
            for (int l : model) if (l > 0 && l <= nvars) { int u = (*vp)[l].first, v = (*vp)[l].second; gm[u] |= 1u << v; gm[v] |= 1u << u; }
            for (int u = 0; u < n; u++) ne += __builtin_popcount(gm[u]);
            ne /= 2;
            pFinal++;
            int idx = matcher.find(gm, n, ne, true);
            if (idx < 0) return true;
            pFinalUnsat++;
            std::vector<int> cl;
            for (auto& e : plib[idx].edges) { int u = matcher.img[e.first], v = matcher.img[e.second]; if (varP2[u][v]) cl.push_back(-varP2[u][v]); }
            pending.push_back(cl); pClausesOut++; pLitsOut += cl.size();
            return false;
        }
        if (pMode < 2 || pMode >= 5) return true;
        double t0 = now();
        std::vector<char> on(nvars + 1, 0); int k = 0;
        for (int l : model) if (l > 0 && l <= nvars) { on[l] = 1; k++; }
        pFinal++; hFinalTrue[std::min(k, 399)]++;
        std::vector<int> core;
        bool r = test(on, &core);
        if (r) { pFinalUnsat++; emit(core); }
        tSign += now() - t0;
        return !r;
    }
    bool cb_has_external_clause(bool& forgettable) override {
        forgettable = false;
        if (!pending.empty()) { cur = pending.back(); pending.pop_back(); curPos = 0; return true; }
        pCalls++;
        if (pMode == 7) {
            if (trail.size() <= checkedUpTo) return false;
            double t0 = now();
            mask gm[MAXV]; memcpy(gm, adj, sizeof(mask) * n);
            for (int l : trail) { int u = (*vp)[l].first, v = (*vp)[l].second; gm[u] |= 1u << v; gm[v] |= 1u << u; }
            matcher.adj = gm; matcher.n = n;
            for (int v = 0; v < n; v++) matcher.gdeg[v] = __builtin_popcount(gm[v]);
            pChk++;
            bool found = false;
            for (size_t t = checkedUpTo; t < trail.size() && !found; t++) {
                int u = (*vp)[trail[t]].first, v = (*vp)[trail[t]].second;
                for (const Pattern& q : rlib) {
                    if (matcher.gdeg[u] < q.pdeg[0] || matcher.gdeg[v] < q.pdeg[1]) continue;
                    matcher.p = &q; matcher.img[0] = u; matcher.img[1] = v;
                    if (matcher.rec(2, 1u << u | 1u << v)) {
                        std::vector<int> cl;
                        for (auto& e : q.edges) { int a = matcher.img[e.first], b = matcher.img[e.second]; if (varP2[a][b]) cl.push_back(-varP2[a][b]); }
                        pChkUnsat++; hCore[std::min<size_t>(cl.size(), 399)]++;
                        pending.push_back(cl); pClausesOut++; pLitsOut += cl.size();
                        found = true; break;
                    }
                }
            }
            if (!found) checkedUpTo = trail.size();
            tSign += now() - t0;
            if (!pending.empty()) { cur = pending.back(); pending.pop_back(); curPos = 0; return true; }
            return false;
        }
        if (pMode == 6) {
            if ((int)trail.size() < pMinTrue || ++calls % pPeriod) return false;
            double t0 = now();
            Bits b = bitsOf(trail);
            for (auto& s : satSets) if (subset(b, s)) { pCacheSat++; tSign += now() - t0; return false; }
            mask gm[MAXV]; memcpy(gm, adj, sizeof(mask) * n); int ne = 0;
            for (int u = 0; u < n; u++) ne += __builtin_popcount(adj[u]);
            ne /= 2;
            for (int l : trail) { int u = (*vp)[l].first, v = (*vp)[l].second; if (!(gm[u] >> v & 1)) { gm[u] |= 1u << v; gm[v] |= 1u << u; ne++; } }
            pChk++;
            int idx = matcher.find(gm, n, ne, true);
            if (idx >= 0) {
                pChkUnsat++; hTrueUnsat[std::min<size_t>(trail.size(), 399)]++;
                const Pattern& p = plib[idx];
                std::vector<int> cl;
                for (auto& e : p.edges) { int u = matcher.img[e.first], v = matcher.img[e.second]; if (varP2[u][v]) cl.push_back(-varP2[u][v]); }
                hCore[std::min<size_t>(cl.size(), 399)]++;
                pending.push_back(cl); pClausesOut++; pLitsOut += cl.size();
            } else { hTrueSat[std::min<size_t>(trail.size(), 399)]++; if (satSets.size() < 64) satSets.push_back(b); else { satSets[satPos] = b; satPos = (satPos + 1) % 64; } }
            tSign += now() - t0;
            if (!pending.empty()) { cur = pending.back(); pending.pop_back(); curPos = 0; return true; }
            return false;
        }
        if (pMode == 0 || pMode >= 3) return false;
        if ((int)trail.size() < pMinTrue) return false;
        if (++calls % pPeriod) return false;
        double t0 = now();
        Bits b = bitsOf(trail);
        for (auto& s : satSets) if (subset(b, s)) { pCacheSat++; tSign += now() - t0; return false; }
        if (pMode == 1) for (auto& c : unsatCores) if (subset(c, b)) { pCacheUnsat++; tSign += now() - t0; return false; }
        std::vector<char> on(nvars + 1, 0); int k = 0;
        for (int l : trail) if (!on[l]) { on[l] = 1; k++; }
        std::vector<int> core;
        pChk++;
        bool r = test(on, &core);
        if (r) { pChkUnsat++; hTrueUnsat[std::min(k, 399)]++; emit(core); }
        else { hTrueSat[std::min(k, 399)]++; if (satSets.size() < 64) satSets.push_back(b); else { satSets[satPos] = b; satPos = (satPos + 1) % 64; } }
        tSign += now() - t0;
        if (!pending.empty()) { cur = pending.back(); pending.pop_back(); curPos = 0; return true; }
        return false;
    }
    int cb_add_external_clause_lit() override { return curPos < cur.size() ? cur[curPos++] : 0; }
};

static void process(const Structure& s) {
    nStruct++;
    if (enumOnly) return;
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
    if (pNoColour) { clauses.clear(); dead = false; }
    // Minimum degree three
    for (int v = 0; v < n && !dead; v++) if (s.deg[v] == 1) {
        std::vector<int> c;
        for (int w = 0; w < n; w++) if (var[v][w]) c.push_back(var[v][w]);
        if (c.empty()) dead = true;
        clauses.push_back(c);
    }
    if (dead) { nPre++; return; }

    std::unique_ptr<SignProp> prop;
    CaDiCaL::Solver sol;
    sol.set("quiet", 1);
    if (pMode) { prop.reset(new SignProp(n, nvars, adj, &vp)); sol.connect_external_propagator(prop.get()); for (int i = 1; i <= nvars; i++) sol.add_observed_var(i); }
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
    if (prop) prop->varP2 = var;
    if (prop && symBreak) { prop->gensP = &gens; prop->varP = var; }
    if (pTarget) for (int i = 1; i <= nvars; i++) if (!tgt[vp[i].first][vp[i].second]) sol.clause(-i);
    nSolved++;
    unsigned long long c0 = pCalls, b0 = pBack, k0 = pChk, u0 = pChkUnsat; double s0 = tSolveTot, g0 = tSign;
    if (verbose) printStructure("STRUCT", s);
    mask ga[MAXV];
    for (;;) {
        nSatCalls++;
        if (conflictLimit) sol.limit("conflicts", conflictLimit);
        double ts0 = now();
        int r = sol.solve();
        tSolveTot += now() - ts0;
        if (r == 0) { nHard++; printStructure("HARD", s); break; }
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
        if (allModels) {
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
            if (printModels) { printf("MODEL %d %d %zu %zu ", s.m, p.nv, p.edges.size(), cl.size()); printG6(ga, n); }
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
    if (prop) sol.disconnect_external_propagator();
    if (pPer) fprintf(stderr, "PS %llu m=%d calls=%llu back=%llu checks=%llu unsat=%llu tsolve=%.4f tsign=%.4f\n", nSolved, s.m, pCalls - c0, pBack - b0, pChk - k0, pChkUnsat - u0, tSolveTot - s0, tSign - g0);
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
        else if (a == "-m") printModels = true;
        else if (a == "-P") pMode = atoi(argv[++i]);
        else if (a == "-Pp") pPeriod = atoi(argv[++i]);
        else if (a == "-Pk") pMinTrue = atoi(argv[++i]);
        else if (a == "-Pm") pMinim = true;
        else if (a == "-Pv") pPer = true;
        else if (a == "-Pn") pNoColour = true;
        else if (a == "-Pl") { loadToP = true; loadLib(argv[++i]); loadToP = false; }
        else if (a == "-Pg") { pTarget = argv[++i]; FILE* f = fopen(pTarget, "r"); int nv, ne, u, v; if (!f || fscanf(f, "%d %d", &nv, &ne) != 2) return 1;
            for (int k = 0; k < ne; k++) { if (fscanf(f, "%d-%d", &u, &v) != 2) return 1; tgt[u][v] = tgt[v][u] = true; } fclose(f); }
        else if (a == "-Pi") pImages = true;
        else if (a == "-Pc") pCap = atoi(argv[++i]);
        else if (a == "-c") conflictLimit = atol(argv[++i]);
        else if (a == "-f") structFile = argv[++i];
        else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 1; }
    }
    Structure s;
    if (structFile) processFile(structFile); else gen(s);
    fprintf(stderr, "n=%d part=%d/%d structures=%llu precheck=%llu solved=%llu satcalls=%llu "
            "models=%llu obsclauses=%llu libdead=%llu candidates=%llu hard=%llu nauty=%llu\n",
            N, partId, partCnt, nStruct, nPre, nSolved, nSatCalls, nModels, nObsClauses,
            nLibDead, nCand, nHard, nNauty);
    fprintf(stderr, "cpu=%.2f tSolve=%.2f tSign=%.2f\n", (double)clock() / CLOCKS_PER_SEC, tSolveTot, tSign);
    if (pMode) {
        fprintf(stderr, "prop: mode=%d back=%llu calls=%llu checks=%llu unsat=%llu cacheSat=%llu cacheUnsat=%llu final=%llu finalUnsat=%llu rounds=%llu inst=%llu solves=%llu clauses=%llu lits=%llu\n",
                pMode, pBack, pCalls, pChk, pChkUnsat, pCacheSat, pCacheUnsat, pFinal, pFinalUnsat, pRounds, pInst, pSolves, pClausesOut, pLitsOut);
        for (int i = 0; i < 400; i++) if (hTrueUnsat[i] || hTrueSat[i] || hCore[i] || hFinalTrue[i])
            fprintf(stderr, "hist k=%d partialUnsat=%llu partialSat=%llu core=%llu finalModels=%llu\n", i, hTrueUnsat[i], hTrueSat[i], hCore[i], hFinalTrue[i]);
    }
    return 0;
}

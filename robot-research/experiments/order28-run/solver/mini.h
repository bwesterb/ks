// Small CDCL solver for "extra edges of a basis structure".
// Edge variables 1..ne are pairs of vertices; triangles and 4-cycles are
// propagated natively on adjacency masks (no clauses, lazy reasons).
// Other variables (aux) are plain.  Literals: 2v = v true, 2v+1 = v false.
#include <cstdint>
#include <vector>
#include <string>
#include <cstring>
#include <cmath>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include "trie.h"
#include "ring2.h"
#include "vec.h"
#define BITS(b, m) for (uint32_t b##_ = (m), b; b##_ && ((b = __builtin_ctz(b##_)), true); b##_ &= b##_ - 1)
struct Mini {
    Trie* tr = nullptr; int pq; unsigned long long nPat = 0, tPat = 0, tTot = 0; std::vector<int> pc;
    std::vector<int> blk;   // library clauses found on partial assignments (external, 0-terminated)

    static const int MV = 16000;
    static constexpr int NOREASON = -1;
    int n, ne, nv;                 // vertices, edge variables, variables
    const int (*var)[32];
    int8_t eu[MV], ev[MV];
    uint32_t G[32], av[32], base[32];
    int8_t val[2 * MV + 8];            // 1 true, -1 false, 0 undefined
    int level[MV], reason[MV];     // >=0 clause, -1 none, <=-2 path
    int8_t phase[MV]; uint8_t seen[MV];
    alignas(64) float act[MV + 64]; float inc;
    int trail[MV]; int tn, qh;
    std::vector<int> lim;
    std::vector<int16_t> ar;           // clause arena: size, lits
    struct W { int c, b; };
    struct WL { W* p = nullptr; int n = 0, cap = 0;          // a watch list; memory is kept for the next structure
        void push(W w) { if (__builtin_expect(n == cap, 0)) grow(); p[n++] = w; }
        __attribute__((noinline)) void grow() { cap = cap ? 2 * cap : 8; p = (W*)realloc(p, cap * sizeof(W)); if (!p) abort(); } };
    WL ws[2 * MV + 2];
    uint64_t fr[MV / 64 + 2] = {0};    // unassigned variables, for pick()
    struct Lits { int d[MV], n = 0; void clear() { n = 0; } void push_back(int l) { d[n++] = l; } const int* begin() const { return d; } const int* end() const { return d + n; }
        template<class I> void assign(I b, I e) { n = 0; for (; b != e; ++b) d[n++] = *b; } };
    Lits cc;                       // conflict clause
    int learnt[MV], cl[MV];        // learnt clause, variables seen
    bool ok;
    struct L { int c; int lbd; };       // learnt clauses
    std::vector<L> le; unsigned long long nextReduce; int redFirst = 1000, redInc = 200, keepLbd = 3, keepMax = 0, saveP = 0; unsigned stamp[MV] = {0}, st = 0;
    unsigned long long conflicts, decisions, props;

    // Positive clauses over edge variables (colourings, degrees), bit-sliced:
    // cs[0..sl-1] = number of literals not yet false, cs[sl] = satisfied.
    // State is saved per decision level.  Reasons: CBASE - clause.
    // Rule "four triangles": for every vertex r, sum of tb[u] over the added neighbours u of r <= room of r.
    // four: 0 off, 1 check only, 2 propagate.  Reasons BBASE - r, with the added neighbours at that moment in bm[].
    static constexpr int BBASE = -1200, BEND = -1300;
    int four = 0, tb[32], rem[32]; uint32_t heavy[32], bm[MV];
    unsigned long long nB = 0, nBp = 0, nBd = 0, hB[40] = {0};   // conflicts, forced pairs, static deaths, conflicts by number of added pairs
    // added neighbours m of r, thinned to a minimal set whose weight still exceeds lim
    uint32_t thin(int r, uint32_t m, int lim) {
        int s = 0; BITS(u, m) s += tb[u];
        BITS(u, m) if (s - tb[u] > lim) { s -= tb[u]; m &= ~(1u << u); }
        return m;
    }
    int room0[32];
    // Rule "four triangles off an added pair": H[r] = bases with a ray in N(r); for every added pair r-u |H[r] | H[u]| <= T - 4.
    // four: 3 check (and the bases alone), 4 also forbids open pairs, 5 static only (both rules).
    // Reason PBASE; added neighbours of eu, ev at that moment in bm, bm2.
    static constexpr int PBASE = -1250;
    uint32_t H[32], H0[32], Bt[32], bm2[MV]; int lim2 = 0; unsigned long long nS2 = 0;
    void setPairs(const uint32_t* b, int T) {         // after setFour
        if (!ok) return;
        lim2 = T - 4;
        for (int r = 0; r < n; r++) { H[r] = Bt[r] = 0; for (int i = 0; i < T; i++) { if (b[i] & base[r]) H[r] |= 1u << i; if (b[i] >> r & 1) Bt[r] |= 1u << i; } H0[r] = H[r]; }
        for (int x = 1; x <= ne; x++) if (!val[2 * x] && __builtin_popcount(H[eu[x]] | H[ev[x]]) > lim2) { nS2++; enq(2 * x + 1, NOREASON); }
    }
    // added neighbours a of r and b of w (not the pair itself) that push the pair r-w over the limit, thinned
    void pairWhy(int r, int w, uint32_t a, uint32_t b, Lits& o) {
        a &= ~(1u << w); b &= ~(1u << r);
        for (int k = 0; k < 2; k++) { uint32_t& m = k ? b : a; uint32_t it = m;
            BITS(u, it) {
                uint32_t m0 = m; m &= ~(1u << u);
                uint32_t h = H0[r] | H0[w]; BITS(p, a) h |= Bt[p]; BITS(q, b) h |= Bt[q];
                if (__builtin_popcount(h) <= lim2) m = m0;
            }
        }
        BITS(p, a) o.push_back(2 * var[r][p] + 1);
        BITS(q, b) o.push_back(2 * var[w][q] + 1);
    }
    bool added(int u, int v) {                        // both counters are updated before either test can fail
        if (four < 3) return budget(u, v);
        H[u] ^= Bt[v]; H[v] ^= Bt[u];
        if (four == 6 && !budget(u, v)) return false;
        if (!pairs(u, v)) return false;
        return !(fw | fb) || fAdded(u, v);
    }
    // V4: frame rules, tested only where their counters changed.
    // fw = 2: rule V (wave/N10; the same clause as N04's -W 2; FULL graphs only).  fw = 4: rule W (wave/N04, -W 4; holds for subgraphs).
    //   centre r, ray w not joined to r, more than T - 4 bases meet N[r] + {w}  =>  some mate z of r is orthogonal to w
    //   (fw 2: pair z-w present or open; fw 4: present, or G + zw has no square and rule 2 holds at z-w).
    // fb = 1: rule B, full-graph form (wave/N03, RB=3), check only.  fprop: 0 conflicts only, 1 also forces pairs (clause stored as a learnt clause).
    int fw = 0, fb = 0, fprop = 1, fT = 0, fdmax = 0; uint32_t fBs[32], fAll = 0;
    unsigned long long nFW = 0, nFWp = 0, nFWq = 0, nFB = 0, nFW0 = 0, nFWt = 0, nFBt = 0;   // conflicts, forbidden, forced, rule B conflicts, at level 0, tests
    void fSet(const uint32_t* b, int T) {              // after setPairs, level 0
        fT = T; fdmax = 0; fAll = n == 32 ? ~0u : (1u << n) - 1;
        for (int i = 0; i < T; i++) fBs[i] = b[i];
        for (int r = 0; r < n; r++) fdmax = std::max(fdmax, __builtin_popcount(Bt[r]));
        if (!ok) return;
        bool good = true;
        if (fw) for (int r = 0; r < n && good; r++) good = fCentre(r, fAll);
        if (fb) for (int i = 0; i < T && good; i++) good = fBase(i);
        if (!good) { ok = false; nFW0++; }
    }
    bool fEsc(int r, int w) const {                    // can w still be orthogonal to a mate of r?
        if (fw == 2) return (G[w] | av[w]) & base[r];
        BITS(z, base[r]) {
            if (G[z] >> w & 1) return true;
            uint32_t R = 0; BITS(a, G[z]) R |= G[a];
            if (!(R & G[w] & ~(1u << z)) && __builtin_popcount(H[z] | H[w] | Bt[z] | Bt[w]) <= lim2) return true;
        }
        return false;
    }
    // clause into cc: the added pairs at r (and r-p if p >= 0), thinned, that leave fewer than 4 bases off N[r] and w; and why no mate helps
    void fWhy(int r, int w, int p) {
        cc.clear();
        uint32_t m = G[r] ^ base[r]; if (p >= 0) m |= 1u << p; uint32_t it = m;
        BITS(u, it) { uint32_t h = H0[r] | Bt[w]; BITS(q, m & ~(1u << u)) h |= Bt[q]; if (__builtin_popcount(h) > lim2) m &= ~(1u << u); }
        BITS(u, m) cc.push_back(2 * var[r][u] + 1);
        BITS(z, base[r]) {
            if (fw == 2) { if (int x = var[z][w]) cc.push_back(2 * x); continue; }
            uint32_t R = 0; BITS(a, G[z]) R |= G[a];
            if (!(R & G[w] & ~(1u << z))) {            // no square: rule 2 at z-w in G + zw is the cause
                BITS(q, G[z] ^ base[z]) cc.push_back(2 * var[z][q] + 1); BITS(q, G[w] ^ base[w]) cc.push_back(2 * var[w][q] + 1); continue; }
            BITS(a, G[z]) { uint32_t t = G[a] & G[w] & ~(1u << z); if (!t) continue; int b = __builtin_ctz(t);
                if (!(base[z] >> a & 1)) cc.push_back(2 * var[z][a] + 1);
                if (!(base[a] >> b & 1)) cc.push_back(2 * var[a][b] + 1);
                if (!(base[b] >> w & 1)) cc.push_back(2 * var[b][w] + 1);
                break; }
        }
        std::sort(cc.d, cc.d + cc.n); cc.n = std::unique(cc.d, cc.d + cc.n) - cc.d;
    }
    // cc: every literal false except l, which is open: l becomes true with cc as its reason
    void fUnit(int l) {
        if (val[l]) return;
        if (lim.empty()) { enq(l, NOREASON); return; }
        if (cc.n < 2) return;
        for (int i = 0; i < cc.n; i++) if (cc.d[i] == l) std::swap(cc.d[0], cc.d[i]);
        if (cc.d[0] != l) return;
        int m = 1; for (int i = 2; i < cc.n; i++) if (level[cc.d[i] >> 1] > level[cc.d[m] >> 1]) m = i;
        std::swap(cc.d[1], cc.d[m]);
        int c = store(cc.d, cc.n); attach(c); le.push_back({c, cc.n}); enq(l, c);
    }
    bool fCentre(int r, uint32_t ws_, bool pr = true) {                // rule V / W at centre r for the rays w of ws_
        pr = pr && fprop;
        if (__builtin_popcount(H[r]) + (pr ? 2 : 1) * fdmax <= lim2) return true;
        BITS(w, ws_ & ~G[r] & ~(1u << r)) {
            const uint32_t h = H[r] | Bt[w]; const int c = __builtin_popcount(h);
            if (c + (pr ? fdmax : 0) <= lim2) continue;
            nFWt++;
            if (c > lim2) {
                if (!fEsc(r, w)) { nFW++; fWhy(r, w, -1); return false; }
                if (fw == 2 && pr && !(G[w] & base[r])) {   // one open pair w-mate left: it is forced
                    int open = 0, x1 = 0; BITS(z, base[r]) if (int x = var[z][w]) { if (val[2 * x] > 0) open = 9; else if (!val[2 * x]) { open++; x1 = x; } }
                    if (open == 1) { nFWq++; fWhy(r, w, -1); fUnit(2 * x1); }
                }
                continue;
            }
            uint32_t ps = 0; BITS(p, av[r] & ~G[r]) if (__builtin_popcount(h | Bt[p]) > lim2) ps |= 1u << p;
            if (!ps || fEsc(r, w)) continue;
            BITS(p, ps) { int x = var[r][p]; if (val[2 * x]) continue; nFWp++; fWhy(r, w, p); fUnit(2 * x + 1); }
            continue;
        }
        return true;
    }
    // rule B at base i = {a0,a1,a2}, full graph: g = bases off N[a0] + N[a1] + N[a2]; U_k = neighbours u of a_k outside the base in a base off a_k
    // without neighbours of the other two (open pairs count as present); need 4 if some U_k is empty, else 0, 2, 3, 3 for 0..3 sets of size 1.
    bool fBase(int i) {
        int a[3], m = 0; BITS(w, fBs[i]) a[m++] = w;
        const uint32_t HH[3] = { H[a[0]], H[a[1]], H[a[2]] };
        int g = fT - __builtin_popcount(HH[0] | HH[1] | HH[2]);
        if (g >= 4) return true;
        nFBt++;
        int ones = 0, zero = 0; uint32_t cand[3];
        for (int k = 0; k < 3; k++) { const uint32_t oth = HH[(k + 1) % 3] | HH[(k + 2) % 3] | Bt[a[k]]; int c = 0; cand[k] = 0;
            const uint32_t nb = G[a[k]] | av[a[k]];
            BITS(u, fAll & ~fBs[i]) if (Bt[u] & ~oth) { if (nb >> u & 1) c++; else if (var[a[k]][u]) cand[k] |= 1u << u; }
            if (c == 0) zero = 1; else if (c == 1) ones++; }
        static const int nd[4] = {0, 2, 3, 3}; const int need = zero ? 4 : nd[ones];
        if (g >= need) return true;
        nFB++; cc.clear();
        for (int k = 0; k < 3; k++) { BITS(w, G[a[k]] ^ base[a[k]]) cc.push_back(2 * var[a[k]][w] + 1); BITS(u, cand[k]) cc.push_back(2 * var[a[k]][u]); }
        return false;
    }
    bool fAdded(int u, int v) {                        // pair u-v was added: H[u], H[v] changed
        if (fw == 2) { if (!fCentre(u, fAll) || !fCentre(v, fAll)) return false; }
        else if (fw) { for (int r = 0; r < n; r++) if (!fCentre(r, fAll, r == u || r == v)) return false; }     // the escape of rule W depends on pairs anywhere
        if (fb) { BITS(i, Bt[u] | Bt[v]) if (!fBase(i)) return false; }
        return true;
    }
    bool fFalse(int z, int w) {                        // pair z-w became false
        if (fw == 2) { BITS(r, base[z]) if (!fCentre(r, 1u << w)) return false; BITS(r, base[w]) if (!fCentre(r, 1u << z)) return false; }
        if (fb) { BITS(i, Bt[z] | Bt[w]) if (!fBase(i)) return false; }
        return true;
    }
    bool pairs(int u, int v) {                        // pair u-v was added to G
        for (int k = 0; k < 2; k++) { int r = k ? v : u;
            BITS(w, G[r] ^ base[r]) if (__builtin_popcount(H[r] | H[w]) > lim2) {
                nB++; int p = 0; for (int i = 0; i < n; i++) p += __builtin_popcount(G[i] ^ base[i]); hB[std::min(p / 2, 39)]++;
                cc.clear(); cc.push_back(2 * var[r][w] + 1); pairWhy(r, w, G[r] ^ base[r], G[w] ^ base[w], cc);
                return false;
            }
        }
        if (four == 4 || four == 6) for (int k = 0; k < 2; k++) { int r = k ? v : u;
            BITS(w, av[r] & ~G[r]) if (__builtin_popcount(H[r] | H[w]) > lim2) {
                int x = var[r][w]; if (val[2 * x]) continue;
                nBp++; bm[x] = G[eu[x]] ^ base[eu[x]]; bm2[x] = G[ev[x]] ^ base[ev[x]]; enq(2 * x + 1, PBASE);
            }
        }
        return true;
    }
    void setFour(const int* deg, int T) {             // at level 0, before solving
        for (int r = 0; r < n; r++) {
            int s = T + deg[r] - 4 - (four == 6 && deg[r] <= 2); BITS(u, base[r]) s -= deg[u];
            tb[r] = deg[r]; rem[r] = room0[r] = s; if (s < 0) ok = false;
        }
        if (!ok) { nBd++; return; }
        for (int k = 0; k < 32; k++) heavy[k] = 0;
        for (int u = 0; u < n; u++) for (int k = std::min(tb[u], 32) - 1; k >= 0; k--) heavy[k] |= 1u << u;
        if (four == 2 || four >= 5) for (int x = 1; x <= ne; x++) if (!val[2 * x] && (tb[eu[x]] > rem[ev[x]] || tb[ev[x]] > rem[eu[x]])) { nBp++; enq(2 * x + 1, NOREASON); }
    }
    // pair u-v was added to G
    bool budget(int u, int v) {
        rem[u] -= tb[v]; rem[v] -= tb[u];
        for (int k = 0; k < 2; k++) { int r = k ? v : u;
            if (rem[r] < 0) {
                nB++; int p = 0; for (int i = 0; i < n; i++) p += __builtin_popcount(G[i] ^ base[i]); hB[std::min(p / 2, 39)]++;
                cc.clear(); BITS(w, thin(r, G[r] ^ base[r], room0[r])) cc.push_back(2 * var[r][w] + 1);
                return false;
            }
        }
        if (four == 2 || four == 6) for (int k = 0; k < 2; k++) { int r = k ? v : u;
            if (rem[r] < 32) BITS(w, av[r] & ~G[r] & heavy[rem[r]]) { int x = var[r][w]; if (val[2 * x]) continue; nBp++; bm[x] = G[r] ^ base[r]; enq(2 * x + 1, BBASE - r); }
        }
        return true;
    }
    static constexpr int CBASE = -5000;
    int nc = 0, zw = 0, sl = 0, ssz = 0;             // clauses, vectors per slice, slices, vectors of state
    std::vector<int> cp; std::vector<int16_t> clit;  // clause literals (variables)
    struct ZV { Z* p = nullptr; size_t cap = 0; void need(size_t k) { if (k > cap) { free(p); cap = k + k / 2; p = (Z*)aligned_alloc(64, cap * 64); } } };
    ZV inC, cs, sv, cm;                               // membership, state, saved states, clause masks (one vector)
    Z falseP, tail;                                   // tail: the unused places of the last vector
    void addPos(const std::vector<int>& c) {          // variables; before setPos
        if (cp.empty()) cp.push_back(0);
        clit.insert(clit.end(), c.begin(), c.end()); cp.push_back(clit.size()); nc++;
    }
    void setPos() {
        if (ne > 511) { fprintf(stderr, "mini: ne\n"); abort(); }
        zw = (nc + 511) / 512; int mx = 1;
        for (int c = 0; c < nc; c++) mx = std::max(mx, cp[c + 1] - cp[c]);
        sl = 32 - __builtin_clz(mx); if (sl < 2) sl = 2;
        ssz = (sl + 1) * zw;
        inC.need((ne + 1) * (size_t)zw); cs.need(ssz); cm.need(nc); sv.need((size_t)(ne + 64) * (ssz + 1));
        memset(inC.p, 0, 64 * (ne + 1) * (size_t)zw); memset(cs.p, 0, 64 * (size_t)ssz); memset(cm.p, 0, 64 * (size_t)nc);
        falseP = Z{}; tail = Z{}; if (nc) for (int c = nc; c < zw * 512; c++) set1(&tail, c & 511);
        for (int c = 0; c < nc; c++) {
            for (int k = cp[c]; k < cp[c + 1]; k++) { int x = clit[k]; set1(inC.p + x * zw, c); set1(cm.p + c, x); }
            int z = cp[c + 1] - cp[c];
            for (int i = 0; i < sl; i++) if (z >> i & 1) set1(cs.p + (c >> 9) * (sl + 1) + i, c & 511);
            if (initAct > 0) for (int k = cp[c]; k < cp[c + 1]; k++) act[clit[k]] += initAct / (initSz ? z : 1);
            if (z == 1 && !val[2 * clit[cp[c]]]) enq(2 * clit[cp[c]], NOREASON);
        }
    }
    static void set1(Z* p, int i) { p[i >> 9][i >> 6 & 7] |= 1ull << (i & 63); }
    void save() {
        size_t need = (lim.size() + 1) * (size_t)(ssz + 1);
        if (need > sv.cap) { fprintf(stderr, "mini: levels\n"); abort(); }
        Z* q = sv.p + lim.size() * (size_t)(ssz + 1); q[0] = falseP; memcpy(q + 1, cs.p, 64 * (size_t)ssz);
    }
    void restore(int lv) { Z* q = sv.p + lv * (size_t)(ssz + 1); falseP = q[0]; memcpy(cs.p, q + 1, 64 * (size_t)ssz); }
    bool posTrue(int x) { Z* s = cs.p + sl, *m = inC.p + x * zw; for (int w = 0; w < zw; w++) s[w * (sl + 1)] |= m[w]; return true; }
    bool posFalse(int x) {
        set1(&falseP, x);
        const Z* m = inC.p + x * zw;
        for (int w = 0; w < zw; w++) {
            const Z in = m[w]; Z b = in;                  // borrow
            Z* c = cs.p + w * (sl + 1);
            Z hi = Z{};
            Z t = c[0]; c[0] = t ^ b; b = ~t & b;
            for (int i = 1; i < sl; i++) { t = c[i]; Z n1 = t ^ b; b = ~t & b; c[i] = n1; hi |= n1; }
            const Z low = ~(hi | c[sl]) & in;
            unsigned nz = nzLanes(low);
            if (__builtin_expect(!nz, 1)) continue;
            alignas(64) uint64_t lw[8]; memcpy(lw, &low, 64);
            for (; nz; nz &= nz - 1) { int j = __builtin_ctz(nz);
                for (uint64_t y = lw[j]; y; y &= y - 1) {
                    int k = w * 512 + j * 64 + __builtin_ctzll(y);
                    const Z rem = ~falseP & cm.p[k];
                    unsigned rz = nzLanes(rem);
                    int l = -1;
                    if (rz) { int h = __builtin_ctz(rz); l = h * 64 + __builtin_ctzll(rem[h]); }
                    if (l >= 0 && val[2 * l] > 0) continue;
                    if (l < 0 || val[2 * l] < 0) {
                        cc.clear(); for (int i = cp[k]; i < cp[k + 1]; i++) cc.push_back(2 * clit[i]);
                        return false;
                    }
                    enq(2 * l, CBASE - k);
                }
            }
        }
        return true;
    }
    static int lit(int d) { return d > 0 ? 2 * d : -2 * d + 1; }

    void init(int n_, const uint32_t* adj, const int (*v)[32], int ne_) {
        memset(fr, 0, sizeof fr); n = n_; ne = ne_; nv = 0; var = v; ok = true; tn = qh = pq = 0; blk.clear(); le.clear(); memset(nq, 0, sizeof nq); memset(pos, 0, sizeof pos); memset(G, 0, sizeof G); nc = zw = 0; cp.clear(); clit.clear(); nextReduce = redFirst; nRed = 0; lim.clear(); ar.clear(); inc = 1;
        conflicts = decisions = props = 0;
        for (int u = 0; u < n; u++) { G[u] = base[u] = adj[u]; av[u] = 0; }
        ensure(ne);
        for (int u = 0; u < n; u++) for (int w = u + 1; w < n; w++) if (int x = var[u][w]) {
            eu[x] = u; ev[x] = w; av[u] |= 1u << w; av[w] |= 1u << u;
        }
    }
    void ensure(int k) {
        if (k >= MV) { fprintf(stderr, "mini: too many variables\n"); abort(); }
        for (int x = nv + 1; x <= k; x++) {
            val[2 * x] = val[2 * x + 1] = 0; phase[x] = 1; seen[x] = 0; act[x] = 0;
            ws[2 * x].n = ws[2 * x + 1].n = 0; fr[x >> 6] |= 1ull << (x & 63);
        }
        if (k > nv) nv = k;
    }
    void enq(int l, int r) {
        int x = l >> 1;
        val[l] = 1; val[l ^ 1] = -1; level[x] = lim.size(); reason[x] = r; trail[tn++] = l; fr[x >> 6] &= ~(1ull << (x & 63));
        if ((l & 1) && x <= ne) { av[eu[x]] &= ~(1u << ev[x]); av[ev[x]] &= ~(1u << eu[x]); }
    }
    void attach(int c) {
        int16_t* p = &ar[c];
        ws[p[1]].push({c, p[2]}); ws[p[2]].push({c, p[1]});
    }
    int store(const std::vector<int>& c) { return store(c.data(), c.size()); }
    int store(const int* c, size_t z) {
        if (ar.size() + z + 1 > (size_t)INT32_MAX || z > INT16_MAX) { fprintf(stderr, "mini: clause arena full\n"); abort(); }   // offsets are int
        int r = ar.size(); ar.resize(r + z + 1); if (ar.capacity() < ar.size() + 32) ar.reserve(2 * ar.size() + 64); int16_t* p = &ar[r]; *p++ = z; for (size_t i = 0; i < z; i++) p[i] = c[i]; return r;
    }
    // add a clause (internal literals) at level 0, before solving
    void add(std::vector<int>& c) {
        if (!ok) return;
        size_t k = 0;
        for (int l : c) { if (val[l] > 0) return; if (!val[l]) c[k++] = l; }
        c.resize(k);
        if (!k) { ok = false; return; }
        if (k == 1) { enq(c[0], NOREASON); return; }
        attach(store(c));
    }
    // variable xy becomes false because of the path x-p-q-y (p==q: triangle)
    bool forbid(int x, int y, int p, int q) {
        int v = var[x][y];
        if (val[2 * v] > 0) {
            cc.clear(); cc.push_back(2 * v + 1); path(x, y, p, q, cc); return false;
        }
        if (eu[v] != x) { int t = p; p = q; q = t; }
        enq(2 * v + 1, -2 - (p << 5 | q));
        return true;
    }
    void path(int x, int y, int p, int q, Lits& o) {
        if (!(base[x] >> p & 1)) o.push_back(2 * var[x][p] + 1);
        if (p != q && !(base[p] >> q & 1)) o.push_back(2 * var[p][q] + 1);
        if (!(base[q] >> y & 1)) o.push_back(2 * var[q][y] + 1);
    }
    bool addEdge(int u, int v) {
        uint32_t A = G[u], B = G[v];
        BITS(b, av[u] & B) if (!forbid(u, b, v, v)) return false;
        BITS(a, av[v] & A) if (!forbid(v, a, u, u)) return false;
        BITS(a, A) {
            uint32_t t = av[a] & B;
            BITS(b, t) if (!forbid(a, b, u, v)) return false;
            t = av[v] & G[a] & ~(1u << u);
            BITS(c, t) if (!forbid(v, c, u, a)) return false;
        }
        BITS(b, B) {
            uint32_t t = av[u] & G[b] & ~(1u << v);
            BITS(c, t) if (!forbid(u, c, v, b)) return false;
        }
        return true;
    }
    // returns false on conflict (cc filled)
    bool propagate() {
        while (qh < tn) {
            int l = trail[qh];
            props++;
            if (!(l & 1) && (l >> 1) <= ne) {
                int u = eu[l >> 1], v = ev[l >> 1];
                if (!addEdge(u, v)) return false;     // qh not advanced: edge not in G
                G[u] |= 1u << v; G[v] |= 1u << u;
                if (four && four != 5 && !added(u, v)) { qh++; return false; }
            }
            qh++;
            if ((fw == 2 || fb) && (l & 1) && (l >> 1) <= ne && four > 2 && four != 5 && !fFalse(eu[l >> 1], ev[l >> 1])) return false;
            if ((l >> 1) <= ne && zw && !((l & 1) ? posFalse(l >> 1) : posTrue(l >> 1))) return false;
            int f = l ^ 1;                            // literal that became false
            // Blockers are tested without branches, 32 watches at a time; a true one stays true during the loop.
            WL& wl = ws[f]; W* w = wl.p; const int m = wl.n; int j = 0; int16_t* A = ar.data();
            for (int h = 0; h <= 2 && qh + h < tn; h++) { const WL& z = ws[trail[qh + h] ^ 1]; __builtin_prefetch(z.p); if (h < 2) __builtin_prefetch(z.p + 8); }   // the next lists
            if (qh + 4 < tn) __builtin_prefetch(&ws[trail[qh + 4] ^ 1]);
            for (int i0 = 0; i0 < m; i0 += 32) {
                const int e = std::min(32, m - i0); W* q = w + i0;
                uint32_t un = openBlockers(q, e), rm = 0; bool confl = false;
                for (uint32_t h = un; h; h &= h - 1) __builtin_prefetch(A + q[__builtin_ctz(h)].c);
                for (; un; un &= un - 1) {
                    const int i = __builtin_ctz(un); const int c = q[i].c;
                    if (val[q[i].b] > 0) continue;
                    int16_t* p = A + c + 1; const int sz = p[-1];
                    const int first = p[0] ^ p[1] ^ f; p[0] = first; p[1] = f;
                    const int8_t vf = val[first];
                    q[i].b = first;
                    if (vf > 0) continue;
                    int k = 2;
                    for (; k < sz; k++) if (val[p[k]] >= 0) break;
                    if (k < sz) { int t = p[k]; p[1] = t; p[k] = f; ws[t].push({c, first}); rm |= 1u << i; continue; }
                    if (vf < 0) { cc.assign(p, p + sz); confl = true; break; }
                    enq(first, c);
                }
                if (rm) { for (int i = 0; i < e; i++) { w[j] = q[i]; j += ~rm >> i & 1; } }
                else if (j == i0) j += e;
                else { memmove(w + j, q, e * sizeof(W)); j += e; }
                if (confl) { int r = m - i0 - e; if (r > 0) { if (j != i0 + e) memmove(w + j, w + i0 + e, r * sizeof(W)); j += r; } wl.n = j; return false; }
            }
            wl.n = j;
        }
        return true;
    }
    uint32_t openBlockers(const W* q, int e) const {
        uint32_t un = 0;
        for (int i = 0; i < e; i++) un |= (uint32_t)(val[q[i].b] <= 0) << i;
        return un;
    }
    void cancel(int lv) {
        if ((int)lim.size() <= lv) return;
        int t0 = lim[lv];
        for (int t = tn - 1; t >= t0; t--) {
            int l = trail[t], x = l >> 1;
            val[l] = val[l ^ 1] = 0; fr[x >> 6] |= 1ull << (x & 63); if (saveP) phase[x] = !(l & 1);
            if (x <= ne) {
                int u = eu[x], v = ev[x];
                if (l & 1) { av[u] |= 1u << v; av[v] |= 1u << u; }
                else if (t < qh) { G[u] &= ~(1u << v); G[v] &= ~(1u << u); if (four > 2 && four != 5) { H[u] ^= Bt[v]; H[v] ^= Bt[u]; } if (four && (four < 3 || four == 6)) { rem[u] += tb[v]; rem[v] += tb[u]; } }
            }
        }
        if (zw) restore(lv);
        tn = t0; if (qh > t0) qh = t0; if (pq > t0) pq = t0; lim.resize(lv);
    }
    void bump(int x) { if ((act[x] += inc) > 1e30f) { for (int i = 1; i <= nv; i++) act[i] *= 1e-30f; inc *= 1e-30f; } }
    Lits tmp;
    const Lits& why(int x) {              // false literals implying x
        tmp.clear();
        int r = reason[x];
        if (r >= 0) { int16_t* p = &ar[r]; for (int k = 1; k <= p[0]; k++) if (p[k] >> 1 != x) tmp.push_back(p[k]); }
        else if (r <= CBASE) { r = CBASE - r; for (int i = cp[r]; i < cp[r + 1]; i++) if (clit[i] != x) tmp.push_back(2 * clit[i]); }
        else if (r == PBASE) pairWhy(eu[x], ev[x], bm[x], bm2[x], tmp);
        else if (r <= BBASE && r > BEND) { r = BBASE - r; int w = eu[x] == r ? ev[x] : eu[x]; BITS(u, thin(r, bm[x], room0[r] - tb[w])) tmp.push_back(2 * var[r][u] + 1); }
        else if (r <= -2) { r = -2 - r; path(eu[x], ev[x], r >> 5, r & 31, tmp); }
        return tmp;
    }
    // cc is a clause false under the assignment. Learn and backjump. false: unsat
    bool resolve() {
        conflicts++;
        int ml = 0;
        for (int l : cc) ml = std::max(ml, level[l >> 1]);
        if (!ml) return ok = false;
        cancel(ml);
        int cnt = 0, idx = tn - 1, x = 0, nl = 1, ncl = 0;
        auto see = [&](int l) {
            int y = l >> 1, ly = level[y];
            if (seen[y] || !ly) return;
            seen[y] = 1; cl[ncl++] = y; bump(y);
            if (ly == ml) cnt++; else learnt[nl++] = l;
        };
        for (int l : cc) see(l);
        for (;;) {
            while (!seen[trail[idx] >> 1]) idx--;
            x = trail[idx--] >> 1;
            if (!--cnt) break;
            int r = reason[x];
            if (r >= 0) { const int16_t* p = &ar[r]; for (int k = 1, z = p[0]; k <= z; k++) if (p[k] >> 1 != x) see(p[k]); }
            else if (r <= CBASE) { r = CBASE - r; for (int i = cp[r]; i < cp[r + 1]; i++) if (clit[i] != x) see(2 * clit[i]); }
            else for (int l : why(x)) see(l);
        }
        learnt[0] = trail[idx + 1] ^ 1;
        // local minimisation
        int k = 1;
        for (int i = 1; i < nl; i++) {
            int y = learnt[i] >> 1, r = reason[y]; bool red = r != NOREASON;
            auto open = [&](int l) { return !seen[l >> 1] && level[l >> 1]; };
            if (r >= 0) { const int16_t* p = &ar[r]; for (int h = 1, z = p[0]; h <= z; h++) if (open(p[h]) && p[h] >> 1 != y) { red = false; break; } }
            else if (r <= CBASE) { r = CBASE - r; for (int h = cp[r]; h < cp[r + 1]; h++) if (open(2 * clit[h]) && clit[h] != y) { red = false; break; } }
            else if (red) for (int l : why(y)) if (open(l)) { red = false; break; }
            if (!red) learnt[k++] = learnt[i];
        }
        nl = k;
        for (int i = 0; i < ncl; i++) seen[cl[i]] = 0;
        inc *= 1.0f / decay;
        if (nl == 1) { cancel(0); enq(learnt[0], NOREASON); return true; }
        int m = 1;
        for (int i = 2; i < nl; i++) if (level[learnt[i] >> 1] > level[learnt[m] >> 1]) m = i;
        std::swap(learnt[1], learnt[m]);
        int lbd = 0; st++;
        for (int i = 0; i < nl; i++) { unsigned& t = stamp[level[learnt[i] >> 1]]; lbd += t != st; t = st; }
        cancel(level[learnt[1] >> 1]);
        int c = store(learnt, nl); attach(c); le.push_back({c, lbd}); enq(learnt[0], c);
        return true;
    }
    float initAct = 0; int initSz = 0;
    float decay = 0.98f; int nRed = 0;
    // level 0, propagated: drop the worse half of the learnt clauses, simplify, rebuild all watches
    void reduce() {
        std::vector<L> k = le;
        std::stable_sort(k.begin(), k.end(), [&](const L& a, const L& b) { return a.lbd != b.lbd ? a.lbd < b.lbd : ar[a.c] < ar[b.c]; });
        size_t h = k.size() / 2; while (h < k.size() && k[h].lbd <= keepLbd) h++;
        if (keepMax && h > (size_t)keepMax) h = keepMax;
        for (size_t i = h; i < k.size(); i++) ar[k[i].c] = -ar[k[i].c];     // mark
        for (int x = 1; x <= nv; x++) ws[2 * x].n = ws[2 * x + 1].n = 0;
        for (int t = 0; t < tn; t++) reason[trail[t] >> 1] = NOREASON;
        std::vector<L> nl; size_t li = 0; int o = 0;
        for (int c = 0; c < (int)ar.size();) {
            int sz = ar[c], len = sz < 0 ? -sz : sz, nx = c + len + 1;
            bool isL = li < le.size() && le[li].c == c; int lbd = isL ? le[li++].lbd : 0;
            if (sz > 0) {
                bool sat = false; int q = o + 1;
                for (int i = 1; i <= len && !sat; i++) { int l = ar[c + i]; if (val[l] > 0) sat = true; else if (!val[l]) ar[q++] = l; }
                if (!sat) { ar[o] = q - o - 1; attach(o); if (isL) nl.push_back({o, lbd}); o = q; }
            }
            c = nx;
        }
        ar.resize(o); le.swap(nl); nRed++;
        nextReduce = conflicts + redFirst + (unsigned long long)redInc * nRed;
    }
    // the clause (negated edges, all false now) is added for good
    bool addBlocking(std::vector<int>& c) {
        cc.assign(c.begin(), c.end());
        if (c.size() >= 2) {
            for (int k = 0; k < 2; k++) {
                int m = k;
                for (size_t i = k; i < c.size(); i++) if (level[c[i] >> 1] > level[c[m] >> 1]) m = i;
                std::swap(c[k], c[m]);
            }
            int c1 = c[0], c2 = c[1];
            if (level[c1 >> 1] == level[c2 >> 1]) attach(store(c));
            else {      // a single literal on the top level: nothing to learn
                conflicts++; for (int l : c) bump(l >> 1);
                cancel(level[c2 >> 1]); int k = store(c); attach(k); enq(c1, k);
                return true;
            }
        }
        return resolve();
    }
    // S2's rule: if the open colouring or degree clause with the fewest open pairs has at most pickK <= 3, its most active pair (first such clause); else 0
    int pickK = 0; unsigned long long nPickPos = 0;
    int pickPos() {
        int cls = 4, at = 0;
        for (int w = 0; w < zw && cls; w++) { const Z* s = cs.p + w * (sl + 1); Z hi = s[sl]; for (int i = 2; i < sl; i++) hi |= s[i];
            if (w == zw - 1) hi |= tail;
            const Z lo = ~hi, c[4] = {lo & ~s[0] & ~s[1], lo & s[0] & ~s[1], lo & ~s[0] & s[1], lo & s[0] & s[1]};
            for (int k = 0; k < cls && k <= pickK; k++) if (unsigned nz = nzLanes(c[k])) { int h = __builtin_ctz(nz); cls = k; at = w * 512 + h * 64 + __builtin_ctzll(c[k][h]); break; } }
        if (cls == 4) return 0;
        const Z o = ~falseP & cm.p[at]; float b = -1; int x = 0;
        for (unsigned nz = nzLanes(o); nz; nz &= nz - 1) { int h = __builtin_ctz(nz); for (uint64_t u = o[h]; u; u &= u - 1) { int v = h * 64 + __builtin_ctzll(u); if (act[v] > b) { b = act[v]; x = v; } } }
        return x;
    }
    int pick() {
        if (pickK && zw) if (int x = pickPos()) { nPickPos++; return x; }
        const int nw = (nv >> 6) + 1;                 // first unassigned variable of largest activity (activities are >= 0)
#ifdef __AVX512F__
        __m512 b0 = _mm512_set1_ps(-1), b1 = b0, b2 = b0, b3 = b0;
        for (int w = 0; w < nw; w++) if (uint64_t f = fr[w]) { const float* a = act + 64 * w;
            b0 = _mm512_mask_max_ps(b0, (__mmask16)f, b0, _mm512_load_ps(a)); b1 = _mm512_mask_max_ps(b1, (__mmask16)(f >> 16), b1, _mm512_load_ps(a + 16));
            b2 = _mm512_mask_max_ps(b2, (__mmask16)(f >> 32), b2, _mm512_load_ps(a + 32)); b3 = _mm512_mask_max_ps(b3, (__mmask16)(f >> 48), b3, _mm512_load_ps(a + 48)); }
        const __m512 b = _mm512_set1_ps(_mm512_reduce_max_ps(_mm512_max_ps(_mm512_max_ps(b0, b1), _mm512_max_ps(b2, b3))));
        for (int w = 0; w < nw; w++) if (uint64_t f = fr[w]) { const float* a = act + 64 * w;
            uint64_t q = _mm512_cmpeq_ps_mask(b, _mm512_load_ps(a)) | (uint64_t)_mm512_cmpeq_ps_mask(b, _mm512_load_ps(a + 16)) << 16
                | (uint64_t)_mm512_cmpeq_ps_mask(b, _mm512_load_ps(a + 32)) << 32 | (uint64_t)_mm512_cmpeq_ps_mask(b, _mm512_load_ps(a + 48)) << 48;
            if (q &= f) return 64 * w + __builtin_ctzll(q); }
        return 0;
#elif defined(__AVX2__)
        const __m256i bit = _mm256_set_epi32(128, 64, 32, 16, 8, 4, 2, 1); const __m256 neg = _mm256_set1_ps(-1); __m256 b0 = neg, b1 = neg;
        auto at8 = [&](const float* a, uint64_t f) { const __m256i q = _mm256_set1_epi32((int)(f & 255)); return _mm256_blendv_ps(neg, _mm256_load_ps(a), _mm256_castsi256_ps(_mm256_cmpeq_epi32(_mm256_and_si256(q, bit), bit))); };
        for (int w = 0; w < nw; w++) if (uint64_t f = fr[w]) for (int k = 0; k < 64; k += 16) { b0 = _mm256_max_ps(b0, at8(act + 64 * w + k, f >> k)); b1 = _mm256_max_ps(b1, at8(act + 64 * w + k + 8, f >> (k + 8))); }
        alignas(32) float t[8]; _mm256_store_ps(t, _mm256_max_ps(b0, b1)); float b = -1; for (float z : t) b = std::max(b, z);
        const __m256 bb = _mm256_set1_ps(b);
        if (b >= 0) for (int w = 0; w < nw; w++) if (uint64_t f = fr[w]) { uint64_t q = 0; for (int k = 0; k < 64; k += 8) q |= (uint64_t)_mm256_movemask_ps(_mm256_cmp_ps(bb, _mm256_load_ps(act + 64 * w + k), _CMP_EQ_OQ)) << k;
            if (q &= f) return 64 * w + __builtin_ctzll(q); }
        return 0;
#else
        float b = -1; int x = 0;
        for (int w = 0; w < nw; w++) for (uint64_t f = fr[w]; f; f &= f - 1) { int i = 64 * w + __builtin_ctzll(f); if (act[i] > b) { b = act[i]; x = i; } }
        return x;
#endif
    }
    // The last graphs of this structure without a library graph through edge x: a subgraph of one of them has none either.
    static constexpr int NQ = 16; Y no[512][NQ][2]; uint8_t nq[512], pos[512]; unsigned long long nNo = 0;
    bool subNo(int x) {
        Y g[2]; memcpy(g, G, 128);
        for (int q = 0, i = pos[x]; q < nq[x]; q++, i = i ? i - 1 : NQ - 1) if (!nzLanes((Z)((g[0] & ~no[x][i][0]) | (g[1] & ~no[x][i][1])))) { nNo++; return true; }
        return false;
    }
    // library graph through a new edge of the current graph?  fills pc
    FILE* tdF = getenv("TD") ? fopen(getenv("TD"), "a") : nullptr; unsigned long long tdN = 0, tdK = getenv("TDK") ? atoi(getenv("TDK")) : 100;   // samples of the matcher's calls, for choosing patterns and orders
    bool pattern() {
        bool set = false;
        for (; pq < tn; pq++) {
            int l = trail[pq], x = l >> 1; if ((l & 1) || x > ne) continue;
            if (subNo(x)) continue;
            if (!set) { tr->setGraph(G, n); set = true; }
            int r = tr->find(eu[x], ev[x]);
            if (tdF && ++tdN % tdK == 0) { int tt[32]; for (int v = 0; v < 32; v++) { tt[v] = 0; for (int k = 1; k < 8; k++) if (tr->gt[k] >> v & 1) tt[v] = k; fprintf(tdF, "%u %d ", tr->H[v], tt[v]); } fprintf(tdF, "%d %d %d\n", eu[x], ev[x], r < 0 ? -1 : tr->owner[r]); }
            if (r < 0) { nq[x] = std::min<int>(nq[x] + 1, NQ); pos[x] = (pos[x] + 1) % NQ; memcpy(no[x][pos[x]], G, 128); }
            if (r >= 0) {
                nPat++; tr->hits[tr->owner[r]]++; pc.clear();
                for (auto& e : tr->pe[r]) {
                    int a = tr->img[e.first], b = tr->img[e.second];
                    if (!(base[a] >> b & 1)) { pc.push_back(2 * var[a][b] + 1); blk.push_back(-var[a][b]); }
                }
                blk.push_back(0);
                return true;
            }
        }
        return false;
    }
    // 10 full assignment, 20 unsat, 0 limit
    int solve(unsigned long long maxConf) {
        if (!ok) return 20;
        for (;;) {
            if (!propagate()) {
                if (!resolve()) return 20;
                if (conflicts >= maxConf) return 0;
                if (conflicts >= nextRestart) { nextRestart = conflicts + restartInt; cancel(0); }
                continue;
            }
            unsigned long long z0 = __rdtsc(); bool hit = tr && pattern(); tPat += __rdtsc() - z0;
            if (hit) { if (pc.empty() || !addBlocking(pc)) { ok = false; return 20; } if (conflicts >= maxConf) return 0; continue; }
            if (conflicts >= nextReduce) { if (lim.size()) { cancel(0); continue; } reduce(); }
            if (ringEvery && decisions >= ringNext && !ringHit.empty()) { ringNext = decisions + ringEvery; if (ringClause()) { ringNext = decisions + ringAgain; if (pc.empty() || !addBlocking(pc)) { ok = false; return 20; } if (conflicts >= maxConf) return 0; continue; } }
            if (reqEvery && decisions >= reqNext) { if (reqClause()) { if (pc.empty() || !addBlocking(pc)) { ok = false; return 20; } if (conflicts >= maxConf) return 0; continue; } }
            if (dumpEvery && decisions % dumpEvery == 0) dumpG();
            int x = pick();
            if (!x) return 10;
            decisions++;
            if (zw) save();
            lim.push_back(tn); enq(phase[x] ? 2 * x : 2 * x + 1, NOREASON);
        }
    }
    unsigned long long dumpEvery = 0;
    // RING(2) at a node, every ringEvery decisions, from ringMin added pairs on; a refutation gives a clause of added pairs, shrunk
    Ring2 ring; unsigned long long ringAgain = 0, ringEvery = 0, ringNext = 0, nRing = 0, tRing = 0, ringLen = 0, ringIn = 0; int ringMin = 0; std::vector<unsigned long long> ringHit = std::vector<unsigned long long>(40);
    // RING(1) with requirements, every reqEvery decisions, at reqMin..reqMax added pairs
    unsigned long long reqEvery = 0, reqNext = 0, nReq = 0, tReq = 0, reqLen = 0; int reqPath = 0, reqMin = 0, reqMax = 99, nBs = 0; const uint32_t* Bs = nullptr; std::vector<unsigned long long> reqHit = std::vector<unsigned long long>(40);
    bool reqClause() {
        int p = 0; for (int i = 0; i < n; i++) p += __builtin_popcount(G[i] ^ base[i]);
        p /= 2; if (p < reqMin || p > reqMax) return false;
        reqNext = decisions + reqEvery; unsigned long long z = __rdtsc(); nReq++;
        ring.n = n; ring.bs = Bs; ring.nb = nBs; memcpy(ring.G, G, sizeof(uint32_t) * n);
        ring.base = base; ring.ph = 0; const int q2 = reqPath; bool h = q2 == 2 ? false : ring.findQ(); if (!h && q2) h = ring.findQ2();
        ring.ph = 1;
        if (h) {
            reqHit[std::min(p, 39)]++; pc.clear();
            for (int t = tn - 1; t >= 0; t--) { int l = trail[t], x = l >> 1; if ((l & 1) || x > ne) continue;
                int u = eu[x], v = ev[x];
                if (!((u == ring.R && (v == ring.A || v == ring.B)) || (v == ring.R && (u == ring.A || u == ring.B)))) {
                    ring.G[u] &= ~(1u << v); ring.G[v] &= ~(1u << u); if (ring.deadX(ring.R, ring.A, ring.B)) continue; ring.G[u] |= 1u << v; ring.G[v] |= 1u << u; }
                pc.push_back(2 * x + 1);
            }
            for (int l : pc) blk.push_back(-(l >> 1)); blk.push_back(0); reqLen += pc.size();
        }
        tReq += __rdtsc() - z; return h;
    }
    bool ringClause() {
        int p = 0; for (int i = 0; i < n; i++) p += __builtin_popcount(G[i] ^ base[i]);
        p /= 2; if (p < ringMin) { ringNext = decisions; return false; }
        unsigned long long z = __rdtsc(); nRing++;
        ring.n = n; memcpy(ring.G, G, sizeof(uint32_t) * n);
        bool h = ring.find();
        if (h) {
            ringHit[std::min(p, 39)]++; pc.clear();
            for (int t = tn - 1; t >= 0; t--) { int l = trail[t], x = l >> 1; if ((l & 1) || x > ne) continue;   // latest pairs first
                int u = eu[x], v = ev[x];
                bool chosen = (u == ring.R && (v == ring.A || v == ring.B)) || (v == ring.R && (u == ring.A || u == ring.B));
                if (!chosen) { ring.G[u] &= ~(1u << v); ring.G[v] &= ~(1u << u); if (ring.dead(ring.R, ring.A, ring.B)) continue; ring.G[u] |= 1u << v; ring.G[v] |= 1u << u; }
                pc.push_back(2 * x + 1);
            }
            for (int l : pc) blk.push_back(-(l >> 1)); blk.push_back(0); ringLen += pc.size(); ringIn += p;
        }
        tRing += __rdtsc() - z; return h;
    }
    void dumpG() {                                    // DUMP n  level  added pairs  graph6
        int p = 0; for (int i = 0; i < n; i++) p += __builtin_popcount(G[i] ^ base[i]);
        std::string s(1, char(63 + n)); int k = 0, y = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { y = y << 1 | (G[i] >> j & 1); if (++k == 6) { s += char(63 + y); k = y = 0; } }
        if (k) s += char(63 + (y << (6 - k)));
        printf("DUMP %d %zu %s\n", p / 2, lim.size(), s.c_str());
    }
    unsigned long long nextRestart = 0, restartInt = 1000000000;
};

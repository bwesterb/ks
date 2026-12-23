// Small CDCL solver for "extra edges of a basis structure".
// Edge variables 1..ne are pairs of vertices; triangles and 4-cycles are
// propagated natively on adjacency masks (no clauses, lazy reasons).
// Other variables (aux) are plain.  Literals: 2v = v true, 2v+1 = v false.
#include <cstdint>
#include <vector>
#include <cstring>
#include <cmath>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include "trie.h"
#include <immintrin.h>
struct Mini {
    Trie* tr = nullptr; int pq; unsigned long long nPat = 0, tPat = 0, tTot = 0; std::vector<int> pc;
    std::vector<int> blk;   // library clauses found on partial assignments (external, 0-terminated)

    static const int MV = 16000;
    static constexpr int NOREASON = -1;
    int n, ne, nv;                 // vertices, edge variables, variables
    const int (*var)[32];
    int8_t eu[MV], ev[MV];
    uint32_t G[32], av[32], base[32];
    int8_t val[2 * MV];            // 1 true, -1 false, 0 undefined
    int level[MV], reason[MV];     // >=0 clause, -1 none, <=-2 path
    int8_t phase[MV]; uint8_t seen[MV];
    float act[MV + 16]; float inc;
    int trail[MV]; int tn, qh;
    std::vector<int> lim;
    std::vector<int16_t> ar;           // clause arena: size, lits
    struct W { int c, b; };
    std::vector<std::vector<W>> ws;
    std::vector<int> cc, learnt;   // conflict clause, learnt clause
    bool ok;
    struct L { int c; int lbd; };       // learnt clauses
    std::vector<L> le; unsigned long long nextReduce; int redFirst = 1000, redInc = 200, keepLbd = 3, keepMax = 0, saveP = 0; int stamp[MV] = {0}, st = 0;
    unsigned long long conflicts, decisions, props;

    // Positive clauses over edge variables (colourings, degrees), bit-sliced:
    // cs[0..sl-1] = number of literals not yet false, cs[sl] = satisfied.
    // State is saved per decision level.  Reasons: CBASE - clause.
    static constexpr int CBASE = -5000;
    typedef __m512i Z;
    int nc = 0, zw = 0, sl = 0, ssz = 0;             // clauses, vectors per slice, slices, vectors of state
    std::vector<int> cp; std::vector<int16_t> clit;  // clause literals (variables)
    struct ZV { Z* p = nullptr; size_t cap = 0; void need(size_t k) { if (k > cap) { free(p); cap = k + k / 2; p = (Z*)aligned_alloc(64, cap * 64); } } };
    ZV inC, cs, sv, cm;                               // membership, state, saved states, clause masks (one vector)
    Z falseP;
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
        falseP = _mm512_setzero_si512();
        for (int c = 0; c < nc; c++) {
            for (int k = cp[c]; k < cp[c + 1]; k++) { int x = clit[k]; set1(inC.p + x * zw, c); set1(cm.p + c, x); }
            int z = cp[c + 1] - cp[c];
            for (int i = 0; i < sl; i++) if (z >> i & 1) set1(cs.p + i * zw, c);
            if (initAct > 0) for (int k = cp[c]; k < cp[c + 1]; k++) act[clit[k]] += initAct / (initSz ? z : 1);
            if (z == 1 && !val[2 * clit[cp[c]]]) enq(2 * clit[cp[c]], NOREASON);
        }
    }
    static void set1(Z* p, int i) { ((uint64_t*)p)[i >> 6] |= 1ull << (i & 63); }
    void save() {
        size_t need = (lim.size() + 1) * (size_t)(ssz + 1);
        if (need > sv.cap) { fprintf(stderr, "mini: levels\n"); abort(); }
        Z* q = sv.p + lim.size() * (size_t)(ssz + 1); q[0] = falseP; memcpy(q + 1, cs.p, 64 * (size_t)ssz);
    }
    void restore(int lv) { Z* q = sv.p + lv * (size_t)(ssz + 1); falseP = q[0]; memcpy(cs.p, q + 1, 64 * (size_t)ssz); }
    bool posTrue(int x) { Z* s = cs.p + sl * zw, *m = inC.p + x * zw; for (int w = 0; w < zw; w++) s[w] = _mm512_or_si512(s[w], m[w]); return true; }
    bool posFalse(int x) {
        set1(&falseP, x);
        const Z* m = inC.p + x * zw;
        for (int w = 0; w < zw; w++) {
            Z b = m[w];                               // borrow
            Z* c = cs.p + w;
            Z hi = _mm512_setzero_si512();
            Z t = c[0]; c[0] = _mm512_xor_si512(t, b); b = _mm512_andnot_si512(t, b);
            for (int i = 1; i < sl; i++) {
                Z* q = c + i * zw; t = *q;
                Z n1 = _mm512_xor_si512(t, b); b = _mm512_andnot_si512(t, b); *q = n1; hi = _mm512_or_si512(hi, n1);
            }
            Z low = _mm512_andnot_si512(_mm512_or_si512(hi, c[sl * zw]), m[w]);
            __mmask8 nz = _mm512_test_epi64_mask(low, low);
            if (!nz) continue;
            alignas(64) uint64_t lw[8]; _mm512_store_si512((Z*)lw, low);
            for (; nz; nz &= nz - 1) { int j = __builtin_ctz(nz);
                for (uint64_t y = lw[j]; y; y &= y - 1) {
                    int k = w * 512 + j * 64 + __builtin_ctzll(y);
                    Z rem = _mm512_andnot_si512(falseP, cm.p[k]);
                    __mmask8 rz = _mm512_test_epi64_mask(rem, rem);
                    int l = -1;
                    if (rz) { alignas(64) uint64_t rw[8]; _mm512_store_si512((Z*)rw, rem); int h = __builtin_ctz(rz); l = h * 64 + __builtin_ctzll(rw[h]); }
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
        n = n_; ne = ne_; nv = 0; var = v; ok = true; tn = qh = pq = 0; blk.clear(); le.clear(); nc = zw = 0; cp.clear(); clit.clear(); nextReduce = redFirst; nRed = 0; lim.clear(); ar.clear(); inc = 1;
        conflicts = decisions = props = 0;
        for (int u = 0; u < n; u++) { G[u] = base[u] = adj[u]; av[u] = 0; }
        ensure(ne);
        for (int u = 0; u < n; u++) for (int w = u + 1; w < n; w++) if (int x = var[u][w]) {
            eu[x] = u; ev[x] = w; av[u] |= 1u << w; av[w] |= 1u << u;
        }
    }
    void ensure(int k) {
        if (k >= MV) { fprintf(stderr, "mini: too many variables\n"); abort(); }
        if ((int)ws.size() < 2 * k + 2) ws.resize(2 * k + 2);
        for (int x = nv + 1; x <= k; x++) {
            val[2 * x] = val[2 * x + 1] = 0; phase[x] = 1; seen[x] = 0; act[x] = 0;
            ws[2 * x].clear(); ws[2 * x + 1].clear();
        }
        if (k > nv) nv = k;
    }
    void enq(int l, int r) {
        int x = l >> 1;
        val[l] = 1; val[l ^ 1] = -1; level[x] = lim.size(); reason[x] = r; trail[tn++] = l;
        if ((l & 1) && x <= ne) { av[eu[x]] &= ~(1u << ev[x]); av[ev[x]] &= ~(1u << eu[x]); }
    }
    void attach(int c) {
        int16_t* p = &ar[c];
        ws[p[1]].push_back({c, p[2]}); ws[p[2]].push_back({c, p[1]});
    }
    int store(const std::vector<int>& c) {
        if (ar.size() + c.size() + 1 > (size_t)INT32_MAX || c.size() > INT16_MAX) { fprintf(stderr, "mini: clause arena full\n"); abort(); }   // offsets are int
        int r = ar.size(); ar.push_back(c.size()); ar.insert(ar.end(), c.begin(), c.end()); return r;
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
    void path(int x, int y, int p, int q, std::vector<int>& o) {
        if (!(base[x] >> p & 1)) o.push_back(2 * var[x][p] + 1);
        if (p != q && !(base[p] >> q & 1)) o.push_back(2 * var[p][q] + 1);
        if (!(base[q] >> y & 1)) o.push_back(2 * var[q][y] + 1);
    }
#define BITS(b, m) for (uint32_t b##_ = (m), b; b##_ && ((b = __builtin_ctz(b##_)), true); b##_ &= b##_ - 1)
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
            }
            qh++;
            if ((l >> 1) <= ne && zw && !((l & 1) ? posFalse(l >> 1) : posTrue(l >> 1))) return false;
            int f = l ^ 1;                            // literal that became false
            std::vector<W>& w = ws[f];
            W *i = w.data(), *j = i, *e = i + w.size();
            for (; i != e;) {
                if (val[i->b] > 0) { *j++ = *i++; continue; }
                int c = i->c; int16_t* p = &ar[c + 1]; int sz = p[-1];
                if (p[0] == f) { p[0] = p[1]; p[1] = f; }
                int first = p[0]; i++;
                if (val[first] > 0) { *j++ = {c, first}; continue; }
                int k = 2;
                for (; k < sz; k++) if (val[p[k]] >= 0) break;
                if (k < sz) { p[1] = p[k]; p[k] = f; ws[p[1]].push_back({c, first}); continue; }
                *j++ = {c, first};
                if (val[first] < 0) {
                    while (i != e) *j++ = *i++;
                    w.resize(j - w.data());
                    cc.assign(p, p + sz);
                    return false;
                }
                enq(first, c);
            }
            w.resize(j - w.data());
        }
        return true;
    }
    void cancel(int lv) {
        if ((int)lim.size() <= lv) return;
        int t0 = lim[lv];
        for (int t = tn - 1; t >= t0; t--) {
            int l = trail[t], x = l >> 1;
            val[l] = val[l ^ 1] = 0; if (saveP) phase[x] = !(l & 1);
            if (x <= ne) {
                int u = eu[x], v = ev[x];
                if (l & 1) { av[u] |= 1u << v; av[v] |= 1u << u; }
                else if (t < qh) { G[u] &= ~(1u << v); G[v] &= ~(1u << u); }
            }
        }
        if (zw) restore(lv);
        tn = t0; if (qh > t0) qh = t0; if (pq > t0) pq = t0; lim.resize(lv);
    }
    void bump(int x) { if ((act[x] += inc) > 1e30f) { for (int i = 1; i <= nv; i++) act[i] *= 1e-30f; inc *= 1e-30f; } }
    std::vector<int> tmp;
    const std::vector<int>& why(int x) {              // false literals implying x
        tmp.clear();
        int r = reason[x];
        if (r >= 0) { int16_t* p = &ar[r]; for (int k = 1; k <= p[0]; k++) if (p[k] >> 1 != x) tmp.push_back(p[k]); }
        else if (r <= CBASE) { r = CBASE - r; for (int i = cp[r]; i < cp[r + 1]; i++) if (clit[i] != x) tmp.push_back(2 * clit[i]); }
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
        learnt.assign(1, 0);
        int cnt = 0, idx = tn - 1, x = 0;
        static std::vector<int> cl; cl.clear();
        const std::vector<int>* s = &cc;
        for (;;) {
            for (int l : *s) {
                int y = l >> 1;
                if (seen[y] || !level[y]) continue;
                seen[y] = 1; cl.push_back(y); bump(y);
                if (level[y] == ml) cnt++; else learnt.push_back(l);
            }
            while (!seen[trail[idx] >> 1]) idx--;
            x = trail[idx--] >> 1;
            if (!--cnt) break;
            s = &why(x);
        }
        learnt[0] = trail[idx + 1] ^ 1;
        // local minimisation
        size_t k = 1;
        for (size_t i = 1; i < learnt.size(); i++) {
            int y = learnt[i] >> 1; bool red = reason[y] != NOREASON;
            if (red) for (int l : why(y)) if (!seen[l >> 1] && level[l >> 1]) { red = false; break; }
            if (!red) learnt[k++] = learnt[i];
        }
        learnt.resize(k);
        for (int y : cl) seen[y] = 0;
        inc *= 1.0f / decay;
        if (learnt.size() == 1) { cancel(0); enq(learnt[0], NOREASON); return true; }
        size_t m = 1;
        for (size_t i = 2; i < learnt.size(); i++) if (level[learnt[i] >> 1] > level[learnt[m] >> 1]) m = i;
        std::swap(learnt[1], learnt[m]);
        int lbd = 0; st++;
        for (int l : learnt) if (stamp[level[l >> 1]] != st) { stamp[level[l >> 1]] = st; lbd++; }
        cancel(level[learnt[1] >> 1]);
        int c = store(learnt); attach(c); le.push_back({c, lbd}); enq(learnt[0], c);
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
        for (int x = 1; x <= nv; x++) ws[2 * x].clear(), ws[2 * x + 1].clear();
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
        cc = c;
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
    int pick() {
        float b = -1; int x = 0;
        for (int i = 1; i <= nv; i++) if (!val[2 * i] && act[i] > b) { b = act[i]; x = i; }
        return x;
    }
    // library graph through a new edge of the current graph?  fills pc
    bool pattern() {
        bool set = false;
        for (; pq < tn; pq++) {
            int l = trail[pq], x = l >> 1; if ((l & 1) || x > ne) continue;
            if (!set) { tr->setGraph(G, n); set = true; }
            int r = tr->find(eu[x], ev[x]);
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
            int x = pick();
            if (!x) return 10;
            decisions++;
            if (zw) save();
            lim.push_back(tn); enq(phase[x] ? 2 * x : 2 * x + 1, NOREASON);
        }
    }
    unsigned long long nextRestart = 0, restartInt = 1000000000;
};

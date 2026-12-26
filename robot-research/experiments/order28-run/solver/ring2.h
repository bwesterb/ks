// RING(2) in ANY mode (pure embeddability, sound for every subgraph), after agent R2's ring.cpp (MODE 16, K = 2 with fallback K = 1).
// find(): first dead anchor (r, a, b); dead(): one anchor again, for shrinking.
#pragma once
#include <cstdint>
#include <cstring>
#include <cstdio>
#include <algorithm>
#include "vec.h"
struct Ring2 {
    typedef uint64_t u64;
    u64 comp[3][64]; int n; uint32_t G[32]; long nodes, LIMIT = 2000;
    Ring2() { for (int K = 1; K <= 2; K++) { int P = 8 * K, Q = 2 * K, NL = P + 4 * K;
        for (int l = 0; l < NL; l++) { comp[K][l] = 0; for (int m = 0; m < NL; m++) { bool ok;
            if (l < P && m < P) { int d = ((m - l) % P + P) % P; if (!(l & 1) && !(m & 1)) ok = d > Q && d < 3 * Q; else if ((l & 1) && (m & 1)) ok = d >= Q && d <= 3 * Q; else ok = d >= Q + 1 && d <= 3 * Q - 1; }
            else if (l < P || m < P) { int p = l < P ? l : m, d = (l < P ? m : l) - P; ok = ((p - d - Q) % (2 * Q) + 2 * Q) % (2 * Q) == 0; }
            else { int d = l - P, e = m - P; ok = ((e - d - Q) % (2 * Q) + 2 * Q) % (2 * Q) == 0; }
            if (ok) comp[K][l] |= 1ull << m; } } } }
    // Domains are 32 words of at most 24 labels.  The closure under prop is unique (monotone deletions), so the order of
    // the deletions is free: verdict and number of nodes are those of the plain version (kbtest/src/ring2.h).
    struct alignas(64) D { Y v[2]; uint32_t& operator[](int i) { return ((uint32_t*)this)[i]; } uint32_t operator[](int i) const { return ((const uint32_t*)this)[i]; } } __attribute__((may_alias));
    uint32_t tb[3][3][256]; bool tabs = false;            // union of comp over the labels of one byte
    void tables() { tabs = true; for (int k = 1; k <= 2; k++) for (int y = 0; y < 3; y++) for (int x = 0; x < 256; x++) { uint32_t o = 0;
        for (int i = 0; i < 8; i++) if (x >> i & 1 && 8 * y + i < 12 * k) o |= comp[k][8 * y + i]; tb[k][y][x] = o; } }
    int K, P, Q;
    uint32_t okOf(uint32_t x) const { return tb[K][0][x & 255] | tb[K][1][x >> 8 & 255] | tb[K][2][x >> 16 & 255]; }
    bool prop(D& d, int r, uint32_t todo) {
        const uint32_t all = n == 32 ? ~0u : (1u << n) - 1, evenDir = 0x55555555u << P;
#ifdef __AVX512F__
        // all changed vertices at once: their deletions are collected from one state, then applied together
        while (todo) { __m512i t0 = _mm512_setzero_si512(), t1 = t0;
            for (uint32_t q = todo; q; q &= q - 1) { const int v = __builtin_ctz(q); const uint32_t x = d[v]; if (!x) return false;
                const uint32_t ok = okOf(x), nb = G[v] & ~(1u << r);
                const __m512i no = _mm512_set1_epi32(~ok); t0 = _mm512_mask_or_epi32(t0, (__mmask16)nb, t0, no); t1 = _mm512_mask_or_epi32(t1, (__mmask16)(nb >> 16), t1, no);
                if (!(x & (x - 1)) && (x & evenDir)) { const uint32_t om = all & ~(1u << v | 1u << r); const __m512i on = _mm512_set1_epi32(x);   // an axis position is taken by one vertex only
                    t0 = _mm512_mask_or_epi32(t0, (__mmask16)om, t0, on); t1 = _mm512_mask_or_epi32(t1, (__mmask16)(om >> 16), t1, on); } }
            const __m512i a0 = (__m512i)d.v[0], a1 = (__m512i)d.v[1], b0 = _mm512_andnot_si512(t0, a0), b1 = _mm512_andnot_si512(t1, a1);
            const __mmask16 c0 = _mm512_test_epi32_mask(a0, t0), c1 = _mm512_test_epi32_mask(a1, t1);
            d.v[0] = (Y)b0; d.v[1] = (Y)b1;
            if (_mm512_mask_testn_epi32_mask(c0, b0, b0) | _mm512_mask_testn_epi32_mask(c1, b1, b1)) return false;
            todo = c0 | (uint32_t)c1 << 16; }
#else
        while (todo) { int v = __builtin_ctz(todo); todo &= todo - 1; const uint32_t x = d[v]; if (!x) return false;
            const uint32_t ok = okOf(x), one = !(x & (x - 1)) ? x & evenDir : 0; uint32_t ch = 0;
            if (one) for (uint32_t m = all & ~(1u << v | 1u << r); m; m &= m - 1) { int w = __builtin_ctz(m); if (d[w] & one) { ch |= 1u << w; if (!(d[w] &= ~one)) return false; } }
            if (ok != (1u << 12 * K) - 1) for (uint32_t m = G[v] & ~(1u << r); m; m &= m - 1) { int w = __builtin_ctz(m); if (d[w] & ~ok) { ch |= 1u << w; if (!(d[w] &= ok)) return false; } }
            todo |= ch; }
#endif
        return true;
    }
    D sol;                                                // the full assignment behind the last verdict 1
    int branchAt(const D& d) const {                      // smallest domain of at least two labels, lowest vertex; -1: none
#if defined(__AVX512F__) && defined(__AVX512VPOPCNTDQ__)
        const __m512i id = _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0), two = _mm512_set1_epi32(2); __m512i b = _mm512_set1_epi32(99 << 5);
        for (int h = 0; h < 2; h++) { __m512i c = _mm512_popcnt_epi32((__m512i)d.v[h]);
            b = _mm512_mask_min_epi32(b, _mm512_cmpge_epi32_mask(c, two), b, _mm512_or_si512(_mm512_slli_epi32(c, 5), _mm512_add_epi32(id, _mm512_set1_epi32(16 * h)))); }
        int x = _mm512_reduce_min_epi32(b); return x == 99 << 5 ? -1 : x & 31;
#else
        int best = -1, bs = 99; for (int v = 0; v < n; v++) { uint32_t x = d[v]; if (!(x & (x - 1))) continue; int c = __builtin_popcount(x); if (c < bs) { bs = c; best = v; } }
        return best;
#endif
    }
    int solve(D& d, int r, uint32_t todo) {
        if (++nodes > LIMIT) return -1;
        if (!prop(d, r, todo)) return 0;
        int best = branchAt(d);
        if (best < 0) { sol = d; return 1; }
        for (uint32_t x = d[best]; x; x &= x - 1) { D e = d; e[best] = x & -x; int s = solve(e, r, 1u << best); if (s) return s; }
        return 0;
    }
    void setK(int k) { if (!tabs) tables(); K = k; P = 8 * K; Q = 2 * K; }
    uint32_t others(int r) const { return (n == 32 ? ~0u : (1u << n) - 1) & ~(1u << r); }
    void domains(D& d, int r) {                           // before a and b are placed
        const uint32_t all = ((1u << 4 * K) - 1) << P, off = (1u << P) - 1; memset(&d, 0, sizeof d);
        for (int v = 0; v < n; v++) d[v] = (G[r] >> v & 1) ? all : off | all;
        d[r] = 0;
    }
    // a at direction 0 and b at direction 2, their common neighbours with r a quarter turn further; later ones overwrite
    uint32_t place(D& d, int r, int a, int b) const {     // returns the vertices placed
        int c[2] = {a, b}, dir[2] = {0, 2}; uint32_t t = 0;
        for (int j = 0; j < 2; j++) { d[c[j]] = 1u << (P + dir[j]); t |= 1u << c[j]; for (uint32_t m = G[c[j]] & G[r]; m; m &= m - 1) { d[__builtin_ctz(m)] = 1u << (P + (dir[j] + Q) % (4 * K)); t |= m & -m; } }
        return t;
    }
    int anchor(int k, int r, int a, int b) {
        setK(k); D d; domains(d, r); place(d, r, a, b);
        nodes = 0; return solve(d, r, others(r));
    }
    bool dead(int r, int a, int b) { return anchor(2, r, a, b) == 0 && anchor(1, r, a, b) == 0; }
    // RING(1) with the colouring requirements (R4), (R5) of balance/R2/PROOF.md, labels for FIXED BASES (ring.cpp MODE 3).
    // Sound only for graphs whose triangles are exactly the bases of the wanted system.
    const uint32_t* bs = nullptr; int nb = 0; u64 rq[24]; int nrq = 0, kq = 1;       // allowed positions of a witness, per requirement
    bool wit(const u64* d, int r, bool leaf) {
        for (int q = 0; q < nrq; q++) { bool f = false;
            for (int i = 0; i < nb && !f; i++) { if (bs[i] >> r & 1) continue; bool g = true;
                for (uint32_t m = bs[i]; m; m &= m - 1) { u64 x = d[__builtin_ctz(m)]; if (leaf ? (x & ~rq[q]) != 0 : !(x & rq[q])) { g = false; break; } } f = g; }
            if (!f) return false; }
        return true;
    }
    bool prop0(u64* d, int r, uint32_t todo) {
        while (todo) { int v = __builtin_ctz(todo); todo &= todo - 1; if (!d[v]) return false;
            u64 ok = 0; for (u64 x = d[v]; x; x &= x - 1) ok |= comp[kq][__builtin_ctzll(x)];
            for (uint32_t m = G[v] & ~(1u << r); m; m &= m - 1) { int w = __builtin_ctz(m); if (d[w] & ~ok) { d[w] &= ok; if (!d[w]) return false; todo |= 1u << w; } } }
        return true;
    }
    int solveQ(u64* d, int r, uint32_t todo) {
        if (++nodes > LIMIT) return -1;
        if (!prop0(d, r, todo) || !wit(d, r, false)) return 0;
        int best = -1, bs_ = 99; for (int v = 0; v < n; v++) if (v != r) { int c = __builtin_popcountll(d[v]); if (c > 1 && c < bs_) { bs_ = c; best = v; } }
        if (best < 0) return wit(d, r, true);
        for (u64 x = d[best]; x; x &= x - 1) { u64 e[32]; memcpy(e, d, sizeof(u64) * n); e[best] = x & -x; int s = solveQ(e, r, 1u << best); if (s) return s; }
        return 0;
    }
    bool deadQ(int r, int a) {
        const u64 off = 255, odd = 0xA00; u64 d[32];    // positions 0..7, directions 8..11
        for (int v = 0; v < n; v++) d[v] = (G[r] >> v & 1) ? odd : off | odd;
        d[r] = 0; d[a] = 1u << 8; bool partner = false;
        for (uint32_t m = G[a] & G[r]; m; m &= m - 1) { d[__builtin_ctz(m)] = 1u << 10; partner = true; }
        nrq = 0; auto add = [&](int p, int q) { u64 f = 0; for (; p <= q; p++) f |= 1u << (p & 7); rq[nrq++] = off & ~f; };
        for (int m = 0; m < 4; m++) { if (!partner) add(2 * m, 2 * m + 2); add(2 * m + 1, 2 * m + 2); add(2 * m, 2 * m + 1); }
        nodes = 0; return solveQ(d, r, ((1ull << n) - 1) & ~(1u << r)) == 0;
    }
    // N01: RING(2) with requirements at a path a-r-b (a, b not joined), FIXED BASES labels (ring.cpp K = 2, MODE 3)
    bool deadQ2(int r, int a, int b) {
        const u64 off = 0xFFFF, odd = 0xAAull << 16; u64 d[32]; kq = 2;
        for (int v = 0; v < n; v++) d[v] = (G[r] >> v & 1) ? odd : off | odd;
        d[r] = 0; d[a] = 1ull << 16; d[b] = 1ull << 18; bool pa = false, pb = false;
        for (uint32_t m = G[a] & G[r]; m; m &= m - 1) { d[__builtin_ctz(m)] = 1ull << 20; pa = true; }
        for (uint32_t m = G[b] & G[r]; m; m &= m - 1) { d[__builtin_ctz(m)] = 1ull << 22; pb = true; }
        nrq = 0; auto add = [&](int p, int q) { u64 f = 0; for (; p <= q; p++) f |= 1ull << (p & 15); rq[nrq++] = off & ~f; };
        for (int j = 0; j < 2; j++) { int e = 2 * j; bool pt = j ? pb : pa;
            for (int m = 0; m < 4; m++) { if (!pt) add(e + 4 * m, e + 4 * m + 4); add(e + 4 * m + 1, e + 4 * m + 4); add(e + 4 * m, e + 4 * m + 3); } }
        nodes = 0; bool z = solveQ(d, r, ((1ull << n) - 1) & ~(1u << r)) == 0; kq = 1; return z;
    }
    // V5: the same two tests (same labels, same requirements, so the same verdict whenever both searches finish), searched by
    // witnesses: a requirement that is still open takes one of its candidate bases (domains cut to the allowed positions),
    // closure with the vector prop(), and the plain label search only when every requirement has its witness.
    // k = 1: edge r-a (b = a).  k = 2: path a-r-b.  Returns 0 dead, 1 labelling found, -1 limit.
    int fast = 0; alignas(64) uint32_t rw[32] = {}; int nrw = 0; unsigned long long nW = 0, nWnodes = 0, nWroot = 0, nWlim = 0;
    uint32_t wb[32]; int nwb = 0;                         // bases without r and without a neighbour of r
    int solveW(D& d, int r, uint32_t todo, uint32_t open) {
        if (++nodes > LIMIT) return -1;
        int bq, bc; uint32_t bcand;
        for (;;) {                                        // closure, then requirements with one candidate base are forced
            if (!prop(d, r, todo)) return 0;
            bq = -1; bc = 99; bcand = 0;
#ifdef __AVX512F__
            {   // all requirements against one base at a time: 24 masks in two vectors
                const __m512i f0 = _mm512_load_si512((const void*)rw), f1 = _mm512_load_si512((const void*)(rw + 16)); __m512i c0 = _mm512_setzero_si512(), c1 = c0; uint32_t sat = 0;
                for (int i = 0; i < nwb; i++) { const uint32_t m = wb[i]; const int x = __builtin_ctz(m), y = __builtin_ctz(m & (m - 1)), z = 31 - __builtin_clz(m);
                    const __m512i dx = _mm512_set1_epi32(d[x]), dy = _mm512_set1_epi32(d[y]), dz = _mm512_set1_epi32(d[z]), du = _mm512_or_si512(dx, _mm512_or_si512(dy, dz)), bit = _mm512_set1_epi32(1u << i);
                    const __mmask16 k0 = _mm512_test_epi32_mask(dx, f0) & _mm512_test_epi32_mask(dy, f0) & _mm512_test_epi32_mask(dz, f0);
                    const __mmask16 k1 = _mm512_test_epi32_mask(dx, f1) & _mm512_test_epi32_mask(dy, f1) & _mm512_test_epi32_mask(dz, f1);
                    sat |= (uint32_t)(k0 & _mm512_testn_epi32_mask(du, _mm512_andnot_si512(f0, du))) | (uint32_t)(k1 & _mm512_testn_epi32_mask(du, _mm512_andnot_si512(f1, du))) << 16;
                    c0 = _mm512_mask_or_epi32(c0, k0, c0, bit); c1 = _mm512_mask_or_epi32(c1, k1, c1, bit); }
                open &= ~sat; alignas(64) uint32_t cv[32]; _mm512_store_si512((void*)cv, c0); _mm512_store_si512((void*)(cv + 16), c1);
                for (uint32_t o = open; o; o &= o - 1) { const int q = __builtin_ctz(o); const uint32_t cand = cv[q]; if (!cand) return 0;
                    const int c = __builtin_popcount(cand); if (c < bc) { bc = c; bq = q; bcand = cand; if (c == 1) break; } }
            }
#else
            for (uint32_t o = open; o; o &= o - 1) { const int q = __builtin_ctz(o); const uint32_t f = rw[q]; uint32_t cand = 0; bool sat = false;
                for (int i = 0; i < nwb; i++) { const uint32_t m = wb[i]; const int x = __builtin_ctz(m), y = __builtin_ctz(m & (m - 1)), z = 31 - __builtin_clz(m);
                    const uint32_t dx = d[x], dy = d[y], dz = d[z];
                    if (!(dx & f) || !(dy & f) || !(dz & f)) continue;
                    if (!((dx | dy | dz) & ~f)) { sat = true; break; }
                    cand |= 1u << i; }
                if (sat) { open &= ~(1u << q); continue; }
                if (!cand) return 0;
                const int c = __builtin_popcount(cand); if (c < bc) { bc = c; bq = q; bcand = cand; if (c == 1) break; } }
#endif
            if (bc != 1) break;
            const uint32_t m = wb[__builtin_ctz(bcand)], f = rw[bq]; todo = 0; open &= ~(1u << bq);
            for (uint32_t q = m; q; q &= q - 1) { const int w = __builtin_ctz(q); if (d[w] & ~f) { d[w] &= f; todo |= 1u << w; } }
        }
        const int best = branchAt(d);
        if (bq < 0 && best < 0) return 1;
        if (best >= 0 && (bq < 0 || __builtin_popcount(d[best]) < bc + wbias)) {
            for (uint32_t x = d[best]; x; x &= x - 1) { D e = d; e[best] = x & -x; int s = solveW(e, r, 1u << best, open); if (s) return s; }
            return 0; }
        const uint32_t f = rw[bq];
        for (; bcand; bcand &= bcand - 1) { const uint32_t m = wb[__builtin_ctz(bcand)]; D e = d; uint32_t t = 0;
            for (uint32_t q = m; q; q &= q - 1) { const int w = __builtin_ctz(q); if (e[w] & ~f) { e[w] &= f; t |= 1u << w; } }
            int s = solveW(e, r, t, open & ~(1u << bq)); if (s) return s; }
        return 0;
    }
    int wbias = 0, ph = 0; unsigned long long st[2][3][2] = {}; const uint32_t* base = nullptr;
    int anchorW(int k, int r, int a, int b) {
        setK(k); D d; memset(&d, 0, sizeof d);
        const uint32_t off = (1u << P) - 1, odd = (0xAAAAAAAAu & ((1u << 4 * K) - 1)) << P;
        for (int v = 0; v < n; v++) d[v] = (G[r] >> v & 1) ? odd : off | odd;
        d[r] = 0; int c[2] = {a, b}; bool pt[2] = {false, false};
        for (int j = 0; j < k; j++) d[c[j]] = 1u << (P + 2 * j);
        for (int j = 0; j < k; j++) for (uint32_t m = G[c[j]] & G[r]; m; m &= m - 1) { d[__builtin_ctz(m)] = 1u << (P + 2 * j + Q); pt[j] = true; }
        nrw = 0; auto add = [&](int p, int q) { uint32_t f = 0; for (; p <= q; p++) f |= 1u << (p & (P - 1)); rw[nrw++] = off & ~f; };
        for (int j = 0; j < k; j++) { const int e = 2 * j;
            for (int m = 0; m < 4; m++) { if (!pt[j]) add(e + Q * m, e + Q * m + Q); add(e + Q * m + 1, e + Q * m + Q); add(e + Q * m, e + Q * m + Q - 1); } }
        nwb = 0; for (int i = 0; i < nb; i++) if (!(bs[i] & (G[r] | 1u << r))) wb[nwb++] = bs[i];
        nodes = 0; nW++; int s = solveW(d, r, others(r), (1u << nrw) - 1); nWnodes += nodes; if (s < 0) nWlim++; st[ph][s + 1][0]++; st[ph][s + 1][1] += nodes; if (ph == 0 && s == 0 && getenv("V5STAT")) fprintf(stderr, "HIT added=%d degR=%d addR=%d nwb=%d partner=%d\n", int(!(base[r] >> a & 1)), __builtin_popcount(G[r]), __builtin_popcount(G[r] & ~base[r]), nwb, int(pt[0])); return s;
    }
    unsigned long long chkSame = 0, chkDiff = 0, chkUnd = 0;
    int oldX(int r, int a, int b) { bool z = a == b ? deadQ(r, a) : deadQ2(r, a, b); return z ? 0 : nodes > LIMIT ? -1 : 1; }
    bool deadX(int r, int a, int b) { if (fast == 2) { int x = anchorW(a == b ? 1 : 2, r, a, b), y = oldX(r, a, b); if (x < 0 || y < 0) chkUnd++; else if (x == y) chkSame++; else { chkDiff++; fprintf(stderr, "V5 DIFF r=%d a=%d b=%d new=%d old=%d\n", r, a, b, x, y); } return x == 0; }
        if (fast) return anchorW(a == b ? 1 : 2, r, a, b) == 0; return a == b ? deadQ(r, a) : deadQ2(r, a, b); }
    int wmax = 99; bool skipR(int r) const { if (wmax >= 99) return false; int c = 0; for (int i = 0; i < nb; i++) c += !(bs[i] & (G[r] | 1u << r)); return c > wmax; }
    // an anchor that was alive is tested again only after 1, 3, 7, ... pmax - 1 passes; a dead one at once (skipping a test is always allowed)
    struct W { uint8_t per, wait; }; W wt1[32][32], wt2[32][32][32]; int pmax = 1;
    void resetW() { if (pmax > 1) { memset(wt1, 0, sizeof wt1); memset(wt2, 0, sizeof wt2); } firstQ = firstQ2 = 0; }
    bool due(W& w) { if (w.wait) { w.wait--; return false; } return true; }
    bool back(W& w, bool dead) { if (pmax > 1) { if (dead) w.per = w.wait = 0; else { w.per = w.per ? std::min<int>(2 * w.per, pmax) : 2; w.wait = w.per - 1; } } return dead; }
    int firstQ2 = 0; unsigned long long nQ2 = 0;
    bool findQ2() {
        for (int i = 0; i < n; i++) { int r = (firstQ2 + i) % n;
            if (skipR(r)) continue;
            for (uint32_t m = G[r]; m; m &= m - 1) { int a = __builtin_ctz(m); for (uint32_t k = m & (m - 1) & ~G[a]; k; k &= k - 1) { int b = __builtin_ctz(k);
                if (due(wt2[r][a][b]) && back(wt2[r][a][b], deadX(r, a, b))) { R = firstQ2 = r; A = a; B = b; nQ2++; return true; } } } }
        return false;
    }
    int firstQ = 0;
    bool findQ() {
        for (int i = 0; i < n; i++) { int r = (firstQ + i) % n;
            if (skipR(r)) continue;
            for (uint32_t m = G[r]; m; m &= m - 1) if (due(wt1[r][__builtin_ctz(m)]) && back(wt1[r][__builtin_ctz(m)], deadX(r, __builtin_ctz(m), __builtin_ctz(m)))) { R = firstQ = r; A = B = __builtin_ctz(m); return true; } }
        return false;
    }
    int R, A, B, first = 0; unsigned long long nFull = 0, nShared = 0;
    // A solution (K = 2) for one anchor at r answers others: rotations by an even number of directions and reflections are
    // symmetries of comp and of the axis rule, so every two neighbours of r on axis directions a quarter turn apart (labels
    // 2 apart) can be moved to 0 and 2, and two joined ones (4 apart) to 6 and 2, where place() puts them.
    // Such an anchor has a solution, so the plain search says 1 or -1 there, never 0: it is not dead.  done[x]: the y answered.
    void share(int r, uint32_t* done) const {
        int at[4] = {-1, -1, -1, -1};
        for (uint32_t m = G[r]; m; m &= m - 1) { int v = __builtin_ctz(m), l = __builtin_ctz(sol[v]) - 16; if (!(l & 1)) at[l >> 1] = v; }
        for (int k = 0; k < 4; k++) { int x = at[k], y = at[(k + 1) & 3], z = at[(k + 2) & 3]; if (x < 0) continue;
            if (y >= 0) { done[x] |= 1u << y; done[y] |= 1u << x; }
            if (z >= 0 && (G[x] >> z & 1)) { done[x] |= 1u << z; done[z] |= 1u << x; } }
    }
    bool find() {                                     // starts at the centre that was dead last time
        for (int v = n; v < 32; v++) G[v] = 0;
        for (int i = 0; i < n; i++) { int r = (first + i) % n; int stR = 0; D dr;       // dr: closure without a and b (K = 2); 1 there, 2 empty
            uint32_t done[32] = {0};
            for (uint32_t m = G[r]; m; m &= m - 1) { const int a = __builtin_ctz(m); int stA = 0; D da;   // da: closure with a placed
                for (uint32_t m2 = m & (m - 1); m2; m2 &= m2 - 1) { const int b = __builtin_ctz(m2); const uint32_t j = G[a] >> b & 1;
                    if (done[a] >> b & 1) { nShared++; continue; }
                    nFull++; setK(2);
                    if (!stR) { domains(dr, r); stR = prop(dr, r, others(r)) ? 1 : 2; }
                    int v = 0;
                    if (stR == 1) {
                        // the domains of the anchor are contained in the closed ones used, so the closure is that of the intersection
                        D d = dr;
                        if (!j) {
                            if (!stA) { da = dr; uint32_t t = 1u << a; da[a] &= 1u << P; for (uint32_t q = G[a] & G[r]; q; q &= q - 1) { da[__builtin_ctz(q)] &= 1u << (P + Q); t |= q & -q; } stA = prop(da, r, t) ? 1 : 2; }
                            if (stA == 1) d = da;
                        }
                        if (j || stA == 1) {
                            D p; const uint32_t todo = place(p, r, a, b); for (uint32_t q = todo; q; q &= q - 1) { int w = __builtin_ctz(q); d[w] &= p[w]; }
                            nodes = 0; v = solve(d, r, todo);
                        }
                    }
                    if (v == 1) share(r, done);
                    if (v == 0 && anchor(1, r, a, b) == 0) { A = a; B = b; R = first = r; return true; }
                } } }
        return false;
    }
};

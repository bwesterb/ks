// Matching of a few small patterns, anchored at an edge, through a trie of
// extension programs shared by all patterns and anchors.
#include <vector>
#include <cstdint>
#include <algorithm>
#include <map>
#include "vec.h"
#include "plan.h"
#include "plan2.h"
static bool PLAN_TUNED = false;   // -QT: orders of plan2.h
static int LAW = getenv("LAW") ? atoi(getenv("LAW")) : 16;
struct Trie {
    struct Node { uint32_t back; int mindeg, mintri; int pat; std::vector<int> ch; };   // back: positions of earlier neighbours
    std::vector<Node> nd;                       // 0 = after placing the anchor (positions 0,1)
    // flat copy
    struct F { uint32_t back; int8_t mindeg, nb, mintri; int16_t pat; int c0, c1; int8_t b[8]; };
    std::vector<F> fl; int d0 = 9, d1 = 9;
    std::vector<std::vector<std::pair<int,int>>> pe;   // per leaf-pattern: edges in positions (depends on the program)
    static bool autMap(const std::vector<uint32_t>& a, int n, int s, int t, int s2, int t2) {
        std::vector<int> im(n, -1); im[s] = s2; im[t] = t2;
        if (__builtin_popcount(a[s]) != __builtin_popcount(a[s2]) || __builtin_popcount(a[t]) != __builtin_popcount(a[t2])) return false;
        uint32_t used = 1u << s2 | 1u << t2;
        struct R { static bool go(const std::vector<uint32_t>& a, int n, std::vector<int>& im, uint32_t used) {
            int v = -1;                          // next vertex adjacent to a mapped one
            for (int i = 0; i < n && v < 0; i++) if (im[i] < 0) for (int j = 0; j < n; j++) if ((a[i] >> j & 1) && im[j] >= 0) { v = i; break; }
            if (v < 0) return true;
            for (int w = 0; w < n; w++) if (!(used >> w & 1) && __builtin_popcount(a[v]) == __builtin_popcount(a[w])) {
                bool ok = true;
                for (int j = 0; j < n && ok; j++) if (im[j] >= 0 && (a[v] >> j & 1) != (a[w] >> im[j] & 1)) ok = false;
                if (!ok) continue;
                im[v] = w; if (go(a, n, im, used | 1u << w)) return true; im[v] = -1;
            }
            return false; } };
        return R::go(a, n, im, used);
    }
    Trie() { nd.push_back({0, 0, 0, -1, {}}); }
    // the order of plan.h for this pattern and this edge (up to automorphisms), checked; empty if there is none
    static std::vector<int> planned(const std::vector<uint32_t>& a, int s, int t) {
        const int n = a.size(); uint32_t h = 2166136261u; for (uint32_t x : a) h = (h ^ x) * 16777619u;
        const PlanRow* pb = PLAN_TUNED ? PLAN2 : PLAN; const size_t pn = PLAN_TUNED ? sizeof PLAN2 / sizeof *PLAN2 : sizeof PLAN / sizeof *PLAN;
        for (size_t pi = 0; pi < pn; pi++) if (pb[pi].h == h && pb[pi].n == n) { const PlanRow& p = pb[pi];
            std::vector<int> o(p.o, p.o + n); uint32_t in = 0; bool ok = true;
            for (int i = 0; i < n && ok; i++) { if (o[i] < 0 || o[i] >= n || (in >> o[i] & 1) || (i && !(a[o[i]] & in))) ok = false; else in |= 1u << o[i]; }
            if (ok && (autMap(a, n, s, t, o[0], o[1]) || autMap(a, n, s, t, o[1], o[0]))) return o;
        }
        return {};
    }
    // a: adjacency of the (connected) pattern
    bool undirected = false;         // one program per edge, for any(), which starts from both directions of the edge
    Trie* ex = nullptr;              // the programs of any()
    bool extraOnly = false;          // anchors only at edges in no triangle (new edges are in none)
    int split = getenv("SPL") ? atoi(getenv("SPL")) : 0;
    void addPattern(const std::vector<uint32_t>& a) {
        auto tri = [&](int v) { int t = 0; for (size_t w = 0; w < a.size(); w++) if (a[v] >> w & 1) t += __builtin_popcount(a[v] & a[w]); return t / 2; };
        int n = a.size(); std::vector<std::pair<int,int>> reps; for (uint32_t x : a) dmin = std::min(dmin, __builtin_popcount(x));
        for (int s = 0; s < n; s++) for (int t = 0; t < n; t++) if (a[s] >> t & 1) {
            if (extraOnly && (a[s] & a[t])) continue;
            bool dup = false;
            for (auto& r : reps) if (autMap(a, n, r.first, r.second, s, t) || (undirected && autMap(a, n, r.first, r.second, t, s))) { dup = true; break; }
            if (!dup) reps.push_back({s, t});
        }
        for (auto& r : reps) {
            const std::vector<int> want = undirected ? planned(a, r.first, r.second) : std::vector<int>(); if (want.size()) r = {want[0], want[1]};
            std::vector<int> o = {r.first, r.second}; uint32_t done = 1u << r.first | 1u << r.second;
            d0 = std::min(d0, __builtin_popcount(a[o[0]])); d1 = std::min(d1, __builtin_popcount(a[o[1]]));
            int cur = 0;
            while ((int)o.size() < n) {
                int bv = -1; uint32_t bb = 0; int bc = -1;
                for (int v = 0; v < n; v++) if (!(done >> v & 1)) {
                    uint32_t b = 0; for (size_t i = 0; i < o.size(); i++) if (a[v] >> o[i] & 1) b |= 1u << i;
                    if (__builtin_popcount(b) == 0) continue;
                    int la = 0;            // vertices that would then have two placed neighbours
                    for (int w = 0; w < n; w++) if (w != v && !(done >> w & 1) && (a[v] >> w & 1) && (a[w] & done)) la++;
                    int c = __builtin_popcount(b) * 256 + (LAW ? la * LAW : 0) + __builtin_popcount(a[v]);
                    if (c > bc || (c == bc && b < bb)) { bc = c; bb = b; bv = v; }
                }
                if (want.size()) { bv = want[o.size()]; bb = 0; for (size_t i = 0; i < o.size(); i++) if (a[bv] >> o[i] & 1) bb |= 1u << i; }
                int deg = __builtin_popcount(a[bv]), tr = tri(bv), nx = -1;
                for (int c : nd[cur].ch) if (nd[c].back == bb && (nd[c].pat < 0) == ((int)o.size() + 1 < n) && (!split || ((split & 1) == 0 || nd[c].mintri == tr) && ((split & 2) == 0 || nd[c].mindeg == deg))) { nx = c; break; }
                if (nx < 0) { nx = nd.size(); nd.push_back({bb, deg, tr, -1, {}}); nd[cur].ch.push_back(nx); }
                nd[nx].mindeg = std::min(nd[nx].mindeg, deg); nd[nx].mintri = std::min(nd[nx].mintri, tr);
                o.push_back(bv); done |= 1u << bv; cur = nx;
            }
            std::vector<std::pair<int,int>> e;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (a[o[i]] >> o[j] & 1) e.push_back({i, j});
            nd[cur].pat = pe.size(); pe.push_back(e); owner.push_back(np); ord.push_back(o);
        }
        np++; hits.push_back(0);
        if (!undirected) { if (!ex) { ex = new Trie; ex->undirected = true; } ex->extraOnly = extraOnly; ex->addPattern(a); }
    }
    std::vector<int> owner; std::vector<long> hits; int np = 0; std::vector<std::vector<int>> ord;   // per program: position -> pattern vertex (-cert)
    void finish() {                              // breadth first, children contiguous
        fl.clear(); std::vector<int> q = {0};
        for (size_t i = 0; i < q.size(); i++) {
            Node& x = nd[q[i]]; F f; f.back = x.back; f.mindeg = x.mindeg; f.mintri = x.mintri; f.pat = x.pat; f.c0 = q.size(); f.nb = 0;
            for (int k = 0; k < 32; k++) if (x.back >> k & 1) f.b[f.nb++] = k;
            for (int c : x.ch) q.push_back(c);
            f.c1 = q.size(); fl.push_back(f);
        }
        flatten(); if (ex) ex->finish();
    }
    const uint32_t* G; uint32_t ge[12]; int img[32];
    unsigned long long steps = 0;
    void setGraph(const uint32_t* g, int n) {
        // restrict to the core of minimum degree dmin; ge[d]: vertices with at least d neighbours in it
        look = false; uint32_t C = n == 32 ? ~0u : (1u << n) - 1; int cnt[32]; (void)cnt;
        for (int v = n; v < 32; v++) H[v] = 0;
        for (int v = 0; v < n; v++) H[v] = g[v];
#if defined(__AVX512F__) && defined(__AVX512VPOPCNTDQ__)
        const __m512i h0 = _mm512_loadu_si512(H), h1 = _mm512_loadu_si512(H + 16); __m512i c0, c1;
        for (;;) { const __m512i cc = _mm512_set1_epi32(C), dm = _mm512_set1_epi32(dmin);
            c0 = _mm512_popcnt_epi32(_mm512_and_si512(h0, cc)); c1 = _mm512_popcnt_epi32(_mm512_and_si512(h1, cc));
            uint32_t low = C & (_mm512_cmplt_epi32_mask(c0, dm) | (uint32_t)_mm512_cmplt_epi32_mask(c1, dm) << 16);
            if (!low) break;
            C &= ~low; }
        core = C; G = H;
        for (int d = 0; d < 12; d++) { const __m512i dd = _mm512_set1_epi32(d); ge[d] = C & (_mm512_cmpge_epi32_mask(c0, dd) | (uint32_t)_mm512_cmpge_epi32_mask(c1, dd) << 16); }
    }
#else
        for (;;) {
            uint32_t low = 0;
            for (int v = 0; v < 32; v++) cnt[v] = __builtin_popcount(H[v] & C);
            for (int v = 0; v < 32; v++) low |= (uint32_t)(cnt[v] < dmin) << v;
            if (!(low & C)) break;
            C &= ~low;
        }
        core = C; G = H;
        for (int d = 0; d < 12; d++) { uint32_t m = 0; for (int v = 0; v < 32; v++) m |= (uint32_t)(cnt[v] >= d) << v; ge[d] = m & C; }
    }
#endif
    uint32_t gt[8];                              // gt[t]: vertices in at least t triangles; static per structure
    void setTri(const int* t, int n) { look = false; for (int k = 0; k < 8; k++) { gt[k] = 0; for (int v = 0; v < n; v++) gt[k] |= (uint32_t)(t[v] >= k) << v; } }
    uint32_t H[32], core = 0; int dmin = 9; bool look = false;
    // The same search without recursion, on the nodes in depth-first order.  A node has a list of masks to intersect: the
    // neighbours (class 0) of its earlier neighbours, and as a look-ahead, for a vertex w that every leaf below places later as
    // a common neighbour of this vertex and of an earlier position j, the vertices that have a common neighbour with the image of
    // j: through the core (1), through core vertices in a triangle (2), and also of degree 4 (3).  This only cuts branches
    // without a leaf, so the first match found is the same.
    static constexpr int SL = 8, LV = 16;
    struct Nd { uint8_t s[SL]; int16_t sib, pat, sel, end; int8_t pos, ns, nl; int8_t lv[LV]; };   // s: 4 * position + class; sib: next child of the same parent, or -1;
    // end: first node after the subtree; lv: positions up to this one that the subtree looks at
    std::vector<Nd> pr; std::vector<int16_t> par;
    typedef std::map<int, int> Need;                      // position -> class
    static int classOf(const F& f) { return f.mintri >= 1 ? (f.mindeg >= 4 ? 3 : 2) : 1; }
    Need need(int x, int i) const {                       // look-aheads for position i in every path from node x down
        const F& f = fl[x]; Need r; bool one = true;
        for (int c = f.c0; c < f.c1; c++) { Need q = need(c, i); if (one) r = q; else { Need t; for (auto& e : r) { auto k = q.find(e.first); if (k != q.end()) t[e.first] = std::min(e.second, k->second); } r = t; } one = false; }
        if (f.back >> i & 1) for (int j = 0; j < i; j++) if (f.back >> j & 1) r[j] = std::max(r.count(j) ? r[j] : 0, classOf(f));
        return r;
    }
    void put(int x, int i, int up) {
        const F& f = fl[x]; Nd d; d.pos = i; d.pat = f.pat; d.sib = -1; d.sel = f.mindeg * 8 + f.mintri; int k = 0;
        if (f.nb > SL || i > 31 || f.mintri > 7 || f.mindeg > 11 || fl.size() > 32000) { fprintf(stderr, "trie: pattern too large\n"); abort(); }
        for (int j = 0; j < f.nb; j++) d.s[k++] = 4 * f.b[j];
        Need r; bool one = true;
        for (int c = f.c0; c < f.c1; c++) { Need q = need(c, i); if (one) r = q; else { Need t; for (auto& e : r) { auto h = q.find(e.first); if (h != q.end()) t[e.first] = std::min(e.second, h->second); } r = t; } one = false; }
        if (f.pat < 0) for (auto& e : r) if (k < SL) d.s[k++] = 4 * e.first + e.second;
        d.ns = k; while (k < SL) d.s[k++] = 4 * 32;
        const int me = pr.size(); pr.push_back(d); par.push_back(up); int last = -1;
        for (int c = f.c0; c < f.c1; c++) { if (last >= 0) pr[last].sib = pr.size(); last = pr.size(); put(c, i + 1, me); }
        pr[me].end = pr.size(); uint32_t lv = 0; for (size_t c = me + 1; c < pr.size(); c++) for (int j = 0; j < pr[c].ns; j++) lv |= 1u << (pr[c].s[j] >> 2);
        pr[me].nl = 0; for (int j = 0; j <= i; j++) if (lv >> j & 1) { if (pr[me].nl == LV) { fprintf(stderr, "trie: positions\n"); abort(); } pr[me].lv[pr[me].nl++] = j; }
        if (i + 1 >= DP) { fprintf(stderr, "trie: depth\n"); abort(); }
    }
    void flatten() {
        pr.clear(); par.clear(); int last = -1;
        for (int c = fl[0].c0; c < fl[0].c1; c++) { if (last >= 0) pr[last].sib = pr.size(); last = pr.size(); put(c, 2, -1); }
        for (int i = 0; i < 4 * 33; i++) pt[i] = ~0u;
    }
    alignas(64) uint32_t pt[4 * 33];                      // per position: the four masks of its image
    alignas(64) uint32_t R4[32][4]; bool r4 = false;      // per vertex
    static constexpr int DP = 24, CAP = 512;
    uint32_t sg[96];
    void place(int i, int v) { img[i] = v; memcpy(pt + 4 * i, R4[v], 16); }
#ifdef __AVX512F__
    __m512i RT[4][2];                                     // R4 by columns
    void transpose() { const auto& r = RT; r4 = true;
        for (int h = 0; h < 2; h++) {
            __m512i a = _mm512_unpacklo_epi32(r[0][h], r[1][h]), b = _mm512_unpackhi_epi32(r[0][h], r[1][h]), c = _mm512_unpacklo_epi32(r[2][h], r[3][h]), d = _mm512_unpackhi_epi32(r[2][h], r[3][h]);
            __m512i x[4] = {_mm512_unpacklo_epi64(a, c), _mm512_unpackhi_epi64(a, c), _mm512_unpacklo_epi64(b, d), _mm512_unpackhi_epi64(b, d)};
            for (int j = 0; j < 4; j++) { char* o = (char*)R4[16 * h + j];
                _mm_store_si128((__m128i*)o, _mm512_castsi512_si128(x[j])); _mm_store_si128((__m128i*)(o + 64), _mm512_extracti32x4_epi32(x[j], 1));
                _mm_store_si128((__m128i*)(o + 128), _mm512_extracti32x4_epi32(x[j], 2)); _mm_store_si128((__m128i*)(o + 192), _mm512_extracti32x4_epi32(x[j], 3)); } }
    }
    // Is there a match at all?  All partial matches of a node together, 16 at a time, both directions of the edge at once.
    // If the lists would overflow, the search below decides.
    struct alignas(64) Fr { uint32_t col[DP][CAP + 32], fr[CAP + 32]; int cnt; }; Fr* FR = nullptr; unsigned long long nodes = 0;
    int any(int u, int v) {                               // 0 no, 1 yes, 2 the lists overflow
        if (!FR) { FR = (Fr*)aligned_alloc(64, sizeof(Fr) * (DP + 1)); if (!FR) abort(); }
        Fr& f0 = FR[2]; int n0 = 0;
        for (int t = 0; t < 2; t++, std::swap(u, v)) if ((ge[ex->d0] >> u & 1) && (ge[ex->d1] >> v & 1)) { f0.col[0][n0] = u; f0.col[1][n0] = v; f0.fr[n0++] = ~(1u << u | 1u << v); }
        if (!n0) return 0;
        f0.cnt = n0; const Nd* const N = ex->pr.data(); const int nn = ex->pr.size();
        for (int x = 0; x < nn;) {
            const Nd& d = N[x]; const Fr& a = FR[d.pos]; const __m512i sel = _mm512_set1_epi32(sg[d.sel]);
            Fr& o = FR[d.pos + 1]; int m = 0;
            for (int q = 0; q < a.cnt; q += 16) {
                __m512i f = _mm512_load_si512(a.fr + q), k = _mm512_and_si512(f, sel);
                for (int j = 0; j < d.ns; j++) { const int c = d.s[j]; k = _mm512_and_si512(k, _mm512_permutex2var_epi32(RT[c & 3][0], _mm512_load_si512(a.col[c >> 2] + q), RT[c & 3][1])); }
                __mmask16 z = _mm512_test_epi32_mask(k, k); if (a.cnt - q < 16) z &= (1u << (a.cnt - q)) - 1;
                if (d.pat >= 0) { if (z) return 1; continue; }
                while (z) {
                    if (m > CAP) return 2;
                    const __m512i low = _mm512_and_si512(k, _mm512_sub_epi32(_mm512_setzero_si512(), k)), w = _mm512_sub_epi32(_mm512_set1_epi32(31), _mm512_lzcnt_epi32(low));
                    k = _mm512_xor_si512(k, low);
                    for (int j = 0; j < d.nl; j++) { const int p = d.lv[j]; _mm512_storeu_si512(o.col[p] + m, _mm512_maskz_compress_epi32(z, p == d.pos ? w : _mm512_load_si512(a.col[p] + q))); }
                    _mm512_storeu_si512(o.fr + m, _mm512_maskz_compress_epi32(z, _mm512_andnot_si512(low, f)));
                    m += __builtin_popcount(z); z = _mm512_test_epi32_mask(k, k) & z;
                }
            }
            o.cnt = m; x = m ? x + 1 : d.end;
        }
        return 0;
    }
#endif
    void setLook() {                                      // after ge, gt
        const uint32_t via[4] = {0, core, core & gt[1], core & gt[1] & ge[4]};
#ifdef __AVX512F__
        __m512i r[4][2]; r[0][0] = _mm512_loadu_si512(G); r[0][1] = _mm512_loadu_si512(G + 16);
        for (int c = 1; c < 4; c++) r[c][0] = r[c][1] = _mm512_setzero_si512();
        for (uint32_t m = core; m; m &= m - 1) { const int w = __builtin_ctz(m); const __m512i g = _mm512_set1_epi32(G[w]);
            const int c = via[3] >> w & 1 ? 3 : via[2] >> w & 1 ? 2 : 1;
            r[c][0] = _mm512_mask_or_epi32(r[c][0], (__mmask16)G[w], r[c][0], g); r[c][1] = _mm512_mask_or_epi32(r[c][1], (__mmask16)(G[w] >> 16), r[c][1], g); }
        for (int h = 0; h < 2; h++) { r[2][h] = _mm512_or_si512(r[2][h], r[3][h]); r[1][h] = _mm512_or_si512(r[1][h], r[2][h]);
}
        memcpy(RT, r, sizeof r); r4 = false;
#else
        for (int v = 0; v < 32; v++) { R4[v][0] = G[v]; R4[v][1] = R4[v][2] = R4[v][3] = 0; }
        for (uint32_t m = core; m; m &= m - 1) { const int w = __builtin_ctz(m); const uint32_t g = G[w]; __m128i k = _mm_set_epi32(via[3] >> w & 1 ? g : 0, via[2] >> w & 1 ? g : 0, g, 0);
            for (uint32_t q = g; q; q &= q - 1) { __m128i* o = (__m128i*)R4[__builtin_ctz(q)]; _mm_store_si128(o, _mm_or_si128(_mm_load_si128(o), k)); } }
#endif
        for (int d = 0; d < 12; d++) for (int t = 0; t < 8; t++) sg[8 * d + t] = ge[d] & gt[t];
    }
    int go(const std::vector<Nd>& pr, const std::vector<int16_t>& par, uint32_t free) {   // positions 0 and 1 placed
        uint32_t K[34], fr[34]; const Nd* const N = pr.data(); if (pr.empty()) return -1;
        int x = 0, i = 2; fr[2] = free;
        for (;;) {
            const Nd& d = N[x];
            uint32_t k = fr[i] & sg[d.sel] & pt[d.s[0]] & pt[d.s[1]] & pt[d.s[2]] & pt[d.s[3]] & pt[d.s[4]] & pt[d.s[5]] & pt[d.s[6]] & pt[d.s[7]];
            if (k) {
                if (d.pat >= 0) { img[i] = __builtin_ctz(k); steps++; return d.pat; }
            } else {
                for (;;) {                                // next node: a sibling, or the next image of the node above
                    if (N[x].sib >= 0) { x = N[x].sib; break; }
                    x = par[x]; if (x < 0) return -1;
                    i--; k = K[i]; if (k) break;
                }
                if (!k) continue;
            }
            const int v = __builtin_ctz(k); K[i] = k & (k - 1); place(i, v); steps++; fr[i + 1] = fr[i] & ~(1u << v); i++; x++;
        }
    }
    bool hasDeep(int u, int v) {                          // by the search in depth
#ifdef __AVX512F__
        if (!r4) transpose();
#endif
        for (int t = 0; t < 2; t++, std::swap(u, v)) if ((ge[ex->d0] >> u & 1) && (ge[ex->d1] >> v & 1)) { place(0, u); place(1, v); if (go(ex->pr, ex->par, ~(1u << u | 1u << v)) >= 0) return true; }
        return false;
    }
    // is there a library graph containing the edge uv of the current graph?
    bool hasAny(int u, int v) {
        if (!look) { look = true; setLook(); }
#ifdef __AVX512F__
        const int q = any(u, v); if (q < 2) return q;
        return hasDeep(u, v);
#else
        return hasDeep(u, v);
#endif
    }
    // the first one in the order of the programs, or -1; img gives the placement
    int find(int u, int v) {
        if (!hasAny(u, v)) return -1;
#ifdef __AVX512F__
        if (!r4) transpose();
#endif
        for (int t = 0; t < 2; t++, std::swap(u, v)) {
            if (!(ge[d0] >> u & 1) || !(ge[d1] >> v & 1)) continue;
            place(0, u); place(1, v);
            int r = go(pr, par, ~(1u << u | 1u << v)); if (r >= 0) return r;
        }
        return -1;
    }
};

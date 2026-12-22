// Matching of a few small patterns, anchored at an edge, through a trie of
// extension programs shared by all patterns and anchors.
#include <vector>
#include <cstdint>
#include <algorithm>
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
    // a: adjacency of the (connected) pattern
    bool extraOnly = false;          // anchors only at edges in no triangle (new edges are in none)
    int split = getenv("SPL") ? atoi(getenv("SPL")) : 0;
    void addPattern(const std::vector<uint32_t>& a) {
        auto tri = [&](int v) { int t = 0; for (size_t w = 0; w < a.size(); w++) if (a[v] >> w & 1) t += __builtin_popcount(a[v] & a[w]); return t / 2; };
        int n = a.size(); std::vector<std::pair<int,int>> reps; for (uint32_t x : a) dmin = std::min(dmin, __builtin_popcount(x));
        for (int s = 0; s < n; s++) for (int t = 0; t < n; t++) if (a[s] >> t & 1) {
            if (extraOnly && (a[s] & a[t])) continue;
            bool dup = false;
            for (auto& r : reps) if (autMap(a, n, r.first, r.second, s, t)) { dup = true; break; }
            if (!dup) reps.push_back({s, t});
        }
        for (auto& r : reps) {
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
                int deg = __builtin_popcount(a[bv]), tr = tri(bv), nx = -1;
                for (int c : nd[cur].ch) if (nd[c].back == bb && (nd[c].pat < 0) == ((int)o.size() + 1 < n) && (!split || ((split & 1) == 0 || nd[c].mintri == tr) && ((split & 2) == 0 || nd[c].mindeg == deg))) { nx = c; break; }
                if (nx < 0) { nx = nd.size(); nd.push_back({bb, deg, tr, -1, {}}); nd[cur].ch.push_back(nx); }
                nd[nx].mindeg = std::min(nd[nx].mindeg, deg); nd[nx].mintri = std::min(nd[nx].mintri, tr);
                o.push_back(bv); done |= 1u << bv; cur = nx;
            }
            std::vector<std::pair<int,int>> e;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (a[o[i]] >> o[j] & 1) e.push_back({i, j});
            nd[cur].pat = pe.size(); pe.push_back(e); owner.push_back(np);
        }
        np++; hits.push_back(0);
    }
    std::vector<int> owner; std::vector<long> hits; int np = 0;
    void finish() {                              // breadth first, children contiguous
        fl.clear(); std::vector<int> q = {0};
        for (size_t i = 0; i < q.size(); i++) {
            Node& x = nd[q[i]]; F f; f.back = x.back; f.mindeg = x.mindeg; f.mintri = x.mintri; f.pat = x.pat; f.c0 = q.size(); f.nb = 0;
            for (int k = 0; k < 32; k++) if (x.back >> k & 1) f.b[f.nb++] = k;
            for (int c : x.ch) q.push_back(c);
            f.c1 = q.size(); fl.push_back(f);
        }
    }
    const uint32_t* G; uint32_t ge[12]; int img[32];
    unsigned long long steps = 0;
    void setGraph(const uint32_t* g, int n) {
        // restrict to the core of minimum degree dmin; ge[d]: vertices with at least d neighbours in it
        uint32_t C = n == 32 ? ~0u : (1u << n) - 1; int cnt[32];
        for (int v = n; v < 32; v++) H[v] = 0;
        for (int v = 0; v < n; v++) H[v] = g[v];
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
    uint32_t gt[8];                              // gt[t]: vertices in at least t triangles; static per structure
    void setTri(const int* t, int n) { for (int k = 0; k < 8; k++) { gt[k] = 0; for (int v = 0; v < n; v++) gt[k] |= (uint32_t)(t[v] >= k) << v; } }
    uint32_t H[32], core = 0; int dmin = 9;
    int go(int x, int i, uint32_t free) {        // positions 0..i-1 placed
        const F& f = fl[x];
        for (int c = f.c0; c < f.c1; c++) {
            const F& h = fl[c];
            uint32_t k = free & ge[h.mindeg] & gt[(int)h.mintri];
            for (int j = 0; j < h.nb; j++) k &= G[img[(int)h.b[j]]];
            for (; k; k &= k - 1) {
                int v = __builtin_ctz(k); img[i] = v; steps++;
                if (h.pat >= 0) return h.pat;
                int r = go(c, i + 1, free & ~(1u << v)); if (r >= 0) return r;
            }
        }
        return -1;
    }
    // library graph containing the edge uv of the current graph, or -1; img gives the placement
    int find(int u, int v) {
        for (int t = 0; t < 2; t++, std::swap(u, v)) {
            if (!(ge[d0] >> u & 1) || !(ge[d1] >> v & 1)) continue;
            img[0] = u; img[1] = v;
            int r = go(0, 2, ~(1u << u | 1u << v)); if (r >= 0) return r;
        }
        return -1;
    }
};

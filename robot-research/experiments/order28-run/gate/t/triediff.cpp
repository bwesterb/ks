// differential test: old Trie::find against new Trie::any / hasDeep / hasAny / find, plus the 16-graph memory
#include <vector>
#include <cstdint>
#include <algorithm>   // V10: merged ring2.h (V5) includes it; it must come before the namespaces
#include <vector>
#include <map>
#include <string>
#include <algorithm>
#include <map>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <immintrin.h>
namespace OLD {
#include OLDH
}
#include NEWVEC
#include NEWPLAN
namespace NEW {
#include NEWH
}
struct Pat { int nv; std::vector<std::pair<int,int>> e; };
static std::vector<Pat> lib;
int main(int argc, char** argv) {
    const char* fn = argv[1]; int K = atoi(argv[2]); long iters = atol(argv[3]); unsigned seed = atoi(argv[4]); bool extra = argc > 5 && atoi(argv[5]);
    FILE* f = fopen(fn, "r"); int nv, ne;
    while (fscanf(f, "%d %d", &nv, &ne) == 2) { Pat p; p.nv = nv; for (int i = 0; i < ne; i++) { int u, v; if (fscanf(f, "%d-%d", &u, &v) != 2) return 2; p.e.push_back({u, v}); } lib.push_back(p); }
    fclose(f);
    std::vector<int> top = {0,18,17,3,33,1,4,19,47,91,86,21,5,20,45,52,14,59,67,63,23,53,16}; if (K < 23) top.resize(K);
    for (int k = 0; k < K - 23; k++) if (std::find(top.begin(), top.end(), k) == top.end()) top.push_back(k);
    int nplan = 0; OLD::Trie* o = new OLD::Trie; NEW::Trie* w = new NEW::Trie; o->extraOnly = w->extraOnly = extra;
    std::vector<std::vector<uint32_t>> pats;
    for (int t : top) { const Pat& p = lib[t]; std::vector<uint32_t> a(p.nv, 0); for (auto& e : p.e) { a[e.first] |= 1u << e.second; a[e.second] |= 1u << e.first; }
        { int nv = p.nv; std::vector<int> order; uint32_t done = 0;      // the relabelling of kbH.cpp's loadLib
          for (int i = 0; i < nv; i++) { int best = -1, bb = -1, bd = -1; for (int v = 0; v < nv; v++) if (!(done >> v & 1)) { int bk = __builtin_popcount(a[v] & done), d = __builtin_popcount(a[v]); if (bk > bb || (bk == bb && d > bd)) { best = v; bb = bk; bd = d; } } order.push_back(best); done |= 1u << best; }
          std::vector<int> pos(nv); for (int i = 0; i < nv; i++) pos[order[i]] = i; std::vector<uint32_t> b(nv, 0);
          for (int v = 0; v < nv; v++) for (int x = 0; x < nv; x++) if (a[v] >> x & 1) b[pos[v]] |= 1u << pos[x]; a = b;
          int np = 0; uint32_t h = 2166136261u; for (uint32_t x : a) h = (h ^ x) * 16777619u; for (auto& q : PLAN) if (q.h == h && q.n == nv) np++; nplan += np; }
        o->addPattern(a); w->addPattern(a); pats.push_back(a); }
    o->finish(); w->finish();
    fprintf(stderr, "plan rows matching by hash: %d; ", nplan); fprintf(stderr, "old %zu programs %zu nodes; new %zu / %zu; ex %zu / %zu\n", o->pe.size(), o->fl.size(), w->pe.size(), w->fl.size(), w->ex->pe.size(), w->ex->fl.size());
    std::mt19937 rng(seed); long nq = 0, nyes = 0, bad = 0, n2 = 0, memq = 0, memhit = 0, membad = 0;
    static uint32_t mem[512][16][32]; static int mn[512];
    for (long it = 0; it < iters; it++) {
        int n = 20 + rng() % 13; int T = 6 + rng() % 16; uint32_t g[32] = {0}; int tri[32] = {0}; uint32_t base[32] = {0};
        for (int t = 0; t < T; t++) {            // bases sharing at most one ray
            for (int tr = 0; tr < 50; tr++) { int a = rng() % n, b = rng() % n, c = rng() % n; if (a == b || a == c || b == c) continue; if ((g[a] >> b & 1) || (g[a] >> c & 1) || (g[b] >> c & 1)) continue;
                if ((g[a] & g[b]) || (g[a] & g[c]) || (g[b] & g[c])) continue;
                g[a] |= 1u << b | 1u << c; g[b] |= 1u << a | 1u << c; g[c] |= 1u << a | 1u << b; tri[a]++; tri[b]++; tri[c]++; break; } }
        memcpy(base, g, sizeof g);
        int mode = rng() % 4; int extraE = rng() % (mode == 3 ? 60 : 25);
        auto addE = [&](int a, int b, bool strict) { if (a == b || (g[a] >> b & 1)) return; if (strict && (g[a] & g[b])) return; g[a] |= 1u << b; g[b] |= 1u << a; };
        for (int e = 0; e < extraE; e++) addE(rng() % n, rng() % n, mode != 3);
        if (mode >= 1) {                         // plant a pattern, perhaps with one edge missing
            const auto& a = pats[rng() % pats.size()]; int m = a.size(); if (m <= n) { std::vector<int> pm(n); for (int i = 0; i < n; i++) pm[i] = i; std::shuffle(pm.begin(), pm.end(), rng);
                int skip = mode == 2 ? rng() % (m * m) : -1;
                for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) if ((a[i] >> j & 1) && i * m + j != skip) addE(pm[i], pm[j], false); }
            for (int v = 0; v < n; v++) tri[v] = 0;
            if (TRUTH || rng() % 2) { for (int a2 = 0; a2 < n; a2++) for (int b = a2 + 1; b < n; b++) if (g[a2] >> b & 1) for (int c = b + 1; c < n; c++) if ((g[a2] >> c & 1) && (g[b] >> c & 1)) { tri[a2]++; tri[b]++; tri[c]++; } }
            else for (int v = 0; v < n; v++) tri[v] = rng() % 4;
        }
        o->setGraph(g, n); o->setTri(tri, n); w->setGraph(g, n); w->setTri(tri, n);
        int x = 0;
        for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) if (g[u] >> v & 1) { x = (u * 32 + v) % 512;
            if (rng() % 2) std::swap(u, v);
            int r = o->find(u, v); int io[32]; memcpy(io, o->img, sizeof io);
            bool h = w->hasAny(u, v); bool hd = w->hasDeep(u, v);
#ifdef __AVX512F__
            int q = w->any(u, v); if (q == 2) n2++; else if ((q == 1) != (r >= 0)) { bad++; if (bad < 5) fprintf(stderr, "any differs it=%ld u=%d v=%d old=%d any=%d\n", it, u, v, r, q); }
#endif
            int r2 = w->find(u, v);
            nq++; nyes += r >= 0;
            if (h != (r >= 0) || hd != (r >= 0) || r2 != r) { bad++; if (h && r < 0) { fprintf(stderr, "FALSE POSITIVE\n"); } if (bad < 5) fprintf(stderr, "differs it=%ld u=%d v=%d old=%d hasAny=%d deep=%d find=%d\n", it, u, v, r, h, hd, r2); }
            else if (r >= 0) { int m = 0; for (auto& e : o->pe[r]) m = std::max(m, e.second + 1); if (w->pe[r] != o->pe[r] || memcmp(io, w->img, m * sizeof(int))) { bad++; if (bad < 5) fprintf(stderr, "img differs it=%ld\n", it); }
                for (auto& e : w->pe[r]) if (!(g[w->img[e.first]] >> w->img[e.second] & 1)) { bad++; fprintf(stderr, "not a subgraph\n"); } }
            if (u > v) std::swap(u, v);
        }
        nq += 0;
    }
    // memory test: chains of shrinking graphs with the same triangle counts
    for (long it = 0; it < iters / 4; it++) {
        int n = 28; uint32_t g[32] = {0}; int tri[32]; for (int v = 0; v < n; v++) tri[v] = TRUTH ? 3 : 1 + rng() % 3;
        const auto& a = pats[rng() % pats.size()]; int m = a.size(); std::vector<int> pm(n); for (int i = 0; i < n; i++) pm[i] = i; std::shuffle(pm.begin(), pm.end(), rng);
        for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) if (a[i] >> j & 1) { g[pm[i]] |= 1u << pm[j]; g[pm[j]] |= 1u << pm[i]; }
        for (int e = 0; e < 40; e++) { int u = rng() % n, v = rng() % n; if (u != v) { g[u] |= 1u << v; g[v] |= 1u << u; } }
        int u0 = pm[0], v0 = -1; for (int j = 1; j < m; j++) if (a[0] >> j & 1) v0 = pm[j];
        memset(mn, 0, sizeof mn); std::vector<std::vector<uint32_t>> nos;
        for (int step = 0; step < 60; step++) {
            uint32_t h[32]; memcpy(h, g, sizeof h);
            for (int d = 0; d < 1 + (int)(rng() % 12); d++) { int u = rng() % n, v = rng() % n; if (u == v || (u == u0 && v == v0) || (u == v0 && v == u0)) continue; h[u] &= ~(1u << v); h[v] &= ~(1u << u); }
            w->setGraph(h, n); w->setTri(tri, n); bool r = w->find(u0, v0) >= 0; memq++;
            bool sub = false; for (auto& z : nos) { bool s = true; for (int v = 0; v < 32; v++) if (h[v] & ~z[v]) s = false; if (s) sub = true; }
            if (sub) { memhit++; if (r) { membad++; } }
            if (!r) { nos.push_back(std::vector<uint32_t>(h, h + 32)); if (nos.size() > 16) nos.erase(nos.begin()); }
        }
    }
    printf("queries=%ld yes=%ld overflow=%ld bad=%ld | mem queries=%ld hits=%ld bad=%ld\n", nq, nyes, n2, bad, memq, memhit, membad);
    return bad || membad;
}

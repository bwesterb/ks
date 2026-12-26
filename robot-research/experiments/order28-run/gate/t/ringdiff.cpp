// differential test: plain ring2.h (kbtest) against the fast one (wave/code), on random graphs; no input files, bounded loops
#include <cstdint>
#include <algorithm>   // V10: merged ring2.h (V5) includes it; it must come before the namespaces
#include <vector>
#include <map>
#include <string>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <immintrin.h>
#include NEWVEC
namespace Old {
#include OLDH
}
namespace New {
#include NEWH
}
static uint64_t s = 88172645463325252ull; static uint32_t rnd() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s >> 11; }
int main(int argc, char** argv) {
    int T = argc > 1 ? atoi(argv[1]) : 1000; int mode = argc > 2 ? atoi(argv[2]) : 0; if (T > 2000000) T = 2000000;
    static Old::Ring2 o; static New::Ring2 w; long nd = 0, dead = 0, lim = 0, bad = 0, anch = 0, adiff = 0, deadA = 0, ndiff = 0;
    for (int t = 0; t < T; t++) {
        int n = mode == 1 ? 32 : 12 + rnd() % 21; uint32_t G[32] = {0};
        // random triangles (bases) then random extra pairs; sometimes square-free only
        int nt = 4 + rnd() % 14, ne = rnd() % 30; bool sqf = rnd() & 1;
        auto add = [&](int u, int v) { if (u == v) return; if (sqf) { if (__builtin_popcount(G[u] & G[v]) >= 1 && !(G[u] >> v & 1)) { // would close a square if another common nbr
                    } for (int x = 0; x < n; x++) if (x != u && x != v) { if ((G[x] >> u & 1) && __builtin_popcount(G[x] & G[v] & ~(1u << u)) ) return; if ((G[x] >> v & 1) && __builtin_popcount(G[x] & G[u] & ~(1u << v))) return; } }
            G[u] |= 1u << v; G[v] |= 1u << u; };
        for (int i = 0; i < nt; i++) { int a = rnd() % n, b = rnd() % n, c = rnd() % n; if (a == b || b == c || a == c) continue; add(a, b); add(b, c); add(a, c); }
        for (int i = 0; i < ne; i++) add(rnd() % n, rnd() % n);
        o.n = w.n = n; memcpy(o.G, G, sizeof G); memcpy(w.G, G, sizeof G); o.first = w.first = rnd() % n;
        bool ho = o.find(), hw = w.find(); nd++;
        if (ho) dead++;
        if (ho != hw || (ho && (o.R != w.R || o.A != w.A || o.B != w.B)) || o.first != w.first) { bad++; if (bad < 5) { printf("FIND DIFF n=%d old=%d new=%d (%d %d %d) (%d %d %d)\n", n, ho, hw, o.R, o.A, o.B, w.R, w.A, w.B); for (int i = 0; i < n; i++) printf("%08x ", G[i]); puts(""); } }
        // every anchor, K = 2 and K = 1: verdict and nodes
        if (t % 4 == 0) for (int r = 0; r < n; r++) for (uint32_t m = G[r]; m; m &= m - 1) for (uint32_t m2 = m & (m - 1); m2; m2 &= m2 - 1) { int a = __builtin_ctz(m), b = __builtin_ctz(m2);
            for (int k = 1; k <= 2; k++) for (int sw = 0; sw < 2; sw++) { int x = sw ? b : a, y = sw ? a : b; int vo = o.anchor(k, r, x, y); long no = o.nodes; int vw = w.anchor(k, r, x, y); anch++; if (vo == -1) lim++; if (vo == 0) deadA++;
                if (vo != vw) { adiff++; if (adiff < 5) printf("ANCHOR DIFF n=%d k=%d r=%d a=%d b=%d old=%d new=%d\n", n, k, r, x, y, vo, vw); } else if (no != w.nodes) ndiff++; } }
    }
    printf("graphs %ld dead %ld finddiff %ld | anchors %ld dead %ld limit %ld verdictdiff %ld nodediff %ld\n", nd, dead, bad, anch, deadA, lim, adiff, ndiff);
    return bad || adiff;
}

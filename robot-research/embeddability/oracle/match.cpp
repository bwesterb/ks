// match LIB [-1] < graphs.g6 : for every graph prints "g6 idx idx ..." = indices (0-based
// line numbers in LIB) of all library graphs it contains as a subgraph (-1: first only).
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
typedef uint64_t mask;
struct Pattern { int nv; std::vector<int> pdeg; std::vector<std::vector<int>> back; int ne; };
static std::vector<Pattern> lib;
static void loadLib(const char* fn) {
    FILE* f = fopen(fn, "r"); if (!f) { perror(fn); exit(1); }
    int nv, ne;
    while (fscanf(f, "%d %d", &nv, &ne) == 2) {
        std::vector<mask> a(nv, 0);
        for (int i = 0; i < ne; i++) { int u, v; if (fscanf(f, "%d-%d", &u, &v) != 2) { fprintf(stderr, "bad lib\n"); exit(1); }
            a[u] |= (mask)1 << v; a[v] |= (mask)1 << u; }
        std::vector<int> order; mask done = 0;
        for (int i = 0; i < nv; i++) {
            int best = -1, bb = -1, bd = -1;
            for (int v = 0; v < nv; v++) if (!(done >> v & 1)) {
                int bk = __builtin_popcountll(a[v] & done), d = __builtin_popcountll(a[v]);
                if (bk > bb || (bk == bb && d > bd)) { best = v; bb = bk; bd = d; }
            }
            order.push_back(best); done |= (mask)1 << best;
        }
        std::vector<int> pos(nv);
        for (int i = 0; i < nv; i++) pos[order[i]] = i;
        Pattern p; p.nv = nv; p.ne = ne; p.pdeg.resize(nv); p.back.resize(nv);
        for (int i = 0; i < nv; i++) { int v = order[i]; p.pdeg[i] = __builtin_popcountll(a[v]);
            for (int w = 0; w < nv; w++) if ((a[v] >> w & 1) && pos[w] < i) p.back[i].push_back(pos[w]); }
        lib.push_back(p);
    }
    fclose(f);
}
static mask adj[64]; static int n, gdeg[64], img[64]; static const Pattern* p;
static bool rec(int i, mask used) {
    if (i == p->nv) return true;
    mask cand = ~used & ((((mask)1 << n) - 1));
    for (int j : p->back[i]) cand &= adj[img[j]];
    while (cand) { int v = __builtin_ctzll(cand); cand &= cand - 1;
        if (gdeg[v] < p->pdeg[i]) continue;
        img[i] = v; if (rec(i + 1, used | ((mask)1 << v))) return true; }
    return false;
}
int main(int argc, char** argv) {
    loadLib(argv[1]); bool first = argc > 2;
    char line[4096];
    while (fgets(line, sizeof line, stdin)) {
        char* q = line; if (!strncmp(q, "CAND ", 5)) q += 5;
        char* e = q; while (*e > ' ') e++; *e = 0;
        const char* s = q; n = *s++ - 63; int k = 0, x = 0, ne = 0;
        for (int i = 0; i < n; i++) adj[i] = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { if (k == 0) { x = *s++ - 63; k = 6; }
            if (x >> --k & 1) { adj[i] |= (mask)1 << j; adj[j] |= (mask)1 << i; ne++; } }
        for (int v = 0; v < n; v++) gdeg[v] = __builtin_popcountll(adj[v]);
        printf("%s", q);
        for (size_t i = 0; i < lib.size(); i++) { p = &lib[i]; if (p->nv > n || p->ne > ne) continue;
            if (rec(0, 0)) { printf(" %zu", i); if (first) break; } }
        printf("\n");
    }
}

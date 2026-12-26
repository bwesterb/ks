// long.cpp: clauses of 127 to 300 literals through Mini::store, reduce (with and without simplification) and propagate.
// Built against the solver source under test: g++ ... -I SRC t/long.cpp (kbH.cpp is included whole, its main renamed).
#define main kb_main
#include "kbH.cpp"
#undef main
int main() {
    static uint32_t adj[32] = {0}; static int var[32][32] = {{0}};
    const int len[6] = {126, 127, 128, 129, 200, 300}; int bad = 0, x = 0, first[6], off[6];
    mini.init(4, adj, var, 0); mini.ensure(1300);
    for (int k = 0; k < 6; k++) { std::vector<int> c; first[k] = x + 1; for (int i = 0; i < len[k]; i++) c.push_back(Mini::lit(++x)); off[k] = mini.store(c); mini.attach(off[k]); }
    for (int round = 0; round < 3; round++) {
        // round 1: one literal of every clause is made false at level 0 (enqueued and propagated), so reduce shortens each clause by one
        if (round == 1) { for (int k = 0; k < 6; k++) mini.enq(Mini::lit(-(first[k] + 5)), Mini::NOREASON); if (!mini.propagate()) { printf("LONG conflict at level 0\n"); bad++; } }
        // round 2: again, the clause of 129 comes down to 127
        if (round == 2) { for (int k = 0; k < 6; k++) mini.enq(Mini::lit(-(first[k] + 9)), Mini::NOREASON); if (!mini.propagate()) { printf("LONG conflict at level 0\n"); bad++; } }
        mini.reduce();
        int c = 0, k = 0;
        for (; c < (int)mini.ar.size() && k < 6; k++) {
            int want = len[k] - round, sz = mini.ar[c];
            if (sz != want) { printf("LONG round %d: clause %d has length %d in the arena, should be %d\n", round, k, sz, want); bad++; break; }
            int y = first[k];
            for (int i = 1; i <= sz; i++, y++) { while (round >= 1 && (y == first[k] + 5 || (round == 2 && y == first[k] + 9))) y++; if (mini.ar[c + i] != Mini::lit(y)) { printf("LONG round %d: clause %d literal %d wrong\n", round, k, i); bad++; i = sz; } }
            c += sz + 1;
        }
        if (!bad && (k != 6 || c != (int)mini.ar.size())) { printf("LONG round %d: arena has %d clauses, %d of %zu entries used\n", round, k, c, mini.ar.size()); bad++; }
        if (bad) break;
    }
    // unit propagation through the long clauses: all literals but the last false -> the last one true
    if (!bad) for (int k = 0; k < 6; k++) {
        for (int y = first[k]; y < first[k] + len[k] - 1; y++) if (!mini.val[Mini::lit(y)]) mini.enq(Mini::lit(-y), Mini::NOREASON);
        if (!mini.propagate()) { printf("LONG clause %d: conflict\n", k); bad++; }
        else if (mini.val[Mini::lit(first[k] + len[k] - 1)] <= 0) { printf("LONG clause %d (%d literals): last literal not forced\n", k, len[k]); bad++; }
    }
    printf("LONG clauses of 126 to 300 literals: %s\n", bad ? "FAIL" : "ok");
    return bad != 0;
}

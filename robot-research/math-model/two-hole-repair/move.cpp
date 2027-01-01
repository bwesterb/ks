// 107f. Reuse 107's search up to a global permutation of the labels.
#include "orders.hpp"

int main() {
    string w;
    while (cin >> w) {
        Problem g(w);
        bool flat = true;
        for (int i=0; i<g.n; i++) {
            if (g.mult[i]<1 || g.mult[i]>2 || g.degree[i]<3) flat = false;
        }
        if (!flat || g.selection(bit(g.t)-1, g.all)) continue;
        int kind = 0;
        auto visit = [&]() {
            kind = max(kind, 1);
            Mask holes = g.all^(g.group[0]|g.group[1]|g.group[2]);
            for (Mask v=holes; v; v&=v-1) {
                int i = first(v);
                for (Mask group: g.group) {
                    Mask r = g.nbr[i]&group;
                    assert(r);
                    if (popcount(r)>1) continue;
                    kind = max(kind, 2);
                    if (g.at[i]&g.at[first(r)]) kind = 3;
                }
            }
            return kind == 3;
        };
        g.holes(false, visit);
        cout << w << " " << g.n << " " << g.t << " " << g.m << " " << kind << "\n";
    }
}

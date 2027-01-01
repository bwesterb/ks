// Minimal sets of extra perpendicularities for 088i and 088j.
// One 128-bit mask suffices for the at most 120 candidate edges.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using B = __uint128_t;
using U = unsigned;

int low(B a) {
    return uint64_t(a) ? countr_zero(uint64_t(a)) : 64 + countr_zero(uint64_t(a>>64));
}
int sizeB(B a) {
    return popcount(uint64_t(a)) + popcount(uint64_t(a>>64));
}
B bit(int i) { return B(1) << i; }

struct Search {
    static constexpr int maxn = 16;
    int n, m = 0;
    U context[6], fixed[maxn]{}, g[maxn]{};
    int a[128], b[128], idx[maxn][maxn];
    vector<B> clauses, omit[6];

    // The pair is not an edge yet. Reject a triangle with a fixed
    // edge or a four-cycle. Both contradict realisability.
    bool legal(int x, int y) {
        if ((g[y] & fixed[x]) || (g[x] & fixed[y])) return false;
        for (U j = g[x]; j; j &= j-1)
            if (g[countr_zero(j)] & g[y]) return false;
        return true;
    }

    // Record the possible contacts hitting each transversal.
    // Already hit contexts require no new choice.
    void trans(U left, U chosen, U banned, B row, vector<B>& out) {
        if (!left) {
            out.push_back(row);
            return;
        }
        int i = countr_zero(left);
        if (context[i] & chosen) {
            trans(left & (left-1), chosen, banned, row, out);
            return;
        }
        for (U j = context[i] & ~banned; j; j &= j-1) {
            int x = countr_zero(j);
            B t = row;
            for (U q = chosen; q; q &= q-1) {
                int e = idx[x][countr_zero(q)];
                if (e >= 0) t |= bit(e);
            }
            trans(left & (left-1), chosen | (1u<<x), banned | fixed[x], t, out);
        }
    }

    void add(int i) { g[a[i]] |= 1u<<b[i]; g[b[i]] |= 1u<<a[i]; }
    void drop(int i) { g[a[i]] ^= 1u<<b[i]; g[b[i]] ^= 1u<<a[i]; }

    void solve(B used, B available) {
        B live = 0;
        for (B x = available; x; x &= x-1) {
            int j = low(x);
            if (legal(a[j], b[j])) live |= bit(j);
        }
        // Each used contact needs a row that no other used contact hits.
        // On unhit rows branch on a smallest set of eligible contacts.
        B req = 0, direct = 0;
        int k = 129;
        for (auto c : clauses) {
            B t = c & used;
            if (t) {
                if (!(t & (t-1))) direct |= t;
                continue;
            }
            B u = c & live;
            if (!u) return;
            int w = sizeB(u);
            if (w < k) { k = w; req = u; }
        }
        if (direct != used) return;
        // Every five-context subfamily must still be soluble (088h).
        for (auto& list : omit) {
            bool ok = false;
            for (B c : list) {
                if (!(c & used)) { ok = true; break; }
            }
            if (!ok) return;
        }
        if (!req) {
            cout << sizeB(used);
            for (B r = used; r; r &= r-1) {
                int j = low(r);
                cout << " " << a[j] << " " << b[j];
            }
            cout << "\n";
            return;
        }
        for (; req; req &= req-1) {
            // Earlier choices stay excluded in later siblings.
            int j = low(req);
            live &= ~bit(j);
            add(j);
            solve(used | bit(j), live);
            drop(j);
        }
    }

    void go() {
        for (U& c : context) {
            cin >> c;
            assert(cin && c < (1u<<n) && (popcount(c) == 2 || popcount(c) == 3));
            for (U u = c; u; u &= u-1) {
                int x = countr_zero(u);
                fixed[x] |= c & ~(1u<<x);
            }
        }
        copy(fixed, fixed+n, g);
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < i; j++) {
                idx[i][j] = idx[j][i] = -1;
                if ((g[i]>>j & 1) || !legal(i, j)) continue;
                a[m] = j;
                b[m] = i;
                idx[i][j] = idx[j][i] = m++;
            }
        }
        assert(m < 128);
        trans(63, 0, 0, 0, clauses);
        for (int i = 0; i < 6; i++)
            trans(63 - (1u<<i), 0, 0, 0, omit[i]);

        int r;
        cin >> r;
        while (r--) {
            B used = 0;
            int k;
            cin >> k;
            while (k--) {
                int x, y;
                cin >> x >> y;
                assert(cin && x >= 0 && x < n && y >= 0 && y < n && x != y);
                int j = idx[x][y];
                assert(j >= 0 && legal(x, y));
                add(j);
                used |= bit(j);
            }
            solve(used, (bit(m)-1) & ~used);
            copy(fixed, fixed+n, g);
        }
        cout << "-1\n";
    }
};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    while (true) {
        Search s;
        if (!(cin >> s.n)) break;
        assert(0 < s.n && s.n <= s.maxn);
        s.go();
    }
    assert(cin.eof() && cout.good());
}

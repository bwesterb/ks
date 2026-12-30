#pragma once
// Local covering problem from 029. Rows are positive clauses over open pairs.
// Up to 64 rows and 64 open pairs. The diagonal is compatible with itself.
#include <algorithm>
#include <cassert>
#include <cstdint>

namespace open_pairs {
using Mask = std::uint64_t;
inline int first(Mask x) { return __builtin_ctzll(x); }
inline int count(Mask x) { return __builtin_popcountll(x); }
inline Mask bit(int i) { return Mask(1) << i; }
inline Mask all(int n) { return n == 64 ? ~Mask(0) : bit(n) - 1; }

struct Cover {
    int variables, rows;
    int left[64], right[64], original[64];
    Mask clause[64], hits[64], bad[64];

    // State for the bounded search. reasons indexes sufficient input rows.
    int steps, limit;
    Mask reasons;
    bool interrupted;

    void clear() { variables = rows = 0; }

    int add_variable(int x, int y) {
        assert(variables < 64 && 0 <= x && x < 32 && 0 <= y && y < 32 && x != y);
        left[variables] = x;
        right[variables] = y;
        hits[variables] = 0;
        return variables++;
    }

    // Drop a superset of an earlier clause. This is safe even if we later
    // use only a subfamily of the retained clauses.
    void add_clause(int id, Mask c) {
        assert(rows < 64 && !(c & ~all(variables)));
        for (int i = 0; i < rows; ++i)
            if (!(clause[i] & ~c)) return;
        for (Mask t = c; t; t &= t-1) hits[first(t)] |= bit(rows);
        original[rows] = id;
        clause[rows++] = c;
    }

    // G includes all present edges. Each open pair by itself must be
    // triangle-free relative to G. In particular its ends have no common
    // current neighbour. No test on orthogonal representations is needed.
    void incompatible(const std::uint32_t *G, int n) {
        assert(n <= 32);
        Mask incident[32] = {}, one[32], two[32];
        for (int i = 0; i < variables; ++i) {
            assert(left[i] < n && right[i] < n && !(G[left[i]] & G[right[i]]));
            incident[left[i]] |= bit(i);
            incident[right[i]] |= bit(i);
        }
        for (int x = 0; x < n; ++x) {
            Mask r = 0;
            for (auto v = G[x]; v; v &= v-1) r |= incident[__builtin_ctz(v)];
            one[x] = r;
        }
        for (int x = 0; x < n; ++x) {
            Mask r = one[x];
            for (auto v = G[x]; v; v &= v-1) r |= one[__builtin_ctz(v)];
            two[x] = r;
        }
        for (int i = 0; i < variables; ++i) {
            int x = left[i], y = right[i];
            bad[i] = ((incident[x] & two[y]) | (incident[y] & two[x])
                     | (one[x] & one[y])) & ~bit(i);
        }
    }

    // Branch on a shortest remaining clause. If budgeted, disjoint rows
    // also give a lower bound on the number of further pairs required.
    template<bool budgeted>
    bool search(Mask allow, Mask pending, int budget) {
        if (!pending) return true;
        if (++steps > limit) {
            interrupted = true;
            return true;
        }
        int fewest = 65, j = 0, needed = 0;
        Mask options = 0, reserved = 0;
        for (Mask t = pending; t; t &= t-1) {
            int i = first(t);
            Mask a = clause[i] & allow;
            if (!a) { reasons |= bit(i); return false; }
            if constexpr (budgeted) {
                if (!(a & reserved)) {
                    reserved |= a;
                    if (++needed > budget) {
                        reasons |= pending;
                        return false;
                    }
                }
            }
            int k = count(a);
            if (k < fewest) { fewest = k; j = i; options = a; }
        }
        for (Mask t = options; t; t &= t-1) {
            int i = first(t);
            // Row hits remove all rows containing i, so i cannot recur.
            if (search<budgeted>(allow & ~bad[i], pending & ~hits[i], budget-1))
                return true;
            // Remaining siblings specify that i is absent.
            allow &= ~bit(i);
        }
        reasons |= bit(j);
        return false;
    }

    // A false answer is a refutation. A true answer can be a timeout.
    bool possible(int max_steps, int budget = 64) {
        assert(budget >= 0);
        steps = 0;
        limit = max_steps;
        reasons = 0;
        interrupted = false;
        if (budget >= rows) return search<false>(all(variables), all(rows), budget);
        return search<true>(all(variables), all(rows), budget);
    }

    // Independent path consistency test. Changes bad[], so call this
    // after any direct checks or restore the original compatibility first.
    bool consistent() {
        Mask live = all(variables);
        bool changed;
        do {
            changed = false;
            for (int j = 0; j < rows; ++j) {
                Mask c = clause[j] & live;
                if (!c) return false;
                Mask touched = 0, dead = live;
                for (Mask m = c; m; m &= m-1) {
                    auto b = bad[first(m)];
                    touched |= b;
                    dead &= b;
                }
                if (dead) { live &= ~dead; changed = true; }
                int threshold = (count(c)+1)/2;
                for (Mask m = touched & live; m; m &= m-1) {
                    int i = first(m);
                    // A forbidden pair together blocks all of c. At
                    // least one of its ends therefore blocks half of c.
                    if (count(bad[i] & c) < threshold) continue;
                    Mask b = live & ~bad[i];
                    for (Mask q = c & ~bad[i]; b && q; q &= q-1) b &= bad[first(q)];
                    if (!b) continue;
                    bad[i] |= b;
                    for (Mask q = b; q; q &= q-1) bad[first(q)] |= bit(i);
                    changed = true;
                }
            }
        } while (changed);
        return true;
    }
};
}

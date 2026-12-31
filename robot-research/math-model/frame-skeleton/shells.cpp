// Finite search for 061b. Rays 0..36 have free bits, 37..60 are
// second-generation interiors, and 61..84 are their extra-base flags.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <utility>
#include <vector>

using Bits = std::uint64_t;
using Set = __uint128_t;
constexpr Bits core = (Bits(1) << 37) - 1;
constexpr Bits second = (Bits(1) << 61) - 1 - core;

int first(Set m) {
    return Bits(m) ? std::countr_zero(Bits(m)) : 64 + std::countr_zero(Bits(m >> 64));
}

// Twice the number of rays needed.
int cost(Set m) {
    int z = std::popcount(Bits(m) & second), f = std::popcount(Bits(m >> 61));
    return 2 * std::popcount(Bits(m) & (core | second)) + (z ? std::max(4, z + 2*f) : 0) + (f ? 4 : 0);
}

std::array<std::array<int, 85>, 24> perms;
std::vector<Bits> edges, bases;
std::array<std::vector<Set>, 3> guarded;
std::array<std::array<Bits, 4>, 3> starts;

Set canonical(Set m) {
    Set c = m;
    for (const auto& p : perms) {
        Set t = 0;
        for (Set a = m; a; a &= a-1) t |= Set(1) << p[first(a)];
        c = std::min(c, t);
    }
    return c;
}

struct Hash {
    std::size_t operator()(Set m) const {
        return Bits(m) + Bits(m >> 64) * 828382381221ULL;
    }
};
std::unordered_set<Set, Hash> seen;

// Search for one test passing on m. The selected axis stays fixed.
// Each recursion changes a bit in a failed constraint, then freezes it.
struct Solver {
    std::array<Bits, 138> pairs;
    std::array<Bits, 46> triples;
    int ne = 0, nb = 0;
    Solver(Set m, int k) {
        for (unsigned i = 0; i < edges.size(); ++i)
            if (!(guarded[k][i] & ~m)) pairs[ne++] = edges[i];
        for (Bits b : bases) if (!(b & ~m)) triples[nb++] = b;
    }
    Bits find(Bits c, Bits free) const {
        Bits failed = 0;
        for (int i = 0; i < ne; ++i)
            if (!(pairs[i] & ~c)) { failed = pairs[i]; break; }
        if (!failed) for (int i = 0; i < nb; ++i)
            if (!(triples[i] & c)) { failed = triples[i]; break; }
        if (!failed) return c;
        for (Bits m = failed & free; m; m &= m-1) {
            Bits bit = m & -m;
            if (Bits r = find(c ^ bit, free ^ bit)) return r;
        }
        return 0;
    }
};

struct Branch {
    std::vector<Set> next;
    static constexpr int none = 1 << 25;
    int score = none;

    // One possible obstruction for each violation of this test.
    // The score only chooses between valid tests.
    void consider(Set m, Bits c, int k) {
        std::vector<Set> row;
        int value = 0;
        auto add = [&](Set witness) {
            Set t = m | witness;
            assert(t != m);
            if (cost(t) > 66 || std::find(row.begin(), row.end(), t) != row.end()) return;
            row.push_back(t);
            value += 1 << std::max(0, 8 - (cost(t) - cost(m)));
        };
        for (unsigned i = 0; i < edges.size(); ++i) if (!(edges[i] & ~c)) {
            add(guarded[k][i]);
            if (value >= score) return;
        }
        for (Bits b : bases) if (!(b & c)) {
            add(b);
            if (value >= score) return;
        }
        score = value;
        next = std::move(row);
    }
};

void solve(Set m) {
    m = canonical(m);
    if (!seen.insert(m).second) return;
    Branch branch;
    for (int k = 0; k < 3; ++k) {
        Solver solver(m, k);
        for (Bits c : starts[k]) {
            Bits test = solver.find(c, core ^ 7);
            if (!test) break;
            branch.consider(m, test, k);
            if (!branch.score) return;
        }
    }
    if (branch.score == Branch::none) {
        std::cout << Bits(m) << ' ' << Bits(m >> 64) << '\n';
        return;
    }
    for (Set t : branch.next) solve(t);
}

int main() {
    edges.resize(138);
    bases.resize(46);
    for (Bits& a : edges) std::cin >> a;
    for (Bits& b : bases) std::cin >> b;
    for (int k = 0; k < 3; ++k) {
        for (Bits& c : starts[k]) std::cin >> c;
        for (Bits e : edges) {
            Set witness = e;
            if (e & second & starts[k][0]) witness |= Set(e & second) << 24;
            guarded[k].push_back(witness);
        }
    }
    for (auto& p : perms) {
        for (int i = 0; i < 61; ++i) std::cin >> p[i];
        for (int i = 61; i < 85; ++i) p[i] = p[i-24]+24;
    }
    assert(std::cin);
    solve(7);
    std::cerr << seen.size() << " partial records\n";
}

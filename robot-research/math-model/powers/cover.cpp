// Exhaust the necessary rows of 050 without a SAT solver.
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <unordered_set>
#include <vector>

struct Set {
    std::uint64_t w[3]{};
    bool operator==(const Set&) const = default;
    int size() const {
        return std::popcount(w[0]) + std::popcount(w[1]) + std::popcount(w[2]);
    }
    bool subset(Set b) const {
        for (int i = 0; i < 3; ++i) if (w[i] & ~b.w[i]) return false;
        return true;
    }
    Set operator|(Set b) const {
        for (int i = 0; i < 3; ++i) b.w[i] |= w[i];
        return b;
    }
};
struct Hash {
    std::size_t operator()(Set b) const {
        return b.w[0] + 37*b.w[1] + 202013*b.w[2];
    }
};

using Row = std::vector<Set>;
std::vector<Row> tests;
Row targets;
int limit;
std::unordered_set<Set, Hash> seen;

Row read_row() {
    int k;
    std::cin >> k;
    assert(std::cin && k >= 0);
    Row r(k);
    for (Set& b : r) for (auto& x : b.w) std::cin >> x;
    assert(std::cin);
    return r;
}

bool met(const Row& r, Set b) {
    for (Set q : r) if (q.subset(b)) return true;
    return false;
}

void solve(Set b) {
    if (!seen.insert(b).second || met(targets, b)) return;
    const Row* next = nullptr;
    auto best = std::numeric_limits<std::size_t>::max();
    for (const Row& row : tests) {
        if (met(row, b)) continue;
        std::size_t count = 0;
        for (Set q : row) if ((q | b).size() <= limit) ++count;
        if (!count) return;
        if (count < best) {
            next = &row;
            best = count;
        }
        if (best == 1) break;
    }
    if (!next) {
        std::cerr << "Unresolved set of size " << b.size() << '\n';
        for (auto w : b.w) std::cerr << w << ' ';
        std::cerr << '\n';
        std::exit(1);
    }
    for (Set q : *next) if ((q | b).size() <= limit) solve(q | b);
}

int main(int argc, char** argv) {
    assert(argc == 2);
    limit = std::atoi(argv[1]);
    int n;
    std::cin >> n;
    assert(std::cin && n > 0);
    for (int i = 0; i < n; ++i) tests.push_back(read_row());
    targets = read_row();
    solve({});
    std::cout << seen.size() << " subsets visited, all branches closed\n";
}

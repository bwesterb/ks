#ifndef KS_SQUARED_INTERVALS_HPP
#define KS_SQUARED_INTERVALS_HPP
// Necessary conditions on lines in real or complex dimension three.
// Coincident lines at nonadjacent vertices are allowed.
// A false result of refuted() is inconclusive.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

namespace cosine {
#ifdef KS_WIDE_INTERVALS
using Mask = std::uint64_t;
constexpr int Max = 55;
#else
using Mask = std::uint32_t;
constexpr int Max = 31;
#endif
constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr int Vars = Max * (Max - 1) / 2;
constexpr int One = 1 << 23;
using Wide = std::int64_t;

inline int number(int a, int b) {
    assert(a != b);
    if (a > b) std::swap(a, b);
    return b * (b-1) / 2 + a;
}
struct Interval {
    int lo, hi;
    bool meet(int l, int h) {
        lo = std::max(lo, l);
        hi = std::min(hi, h);
        return lo <= hi;
    }
    Interval complement() const { return {One - hi, One - lo}; }
};
using Box = std::array<Interval, Vars>;
inline int down(Wide x, int d) { return int(x / d); }
inline int up(Wide x, int d) { return int((x + d - 1) / d); }

// Given z = a*b in [0,1], contract a. Zero divisors are allowed.
inline bool factor(Interval& a, Interval b, Interval z) {
    if (z.lo > b.hi) return false;
    int l = b.hi == 0 ? 0 : down(Wide(z.lo)*One, b.hi);
    int h = b.lo <= z.hi ? One : up(Wide(z.hi)*One, b.lo);
    return a.meet(l, h);
}
inline bool product(Interval& x, Interval& y, Interval& z) {
    // z = (1-x)(1-y)
    Interval a = x.complement(), b = y.complement();
    if (!z.meet(down(Wide(a.lo)*b.lo, One), up(Wide(a.hi)*b.hi, One))) return false;
    if (!factor(a,b,z) || !factor(b,a,z)) return false;
    x = a.complement();
    y = b.complement();
    return true;
}

class Test {
    using Triple = std::array<int,3>;
    std::vector<Triple> sums, products;
    std::vector<std::array<int,2>> pairs;
    int m = 0;
    int trials = 0;
    Wide width(const Box& b) const {
        Wide w = 0;
        for (int i = 0; i < m; ++i) w += b[i].hi - b[i].lo;
        return w;
    }
    bool contract(Box& b) const {
        // Each update preserves every exact solution. Stopping early is safe.
        Wide prev = -1;
        for (int pass = 0; pass < 32; ++pass) {
            for (auto [i,j,k] : sums) {
                Interval& x = b[i]; Interval& y = b[j]; Interval& z = b[k];
                if (!x.meet(One-y.hi-z.hi, One-y.lo-z.lo) ||
                    !y.meet(One-x.hi-z.hi, One-x.lo-z.lo) ||
                    !z.meet(One-x.hi-y.hi, One-x.lo-y.lo)) return false;
            }
            for (auto [i,j] : pairs) {
                if (!b[i].meet(0, One-b[j].lo) || !b[j].meet(0, One-b[i].lo))
                    return false;
            }
            for (auto [i,j,k] : products)
                if (!product(b[i], b[j], b[k])) return false;
            Wide w = width(b);
            if (prev >= 0 && prev-w <= 16) break;
            prev = w;
        }
        return true;
    }

    // Test both halves of each coordinate. Intersect the current box with
    // the coordinatewise hull of the survivors. For hard examples also
    // branch recursively on one of the tested splits. All children of a
    // split include its midpoint, so irrational solutions cannot escape.
    bool exclude(Box& b, int depth, int budget) {
        if (!contract(b)) return true;
        if (depth == 0 || trials >= budget) return false;
        int split = -1, cut = 0;
        Wide start = width(b), score = 3 * start;
        for (int i = m-1; i >= 0; --i) {
            int mid = (b[i].lo + b[i].hi) / 2;
            if (mid <= b[i].lo || mid >= b[i].hi) continue;
            Box left = b, right = b;
            left[i].hi = right[i].lo = mid;
            ++trials;
            bool l = contract(left), r = contract(right);
            if (!l && !r) return true;
            if (!l) b = right;
            else if (!r) b = left;
            else {
                if (depth > 1) {
                    Wide wl = width(left), wr = width(right);
                    Wide cost = wl + wr + std::max(wl,wr);
                    if (cost < score) { score = cost; split = i; cut = mid; }
                }
                for (int j = 0; j < m; ++j) {
                    b[j].lo = std::min(left[j].lo, right[j].lo);
                    b[j].hi = std::max(left[j].hi, right[j].hi);
                }
            }
        }
        if (depth == 1) return !contract(b);
        if (split < 0 || b[split].lo >= cut || b[split].hi <= cut ||
            4*width(b) < 3*start) {
            if (start == width(b)) return false;
            return exclude(b, depth-1, budget);
        }
        Box other = b;
        b[split].hi = other[split].lo = cut;
        return exclude(b,depth-1,budget) && exclude(other,depth-1,budget);
    }
public:
    bool refuted(int n, const Mask* g, int depth = 1, int budget = 100000) {
        assert(0 < n && n <= Max && depth >= 0);
        sums.clear(); pairs.clear(); products.clear();
        m = n*(n-1)/2;
        trials = 0;
        Box b{};
        for (int x = 0; x < n; ++x) {
            assert(!(g[x] & bit(x)) && (g[x] >> n) == 0);
            for (int y = 0; y < x; ++y) {
                assert(bool(g[x]&bit(y)) == bool(g[y]&bit(x)));
                b[number(x,y)] = {0, (g[x] & bit(y)) ? 0 : One};
                if (!(g[x] & bit(y))) continue;
                Mask shared = g[x] & g[y];
                // An edge inside a triangle already has the sum bound.
                if (!shared) {
                    for (int u = 0; u < n; ++u) if (u != x && u != y)
                        pairs.push_back({number(u,x), number(u,y)});
                }
                for (Mask t = shared & (bit(y)-1); t; t &= t-1) {
                    int z = __builtin_ctzll(t);
                    for (int u = 0; u < n; ++u) if (u != x && u != y && u != z)
                        sums.push_back({number(u,x), number(u,y), number(u,z)});
                }
                // Paths p-x-y-q with four distinct indices. Skipping paths
                // having a chord to a middle vertex only weakens the test.
                for (Mask a = g[x] & ~g[y] & ~bit(y); a; a &= a-1)
                    for (Mask d = g[y] & ~g[x] & ~bit(x); d; d &= d-1) {
                        int p = __builtin_ctzll(a), q = __builtin_ctzll(d);
                        products.push_back({number(p,y),number(x,q),number(p,q)});
                    }
            }
        }
        return exclude(b,depth,budget);
    }
};
}
#endif

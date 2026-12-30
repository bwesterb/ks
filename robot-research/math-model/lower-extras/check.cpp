// Replay the 029 benchmark. No dependence on SAT software or graph libraries.
#include "clauses.hpp"
#include <array>
#include <chrono>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions for this checker
#endif

using namespace open_pairs;

struct Node {
    std::uint32_t G[32] = {}, open[32] = {}, base[32], belongs[32] = {};
    int left[512], right[512], id[32][32], n, T = 0, W = 0, E = 0, vars = 0;
    using Row = std::array<int, 8>;
    std::vector<Row> clauses[9];

    void graph(const std::string& str, std::uint32_t* g) {
        assert(str.size() == 1 + (n*(n-1)+11u)/12u && str[0] == n+63);
        for (auto c : str) assert(c >= 63 && c <= 126);
        int k = 0;
        for (int j = 0; j < n; ++j) for (int i = 0; i < j; ++i, ++k) {
            if ((str[1+k/6]-63) >> (5-k%6) & 1) {
                g[i] |= 1u << j;
                g[j] |= 1u << i;
            }
        }
    }

    Node(const std::string& g, const std::string& h, bool degree) {
        n = g.at(0) - 63;
        assert(0 < n && n <= 32);
        graph(g,G);
        graph(h,open);
        for (int j = 0; j < n; ++j) for (int i = 0; i < j; ++i) {
            auto common = G[i] & G[j];
            assert(count(common) <= 1);
            if (open[i] >> j & 1) {
                assert(!(G[i] >> j & 1) && !common);
                for (auto z = G[i]; z; z &= z-1)
                    assert(!(G[first(z)] & G[j]));
                id[i][j] = id[j][i] = vars;
                left[vars] = i;
                right[vars++] = j;
            }
            if (G[i] >> j & 1) {
                ++E;
                if (common && first(common) < i) {
                    int k = first(common);
                    assert(T < 32);
                    belongs[i] |= bit(T);
                    belongs[j] |= bit(T);
                    belongs[k] |= bit(T);
                    base[T++] = bit(i) | bit(j) | bit(k);
                }
            }
        }
        E -= 3*T;
        for (int i = 0; i < T; ++i) {
            int k = 0;
            for (auto x = base[i]; x; x &= x-1) k += count(belongs[first(x)]) == 2;
            W += k*(k-1)/2;
        }
        colours(all(T), 0, 0, {}, 0);
        for (int i = 0; i < n; ++i) {
            assert(belongs[i]);
            if (degree && count(G[i]) < 3 && count(open[i]) <= 8) {
                Row v{};
                int k = 0;
                for (auto x = open[i]; x; x &= x-1) v[k++] = id[i][first(x)];
                clauses[k].push_back(v);
            }
        }
    }

    // Enumerate independent sets hitting every base exactly once.
    // Once nine potential new blockers occur, this row will be skipped.
    void colours(std::uint32_t need, std::uint32_t yes, std::uint32_t bad, Row v, int k) {
        if (!need) { clauses[k].push_back(v); return; }
        for (auto x = base[first(need)] & ~bad; x; x &= x-1) {
            int i = first(x), q = k;
            auto near = yes & open[i];
            if (k + count(near) > 8) continue;
            for (; near; near &= near-1) v[q++] = id[i][first(near)];
            colours(need & ~belongs[i], yes | bit(i), bad | G[i], v, q);
        }
    }

    void collect(Cover& p, int width = 8) const {
        int loc[512], back[64], no = 0;
        std::fill(loc, loc+vars, -1);
        p.clear();
        for (int k = 0; k <= width; ++k) for (auto& v : clauses[k]) {
            int before = p.variables, old = p.rows;
            Mask c = 0;
            for (int j = 0; j < k; ++j) {
                int i = v[j];
                if (loc[i] < 0) {
                    if (p.variables == 64) {
                        p.variables = before;
                        return;
                    }
                    loc[i] = p.add_variable(left[i], right[i]);
                    back[loc[i]] = i;
                }
                c |= bit(loc[i]);
            }
            p.add_clause(no++, c);
            if (p.rows == 64) return;
            if (p.rows == old) while (p.variables > before)
                loc[back[--p.variables]] = -1;
        }
    }

    // Direct check on every pair. A square uses the two new edges on
    // adjacent or opposite sides. A triangle uses them on adjacent sides.
    void verify(const Cover& p) const {
        auto join = [&](int x, int y) { return G[x] >> y & 1; };
        auto close = [&](int x, int y) { return join(x,y) || (G[x] & G[y]); };
        for (int i = 0; i < p.variables; ++i) for (int j = 0; j < i; ++j) {
            int x = p.left[i], y = p.right[i], a = p.left[j], b = p.right[j];
            bool conflict = (x == a && close(y,b)) || (x == b && close(y,a))
                         || (y == a && close(x,b)) || (y == b && close(x,a))
                         || (join(x,a) && join(y,b)) || (join(x,b) && join(y,a));
            assert(bool(p.bad[i] & bit(j)) == conflict);
            assert(bool(p.bad[j] & bit(i)) == conflict);
        }
    }
};

// The rows in the reasons mask suffice on their own. Recheck that claim
// using the separately verified matrix, no sibling exclusion or cutoff.
bool rec_check(const Cover& p, Mask need, Mask chosen, int budget = 64) {
    if (!need) return true;
    if (budget <= 0) return false;
    Mask best = ~Mask(0);
    for (Mask t = need; t; t &= t-1) {
        Mask c = p.clause[first(t)], avail = 0;
        for (Mask a = c; a; a &= a-1)
            if (!(p.bad[first(a)] & chosen)) avail |= a & -a;
        if (!avail) return false;
        if (count(avail) < count(best)) best = avail;
    }
    for (Mask a = best; a; a &= a-1) {
        Mask v = a & -a, rest = need;
        for (Mask r = need; r; r &= r-1)
            if (v & p.clause[first(r)]) rest &= ~(r & -r);
        if (rec_check(p, rest, chosen | v, budget - 1)) return true;
    }
    return false;
}

int main(int argc, char **argv) {
    bool degree = false, recheck = false;
    for (int i = 1; i < argc; ++i) {
        if (!std::strcmp(argv[i],"--degree")) degree = true;
        else if (!std::strcmp(argv[i],"--recheck")) recheck = true;
        else return 2;
    }
    std::string line;
    int bases = 0, seed = 0, probe = 0, shape = 0, index = 0;
    while (std::getline(std::cin,line)) {
        if (line.empty()) continue;
        std::istringstream in(line);
        if (line[0] == '#') {
            char hash;
            in >> hash >> bases >> seed >> probe >> shape;
            index = 0;
            assert(in);
            continue;
        }
        std::string g, h;
        int n, level;
        in >> n >> level >> g >> h;
        assert(in);
        Node I(g,h,degree);
        assert(n == I.E && bases == I.T);
        Cover p{};
        auto start = std::chrono::steady_clock::now();
        I.collect(p);
        p.incompatible(I.G,I.n);
        bool fast = !p.possible(100);
        auto elapsed = std::chrono::steady_clock::now() - start;
        auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(elapsed).count();
        I.verify(p);
        bool cut = !p.possible(2000);
        int used = cut ? count(p.reasons) : 0;
        if (cut && recheck) assert(!rec_check(p,p.reasons,0));
        bool undecided = p.interrupted;
        assert(!fast || cut);

        // A budget refutation independently raises the lower bound.
        int bound = I.E;
        if (!cut) {
            int lo = 0, hi = p.rows;
            while (lo < hi) {
                int mid = (lo + hi)/2;
                if (p.possible(2000,mid)) hi = mid;
                else lo = mid + 1;
            }
            bound += lo;
            if (lo && recheck) assert(!rec_check(p, all(p.rows), 0, lo - 1));
        }
        bool path = !p.consistent();
        assert(!path || cut || undecided);
        int floor013 = (10000000 - 231628*I.W - 158840*(3*I.T-I.n) + 311047)/311048;
        std::cout << bases << ' ' << seed << ' ' << probe << ' ' << shape << ' '
                  << ++index << ' ' << n << ' ' << level << ' ' << I.vars << ' '
                  << p.variables << ' ' << p.rows << ' ' << path << ' ' << fast << ' '
                  << cut << ' ' << undecided << ' ' << used << ' ' << floor013 << ' '
                  << bound << ' ' << ns << '\n';
    }
}

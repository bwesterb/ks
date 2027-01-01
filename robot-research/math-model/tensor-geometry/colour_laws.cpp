// Short linear equations on the classes of proper three-colourings, 082f.
// Read the --list output of low_degree_mates through order 18.
#include "../base-types/dense_signs.hpp"
#include <algorithm>
#include <cstdlib>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using M = std::uint32_t;
constexpr int N = 18;
constexpr M bit(int i) { return M(1) << i; }
#define EACH(i,m) for (M iter_##i=(m), i; iter_##i && (i=std::countr_zero(iter_##i),true); iter_##i&=iter_##i-1)

struct Space {
    M pivot[N]{};
    int rank = 0;
    M reduce(M x) const {
        for (int i=0; i<N; ++i) if (x & bit(i)) x ^= pivot[i];
        return x;
    }
    void add(M x) {
        while (x) {
            int i = std::countr_zero(x);
            if (!pivot[i]) {
                pivot[i] = x;
                ++rank;
                return;
            }
            x ^= pivot[i];
        }
    }
};

enum Stage { Bases, NoColouring, Equal, Rainbow, Four, SignsFail, Five, Six, Seven, Eight };
struct Graph {
    int n = 0, t = 0;
    M g[N]{}, rows[N]{}, occ[N]{}, mates[N]{}, all = 0;
    M colours[3]{}, same[N]{}, different[N]{};
    Space classes, laws;
    std::vector<M> list;

    bool done() const {
        assert(laws.rank + classes.rank <= n);
        return laws.rank + classes.rank == n;
    }

    // Order colours by first appearance. Stop early only for the basis certificate.
    void visit(int v=0, int used=0) {
        if (v == n) {
            for (M s: colours) {
                classes.add(all ^ s); // 3 times indicator minus one, modulo 2
                list.push_back(s);
                EACH(i,s) {
                    same[i] &= s;
                    different[i] &= ~s;
                }
            }
            return;
        }
        for (int j=0; j<std::min(3,used+1); ++j) if (!(g[v] & colours[j])) {
            colours[j] ^= bit(v);
            visit(v+1,used+(j==used));
            colours[j] ^= bit(v);
            if (done()) break;
        }
    }

    bool valid(M pos, M neg) const {
        int d = std::popcount(pos)-std::popcount(neg);
        if (d%3) return false;
        for (M s: list)
            if (std::popcount(s&pos)-std::popcount(s&neg) != d/3) return false;
        return true;
    }

    bool signs() {
        if (t>9) return true;
        Signs s;
        if (!s.init(n,occ,mates,rows,g)) return false;
        for (int i=1; i<n; ++i) EACH(j,(g[i]^mates[i])&(bit(i)-1))
            if (!s.cross(i,j) || !s.paths(i,j,g[i]&~bit(j))) return false;
        return true;
    }

    Stage check(const std::string& line) {
        std::istringstream input(line);
        M x;
        while (input >> x) { assert(n < N); g[n++] = x; }
        assert(input.eof() && n >= 3);
        all = bit(n)-1;
        for (int i=0; i<n; ++i) {
            same[i] = different[i] = all;
            EACH(j,g[i]&(bit(i)-1)) EACH(k,g[i]&g[j]&(bit(j)-1)) {
                assert(t < N);
                M h = bit(i)|bit(j)|bit(k);
                rows[t] = h;
                EACH(a,h) { mates[a] |= h^bit(a); occ[a] |= bit(t); }
                ++t;
                laws.add(h);
            }
        }
        visit();
        if (list.empty()) return NoColouring;
        if (done()) return Bases;
        if (n<=13 && !signs()) return SignsFail;

        for (int i=1; i<n; ++i) EACH(j,same[i]&(bit(i)-1))
            laws.add(bit(i)|bit(j));
        if (done()) return Equal;
        for (int i=1; i<n; ++i) EACH(j,different[i]&(bit(i)-1))
            EACH(k,different[i]&different[j]&(bit(j)-1))
                laws.add(bit(i)|bit(j)|bit(k));
        if (done()) return Rainbow;
        if (n>13 && n<=15 && !signs()) return SignsFail;

        for (int i=3;i<n;++i) for (int j=2;j<i;++j)
        for (int k=1;k<j;++k) for (int l=0;l<k;++l) {
            M a=bit(i), b=bit(j), c=bit(k), d=bit(l);
            if (valid(a|b,c|d) || valid(a|c,b|d) || valid(a|d,b|c)) {
                laws.add(a|b|c|d);
                if (done()) return Four;
            }
        }
        if (n>15 && !signs()) return SignsFail;

        // A signed law must reduce to a binary vector perpendicular to classes.
        // List those vectors by choosing their non-pivot coordinates.
        M free = 0;
        for (int i=0; i<n; ++i) if (!classes.pivot[i]) free |= bit(i);
        for (int size=5; size<=8; ++size) {
            for (M a=free; a; a=(a-1)&free) {
                M h = a;
                for (int i=n-1; i>=0; --i)
                    if (std::popcount(classes.pivot[i]&h)%2) h |= bit(i);
                if (std::popcount(h) != size || !laws.reduce(h)) continue;
                for (M neg=h;;neg=(neg-1)&h) {
                    if (valid(h^neg,neg)) {
                        laws.add(h);
                        if (done()) return Stage(int(Five)+size-5);
                        break;
                    }
                    if (!neg) break;
                }
            }
        }
        std::cerr << "unresolved " << line << std::endl;
        std::abort();
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string line;
    int count[N+1][10]{}, total[N+1]{};
    while (std::getline(std::cin,line)) {
        Graph g;
        Stage stage=g.check(line);
        ++count[g.n][stage];
        ++total[g.n];
    }
    assert(std::cin.eof());
    for (int n=3; n<=N; ++n) {
        std::cout << n << ' ' << total[n];
        for (int j:count[n]) std::cout << ' ' << j;
        std::cout << '\n';
    }
    assert(total[16]==488458 && total[17]==5231704);
    if (total[18]) assert(total[18]==67174715);
}

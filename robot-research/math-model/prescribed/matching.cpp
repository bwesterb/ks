// Input: graph6 records for square-free graphs of orders 3 through 15.
// Look for extra forbidden pairs that form a matching and destroy all
// colourings. Check the geometric extension for every minimal failure.
#include "../squared_intervals.hpp"
#include <bit>
#include <iostream>
#include <string>

#ifdef NDEBUG
#error Enable assertions
#endif

using cosine::Mask;
using cosine::bit;
constexpr int limit = 15;
int n;
Mask graph[cosine::Max], partner[limit];
std::vector<Mask> bases;
struct Counts {
    long long total = 0, covered = 0, nodes = 0, failures = 0;
} counts[limit+1];

void edge(int x, int y) {
    graph[x] |= bit(y);
    graph[y] |= bit(x);
}

// Return any independent transversal, or 0 if impossible.
// Only invoked on graphs covered by nonempty families of triangles.
Mask colour(Mask selected, Mask excluded) {
    Mask options = 0;
    int best = 4;
    for (Mask t : bases) if (!(t & selected)) {
        Mask remaining = t & ~excluded;
        if (!remaining) return 0;
        if (std::popcount(remaining) < best) {
            options = remaining;
            best = std::popcount(remaining);
        }
    }
    if (!options) return selected;
    for (Mask r = options; r; r &= r-1) {
        int i = std::countr_zero(r);
        Mask result = colour(selected | bit(i), excluded | graph[i] | partner[i]);
        if (result) return result;
        excluded |= bit(i);
    }
    return 0;
}

// Each forbidden pair x,y is realised by a base (u,a,b), with
// a perpendicular to x and b perpendicular to y. Omit unused mates.
void check_extension() {
    ++counts[n].failures;
    Mask saved[cosine::Max];
    std::copy_n(graph, n, saved);
    std::fill(graph+n, graph+cosine::Max, 0);
    int order = n+1;
    std::cout << "failure at " << n;
    for (int x = 0; x < n; ++x) if (partner[x]) {
        int y = std::countr_zero(partner[x]);
        if (x > y) continue;
        std::cout << " " << x << "-" << y;
        int a = order++, b = order++;
        assert(order <= 22);
        edge(n,a); edge(n,b); edge(a,b);
        edge(x,a); edge(y,b);
    }
    cosine::Test test;
    bool excluded = test.refuted(order, graph, 8);
    std::cout << (excluded ? " refuted\n" : " unresolved\n") << std::flush;
    assert(excluded);
    std::copy_n(saved, n, graph);
}

void search(Mask used, int budget) {
    ++counts[n].nodes;
    Mask s = colour(0,0);
    if (!s) {
        check_extension();
        return;
    }
    if (!budget) return;
    // A matching destroying this colouring must pair two free selected rays.
    for (Mask i = s & ~used; i; i &= i-1)
        for (Mask j = i & (i-1); j; j &= j-1) {
            int x = std::countr_zero(i), y = std::countr_zero(j);
            partner[x] = bit(y);
            partner[y] = bit(x);
            search(used | bit(x) | bit(y), budget-1);
            partner[x] = partner[y] = 0;
        }
}

void process(const std::string& record) {
    n = record[0]-63;
    assert(3 <= n && n <= limit);
    assert(record.size() == 1u + (n*(n-1)/2+5)/6);
    ++counts[n].total;
    std::fill_n(graph, n, 0);
    int k = 0;
    for (int j = 0; j < n; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if ((record[1+k/6]-63) >> (5-k%6) & 1) edge(i,j);

    Mask covered = 0;
    bases.clear();
    for (int i = 0; i < n; ++i) {
        for (Mask r = graph[i] & ~(bit(i+1)-1); r; r &= r-1) {
            int j = std::countr_zero(r);
            Mask common = graph[i] & graph[j] & ~(bit(j+1)-1);
            while (common) {
                Mask t = bit(i) | bit(j) | bit(std::countr_zero(common));
                covered |= t;
                bases.push_back(t);
                common &= common-1;
            }
        }
        if (!(covered & bit(i))) return;
    }
    ++counts[n].covered;
    search(0,(21-n)/2);
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string record;
    while (std::cin >> record) process(record);
    assert(std::cin.eof());
    std::cout << "n graphs covered nodes failures\n";
    for (int i = 3; i <= limit; ++i) if (counts[i].total) {
        auto [g,c,h,f] = counts[i];
        std::cout << i << " " << g << " " << c << " " << h << " " << f << "\n";
    }
}

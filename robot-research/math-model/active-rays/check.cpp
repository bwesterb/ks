// Read connected square-free graphs of minimum degree two, one order at
// a time in graph6. Test candidate families of contexts for a GHZ proof.
#include "../squared_intervals.hpp"
#include <iostream>
#include <string>
#ifdef NDEBUG
#error Enable assertions for this check
#endif

using cosine::bit;
using cosine::Mask;
constexpr int Limit = 16;
struct Counts {
    long long graphs = 0, eligible = 0, matchings = 0, candidates = 0, survivors = 0;
};
struct Search {
    int n = 0;
    std::array<Mask, cosine::Max> adj{};
    Mask allowed[Limit];            // possible partners in a two-ray context
    Mask context[Limit * Limit];    // triangles first, then matched pairs
    int triangles;
    Counts count;
    cosine::Test test;

    bool colour(int end, Mask chosen, Mask forbidden) const {
        Mask options = 0;
        int least = 4;
        for (int i = 0; i < end; ++i) if (!(context[i] & chosen)) {
            Mask available = context[i] & ~forbidden;
            if (!available) return false;
            int k = __builtin_popcount(available);
            if (k < least) { options = available; least = k; }
        }
        if (!options) return true;
        for (Mask t = options; t; t &= t-1) {
            int v = __builtin_ctz(t);
            if (colour(end, chosen | bit(v), forbidden | adj[v])) return true;
        }
        return false;
    }

    void evaluate(int end) {
        ++count.matchings;
        if (colour(end, 0, 0)) return;
        // A minimal list of pairs is enough. All triangles stay required.
        for (int i = triangles; i < end; ++i) {
            std::swap(context[i], context[end-1]);
            bool sat = colour(end-1, 0, 0);
            std::swap(context[i], context[end-1]);
            if (!sat) return;
        }
        // Erasing one vertex must break the proof. A bit in both masks
        // marks incident contexts satisfied and blocks the deleted vertex.
        // Its neighbours remain available.
        for (int i = 0; i < n; ++i)
            if (!colour(end, bit(i), bit(i))) return;
        ++count.candidates;
        auto graph = adj;
        int v = n + end - triangles;   // state
        assert(v < cosine::Max);
        for (int i = triangles; i < end; ++i) {
            int h = n+i-triangles;    // a separate completion per pair
            graph[h] = context[i] | bit(v);
            graph[v] |= bit(h);
            for (Mask t = context[i]; t; t &= t-1)
                graph[__builtin_ctz(t)] |= bit(h);
        }
        if (test.refuted(v+1, graph.data())) return;
        ++count.survivors;
        // Full adjacency masks including all the completion vertices.
        std::cout << "survivor " << n << ' ' << triangles << ' ' << end-triangles;
        for (int i = 0; i <= v; ++i) std::cout << ' ' << graph[i];
        std::cout << '\n';
    }

    void match(Mask undecided, Mask uncovered, int end) {
        if (!undecided) { evaluate(end); return; }
        int i = __builtin_ctz(uncovered ? uncovered : undecided);
        undecided ^= bit(i);
        if (!uncovered) match(undecided, 0, end);
        for (Mask t = allowed[i] & undecided; t; t &= t-1) {
            int j = __builtin_ctz(t);
            context[end] = bit(i) | bit(j);
            match(undecided ^ bit(j), uncovered & ~context[end], end+1);
        }
    }

    void process(const std::string& line) {
        ++count.graphs;
        assert(line.size() == std::size_t(1 + (n*(n-1)/2+5)/6) && line.front()-63 == n);
        for (unsigned char c : line) { assert(63 <= c && c <= 126); }
        adj.fill(0);
        int k = 0;
        for (int j = 1; j < n; ++j) for (int i = 0; i < j; ++i, ++k) {
            if ((line[1+k/6]-63) & (32 >> (k%6))) {
                adj[i] |= bit(j);
                adj[j] |= bit(i);
            }
        }
        triangles = 0;
        Mask covered = 0;
        for (int i = 0; i < n; ++i) {
            int degree = __builtin_popcount(adj[i]);
            assert(degree >= 2);
            allowed[i] = 0;
            for (int j = 0; j < n; ++j) if (adj[i] & bit(j)) {
                Mask z = adj[i] & adj[j];
                if (!z) allowed[i] |= bit(j);
                else {
                    if (degree == 2) return;
                    assert(!(z & (z-1)));
                    if (i < j && j < __builtin_ctz(z)) {
                        context[triangles++] = bit(i) | bit(j) | z;
                        covered |= bit(i) | bit(j) | z;
                    }
                }
            }
        }
        ++count.eligible;
        match(bit(n)-1, (bit(n)-1) & ~covered, triangles);
    }
};
int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Search s;
    s.n = std::stoi(argv[1]);
    assert(3 <= s.n && s.n <= Limit);
    std::string line;
    while (std::getline(std::cin,line)) s.process(line);
    if (!std::cin.eof()) return 2;
    const auto& c = s.count;
    std::cout << s.n << ' ' << c.graphs << ' ' << c.eligible << ' ' << c.matchings
              << ' ' << c.candidates << ' ' << c.survivors << '\n';
}

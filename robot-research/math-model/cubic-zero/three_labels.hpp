// 091f. Three distinct horizontal normals and 18 active vertices.
// Inserted in the 028b program after Graph, Set, bit() and size_of().
// Numbers of partitions into three nonempty parts at k = 6, 7, 8.
static_assert(K_MAX >= 6 && K_MAX <= 8);
constexpr int partitions = K_MAX == 6 ? 90 : K_MAX == 7 ? 301 : 966;
using Pool = std::bitset<partitions>;

struct Labels {
    int k = 0, count = 0;
    Graph bare;
    Mask mandatory = 0;
    Set incident[18];
    Pool all, different[2*K_MAX][2*K_MAX];
    int colour[partitions][2*K_MAX];

    // Open groups in order of first occurrence. The neighbourhoods of
    // endpoints with one common horizontal normal have to be disjoint.
    void split(int i, int h, Mask* used, int* mark) {
        if (k-i+h < 3) return;
        if (i == k) {
            assert(h == 3 && count < partitions);
            for (int a=0; a<2*k; ++a) {
                colour[count][a] = mark[a/2];
                for (int b=0; b<2*k; ++b)
                    if (mark[a/2] != mark[b/2]) different[a][b].set(count);
            }
            all.set(count++);
            return;
        }
        Mask near = bare[i*2] | bare[i*2+1];
        for (int j=0; j<=h && j<3; ++j) {
            if (near & used[j]) continue;
            used[j] |= near;
            mark[i] = j;
            split(i+1, std::max(h,j+1), used, mark);
            used[j] ^= near;
        }
    }

    void set_up(const Graph& g, int pairs, const vector<pair<int,int>>& edge) {
        k = pairs;
        assert(5 <= k && k <= K_MAX);
        bare = g;
        Mask used[3]{};
        int mark[K_MAX];
        split(0,0,used,mark);
        if (!count) return;
        // A ray in one context needs an extra active neighbour.
        for (int i=0; i<18; ++i)
            if (size_of(g[i]) == (i<2*k ? 1 : 2)) mandatory |= bit(i);
        for (size_t e=0; e<edge.size(); ++e) {
            auto [a,b] = edge[e];
            incident[a].set(e);
            incident[b].set(e);
        }
    }

    // Only i and j can become new common neighbours of endpoints.
    Pool with_edge(Pool p, const Graph& g, int i, int j) const {
        if (j < 2*k)
            for (Mask v=g[i]&(bit(2*k)-1); v; v&=v-1)
                p &= different[j][first(v)];
        if (i < 2*k)
            for (Mask v=g[j]&(bit(2*k)-1); v; v&=v-1)
                p &= different[i][first(v)];
        return p;
    }

    bool needs(const Set& free, Set& options, size_t& least, const Graph& g) const {
        for (Mask r=mandatory; r; r&=r-1) {
            int a=first(r);
            if (g[a]==bare[a]) {
                Set avail=incident[a]&free;
                if (!avail.any()) return false;
                if (avail.count() < least) {
                    least=avail.count();
                    options=avail;
                }
            }
        }
        return true;
    }
};

uint64_t trials=0, signs=0;

bool passes(const Graph& graph, int k, const int* colour) {
    ++trials;
    Mask g[22]{};
    std::copy_n(graph.begin(),18,g);
    for (int i=0; i<2*k; ++i) {
        int j = 18+colour[i];
        g[i] |= bit(j);
        g[j] |= bit(i);
    }
    for (int j=18; j<21; ++j) {
        g[j] |= bit(21);
        g[21] |= bit(j);
    }
    if (!paths<22>(g,22)) return false;
    ++signs;
    static cosine::Test test;
    return !test.refuted(22,g,12);
}

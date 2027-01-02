// Exact dynamic programme for 110b. No floating point arithmetic.
// Compile with a C++20 compiler and assertions enabled.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <memory>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;

using m = uint64_t;
using ll = long long;
constexpr int K = 31;
constexpr m b(int i) { return m(1) << i; }
constexpr int pc(int x) { return __builtin_popcount(x); }
constexpr int group(int i) { return 7 << (3 * i); }
constexpr int part(int x, int i) { return (x >> (3 * i)) & 7; }
constexpr int slot(int i, int j) { return 1 << (3 * i + j); }
#define sub(s, X) for (int s = X; s >= 0; s = s ? ((s - 1) & (X)) : -1)
#define each(i, M)                                                                           \
    for (int i##_temp = (M), i; i##_temp && ((i = __builtin_ctz(i##_temp)), true);           \
         i##_temp &= i##_temp - 1)
// Each interface has three groups of three bits (C, B, B').
// flip matches the opposite group across an axis. sides gives the two
// B neighbours of D_i, exchanged on crossing its edge.
constexpr int flip(int x) { return ((x & 146) << 1) | ((x & 292) >> 1) | (x & 73); }
constexpr int sides(int i) { return slot((i + 2) % 3, 1) | slot((i + 1) % 3, 2); }
constexpr int turn(int x) {
    for (int i = 0; i < 3; i++)
        if (pc(x & sides(i)) == 1)
            x ^= sides(i);
    return x;
}
int depL[512][512], nums[512], ng[512];
// A relation contains bit s for each allowed set of ones s.
struct B {
    array<m, 8> r{};
    bool operator==(const B &) const = default;
    inline void set(int i) { r[i >> 6] |= b(i & 63); }
    inline bool get(int i) const { return r[i >> 6] & b(i & 63); }
    bool le(const B &v) const {
        for (int i = 0; i < 8; i++)
            if (r[i] & ~v.r[i])
                return false;
        return true;
    }
    bool any() const { return r != array<m, 8>{}; }
};
B operator&(const B &v, const B &w) {
    B a;
    for (int i = 0; i < 8; i++)
        a.r[i] = v.r[i] & w.r[i];
    return a;
}
B yes[512], wed[8];
void init() {
    for (int P = 0; P < 512; P++) {
        int u = 0;
        for (int s = 0; s < 512; s++)
            if ((s & P) == s) {
                depL[P][u++] = s;
                yes[P].set(s);
            }
        for (int i = 0; i < 3; i++)
            if (P & group(i))
                ng[P] |= 1 << i;
        nums[P] = u;
        assert(turn(turn(P)) == P);
    }
    for (int d = 0; d < 8; d++)
        for (int s = 0; s < 512; s++) {
            bool ok = true;
            if (s & 73)
                each(i, d) if (!(s & slot(i, 0)) && (s & sides(i))) ok = false;
            if (ok)
                wed[d].set(s);
        }
}
B turned(const B &r, int P) {
    B t;
    sub(s, P) if (r.get(s)) t.set(turn(s));
    return t;
}
// Extra rays at an edge with D set d. Negative means ineligible.
int need(int P, int d) {
    if (!d)
        return 0;
    if (pc(P & 73) + pc(d) < 3)
        return -1;
    each(i, d) if (!(P & slot(i, 0)) || !(P & sides(i))) return -1;
    return pc(d) + 1;
}
// Check the selected axes for a basis and degree at least three.
bool okA(int P, int T, int A) {
    each(i, A) {
        if (pc(part(P, i)) + pc(part(T, i)) + pc(A) - 1 < 3)
            return false;
        if (A != 7 && !(P & flip(T) & group(i)))
            return false;
    }
    return true;
}
struct Rel {
    B v;
    int j;
};
using Rows = vector<Rel>;
Rows C[512], E[512];
ll good[2][32];
// A strictly cheaper subset of the relation would replace this side.
// At equal cost we coalesce only identical relations.
bool append(Rows *D, int P, int j, const B &v) {
    auto &L = D[P];
    int w = j * 2 + pc(P), k = D == E;
    assert(w <= K);
    assert(v.any());
    for (auto &t : L) {
        if (t.j > j)
            break;
        if (t.v == v || (t.j < j && t.v.le(v))) {
            return false;
        }
    }
    assert(!L.size() || L.back().j <= j);
    L.push_back(Rel{v, j});
    good[k][w]++;
    return true;
}

// P and T are the two nine-bit port masks at a cell, y and z their
// selected ones. L is the set of forced axes, F the possible ones.
inline bool local(int pairs, int y, int z, int A) {
    if (y & flip(z))
        return false;
    if (!A)
        return true;
    int L = ng[pairs & ~(y | flip(z))] & A;
    int F = A & ~ng[y | z];
    return !(L & ~F) && !(L & (L - 1)) && (A != 7 || F);
}
// Eliminate the opposite nine slots with the other three edges attached.
B project(int P, int T, int A, const B &u, const B &v, const B &w) {
    int pairs = P & flip(T);
    B ret;
    sub(y, P) sub(z, T) {
        if (!local(pairs, y, z, A))
            continue;
        if (u.get((y & 7) | (z & 504)) && v.get((y & 56) | (z & 455)) &&
            w.get((y & 448) | (z & 63))) {
            ret.set(y);
            break;
        }
    }
    return ret;
}
// A T port has at most two neighbours here. It needs a nonempty arm.
bool covered(int T, int h) {
    each(i, ng[T]) if (!(h & ~(1 << i))) return false;
    return true;
}

vector<B> tableE[512][16];
void prepare(int w) {
    for (int P = 0; P < 512; P++) {
        if (w < pc(P) || (w - pc(P)) % 2)
            continue;
        int j = (w - pc(P)) / 2;
        for (auto &a : E[P])
            if (a.j == j)
                tableE[P][j].push_back(a.v);
    }
}
void grow(int P, int j) {

    for (int T = 0; T < 512; T++) {
        if (pc(T) > j)
            continue;
        int a = (P & 7) | (T & 504), b = (P & 56) | (T & 455), c = (P & 448) | (T & 63);
        for (int A = 0; A < 8; A++) {
            int k = j - pc(T) - pc(A);
            if (k < 0 || !okA(P, T, A))
                continue;
            for (int l = 0; l <= k; l++) {
                auto &u = tableE[a][l];
                if (u.empty())
                    continue;
                for (int m = 0; m <= k - l; m++) {
                    int n = k - l - m;
                    auto &v = tableE[b][m], &x = tableE[c][n];
                    if (v.empty() || x.empty() ||
                        !covered(T, (l ? 1 : 0) | (m ? 2 : 0) | (n ? 4 : 0)))
                        continue;

                    for (auto &r : u)
                        for (auto &s : v)
                            for (auto &t : x) {
                                B out = project(P, T, A, r, s, t);
                                append(C, P, j, out);
                            }
                }
            }
        }
    }
}
void build() {
    init();
    for (int w = 0; w <= K; w++) {
        for (int P = 0; P < 512; P++) {
            if (w < pc(P) || (w - pc(P)) % 2)
                continue;
            int j = (w - pc(P)) / 2;
            if (!j) {
                append(C, P, 0, yes[P]);
                continue;
            }
            grow(P, j);
        }
        for (int P = 0; P < 512; P++) {
            if (w < pc(P) || (w - pc(P)) % 2)
                continue;
            int j = (w - pc(P)) / 2;
            for (int d = 0; d < 8; d++) {
                int e = need(P, d);
                if (e < 0 || e > j)
                    continue;
                for (auto &a : C[turn(P)])
                    if (a.j + e == j)
                        append(E, P, j, turned(a.v, turn(P)) & wed[d]);
            }
        }
        // zero-cost passage through a node
        bool change = true;
        while (change) {
            change = false;
            for (int P = 1; P < 512; P++) {
                if (w < pc(P) || (w - pc(P)) % 2 || pc(ng[P]) > 1)
                    continue;
                int j = (w - pc(P)) / 2;
                Rows current = E[P];
                for (auto &a : current)
                    if (a.j == j && append(C, P, j, a.v)) {
                        bool t = append(E, turn(P), j, turned(a.v, P));
                        change |= t;
                    }
            }
        }
        prepare(w);
        cout << "weight " << w << " " << good[0][w] << " " << good[1][w] << endl;
    }
}

// Batch joins. A node stores the intersection of its leaves. Finding
// a common local choice proves all combinations below it work at once.
struct Node {
    B r;
    Node *l = nullptr, *u = nullptr;
    int n;
    ~Node() {
        delete l;
        delete u;
    }
    Node(vector<B>::iterator a, int s) : n(s) {
        if (n == 1) {
            r = *a;
            return;
        }
        l = new Node(a, n / 2);
        u = new Node(a + n / 2, n - n / 2);
        r = l->r & u->r;
    }
};
Node *tree[512][16];
struct Step {
    int x, y, z, t;
};
vector<Step> options[8];
int made[8], pass;
ll nodes, jobs, combinations;
ll failures;
bool lessB(const B &x, const B &y) {
    for (int i = 0; i < 8; i++) {
        m diff = x.r[i] ^ y.r[i];
        if (diff)
            return (diff & -diff) & x.r[i];
    }
    return false;
}
void setup() {
    for (int P = 0; P < 512; P++)
        for (int j = 0; j <= 15; j++) {
            auto &v = tableE[P][j];
            if (v.empty())
                continue;
            sort(v.begin(), v.end(), lessB);
            tree[P][j] = new Node(v.begin(), v.size());
        }
}
void localopts(int P, int T, int A) {
    if (made[A] == pass)
        return;
    made[A] = pass;
    auto &v = options[A];
    v.clear();
    int pairs = P & flip(T);
    for (int i = 0; i < nums[P]; i++) {
        int y = depL[P][i];
        for (int j = 0; j < nums[T]; j++) {
            int z = depL[T][j];
            if (local(pairs, y, z, A))
                v.push_back(
                    {y, (y & 7) | (z & 504), (y & 56) | (z & 455), (y & 448) | (z & 63)});
        }
    }
}
inline bool common(Node *x, Node *y, Node *z, Node *t, const vector<Step> &v) {
    if (!x->r.any() || !y->r.any() || !z->r.any() || !t->r.any()) {
        return false;
    }
    for (auto &s : v) {

        if (x->r.get(s.x) && y->r.get(s.y) && z->r.get(s.z) && t->r.get(s.t))
            return true;
    }
    return false;
}
array<int, 6> details;
int identify(int P, const B &r) {
    bool witness = false;
    sub(s, P) if (pc(s) == 2 && !r.get(s)) witness = true;
    assert(witness);
    int Q = turn(P);
    // This checks the statement for every possible decomposition at cost three,
    // including the case of no local W or D.
    int only = -1;
    for (int d = 0; d < 8; d++) {
        int e = need(P, d);
        if (e < 0 || e > 3)
            continue;
        for (auto &a : C[Q])
            if (a.j + e == 3 && ((turned(a.v, Q) & wed[d]) == r)) {
                assert(e == 3 && only < 0);
                only = d;
            }
    }
    assert(only > 0);
    return only;
}
void record(Node *x, Node *y, Node *z, Node *t, int k, int A) {
    auto [P, T, a, l, m, n] = details;
    assert(k == 31 && A == 7 && a == 3 && l == 3 && m == 3 && n == 3);
    cout << "equality " << P << " " << T << " " << A << " " << identify(P, x->r) << " "
         << identify((P & 7) | (T & 504), y->r) << " " << identify((P & 56) | (T & 455), z->r)
         << " " << identify((P & 448) | (T & 63), t->r) << endl;
}
void examine(Node *x, Node *y, Node *z, Node *t, int A, int k) {
    nodes++;
    auto &v = options[A];
    if (common(x, y, z, t, v))
        return;
    int h = max(max(x->n, y->n), max(z->n, t->n));
    if (h == 1) {
        record(x, y, z, t, k, A);
        failures++;
        return;
    }
    if (h == x->n) {
        examine(x->l, y, z, t, A, k);
        examine(x->u, y, z, t, A, k);
    } else if (h == y->n) {
        examine(x, y->l, z, t, A, k);
        examine(x, y->u, z, t, A, k);
    } else if (h == z->n) {
        examine(x, y, z->l, t, A, k);
        examine(x, y, z->u, t, A, k);
    } else {
        examine(x, y, z, t->l, A, k);
        examine(x, y, z, t->u, A, k);
    }
}

// First type of centre, an edge. Test every admissible local D set.
void edges() {
    ll edgeTests = 0;
    for (int P = 0; P < 512; P++) {
        int Q = turn(P);
        for (auto &r : C[P]) {
            B t = turned(r.v, P);
            for (auto &s : C[Q]) {
                int n = r.j + s.j + pc(P);
                if (n > K)
                    break;
                for (int d = 0; d < 8; d++) {
                    int e = need(Q, d);
                    if (e < 0 || n + e > K)
                        continue;
                    edgeTests++;
                    assert((t & wed[d] & s.v).any());
                }
            }
        }
    }
    cout << "edge tests " << edgeTests << endl;
}
// Second type of centre, a cell. Permute the four arms by weight.
void root() {
    vector<int> jl[512];
    for (int P = 0; P < 512; P++)
        for (int j = 0; j <= 15; j++)
            if (!tableE[P][j].empty())
                jl[P].push_back(j);
    for (int P = 0; P < 512; P++)
        for (int T = 0; T < 512; T++) {
            pass++;

            int q1 = (P & 7) | (T & 504), q2 = (P & 56) | (T & 455),
                q3 = (P & 448) | (T & 63), r = pc(P) + pc(T);
            int h = pc(P), u = pc(q1), v = pc(q2), z = pc(q3);
            int Al[8], len = 0;
            for (int A = 0; A < 8; A++)
                if (okA(P, T, A))
                    Al[len++] = A;
            for (int a : jl[P]) {
                int w0 = h + 2 * a;
                ll m0 = tableE[P][a].size();
                for (int l : jl[q1]) {
                    int w1 = u + 2 * l;
                    if (w1 > w0)
                        break;
                    ll m1 = tableE[q1][l].size();
                    for (int m : jl[q2]) {
                        int w2 = v + 2 * m;
                        if (w2 > w1)
                            break;
                        ll m2 = tableE[q2][m].size();
                        for (int n : jl[q3]) {
                            int w3 = z + 2 * n, alg = r + a + l + m + n;
                            if (w3 > w2 || alg > K)
                                break;
                            if (!covered(T, (l ? 1 : 0) | (m ? 2 : 0) | (n ? 4 : 0)))
                                continue;
                            if (!a &&
                                ((!l && (P & 7)) || (!m && (P & 56)) || (!n && (P & 448))))
                                continue;
                            ll m3 = tableE[q3][n].size();
                            ll M = m0 * m1 * m2 * m3;
                            for (int i = 0; i < len; i++) {
                                int A = Al[i], b = pc(A), k = alg + b;
                                if (k > K || w0 > k)
                                    continue;
                                combinations += M;
                                jobs++;
                                localopts(P, T, A);
                                details = {P, T, a, l, m, n};
                                examine(tree[P][a], tree[q1][l], tree[q2][m], tree[q3][n], A,
                                        k);
                            }
                        }
                    }
                }
            }
        }

    cout << "cell groups " << jobs << " combinations " << combinations << " nodes " << nodes
         << " failures " << failures << endl;
    assert(failures == 6);
}
int main() {
    build();
    edges();
    setup();
    root();
    for (auto &row : tree)
        for (Node *t : row)
            delete t;
}

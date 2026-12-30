// 028b. Enumerate bare contexts, then minimal sets of extra orthogonal pairs.
// C++20, standard library only. Keep assertions enabled.
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using std::array;
using std::vector;
using std::pair;
using Mask = unsigned;
#ifdef KS_ENUM18
constexpr int active_limit = 18;
#else
constexpr int active_limit = 17;
#endif
using Graph = array<Mask,active_limit>;
constexpr Mask bit(int i) { return 1u << i; }
int first(Mask s) { assert(s); return std::countr_zero(s); }
int size_of(Mask s) { return std::popcount(s); }

struct Stats {
    uint64_t bare = 0, nodes = 0, covers = 0, tests = 0, left = 0;
};

// Geometry. Each entry q[j] bounds either p(x,y) (even index) or
// 1-p(x,y) (odd index) from above, in units of 1/M.
struct Bounds {
    static constexpr int M = 16384, max_n = active_limit + active_limit/2 + 1;
    using Box = array<int,max_n*(max_n-1)>;
    int count = 0;
    Box initial{};
    vector<array<int,3>> sums, products;
    vector<pair<int,int>> disjoint;

    Bounds(const Graph& g, int n, int k) {
        // Attach a formal normal h_i to each pair 2i,2i+1, and a final
        // vertex for the proof state. Normals may coincide in a placement.
        int last = n+k;
        assert(last < max_n);
        array<Mask,max_n> a{};
        std::copy_n(g.begin(),n,a.begin());
        for (int i=0; i<k; ++i) {
            a[2*i] |= bit(n+i);
            a[2*i+1] |= bit(n+i);
            a[n+i] = bit(2*i) | bit(2*i+1) | bit(last);
            a[last] |= bit(n+i);
        }
        int id[max_n][max_n] = {};
        for (int i=1; i<=last; ++i) for (int j=0; j<i; ++j) {
            id[i][j] = id[j][i] = count;
            initial[count++] = (a[i] & bit(j)) ? 0 : M;
            initial[count++] = M;
        }
        for (int i=1; i<=last; ++i) for (int j=0; j<i; ++j) if (a[i]&bit(j)) {
            Mask c = a[i] & a[j];
            assert(size_of(c) <= 1);
            if (c) {
                int r = first(c);
                if (r<j) for (int z=0; z<=last; ++z) if (z!=i && z!=j && z!=r)
                    sums.push_back({id[z][i], id[z][j], id[z][r]});
            } else {
                for (int z=0; z<=last; ++z) if (z!=i && z!=j)
                    disjoint.emplace_back(id[z][i],id[z][j]);
            }
            // x-i-j-y, all different
            for (Mask l=a[i]&~bit(j); l; l&=l-1)
              for (Mask r=a[j]&~bit(i); r; r&=r-1) {
                int x = first(l), y = first(r);
                if (x!=y) products.push_back({id[x][j]^1,id[y][i]^1,id[x][y]});
              }
        }
    }

    static bool lower(int& u,int v) {
        if (v>=u) return false;
        assert(v>=0);
        u=v;
        return true;
    }

    bool possible(Box& q) const {
        for (int pass=0; pass<40; ++pass) {
            bool changed = false;
            for (auto [x,y,z] : sums) {             // x+y+z=1
                if (q[x]+q[y]+q[z]<M || q[x^1]+q[y^1]+q[z^1]<2*M) return false;
                changed |= lower(q[x^1], q[y]+q[z]);
                changed |= lower(q[y^1], q[z]+q[x]);
                changed |= lower(q[z^1], q[x]+q[y]);
                changed |= lower(q[x], q[y^1]+q[z^1]-M);
                changed |= lower(q[y], q[z^1]+q[x^1]-M);
                changed |= lower(q[z], q[x^1]+q[y^1]-M);
            }
            for (auto [x,y] : disjoint) {           // x+y<=1
                changed |= lower(q[x],q[y^1]);
                changed |= lower(q[y],q[x^1]);
            }
            for (auto [x,y,z] : products) {         // z=xy
                changed |= lower(q[z], (q[x]*q[y]+M-1)/M);
                changed |= lower(q[z^1], M-(M-q[x^1])*(M-q[y^1])/M);
                if (q[z]+q[z^1]<M) return false;
                for (int p=0; p<2; ++p, std::swap(x,y)) {
                    if (q[y]+q[z^1]<M) return false; // z<=y
                    if (q[y] && q[z^1]<M)
                        changed |= lower(q[x^1], M-M*(M-q[z^1])/q[y]);
                    if (M-q[y^1]>q[z])
                        changed |= lower(q[x], (M*q[z]+M-q[y^1]-1)/(M-q[y^1]));
                }
            }
            for (int i=0; i<count; i+=2) if (q[i]+q[i+1]<M) return false;
            if (!changed) break;
        }
        return true;
    }

    bool survives() const {
        Box q=initial;
        if (!possible(q)) return false;
        for (int pass=0; pass<2; ++pass) for (int i=count-2; i>=0; i-=2) {
            int mid=(M+q[i]-q[i+1])/2;
            if (mid>=q[i] || M-mid>=q[i+1]) continue;
            Box a=q, b=q;
            a[i]=mid;
            b[i+1]=M-mid;
            bool left=possible(a), right=possible(b);
            if (!left && !right) return false;
            if (!left) q=b;
            else if (!right) q=a;
            else for (int j=0; j<count; ++j) q[j]=std::max(a[j],b[j]);
        }
        return true;
    }
};

constexpr int edge_limit = active_limit*(active_limit-1)/2;
using Set = std::bitset<edge_limit>;

struct Cover {
    Graph g;
    int n, k;
    Stats& stats;
    vector<Mask> contexts;
    vector<pair<int,int>> edge;
    Set var[active_limit][active_limit];
    vector<Set> rows;
    vector<vector<pair<int,int>>> permutations;

    Cover(Graph g0,int n0,int k0,Stats& stats0) : g(g0), n(n0), k(k0), stats(stats0) {
        ++stats.bare;
        for (int i=0; i<k; ++i) contexts.push_back(bit(2*i)|bit(2*i+1));
        for (int i=0; i<n; ++i) {
            Mask near=g[i];
            for (Mask p=g[i]; p; p&=p-1) near |= g[first(p)];
            for (int j=0; j<i; ++j) {
                if (g[i]&bit(j)) {
                    Mask third=g[i]&g[j]&(bit(j)-1);
                    if (third) contexts.push_back(bit(i)|bit(j)|third);
                }
                // Distance at least four, including infinite.
                if (!(near & (g[j]|bit(j)))) {
                    var[i][j].set(edge.size());
                    var[j][i]=var[i][j];
                    edge.emplace_back(i,j);
                }
            }
        }
        if (!transversals(0,0)) return;
        symmetries();
        Set all;
        for (size_t i=0; i<edge.size(); ++i) all.set(i);
        visit(all,Set{});
    }

    // One row for every independent transversal. An empty row cannot be hit.
    bool transversals(Mask ones,Mask blocked) {
        for (Mask t : contexts) if (!(t&ones)) {
            for (Mask p=t&~blocked; p; p&=p-1) {
                int x=first(p);
                if (!transversals(ones|bit(x),blocked|g[x])) return false;
            }
            return true;
        }
        Set row;
        for (Mask a=ones; a; a&=a-1)
            for (Mask b=a&(a-1); b; b&=b-1) row |= var[first(a)][first(b)];
        rows.push_back(row);
        return row.any();
    }

    // Only transpositions, extending a swap of pair members to their mates.
    // Check each permutation directly on the mandatory graph.
    void symmetries() {
        for (int i=0; i<n; ++i) for (int j=0; j<i; ++j) {
            if ((i<2*k)!=(j<2*k)) continue;
            int p[active_limit];
            std::iota(p,p+n,0);
            std::swap(p[i],p[j]);
            if (i<2*k && (i^1)!=j) std::swap(p[i^1],p[j^1]);
            bool ok=true;
            for (int a=0; a<n; ++a) for (int b=0; b<a; ++b)
                if (((g[a]>>b) ^ (g[p[a]]>>p[b]))&1) ok=false;
            if (!ok) continue;
            vector<pair<int,int>> moved;
            for (size_t e=0; e<edge.size(); ++e) {
                auto [a,b]=edge[e];
                Set v=var[p[a]][p[b]];
                assert(v.count()==1);
                if (!v[e]) {
                    size_t f=0;
                    while (!v[f]) ++f;
                    moved.emplace_back(e,f);
                }
            }
            if (!moved.empty()) permutations.push_back(moved);
        }
    }

    bool ordered(const Set& free,const Set& chosen) const {
        for (const auto& moved : permutations) for (auto [i,j] : moved) {
            if (free[i] || free[j]) break;          // first disagreement not yet decided
            if (chosen[i]!=chosen[j]) {
                if (!chosen[i]) return false;       // image strictly larger
                break;
            }
        }
        return true;
    }

    // Arrow i -> j when j is perpendicular to i's mate, j != i.
    bool acyclic() const {
        Mask live=bit(2*k)-1;
        while (live) {
            Mask keep=0;
            for (Mask p=live; p; p&=p-1) {
                int i=first(p);
                if ((g[i^1]&live)&~bit(i)) keep |= bit(i);
            }
            if (live==keep) return false;
            live=keep;
        }
        return true;
    }

    // Omit one pair, or remove a vertex by marking all its contexts met
    // while forbidding that vertex as a possible choice.
    bool can_colour(Mask met,Mask blocked,int omit) const {
        Mask q=0;
        for (int i=0; i<int(contexts.size()); ++i) if (i!=omit && !(contexts[i]&met)) {
            Mask p=contexts[i]&~blocked;
            if (!p) return false;
            if (!q || size_of(p)<size_of(q)) q=p;
        }
        if (!q) return true;
        for (; q; q&=q-1) {
            int x=first(q);
            if (can_colour(met|bit(x),blocked|g[x],omit)) return true;
        }
        return false;
    }

    void test() {
        ++stats.covers;
        for (int i=0; i<n; ++i) if (!can_colour(bit(i),bit(i),-1)) return;
        for (int i=0; i<k; ++i) if (!can_colour(0,0,i)) return;
        assert(!can_colour(0,0,-1));
        ++stats.tests;
        if (!Bounds(g,n,k).survives()) return;
        ++stats.left;
        std::cout << "SURVIVOR " << n << ' ' << k;
        for (int i=0; i<n; ++i) std::cout << ' ' << g[i];
        std::cout << '\n';
    }

    void visit(Set free,Set chosen) {
        ++stats.nodes;
        if (!acyclic() || !ordered(free,chosen)) return;
        Set unique, options;
        size_t least=edge_limit+1;
        for (const Set& row : rows) {
            Set used=row & chosen;
            if (used.any()) {
                if (used.count()==1) unique |= used;
            } else {
                Set avail=row & free;
                if (avail.none()) return;
                if (least>1 && avail.count()<least) {
                    least=avail.count();
                    options=avail;
                }
            }
        }
        if (chosen!=unique) return;               // some selected edge is redundant
        if (options.none()) { test(); return; }
        for (int e=0; e<int(edge.size()); ++e) if (options[e]) {
            free.reset(e);                       // also exclude it from later branches
            Set rest=free;
            auto [x,y]=edge[e];
            // Forbid any second edge forming a new triangle or square with xy.
            for (Mask p=g[x]; p; p&=p-1) {
                int i=first(p);
                rest &= ~var[i][y];
                for (Mask q=g[y]; q; q&=q-1) rest &= ~var[i][first(q)];
                for (Mask q=g[i]; q; q&=q-1) rest &= ~var[y][first(q)];
            }
            for (Mask p=g[y]; p; p&=p-1) {
                int i=first(p);
                rest &= ~var[i][x];
                for (Mask q=g[i]; q; q&=q-1) rest &= ~var[x][first(q)];
            }
            g[x] |= bit(y); g[y] |= bit(x);
            visit(rest,chosen|var[x][y]);
            g[x] ^= bit(y); g[y] ^= bit(x);
        }
    }
};

// Each key is the result of relabelling a graph. Even choosing a noncanonical
// ordering of tied vertices could only cause duplicate work.
Mask neighbours(const Graph& g,Mask t) {
    Mask z=0;
    for (; t; t&=t-1) z |= g[first(t)];
    return z;
}

Graph component(const Graph& g,vector<Mask> cells) {
    for (;;) {
        vector<Mask> next;
        for (Mask c : cells) {
            std::map<uint64_t,Mask> by_counts;
            for (Mask p=c; p; p&=p-1) {
                int i=first(p);
                uint64_t score=0;
                for (Mask d : cells) score=(score<<4)|size_of(d&g[i]);
                by_counts[score] |= bit(i);
            }
            for (auto [score,d] : by_counts) next.push_back(d);
        }
        if (next.size()==cells.size()) break;
        cells.swap(next);
    }
    Graph key{};
    for (size_t i=0; i<cells.size(); ++i) if (size_of(cells[i])>1) {
        key.fill(~Mask(0));
        for (Mask p=cells[i]; p; p&=p-1) {
            int x=first(p);
            auto child=cells;
            child[i] ^= bit(x);
            child.push_back(bit(x));
            key=std::min(key,component(g,child));
            // Skip vertices interchangeable with x by a transposition.
            for (Mask z=p&(p-1); z; z&=z-1) {
                int y=first(z);
                if (!((g[x]^g[y])&~(bit(x)|bit(y)))) p ^= bit(y);
            }
        }
        return key;
    }
    for (size_t i=0; i<cells.size(); ++i) for (size_t j=0; j<cells.size(); ++j)
        if (g[first(cells[i])]&cells[j]) key[i] |= bit(j);
    return key;
}

Graph key(const Graph& g,int n) {
    vector<pair<int,Graph>> ordered;
    Mask left=bit(n)-1;
    while (left) {
        Mask c=bit(first(left));
        while (neighbours(g,c)&~c) c |= neighbours(g,c);
        left ^= c;
        ordered.emplace_back(size_of(c),component(g,{c}));
    }
    std::sort(ordered.begin(),ordered.end());
    Graph z{};
    int p=0;
    for (auto [s,a] : ordered) {
        for (int i=0; i<s; ++i) z[p+i]=a[i]<<p;
        p+=s;
    }
    return z;
}

struct Generate {
    int n,k;
    Stats& stats;
    std::set<Graph> seen;

    void visit(const Graph& g) {
        if (!seen.insert(key(g,n)).second) return;
        if (std::all_of(g.begin(),g.begin()+n,[](Mask x){return x!=0;}))
            Cover(g,n,k,stats);
        // Add any triangle whose three pairwise distances are all at least four.
        Mask far[active_limit];
        for (int i=0; i<n; ++i) {
            Mask z=bit(i);
            for (int d=0; d<3; ++d) z |= neighbours(g,z);
            far[i]=(bit(i)-1)&~z;
        }
        for (int i=2; i<n; ++i) for (Mask y=far[i]; y; y&=y-1) {
            int j=first(y);
            for (Mask z=far[i]&far[j]; z; z&=z-1) {
                int l=first(z);
                Graph h=g;
                h[i] |= bit(j)|bit(l);
                h[j] |= bit(i)|bit(l);
                h[l] |= bit(i)|bit(j);
                visit(h);
            }
        }
    }
};

int main(int argc, char** argv) {
    // Default run is 028b. For later notes one order can be run separately,
    // optionally restricting the inclusive range of numbers of pairs.
    assert(argc==1 || argc==2 || argc==4);
    int lo=argc>1 ? std::stoi(argv[1]) : 3;
    int hi=argc>1 ? lo : 15;
    assert(3<=lo && hi<=active_limit);
    std::cout << "n bare nodes covers tests survivors\n";
    uint64_t survivors=0;
    for (int n=lo; n<=hi; ++n) {
        Stats stats;
        int from=argc==4 ? std::stoi(argv[2]) : 0;
        int to=argc==4 ? std::stoi(argv[3]) : n/2;
        assert(0<=from && from<=to && to<=n/2);
        for (int k=from; k<=to; ++k) {
            Graph initial{};
            for (int i=0; i<2*k; ++i) initial[i]=bit(i^1);
            Generate{n,k,stats,{}}.visit(initial);
        }
        std::cout << n << ' ' << stats.bare << ' ' << stats.nodes << ' '
                  << stats.covers << ' ' << stats.tests << ' ' << stats.left << '\n';
        survivors+=stats.left;
    }
    if (argc==1) assert(survivors==1);
}

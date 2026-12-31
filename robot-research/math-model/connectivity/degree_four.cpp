// Graph relabelling adapted from 028b classify.cpp, with space for 25 rays.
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
constexpr int active_limit = 25;
using Graph = array<Mask,active_limit>;
constexpr Mask bit(int i) { return 1u << i; }
int first(Mask s) { assert(s); return std::countr_zero(s); }
int size_of(Mask s) { return std::popcount(s); }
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

#include "../squared_intervals.hpp"
using namespace std;

struct Stats {
    uint64_t passed=0, bare=0, nodes=0, dead=0, critical=0, tests=0, left=0, maxrows=0;
    void report() const {
        cerr << "bare " << bare << " nodes " << nodes << " dead " << dead
             << " critical " << critical << " tests " << tests << " angles " << passed << " open " << left
             << " maxrows " << maxrows << endl;
    }
};

void link(Graph& g,int x,int y) {
    g[x] |= bit(y);
    g[y] |= bit(x);
}

// Labels 0..m-1 are residual, m..n-2 the paired mates, u=n-1.
// The first c pairs each supply an additional four-element requirement.
// Project the vertices of R onto the equator. For each opposed pair
// of mates, all its contacts have the same angle modulo a quarter turn.
struct PhaseOrder {
    const Graph& g;
    int m,r;
    Mask R,H,support,active;
    int label[active_limit]{};
    Mask group[active_limit]{};

    PhaseOrder(const Graph& g,int m,int r)
      : g(g), m(m), r(r), R(bit(m)-1), H((bit(m+2*r)-1)^R) {
        support = neighbours(g,H)&R;
        active = (support|neighbours(g,support))&R;
        for (int x=0; x<m; x++) {
            if (g[x]&H) {
                label[x] = first(g[x]&H);
                int i = m + 2*((label[x]-m)/2);
                group[x] = (g[i]|g[i+1])&R;
            } else group[x] = bit(x);
        }
    }

    // Remove groups with no outgoing strict comparison.
    bool order(const Graph& C) const {
        Mask A=active;
        while (A) {
            Mask rest=0;
            for (Mask p=A; p; p&=p-1) {
                int i = first(p), t = first(C[i]);
                for (Mask q=g[i]&A; q; q&=q-1) {
                    int j = first(q);
                    if (C[j]&bit((t+1)&3)) {
                        rest |= group[i]&active;
                        break;
                    }
                }
            }
            if (rest==A) return false;
            A=rest;
        }
        return true;
    }

    bool search(Graph C,Mask free) const {
        if (!free) return order(C);
        int i=-1,k=10;
        for (Mask p=free; p; p&=p-1) {
            int x=first(p),a=size_of(C[x]);
            if (a<k) {
                i=x;
                k=a;
                if (k<2) break;
            }
        }
        free &= ~bit(i);
        for (Mask b=C[i]; b; b&=b-1) {
            Graph D=C;
            D[i]=b&-b;
            bool ok=true;
            for (Mask p=g[i]&free; p; p&=p-1) ok &= bool(D[first(p)] &= ~D[i]);
            if (support&bit(i)) {
                Mask same = (D[i]&5) ? 5 : 10;
                for (Mask p=group[i]&free; p; p&=p-1) {
                    int j = first(p);
                    ok &= bool(D[j] &= (label[i]==label[j] ? same : 15^same));
                }
            }
            if (ok && search(D,free)) return true;
        }
        return false;
    }

    bool possible() const {
        Graph C;
        C.fill(15);
        int i = first(g[m]&R), j = first(g[m+1]&R);
        C[i]=1;
        C[j]=2;
        return search(C,R);
    }
};

struct Search {
    int n,m,r,c,u;
    Mask R,H;
    Stats& stats;
    struct Node {
        Graph g, bans{}, conflict{};
        int used;
    };
    vector<Mask> contexts, rows, outer;
    vector<pair<int,int>> twins;

    Search(const Graph& g,int n,int r,int c,Stats& stats)
      : n(n),m(n-1-2*r),r(r),c(c),u(n-1),R(bit(m)-1),H((bit(u)-1)^R),stats(stats) {
        Node h{g,{},{},c};
        for (int j=0; j<c; j++) {
            Mask q = 15u << (4*j);
            contexts.push_back(q);
            for (int a=4*j; a<4*j+4; a++) h.conflict[a] |= q&~bit(a);
        }
        for (int i=0; i<m; i++) {
            for (Mask a=g[i]&(bit(i)-1); a; a&=a-1) {
                int j = first(a);
                Mask z = g[i]&g[j]&(bit(j)-1);
                if (z) contexts.push_back(bit(i)|bit(j)|z);
            }
            h.conflict[i] |= g[i]&R;
        }
        for (int i=c; i<r; i++) {
            link(h.g,m+2*i,u);
            link(h.g,m+2*i+1,u);
            link(h.g,m+2*i,m+2*i+1);
        }
        for (int i=0; i<m; i++) for (int j=i+1; j<m; j++)
            if (!((g[i]^g[j])&~(bit(i)|bit(j)))) twins.emplace_back(i,j);
        transversals(h,0,0);
        stats.maxrows = max<uint64_t>(stats.maxrows,rows.size());
        sort(rows.begin(),rows.end(),[](Mask x,Mask y){return size_of(x)<size_of(y);});
        visit(h,rows);
    }

    void transversals(const Node& h,Mask selected,Mask excluded) {
        for (Mask t : contexts) if (!(t&selected)) {
            for (Mask a=t&~excluded; a; a&=a-1) {
                int x = first(a);
                transversals(h,selected|bit(x),excluded|h.conflict[x]);
            }
            return;
        }
        rows.push_back(selected);
    }

    // Every ordinary mate contact and when c>0 every extra residual edge outside
    // triangles must be needed by a minimal cover of the initial rows.
    bool essential(const Node& h) const {
        Mask req=0;
        pair<int,int> P[64];
        int e=0;
        for (int i=0; i<m; i++) {
            if (i>=4*c && h.g[i]&H) req |= bit(i);
            for (Mask a=h.g[i]&(bit(i)-1); a; a&=a-1) {
                int j = first(a);
                if (c && !(h.g[i]&h.g[j])) {
                    assert(e<63);
                    P[e++] = {i,j};
                }
            }
        }
        uint64_t edges = (uint64_t(1)<<e)-1;
        for (Mask s : rows) {
            Mask add=0;
            uint64_t a=0;
            int k=0;
            for (int i=0; i<e; i++) {
                auto [x,y] = P[i];
                if (s&bit(x) && s&bit(y)) {
                    if (k++) break;
                    a = uint64_t(1)<<i;
                }
            }
            if (k>=2) continue;
            for (int i=2*c; i<2*h.used; i+=2) {
                Mask X = h.g[m+i]&s, Y = h.g[m+i+1]&s;
                if (X && Y) {
                    if (k++) break;
                    if (!(X&(X-1))) add |= X;
                    if (!(Y&(Y-1))) add |= Y;
                }
            }
            if (k==1) {
                req &= ~add;
                edges &= ~a;
            }
            if (!req && !edges) return true;
        }
        return false;
    }

    // The full graph test includes all bases incident with u. A removed
    // vertex is marked as meeting its bases, with no ban on its neighbours.
    bool colour_all(const Graph& g,Mask met,Mask excluded) const {
        Mask best=0;
        for (Mask t : outer) {
            if (t&met) continue;
            Mask q = t&~excluded;
            if (!q) return false;
            if (!best || size_of(q)<size_of(best)) best=q;
        }
        if (!best) return true;
        for (Mask a=best; a; a&=a-1) {
            int i = first(a);
            if (colour_all(g,met|bit(i),excluded|g[i])) return true;
        }
        return false;
    }

    void test(const Node& a) {
        stats.dead++;
        if (a.used<r) return;
        for (int i=0; i<u; i++) if (size_of(a.g[i])<3) return;
        if (!essential(a)) return;
        stats.critical++;
        outer.clear();
        for (int j=0; j<n; j++) for (Mask t=a.g[j]&(bit(j)-1); t; t&=t-1) {
            int i = first(t);
            Mask z = a.g[i]&a.g[j]&(bit(i)-1);
            if (z) outer.push_back(bit(i)|bit(j)|z);
        }
        for (int i=0; i<u; i++) if (!colour_all(a.g,bit(i),bit(i)|bit(u))) return;
        assert(!colour_all(a.g,0,bit(u)));
        stats.tests++;
        if (!PhaseOrder(a.g,m,r).possible()) return;
        ++stats.passed;
        cosine::Test filter;
        if (filter.refuted(n,a.g.data(),2)) return;
        stats.left++;
        cout << n << " " << r << " " << c;
        for (int i=0; i<n; i++) cout << " " << a.g[i];
        cout << endl;
    }

    bool assign(Node& h,int x,int side) const {
        int y = m+side;
        if (h.g[y]&bit(x)) return true;
        if ((h.g[x]&H) || size_of(h.g[y]&R)>=2 ||
            (neighbours(h.g,h.g[x])&h.g[y])) return false;
        Mask z = h.g[m+(side^1)]&R;
        if (z&h.bans[x]) return false;
        link(h.g,x,y);
        h.conflict[x] |= z;
        for (Mask q=z; q; q&=q-1) h.conflict[first(q)] |= bit(x);
        return true;
    }

    bool secondary(const Node& h,int side) const {
        Mask s = h.g[m+side]&R;
        return s && (h.g[first(s)]&s);
    }

    // At every possible pole among the current vertices, test the
    // directed inequalities between paired projections from 028b.
    static bool strict(const Graph& g,int n) {
        int mate[active_limit];
        for (int v=n-1; v>=0; --v) {
            Mask M=0;
            for (Mask q=g[v]; q; q&=q-1) {
                int h = first(q);
                for (Mask a=g[h]&~g[v]&~bit(v); a; a&=a-1) {
                    int x = first(a);
                    Mask y = g[h]&g[x];
                    if (y) {
                        M |= bit(x);
                        mate[x] = first(y);
                    }
                }
            }
            if (size_of(M)<6) continue;
            while (M) {
                Mask keep=0;
                for (Mask q=M; q; q&=q-1) {
                    int x = first(q);
                    if ((g[mate[x]]&~bit(x))&M) keep |= bit(x);
                }
                if (keep==M) return false;
                M=keep;
            }
        }
        return true;
    }

    void child(Node& h,const vector<Mask>& A,int x,int y) {
        vector<Mask> B;
        B.reserve(A.size());
        for (Mask s : A) {
            if ((s&bit(x)) && (h.conflict[x]&s)) continue;
            if ((s&bit(y)) && (h.conflict[y]&s)) continue;
            B.push_back(s);
        }
        visit(h,B);
    }

    void visit(Node h,const vector<Mask>& A) {
        stats.nodes++;
        if (!strict(h.g,n)) return;
        if (A.empty()) {
            test(h);
            return;
        }
        if (A.size()<size_t(r-h.used)) return;
        Mask avail = R&~neighbours(h.g,H);
        if (size_of(avail)<2*(r-h.used)) return;

        // Overestimate the possible extra conflicts for this subtree.
        Graph virt{}, real{}, can{}, legal{};
        if (h.used<r)
            for (Mask a=avail; a; a&=a-1) virt[first(a)]=avail;
        for (int j=2*c; j<2*h.used; j++) {
            int t = m+j;
            Mask Z = h.g[t]&R;
            legal[j] = Z;
            if (size_of(Z)<2) {
                Mask yes = avail&~neighbours(h.g,neighbours(h.g,h.g[t]));
                yes &= ~neighbours(h.bans,h.g[m+(j^1)]&R);
                if (secondary(h,j^1)) yes &= ~neighbours(h.g,Z);
                legal[j] |= yes;
            }
        }
        for (int j=2*c; j<2*h.used; j++)
            for (Mask a=legal[j]; a; a&=a-1) virt[first(a)] |= legal[j^1];
        for (int i=0; i<m; i++) {
            Mask q = neighbours(h.g,h.g[i]);
            Mask forbid = h.bans[i]|h.conflict[i]|bit(i);
            // A common mate may complete this edge. It cannot
            // complete both sides of an ordinary pair.
            Mask near=q;
            if (i>=4*c && (h.g[i]&H)) {
                int j = first(h.g[i]&H)-m;
                if (!secondary(h,j^1)) near=neighbours(h.g,h.g[i]&R);
            }
            if (c) real[i] = R&~(near|neighbours(h.g,q)|forbid);
            virt[i] &= ~forbid;
            can[i] = real[i]|virt[i];
            if (size_of(h.g[i])+size_of(real[i])+int(virt[i] && (avail&bit(i)))<3)
                return;
        }
        // Keep the lexicographically largest conflict matrix for twin swaps.
        for (auto [i,j] : twins) {
            Mask diff = ((h.conflict[i]^h.conflict[j])|can[i]|can[j])&~(bit(i)|bit(j));
            Mask b = diff & -diff;
            if ((b&h.conflict[j]) && !(b&(can[i]|h.conflict[i]))) return;
        }
        // A still-needed contact has a private witness among the
        // surviving rows. A degree-two vertex needs another contact.
        Graph co{};
        for (Mask s : A) for (Mask a=s; a; a&=a-1) co[first(a)] |= s;
        Mask fresh=0, chosen=0;
        int pivot=-1, best=10000, req=0;
        for (int x=0; x<m; x++) {
            can[x] &= co[x];
            if ((avail&bit(x)) && (virt[x]&co[x]&avail)) fresh |= bit(x);
            if (size_of(h.g[x])<3) {
                req++;
                int a = size_of(can[x]);
                if (!a) return;
                if (a<best) {
                    best=a;
                    pivot=x;
                }
            }
        }
        if (!c && req+size_of(R&~avail)>4*r) return;
        if (size_t(req)>2*A.size() || size_of(fresh)<2*(r-h.used)) return;
        for (Mask s : A) {
            int a=0;
            for (Mask p=s; p; p&=p-1) {
                int x = first(p);
                a += size_of(can[x]&(p&(p-1)));
                if (a>=best) break;
            }
            if (a<best) {
                best=a;
                chosen=s;
                pivot=-1;
                if (!a) return;
            }
        }
        for (Mask p=(pivot<0 ? chosen : bit(pivot)); p; p&=p-1) {
            int x = first(p);
            for (Mask b=(pivot<0 ? (p&(p-1)) : R)&can[x]; b; b&=b-1) {
                int y = first(b);
                if (real[x]&bit(y)) {
                    Node d=h;
                    link(d.g,x,y);
                    link(d.conflict,x,y);
                    child(d,A,x,y);
                }
                if (virt[x]&bit(y)) {
                    for (int s=2*c; s<2*h.used; s++)
                        if ((legal[s]&bit(x)) && (legal[s^1]&bit(y))) {
                            Node d=h;
                            if (assign(d,x,s) && assign(d,y,s^1) &&
                                !(secondary(d,s) && secondary(d,s^1))) child(d,A,x,y);
                        }
                    if (h.used<r && !(h.g[x]&H) && !(h.g[y]&H)) {
                        Node d=h;
                        int s = 2*d.used++;
                        if (assign(d,x,s) && assign(d,y,s^1)) child(d,A,x,y);
                    }
                }
                link(h.bans,x,y);
            }
        }
    }
};

struct Generate {
    int n,r,c;
    int m=n-1-2*r;
    int u=n-1;
    Stats stats{};
    set<Graph> seen,extras;

    // With no four-element requirements first fix all residual edges,
    // including the extra edges. Only virtual conflicts remain to add.
    void complete(const Graph& g) {
        if (!extras.insert(key(g,m)).second) return;
        if (!Search::strict(g,n)) return;
        int need=0;
        for (int x=0; x<m; x++) if (size_of(g[x])<3) need++;
        if (need<=4*r) Search(g,n,r,c,stats);
        for (int i=1; i<m; i++) {
            Mask q = neighbours(g,g[i]);
            for (Mask a=(bit(i)-1)&~(g[i]|q|neighbours(g,q)); a; a&=a-1) {
                Graph h=g;
                link(h,i,first(a));
                complete(h);
            }
        }
    }

    Generate(int n,int r,int c) : n(n),r(r),c(c) {
        assert(n==24 && 1<=r && r<=5 && 0<=c && c<=r && 2*r+2*c<=m);
        Graph g{};
        for (int i=0; i<c; i++) {
            int a=m+2*i,b=a+1;
            link(g,a,u);
            link(g,b,u);
            link(g,a,b);
            for (int j=0; j<4; j++) link(g,4*i+j,a+j/2);
            link(g,4*i,4*i+1);
            link(g,4*i+2,4*i+3);
        }
        visit(g);
        cerr << "done " << n << " " << r << " " << c << " seen " << seen.size() << " ";
        stats.report();
        assert(stats.left==0);
    }

    void visit(const Graph& g) {
        Graph h=g;
        // The marked mates have loops only in the isomorphism key.
        for (int i=0; i<2*c; i++) h[m+i] |= bit(m+i);
        auto k = key(h,c?n:m);
        if (!seen.insert(k).second) return;
        if (all_of(g.begin(),g.begin()+m,[](Mask x){return x!=0;})) {
            ++stats.bare;
            if (stats.bare%1000==0) stats.report();
            if (c) Search(g,n,r,c,stats);
            else {
                extras.clear();
                complete(g);
            }
        }
        Mask far[active_limit];
        for (int i=0; i<m; i++) {
            Mask z=bit(i);
            for (int d=0; d<3; d++) z |= neighbours(g,z);
            far[i] = (bit(i)-1)&~z;
        }
        for (int i=2; i<m; i++) for (Mask y=far[i]; y; y&=y-1) {
            int j = first(y);
            for (Mask z=far[i]&far[j]; z; z&=z-1) {
                int l = first(z);
                Graph h=g;
                link(h,i,j);
                link(h,i,l);
                link(h,j,l);
                visit(h);
            }
        }
    }
};

int main(int argc,char** argv) {
    if (argc==2 && string(argv[1])=="--example") {
        Graph g{};
        Stats stats;
        for (Mask& x : g) assert(cin>>x);
        Search(g,25,4,1,stats);
        stats.report();
        assert(stats.left==1);
    } else {
        assert(argc==3);
        Generate(24,stoi(argv[1]),stoi(argv[2]));
    }
}

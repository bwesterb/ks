// 057zzh. Three wings on 24 rays, without a double wing.
// The joint cover of 051k, specialized to no positive four-set
// and allowing some fixed shared sides at the start.
#define main previous_degree_four_main
#include "../connectivity/degree_four.cpp"
#undef main

struct Joint {
    static constexpr int n=24,m=17,r=3,u=23;
    static constexpr Mask R=bit(m)-1,H=(bit(u)-1)^R;
    int fixed;
    Mask held=0;
    Stats& stats;
    struct Node {
        Graph g, bans{}, conflict{};
        int used;
    };
    vector<Mask> contexts, rows, outer;
    vector<pair<int,int>> twins;

    Joint(const Graph& g,int fixed,Stats& stats) : fixed(fixed),stats(stats) {
        Node h{g,{},{},fixed};
        for (int j=0; j<fixed; j++) held|=g[m+2*j]&R;
        for (int i=0; i<m; i++) {
            for (Mask a=g[i]&(bit(i)-1); a; a&=a-1) {
                int j = first(a);
                Mask z = g[i]&g[j]&(bit(j)-1);
                if (z) contexts.push_back(bit(i)|bit(j)|z);
            }
            h.conflict[i] |= g[i]&R;
        }
        for (int i=fixed; i<r; i++) {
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

    // Every new mate contact and every extra residual edge outside
    // triangles must be needed by a minimal cover of the initial rows.
    bool essential(const Node& h) const {
        Mask req=0;
        pair<int,int> P[64];
        int e=0;
        for (int i=0; i<m; i++) {
            if (!(held&bit(i)) && h.g[i]&H) req |= bit(i);
            for (Mask a=h.g[i]&(bit(i)-1); a; a&=a-1) {
                int j = first(a);
                if (!(h.g[i]&h.g[j])) {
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
            for (int i=0; i<2*h.used; i+=2) {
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
        for (int depth:{2,8,34}) if (filter.refuted(n,a.g.data(),depth)) return;
        stats.left++;
        cout << n << " " << r << " " << fixed;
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
        if (!Search::strict(h.g,n)) return;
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
        for (int j=0; j<2*h.used; j++) {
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
        for (int j=0; j<2*h.used; j++)
            for (Mask a=legal[j]; a; a&=a-1) virt[first(a)] |= legal[j^1];
        for (int i=0; i<m; i++) {
            Mask q = neighbours(h.g,h.g[i]);
            Mask forbid = h.bans[i]|h.conflict[i]|bit(i);
            // A common mate may complete this edge. It cannot
            // complete both sides of an ordinary pair.
            Mask near=q;
            if (h.g[i]&H) {
                int j = first(h.g[i]&H)-m;
                if (!secondary(h,j^1)) near=neighbours(h.g,h.g[i]&R);
            }
            real[i] = R&~(near|neighbours(h.g,q)|forbid);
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
                    for (int s=0; s<2*h.used; s++)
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

struct Enumerate {
    static constexpr int u=23,m=17;
    static constexpr Mask R=bit(m)-1;
    int lo,hi;
    set<Graph> seen,marked;
    unsigned covered[24]{};
    Stats stats[24]{};

    void groups(const Graph& g,int t,int j,Mask used) {
        assert(6<=t && t<=7 && 0<=j && j<=9-t);
        Graph h=g;
        for (int i=0; i<j; ++i) h[m+i]|=bit(m+i);
        if (!marked.insert(key(h,m+j)).second) return;
        if (j==9-t) {
            Graph q{};
            for (int i=0; i<m; i++) q[i]=g[i]&R;
            for (int i=0; i<j; ++i) {
                int x=m+2*i;
                link(q,x,u);
                link(q,x+1,u);
                link(q,x,x+1);
                for (Mask p=g[m+i]; p; p&=p-1) link(q,x,first(p));
            }
            ++stats[t].bare;
            Joint(q,j,stats[t]);
            return;
        }
        for (int i=1; i<m; i++) if (!(used&bit(i))) {
            Mask z=bit(i);
            for (int d=0; d<3; ++d) z|=neighbours(g,z);
            for (Mask p=(bit(i)-1)&~(z|used); p; p&=p-1) {
                int l=first(p);
                Graph a=g;
                link(a,i,l);
                link(a,i,m+j);
                link(a,l,m+j);
                groups(a,t,j+1,used|bit(i)|bit(l));
            }
        }
    }

    void visit(const Graph& g,int t) {
        if (!seen.insert(key(g,m)).second) return;
        if (all_of(g.begin(),g.begin()+m,[](Mask x){return x!=0;})) {
            assert(6<=t && t<=11);
            ++covered[t];
            if (lo<=t && t<=hi) {
                if (t<=7) groups(g,t,0,0);
                else {
                    ++stats[t].bare;
                    Joint(g,0,stats[t]);
                }
                cerr<<double(clock())/CLOCKS_PER_SEC<<" t "<<t<<" cover "<<covered[t]<<" ";
                stats[t].report();
            }
        }
        Mask far[m];
        for (int i=0; i<m; i++) {
            Mask z=bit(i);
            for (int d=0; d<3; d++) z|=neighbours(g,z);
            far[i]=(bit(i)-1)&~z;
        }
        for (int i=2; i<m; i++) for (Mask y=far[i]; y; y&=y-1) {
            int j=first(y);
            for (Mask z=far[i]&far[j]; z; z&=z-1) {
                int l=first(z);
                Graph h=g;
                link(h,i,j);
                link(h,i,l);
                link(h,j,l);
                visit(h,t+1);
            }
        }
    }

    Enumerate(int a,int b) : lo(a),hi(b) {
        assert(6<=lo && lo<=hi && hi<=11);
        visit(Graph{},0);
        cerr<<"cover keys "<<seen.size()<<endl;
        for (int t=lo; t<=hi; ++t) {
            cerr<<"done "<<t<<" cover "<<covered[t]<<" ";
            stats[t].report();
            assert(stats[t].left==0);
        }
    }
};

int main(int argc,char** argv) {
    assert(argc==1 || argc==3);
    Enumerate(argc==3?stoi(argv[1]):6,argc==3?stoi(argv[2]):11);
}

// 057zzaq. A twenty-base even family plus one arbitrary ray.
// Read the ray graphs produced by even_duals.cpp with EVEN_TWENTY.
// Pipe graph6 output through ../path-signs/sign_rank.cpp.
#define EVEN_EXTENSION
#include "even_signs.cpp"
#include <set>

namespace {
struct Totals {
    uint64_t graphs=0, parity=0, nodes=0, assignments=0, signs=0, order=0, open=0;
    uint64_t profiles=0, blocks=0, leaves=0;
} stats;

using Rows=array<Mask,31>;
struct Edge {
    int i,j;
    bool present(const Rows& g) const { return g[i]&bit(j); }
    void add(Rows& g) const {
        g[i]|=bit(j);
        g[j]|=bit(i);
    }
    bool possible(const Rows& g) const {
        if (present(g)) return true;
        // A nonedge closing a three-step walk makes a square.
        for (Mask t=g[i];t;t&=t-1) if (g[first(t)]&g[j]) return false;
        // All triangles at the outside ray 30 have already been fixed.
        if (i==30) return !(g[i]&g[j]);
        return !(g[i]&g[j]&bit(30));
    }
};
struct Choice {
    // One edge, or all edges of a triangle of old rays.
    Edge e[3];
    int n;
    explicit Choice(Edge a):e{a},n(1) {}
    Choice(int i,int j,int k):e{{i,j},{i,k},{j,k}},n(3) {}
    bool possible(const Rows& g) const {
        for (int i=0;i<n;i++) if (!e[i].possible(g)) return false;
        return true;
    }
    bool present(const Rows& g) const {
        for (int i=0;i<n;i++) if (!e[i].present(g)) return false;
        return true;
    }
    bool apply(Rows& g) const {
        for (int i=0;i<n;i++) {
            if (!e[i].possible(g)) return false;
            e[i].add(g);
        }
        return true;
    }
};

struct Extension {
    Rows old{},far{},unk{};
    vector<Mask> bases,matching;
    vector<Edge> edges,pairs;
    vector<Basis> triangles;
    vector<vector<Choice>> need;

    // Independent selections hitting the twenty old bases.
    void choose(Mask s,Mask ban) {
        for (Mask b:bases) if (!(s&b)) {
            for (Mask t=b&~ban;t;t&=t-1) {
                int i=first(t);
                choose(s|bit(i),ban|old[i]);
            }
            return;
        }
        matching.push_back(s);
    }

    // One blocked row for every old selection still eligible with
    // either value of the outside ray.
    bool rows() {
        need.clear();
        for (Mask s:matching) {
            bool zero=true,one=true;
            for (auto [i,j]:pairs) {
                int count=popcount(s&(bit(i)|bit(j)));
                zero&=count==1;
                one&=count==0;
            }
            if (!zero && !one) continue;
            vector<Choice> row;
            for (Edge e:edges) if ((s&bit(e.i))&&(s&bit(e.j))) row.emplace_back(e);
            for (auto [i,j,k]:triangles) if (!(s&(bit(i)|bit(j)|bit(k))))
                row.emplace_back(i,j,k);
            if (zero) {
                if (row.empty()) return false;
                need.push_back(row);
            }
            // When there are no mixed bases, the zero row implies
            // the one row too.
            if (one && !zero) {
                for (Mask t=s;t;t&=t-1) row.emplace_back(Edge{30,first(t)});
                need.push_back(row);
            }
        }
        return true;
    }

    void emit(const Rows& g) const {
        int n=popcount(g[30])>=3?31:30;
        string s(1+(n*(n-1)+11)/12,'?');
        s[0]+=n;
        for (int i=1,z=0;i<n;i++) for (int j=0;j<i;j++,z++)
            if (g[i]&bit(j)) s[1+z/6]+=1<<(5-z%6);
        stats.leaves++;
        cout<<s<<"\n";
    }

    void block(const Rows& g) {
        stats.blocks++;
        size_t low=SIZE_MAX;
        const vector<Choice>* best=nullptr;
        for (const auto& row:need) {
            size_t k=0;
            for (const Choice& c:row) {
                if (c.present(g)) { k=SIZE_MAX; break; }
                if (c.possible(g)) k++;
            }
            if (!k) return;
            if (k<low) { low=k; best=&row; }
        }
        if (!best) {
            emit(g);
            return;
        }
        for (const Choice& c:*best) {
            Rows h=g;
            if (c.apply(h)) block(h);
        }
    }

    void profiles(const Rows& g,Mask allowed,size_t start) {
        // The current selection of pairs can be the full list.
        stats.profiles++;
        if (rows()) block(g);
        for (size_t z=start;z<edges.size();z++) {
            auto [i,j]=edges[z];
            if (!(allowed&bit(i)) || !(allowed&bit(j))) continue;
            Rows h=g;
            if (!edges[z].possible(h)) continue;
            edges[z].add(h);
            // The new pair is distant from all previous endpoints
            // in the old graph. Add its two edges at 30.
            Edge{30,i}.add(h);
            Edge{30,j}.add(h);
            pairs.push_back(edges[z]);
            profiles(h,allowed&far[i]&far[j],z+1);
            pairs.pop_back();
        }
    }

    Extension(const Graph& G,const Signs& S,const vector<Basis>& B) {
        assert(G.n==30 && B.size()==20);
        for (auto [i,j,k]:B) bases.push_back(bit(i)|bit(j)|bit(k));
        for (int i=0;i<30;i++) {
            old[i]=G.g[i];
            for (int j=0;j<i;j++) {
                if (!(G.g[i]&bit(j)) && !(G.g[i]&G.g[j])) {
                    far[i]|=bit(j);
                    far[j]|=bit(i);
                }
                if (!(G.g[i]&bit(j)) && (S.D[i][j]==unknown || !S.D[i][j])) {
                    assert(far[i]&bit(j));
                    edges.push_back({i,j});
                    edges.back().add(unk);
                }
            }
        }
        // Every old pair already known perpendicular has its third
        // basis member. A new triangle among old rays uses three new pairs.
        for (auto [i,j]:edges)
            for (Mask t=unk[i]&unk[j]&(bit(j)-1);t;t&=t-1)
                triangles.push_back({i,j,first(t)});
        choose(0,0);
        profiles(old,bit(30)-1,0);
    }
};

// Gauge-fixed determinant signs are affine forms in h binary variables.
// Bit zero stores the constant. Bit 63 tags a known nonzero dot product.
struct Affine {
    using U=uint64_t;
    static constexpr U tag=U(1)<<63, missing=~U(0);
    const Graph& G;
    int h;
    U sign[W]{},D[N][N]{};
    vector<Basis> bases;
    vector<array<U,3>> rules;
    Signs S;
    Order O;
    bool survived=false;

    explicit Affine(const Graph& G):G(G),h(G.h) {
        assert(G.n==30 && 0<=h && h<=62);
        int k=0;
        sign[0]=1;
        for (int i=1;i<=G.sys.m;i++) {
            if (!G.sys.used[i]) sign[i]=bit(++k);
            else for (int j=0;j<i;j++)
                if (G.sys.table[i][j>>6]&bit(j&63)) sign[i]^=sign[j];
        }
        assert(k==h);
        for (int i=0;i<30;i++) for (int j=0;j<i;j++) {
            auto [a,b,f]=G.ref[i][j];
            D[i][j]=D[j][i]=(G.g[i]&bit(j))?0:!a?missing:(sign[a]^sign[b]^f)|tag;
            if (G.g[i]&bit(j))
                for (Mask t=G.g[i]&G.g[j]&(bit(j)-1);t;t&=t-1)
                    bases.push_back({i,j,first(t)});
        }
        clauses();
        visit();
        stats.open+=survived;
    }

    void clauses() {
        set<array<U,3>> unique;
        for (auto B:bases) {
            auto outside=[&](int i){ return find(B.begin(),B.end(),i)==B.end(); };
            for (int i=0;i<30;i++) if (outside(i))
                for (int j=0;j<i;j++) if (outside(j) && D[i][j]!=missing) {
                    // In a sum of known nonzero terms some two
                    // must have different signs.
                    array<U,4> terms{};
                    int num=0;
                    if (D[i][j]) terms[num++]=D[i][j]^1;
                    bool known=true;
                    for (int x:B) {
                        if (!D[i][x] || !D[j][x]) continue;
                        if (D[i][x]==missing || D[j][x]==missing) {
                            known=false;
                            break;
                        }
                        terms[num++]=(D[i][x]^D[j][x])|tag;
                    }
                    if (!known || !num) continue;
                    sort(terms.begin(),terms.begin()+num);
                    array<U,3> q{};
                    for (int z=1;z<num;z++) q[z-1]=terms[z]^terms[0];
                    sort(q.begin(),q.end());
                    unique.insert(q);
                }
        }
        rules.assign(unique.begin(),unique.end());
    }

    // Incremental binary elimination. The highest nonconstant bit
    // of each stored expression is the variable it determines.
    U pivot[64]{};
    int stack[64]{},depth=0;
    U reduce(U x) const {
        U r=0;
        while (x>1) {
            int k=63-countl_zero(x);
            if (pivot[k]) x^=pivot[k];
            else {
                r|=bit(k);
                x^=bit(k);
            }
        }
        return r|x;
    }
    void add(U x) {
        int k=63-countl_zero(x);
        assert(k>0 && !pivot[k]);
        stack[depth++]=k;
        pivot[k]=x;
    }

    void visit() {
        stats.nodes++;
        U branch=0;
        int previous;
        do {
            previous=depth;
            branch=0;
            for (auto q:rules) {
                U z=reduce(q[2]),y=reduce(q[1]),x=reduce(q[0]);
                // A subset with XOR 1 makes simultaneous zeros impossible.
                if (z==1 || y==1 || x==1 || (z^y)==1 || (y^x)==1 ||
                    (x^z)==1 || (x^y^z)==1) continue;
                if (!z) swap(z,y);
                if (!z) swap(z,x);
                if (!z) return;
                if ((!x||x==z) && (!y||y==z)) add(z^1);
                else if (!branch) branch=z;
            }
        } while (previous!=depth);
        if (depth==h) {
            U a=1;
            for (int i=1;i<=h;i++) {
                assert(pivot[i]);
                if (popcount(a&pivot[i])&1) a|=bit(i);
            }
            check(a);
            return;
        }
        if (!branch) for (int i=1;i<=h;i++) if (!pivot[i]) { branch=bit(i); break; }
        int d=depth;
        add(branch);
        visit();
        while (depth>d) pivot[stack[--depth]]=0;
        add(branch^1);
        visit();
    }

    void check(U assignment) {
        stats.assignments++;
        for (int i=0;i<30;i++) {
            S.D[i][i]=1;
            for (int j=0;j<i;j++)
                S.D[i][j]=S.D[j][i]=!D[i][j]?0:D[i][j]==missing?unknown:
                                       (popcount(assignment&D[i][j])&1)?-1:1;
        }
        if (!S.propagate(30,bases)) return;
        stats.signs++;
        if (!O.possible(30,S,bases)) return;
        stats.order++;
        survived=true;
#ifdef EVEN_CLASSIFY
        cout<<assignment<<" ";
        for (int i=0;i<30;i++) for (int j=0;j<i;j++)
            cout<<"-0+?"[S.D[i][j]+1];
        cout<<"\n";
#else
        Extension run(G,S,bases);
#endif
    }
};
}

int main() {
    string s;
    while (cin>>s) {
        Graph G(s);
        if (G.n<30) continue;
        stats.graphs++;
        if (!G.paths(false)) continue;
        stats.parity++;
#ifdef EVEN_CLASSIFY
        cout<<">"<<s<<"\n";
#endif
        Affine run(G);
    }
    cerr<<"graphs "<<stats.graphs<<" consistent "<<stats.parity
        <<" nodes "<<stats.nodes<<" assignments "<<stats.assignments
        <<" signs "<<stats.signs<<" order "<<stats.order<<" open "<<stats.open<<"\n";
    cerr<<"profiles "<<stats.profiles<<" block nodes "<<stats.blocks
        <<" leaves "<<stats.leaves<<"\n";
}

// 057zzbb. Affine pruning for the exceptional nineteen-base profile.
#define SINGLETON_EXTENSION
#include "singleton_signs.cpp"
#include <set>

namespace {
using Clause=array<Mask,3>;
bool include_signs=false, use_order=true, use_logs=false;
struct Affine {
    ShortGraph& G;
    static constexpr int max_free=56;
    int h=0;
    Mask wedge[W]{};
    vector<Clause> clauses;
    // High bit set for a known nonzero dot product. The lower bits
    // encode an affine form whose value is one for a negative sign.
    static constexpr Mask mark=Mask(1)<<63, missing=~Mask(0);
    Mask D[N][N]{};
    explicit Affine(ShortGraph& g): G(g) {
        wedge[0]=1;
        auto& sys=G.sys;
        assert(sys.m-sys.rank<=max_free);
        for (int i=1; i<=sys.m; i++) {
            if (!sys.used[i]) wedge[i]=bit(++h);
            else for (int j=0; j<i; j++)
                if (sys.table[i][j>>6]&bit(j&63)) wedge[i]^=wedge[j];
        }
        assert(h==sys.m-sys.rank);
        for (int i=0; i<G.n; i++) for (int j=0; j<i; j++) {
            auto [a,b,f]=G.ref[i][j];
            D[i][j]=D[j][i]=(G.g[i]&bit(j)) ? 0 : !a ? missing :
                      (wedge[a]^wedge[b]^f)|mark;
        }
        // Every nonempty signed expansion needs two opposite terms.
        set<Clause> unique;
        for (auto B:G.bases) for (int i=0; i<G.n; i++) {
            if (find(B.begin(),B.end(),i)!=B.end()) continue;
            for (int j=0; j<i; j++) {
                if (find(B.begin(),B.end(),j)!=B.end() || D[i][j]==missing) continue;
                int k=0;
                Mask terms[4];
                if (D[i][j]) terms[k++]=D[i][j]^1;
                bool known=true;
                for (int x:B) {
                    if (!D[i][x] || !D[j][x]) continue;
                    if (D[i][x]==missing || D[j][x]==missing) {
                        known=false;
                        break;
                    }
                    terms[k++]=(D[i][x]^D[j][x])|mark;
                }
                if (!known || !k) continue;
                Clause q{};
                for (int m=1; m<k; m++) q[m-1]=terms[m]^terms[0];
                sort(q.begin(),q.end());
                if (find(q.begin(),q.end(),1)==q.end()) unique.insert(q);
            }
        }
        clauses.assign(unique.begin(),unique.end());
    }

    uint64_t tried=0,passed=0;
    void check(Mask a, const string& line) {
        tried++;
        Signs S;
        for (int i=0; i<G.n; i++) {
            S.D[i][i]=1;
            for (int j=0; j<i; j++) {
                Mask t=D[i][j];
                S.D[i][j]=S.D[j][i]=!t ? 0 : t==missing ? unknown :
                                      (popcount(a&t)&1) ? -1 : 1;
            }
        }
        if (!S.propagate(G.n,G.bases)) return;
        Order O;
        if (use_order && !O.possible(G.n,S,G.bases)) return;
        if (use_logs) {
            Bits v{};
            for (int i=0; i<=G.sys.m; i++)
                if (popcount(wedge[i]&a)&1) v[i>>6]|=bit(i&63);
            if (h<=30) assert(v==G.sys.solution(a>>1));
            Test T;
            T.relations(S,G,v);
            if (T.impossible()) return;
        }
        passed++;
        cout<<line;
        if (include_signs) {
            cout<<' ';
            for (int i=0; i<G.n; i++) for (int j=0; j<i; j++)
                cout<<"-0+?"[S.D[i][j]+1];
            cout<<'\n';
            return;
        }
        for (int i=0; i<G.n; i++) for (int j=0; j<i; j++) {
            if ((G.g[i]&bit(j)) || abs(S.D[i][j])==1) continue;
            cout<<' '<<i<<','<<j;
        }
        cout<<'\n';
    }

    using Echelon=array<Mask,max_free+1>;
    void visit(Echelon p, const string& line) {
        auto reduce=[&](Mask x) {
            Mask r=0;
            while (x>1) {
                int k=63-countl_zero(x);
                if (p[k]) x^=p[k];
                else {
                    r|=bit(k);
                    x^=bit(k);
                }
            }
            return r|x;
        };
        auto add=[&](Mask x) {
            int k=63-countl_zero(x);
            assert(k>0 && !p[k]);
            p[k]=x;
        };
        bool changed;
        Mask branch;
        do {
            changed=false;
            branch=0;
            for (auto q:clauses) {
                Mask one=0;
                bool several=false;
                for (Mask t:q) {
                    Mask u=reduce(t);
                    if (u==1) {
                        one=1;
                        break;
                    }
                    if (!u) continue;
                    if (one && one!=u) several=true;
                    one=u;
                }
                if (!one) return;
                if (one==1) continue;
                if (!several) {
                    add(one^1);
                    changed=true;
                } else if (!branch) branch=one;
            }
        } while (changed);
        if (!branch) for (int i=1; i<=h; i++) if (!p[i]) {
            branch=bit(i);
            break;
        }
        if (branch) {
            int k=63-countl_zero(branch);
            add(branch);
            visit(p,line);
            p[k]^=1;
            visit(p,line);
        } else {
            Mask a=1;
            for (int i=1; i<=h; i++) if (popcount(a&p[i])&1) a|=bit(i);
            check(a,line);
        }
    }
};
}

#ifndef PAIR_LIFT
int main(int argc, char** argv) {
    use_logs=argc==2 && string(argv[1])=="log-signed";
    include_signs=use_logs || (argc==2 && string(argv[1])=="signed");
    uint64_t total=0,consistent=0,tried=0,passed=0;
    string s;
    while (cin>>s) {
        total++;
        ShortGraph G(s);
        if (!G.paths()) continue;
        consistent++;
        Affine a(G);
        a.visit({},s);
        tried+=a.tried;
        passed+=a.passed;
    }
    cerr<<"lists "<<total<<", paths consistent "<<consistent
        <<", assignments "<<tried<<", passed "<<passed<<'\n';
}
#endif

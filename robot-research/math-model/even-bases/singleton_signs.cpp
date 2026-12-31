// 057zzba. Enumerate the free path signs. Unknown dot products remain
// unknown until a single-factor sign rule forces them.
#ifdef NDEBUG
#error This verifier requires assertions.
#endif
#define EVEN_EXTENSION
#include "even_signs.cpp"
#include "strict_logs.hpp"

namespace {
struct ShortGraph {
    int n,wedge[N][N]{};
    Mask g[N]{};
    Path ref[N][N]{};
    Parity sys;
    vector<Basis> bases;

    explicit ShortGraph(const string& s) {
        n=s[0]-63;
        assert(4<=n && n<=N && int(s.size())==1+(n*(n-1)+11)/12);
        for (int i=1,z=0; i<n; i++) for (int j=0; j<i; j++,z++) {
            if (((s[1+z/6]-63)>>(5-z%6))&1) {
                g[i]|=bit(j);
                g[j]|=bit(i);
            }
        }
        for (int x=0; x<n; x++) {
            assert(popcount(g[x])>=2);
            for (Mask a=g[x]; a; a&=a-1) for (Mask b=a&(a-1); b; b&=b-1) {
                int i=first(a), j=first(b);
                assert(!wedge[i][j]);
                wedge[i][j]=wedge[j][i]=++sys.m;
                if (x>j && (g[i]&bit(j))) bases.push_back({i,j,x});
            }
        }
    }

    bool paths() {
        for (int x=0; x<n; x++) for (Mask t=g[x]&(bit(x)-1); t; t&=t-1) {
            int y=first(t);
            for (Mask p=g[x]&~bit(y); p; p&=p-1)
            for (Mask q=g[y]&~bit(x); q; q&=q-1) {
                int i=first(p), j=first(q);
                assert(!(g[i]&bit(j)));
                int a=wedge[i][y], b=wedge[x][j], f=(i>y)^(x>j);
                auto [c,d,r]=ref[i][j];
                if (i==j || c) {
                    if (!sys.insert(a,b,c,d,f^r)) return false;
                } else ref[i][j]=ref[j][i]={a,b,f};
            }
        }
        // Fix orientations. The neighbours of any degree-two vertex
        // must already have their orientations fixed independently.
        int prior=sys.rank;
        for (int x=0; x<n; x++) {
            Mask a=g[x], b=a&(a-1), c=b&(b-1);
            int i=first(a), j=first(b);
            if (!c) {
                assert(popcount(g[i])>=3 && popcount(g[j])>=3);
                assert(sys.insert(wedge[i][j],0,0,0,0));
            } else {
                int k=first(c);
                assert(sys.insert(wedge[i][j],wedge[j][k],wedge[i][k],0,0));
            }
        }
        assert(prior+n==sys.rank);
        return true;
    }
};

struct Test: StrictLogs {
    int id[N][N]{};
    struct Term { int u,v; };
    void balance(const Term* small, int a, const Term* big, int b) {
        if (min(a,b)!=1) return;
        if (a<b) {
            swap(small,big);
            swap(a,b);
        }
        for (int i=0; i<a; i++)
            (a==1 ? eq : gt).push_back({small[i].u,small[i].v,big[0].u,big[0].v});
    }
    void relations(const Signs& S, const ShortGraph& G, const Bits& signs) {
        const auto& D=S.D;
        // Index common-normal pairs first to keep the elimination sparse.
        for (int z=1; z>=0; z--) for (int i=1; i<G.n; i++) for (int j=0; j<i; j++) {
            if (abs(D[i][j])!=1) continue;
            bool common=false;
            for (int x=0; x<G.n; x++) if (!D[i][x] && !D[j][x]) common=true;
            if (common==z) id[i][j]=id[j][i]=++m;
        }
        for (int i=1; i<=m; i++) gt.push_back({i,0,0,0});
        for (auto B:G.bases) for (int i=0; i<G.n; i++) {
            if (find(B.begin(),B.end(),i)!=B.end()) continue;
            for (int j=0; j<i; j++) {
                if (find(B.begin(),B.end(),j)!=B.end() || D[i][j]==unknown) continue;
                Term plus[4],minus[4];
                int a=0,b=0;
                if (D[i][j]) (D[i][j]>0 ? minus[b++] : plus[a++])={id[i][j],0};
                bool known=true;
                for (int k:B) {
                    int p=D[i][k]*D[j][k];
                    if (!p) continue;
                    if (abs(p)!=1) {
                        known=false;
                        break;
                    }
                    (p>0 ? plus[a++] : minus[b++])={id[i][k],id[j][k]};
                }
                if (known) balance(plus,a,minus,b);
            }
        }
        // Signed cofactor identity between two frames. Use only the
        // three-nonzero-term case, hence only strict inequalities.
        auto orientation=[&](Basis B) {
            int k=G.wedge[B[0]][B[2]];
            return signs[k>>6]&bit(k&63) ? -1 : 1;
        };
        for (auto U:G.bases) for (auto V:G.bases) if (U<V) {
            int s=orientation(U)*orientation(V);
            for (int i=0; i<3; i++) for (int j=0; j<3; j++) {
                int a=U[i],b=U[(i+1)%3],c=U[(i+2)%3];
                int x=V[j],y=V[(j+1)%3],z=V[(j+2)%3];
                int p=D[b][y]*D[c][z],q=-D[b][z]*D[c][y],r=-s*D[a][x];
                if (abs(p)!=1 || abs(q)!=1 || abs(r)!=1) continue;
                Term plus[3],minus[3];
                int u=0,v=0;
                (p>0 ? plus[u++] : minus[v++])={id[b][y],id[c][z]};
                (q>0 ? plus[u++] : minus[v++])={id[b][z],id[c][y]};
                (r>0 ? plus[u++] : minus[v++])={id[a][x],0};
                balance(plus,u,minus,v);
            }
        }
    }
};

int maximum=0;
int check(ShortGraph& G) {
    if (!G.paths()) return 0;
    int h=G.sys.m-G.sys.rank;
    assert(0<=h && h<=20);
    maximum=max(maximum,h);
    Signs S;
    Order O;
    int result=1;
    for (int u=0; u<(1<<h); u++) {
        Bits v=G.sys.solution(u);
        auto val=[&](int i) { return int((v[i>>6]>>(i&63))&1); };
        for (int i=0; i<G.n; i++) {
            S.D[i][i]=1;
            for (int j=0; j<i; j++) {
                auto [a,b,f]=G.ref[i][j];
                S.D[i][j]=S.D[j][i]=(G.g[i]&bit(j)) ? 0 : !a ? unknown :
                                      (val(a)^val(b)^f) ? -1 : 1;
            }
        }
        if (!S.propagate(G.n,G.bases)) continue;
        result=max(result,2);
        if (!O.possible(G.n,S,G.bases)) continue;
        result=3;
        Test T;
        T.relations(S,G,v);
        if (!T.impossible()) return 4;
    }
    return result;
}
}

#ifndef SINGLETON_EXTENSION
int main() {
    map<int,array<int,5>> totals;
    string s;
    while (cin>>s) {
        ShortGraph G(s);
        int k=check(G);
        totals[G.n][k]++;
        if (k==4) cout<<s<<'\n';
    }
    cerr<<"maximum free signs "<<maximum<<'\n';
    cerr<<"n parity signs order logs open\n";
    for (auto [n,row]:totals) {
        cerr<<n;
        for (int v:row) cerr<<' '<<v;
        cerr<<'\n';
    }
}
#endif

// 057zzam. Use the wedge elimination and reorientation of 057zzaj.
#define main sign_rank_main
#include "../path-signs/sign_rank.cpp"
#undef main
#include <bitset>

namespace {
constexpr int unknown=2, N=30;
using Basis=array<int,3>;
struct Signs {
    int D[N][N];
    bool changed=false;

    // Solve D(i,j) minus the expansion over a basis. When all the
    // other nonzero terms agree, force the sole unknown factor.
    bool balance(int i,int j,const Basis& B) {
        int common=0;
        int a=-1,b=0,f=0;
        auto term=[&](int p,int q,int r,int s,int mult) {
            int u=D[p][q],v=D[r][s];
            if (!u || !v) return true;
            if (u==unknown || v==unknown) {
                if (a>=0 || u==v) return false;
                if (u==unknown) { a=p; b=q; f=v*mult; }
                else { a=r; b=s; f=u*mult; }
            } else {
                if (common==-u*v*mult) return false;
                common=u*v*mult;
            }
            return true;
        };
        // A false return from term means further tests are unnecessary
        // or more than one unknown remains.
        if (!term(i,j,i,i,1)) return true;
        for (int x:B) if (!term(i,x,j,x,-1)) return true;
        if (a<0) return common==0;
        D[a][b]=D[b][a]=-common*f;
        changed=true;
        return true;
    }

    bool propagate(int n,const vector<Basis>& bases) {
        do {
            changed=false;
            for (const Basis& B:bases)
                for (int i=0;i<n;i++) for (int j=0;j<i;j++)
                    if (!balance(i,j,B)) return false;
        } while (changed);
        return true;
    }
};

struct Order {
    static constexpr int M=N*(N-1);
    using Row=bitset<M>;
    Row le[M],lt[M];
    // Even indices represent squared dot products, odd their complements.
    static int index(int a,int b) {
        if (a>b) swap(a,b);
        assert(a!=b);
        return b*(b-1)+2*a;
    }
    void put(int i,int j,bool strict) {
        le[i].set(j);le[j^1].set(i^1);
        if (strict) { lt[i].set(j);lt[j^1].set(i^1); }
    }
    bool possible(int n,const Signs& S,const vector<Basis>& bases) {
        auto& D=S.D;
        int m=n*(n-1);
        for (int i=0;i<m;i++) { le[i].reset();lt[i].reset(); }
        for (const Basis& B:bases) {
            auto outside=[&](int i) { return find(B.begin(),B.end(),i)==B.end(); };
            for (int i=0;i<n;i++) if (outside(i)) {
                for (int a:B) for (int b:B) if (a!=b) {
                    int c=B[0]+B[1]+B[2]-a-b;
                    put(index(i,a),index(i,b)^1,abs(D[i][c])==1);
                    if (!D[i][c]) put(index(i,b)^1,index(i,a),false);
                }
                for (int j=0;j<i;j++) if (outside(j) && abs(D[i][j])==1) {
                    int k=-1,opposite=0;
                    for (int x:B) {
                        int d=D[i][j]*D[i][x]*D[j][x];
                        if (d==-1) opposite++;
                        // A term with unknown sign is potentially positive.
                        if (d>0 || d<-1) k=k==-1?x:-2;
                    }
                    if (k>=0 && opposite) {
                        put(index(i,j),index(i,k),true);
                        put(index(i,j),index(j,k),true);
                    }
                }
            }
        }
        for (int k=0;k<m;k++) for (int i=0;i<m;i++) if (le[i][k]) {
            if (lt[i][k]) lt[i]|=le[k];
            lt[i]|=lt[k];
            le[i]|=le[k];
            if (lt[i][i]) return false;
        }
        return true;
    }
};

int stage(Graph& G) {
    assert(G.n<=N);
    if (!G.paths(false)) return 0;
    assert(0<=G.h && G.h<=17);
    vector<Basis> bases;
    for (int i=0;i<G.n;i++) for (Mask t=G.g[i]&(bit(i)-1);t;t&=t-1) {
        int j=first(t);
        for (Mask q=G.g[i]&G.g[j]&(bit(j)-1);q;q&=q-1)
            bases.push_back({i,j,first(q)});
    }
    int result=1;
    Signs S;
    Order O;
    for (int u=0;u<(1<<G.h);u++) {
        Bits v=G.sys.solution(u);
        auto val=[&](int i) { return int((v[i>>6]>>(i&63))&1); };
        for (int i=0;i<G.n;i++) {
            S.D[i][i]=1;
            for (int j=0;j<i;j++) {
                auto [a,b,f]=G.ref[i][j];
                S.D[i][j]=S.D[j][i]=(G.g[i]&bit(j))?0:!a?unknown:
                                       (val(a)^val(b)^f)?-1:1;
            }
        }
        if (!S.propagate(G.n,bases)) continue;
        result=2;
        if (O.possible(G.n,S,bases)) return 3;
    }
    return result;
}
}

#ifndef EVEN_EXTENSION
int main() {
    map<int,array<int,4>> totals;
    string s;
    while (cin>>s) {
        Graph G(s);
        int k=stage(G);
        totals[G.n][k]++;
        if (k==3) cout<<s<<"\n";
    }
    cerr<<"n parity signs order open\n";
    for (auto [n,row]:totals) {
        cerr<<n;
        for (int v:row) cerr<<" "<<v;
        cerr<<"\n";
    }
}
#endif

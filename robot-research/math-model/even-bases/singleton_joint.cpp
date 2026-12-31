// 057zzbc. Two added rays y,z forming a basis with an old ray a.
// A partial graph is emitted once all candidate colourings are blocked.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error This verifier requires assertions.
#endif

namespace {
using U=uint32_t;
using Mask=__uint128_t;
#ifdef PAIR_SUPPORT
// 057zzbe. The two terminal labels 0,1 cannot be perpendicular.
constexpr int n=28;
#else
constexpr int n=29;
#endif
constexpr int y=n, z=n+1;
using Graph=array<U,n+2>;
struct Hash {
    size_t operator()(Mask x) const {
        return uint64_t(x)*11995408973635179863ULL+uint64_t(x>>64);
    }
};
int first(Mask x) {
    return uint64_t(x) ? countr_zero(uint64_t(x)) : 64+countr_zero(uint64_t(x>>64));
}
U bit(int i) { return U(1)<<i; }
Mask mark(int i) { return Mask(1)<<i; }
uint64_t nodes=0,emitted=0,single=0;

void emit(const Graph& g) {
    emitted++;
    string s(1+((n+2)*(n+1)+11)/12,'?');
    s[0]+=n+2;
    for (int i=1,b=0; i<n+2; i++) for (int j=0; j<i; j++,b++)
        if (g[i]&bit(j)) s[1+b/6]+=1<<(5-b%6);
    cout<<s<<'\n';
}

bool add(Graph& g, int u, int v) {
    assert(!(g[u]&bit(v)));
    for (U t=g[u]; t; t&=t-1) if (g[countr_zero(t)]&g[v]) return false;
    g[u]|=bit(v);
    g[v]|=bit(u);
    return true;
}

struct System {
    Graph g{};
    int D[n][n]{};
    vector<U> bases,colours;
    int m=0,idx[31][31];
    vector<pair<int,int>> edges;
    vector<pair<U,Mask>> triangles;
    U opposite[n],same[n],allowed;
    Mask old;
    struct Candidate { vector<Mask> options; };
    vector<Candidate> rows;
    unordered_set<Mask,Hash> cache;

    void colour(U c, U excluded) {
        U options=~U(0);
        for (U b:bases) if (!(c&b) && popcount(b&~excluded)<popcount(options))
            options=b&~excluded;
        if (options==~U(0)) {
            colours.push_back(c);
            return;
        }
        for (U p=options; p; p&=p-1) {
            int i=countr_zero(p);
            colour(c|bit(i),excluded|g[i]);
        }
    }

    System(const string& s, const string& signs) {
        assert(s[0]-63==n && signs.size()==n*(n-1)/2);
        for (auto& row:idx) fill(begin(row),end(row),-1);
        for (int i=0,k=0; i<n; i++) for (int j=0; j<i; j++,k++) {
            if ((s[1+k/6]-63)>>(5-k%6)&1) {
                g[i]|=bit(j);
                g[j]|=bit(i);
            }
            int d=int(string("-0+?").find(signs[k]))-1;
            D[i][j]=D[j][i]=d;
            assert((d==0)==bool(g[i]&bit(j)));
            if (d==2 && !(n==28 && i==1 && j==0)) {
                idx[i][j]=idx[j][i]=m++;
                edges.emplace_back(i,j);
            }
        }
        // Indices 0 through m-1 are possible old edges. The next two
        // blocks of n indices join y and z respectively to old rays.
        assert(m+2*n<128);
        old=mark(m)-1;
        Graph h=g;
        for (auto [i,j]:edges) {
            h[i]|=bit(j);
            h[j]|=bit(i);
        }
        for (int v:{y,z}) for (int i=0; i<n; i++) {
            idx[v][i]=idx[i][v]=int(edges.size());
            edges.emplace_back(v,i);
        }
        for (int i=0; i<n; i++) for (U t=h[i]&(bit(i)-1); t; t&=t-1) {
            int j=countr_zero(t);
            for (U q=h[i]&h[j]&(bit(j)-1); q; q&=q-1) {
                int r=countr_zero(q);
                Mask u=0;
                for (int k:{idx[i][j],idx[i][r],idx[j][r]}) if (k>=0) u|=mark(k);
                U b=bit(i)|bit(j)|bit(r);
                if (!u) bases.push_back(b);
                else triangles.emplace_back(b,u);
            }
        }
        assert(n==29 ? bases.size()==19 : (bases.size()==18 || bases.size()==20));
        colour(0,0);
    }

    // Test whether i and j could meet the same added ray, or opposite
    // added rays, using the old projections onto the plane normal to a.
    void contacts(int a) {
        allowed=0;
        for (int i=0; i<n; i++) {
            opposite[i]=same[i]=0;
            if (i!=a && !(g[a]&bit(i)) && !(g[a]&g[i])) allowed|=bit(i);
        }
        for (U t=allowed; t; t&=t-1) for (U q=t&(t-1); q; q&=q-1) {
            int i=countr_zero(t),j=countr_zero(q);
            int u=D[a][i],v=D[a][j],f=D[i][j];
            bool eq=!(g[i]&bit(j)) && !(g[i]&g[j]);
            bool op=f && (abs(f*u*v)>1 || f*u*v>0);
            for (U b:bases) if (b&bit(a)) {
                int x=countr_zero(b^bit(a));
                int w=countr_zero(b^bit(a)^bit(x));
                int p=D[x][i]*D[w][j],s=D[x][j]*D[w][i];
                if (abs(p)<=1 && abs(s)<=1 && p!=s) eq=false;
                p=D[x][i]*D[x][j];
                s=D[w][i]*D[w][j];
                if (abs(p)<=1 && abs(s)<=1 && p!=-s) op=false;
            }
            if (eq) {
                same[i]|=bit(j);
                same[j]|=bit(i);
            }
            if (op) {
                opposite[i]|=bit(j);
                opposite[j]|=bit(i);
            }
        }
    }

    // All ways to block c by a selected pair or an all-zero triangle.
    bool record(U c) {
        rows.emplace_back();
        auto& v=rows.back().options;
        for (int k=0; k<m; k++) {
            auto [i,j]=edges[k];
            U pair=bit(i)|bit(j);
            if ((c&pair)==pair) v.push_back(mark(k));
            if ((allowed&pair)==pair && !(c&pair) && (same[i]&bit(j)))
                for (int t:{y,z}) if (!(c&bit(t)))
                    v.push_back(mark(k)|mark(idx[t][i])|mark(idx[t][j]));
        }
        for (auto [b,u]:triangles) if (!(b&c)) v.push_back(u);
        for (U t=c&allowed; t; t&=t-1) {
            int i=countr_zero(t);
            for (int q:{y,z}) if (c&bit(q)) v.push_back(mark(idx[q][i]));
        }
        return !v.empty();
    }

    bool extend(const Graph& g0, Mask extra, Graph& h) const {
        h=g0;
        while (extra) {
            int k=first(extra);
            extra&=extra-1;
            auto [i,j]=edges[k];
            if (i>=n) {
                U r=h[i]&allowed,s=h[y+z-i]&allowed;
                if ((r&~same[j]) || (s&~opposite[j])) return false;
            }
            if (!add(h,i,j)) return false;
        }
        return true;
    }

    void visit(const Graph& h, Mask used) {
        // Interchanging y and z preserves the full set of candidates.
        Mask l=(used>>m)&(mark(n)-1),r=used>>(m+n);
        if (l>r) {
            Graph q=h;
            swap(q[y],q[z]);
            for (U& t:q) if (bool(t&bit(y))!=bool(t&bit(z))) t^=bit(y)|bit(z);
            visit(q,(used&old)|(l<<(m+n))|(r<<m));
            return;
        }
        if (!cache.insert(used).second) return;
        nodes++;
        vector<Mask> best;
        for (const auto& row:rows) {
            bool blocked=false;
            for (Mask u:row.options) if (!(u&~used)) {
                blocked=true;
                break;
            }
            if (blocked) continue;
            vector<Mask> opts;
            for (Mask u:row.options) {
                Graph q;
                if (extend(h,u&~used,q)) opts.push_back(u&~used);
                if (!best.empty() && opts.size()>=best.size()) break;
            }
            if (opts.empty()) return;
            if (best.empty() || opts.size()<best.size()) best=move(opts);
            if (best.size()==1) break;
        }
        if (best.empty()) {
            if (!l || !r) single++; // Covered by the one-added-ray step.
            else emit(h);
            return;
        }
        for (Mask t:best) {
            Graph q;
            assert(extend(h,t,q));
            visit(q,used|t);
        }
    }

    void root(int a) {
        Graph h=g;
        assert(add(h,a,y) && add(h,a,z) && add(h,y,z));
        contacts(a);
        rows.clear();
        for (U c:colours) {
            if (c&bit(a)) {
                if (!record(c)) return;
            } else if (!record(c|bit(y)) || !record(c|bit(z))) return;
        }
        stable_sort(rows.begin(),rows.end(),[](const auto& x, const auto& y) {
            return x.options.size()<y.options.size();
        });
        cache.clear();
        visit(h,0);
    }
};
}

int main() {
    string s,t;
    int inputs=0;
    while (cin>>s>>t) {
        inputs++;
        System sys(s,t);
        for (int i=0; i<n; i++) sys.root(i);
    }
    cerr<<"assignments "<<inputs<<", states "<<nodes<<", one side empty "
        <<single<<", emitted "<<emitted<<'\n';
}

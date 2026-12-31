// 057zzaj. Ordinary graph6, one square-free graph per line, minimum degree 3.
// A survivor is inconclusive. The two elimination stages use GF(2) and GF(5).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;

using Mask = uint64_t;
Mask bit(int i) { return Mask(1) << i; }
int first(Mask s) { assert(s); return countr_zero(s); }
constexpr int L = 46, W = L*(L-1)/2+1;
using Bits = array<Mask,(W+63)/64>;

struct Parity {
    int m=0, rank=0;
    Bits table[W];
    bool used[W]{};
    // Variable indices 1 through m. Column zero stores the constant.
    bool insert(int a, int b, int c, int d, int f) {
        Bits r{};
        r[0] = f;
        for (int i : {a,b,c,d}) if (i) r[i>>6] ^= bit(i&63);
        for (int z=m>>6; z>=0; z--) while (r[z]) {
            int e = 64*z+63-countl_zero(r[z]);
            if (e==0) return false;
            if (!used[e]) {
                used[e]=true;
                table[e]=r;
                rank++;
                return true;
            }
            for (int j=0; j<=z; j++) r[j] ^= table[e][j];
        }
        return true;
    }
    Bits solution(int u) const {
        Bits r{};
        r[0]=1;
        for (int i=1; i<=m; i++) {
            int s;
            if (used[i]) {
                Mask x=0;
                for (int j=0; j<=(i>>6); j++) x ^= r[j]&table[i][j];
                s=popcount(x)&1;
            } else {
                s=u&1;
                u>>=1;
            }
            if (s) r[i>>6] |= bit(i&63);
        }
        assert(!u);
        return r;
    }
};

struct Path { int a,b,f; };

struct Graph {
    int n, h=-1, frame=-1, even=-1;
    Mask g[L]{};
    int wedge[L][L]{};
    Path ref[L][L]{};
    Parity sys;
    vector<array<int,4>> rows;
    explicit Graph(const string& s) {
        n=s[0]-63;
        assert(4<=n && n<=L && int(s.size())==1+(n*(n-1)+11)/12);
        int z=0;
        for (int i=1; i<n; i++) for (int j=0; j<i; j++,z++) {
            if (((s[1+z/6]-63)>>(5-z%6))&1) {
                g[i] |= bit(j);
                g[j] |= bit(i);
            }
        }
        for (int x=0; x<n; x++) {
            assert(popcount(g[x])>=3);
            for (Mask a=g[x]; a; a&=a-1) for (Mask b=a&(a-1); b; b&=b-1) {
                int i=first(a), j=first(b);
                assert(!wedge[i][j]);
                wedge[i][j]=wedge[j][i]=++sys.m;
            }
        }
    }
    bool paths(bool analyse) {
        for (int x=0; x<n; x++) for (Mask t=g[x]&(bit(x)-1); t; t&=t-1) {
            int y=first(t);
            for (Mask p=g[x]&~bit(y); p; p&=p-1)
            for (Mask q=g[y]&~bit(x); q; q&=q-1) {
                // Path i,x,y,j. A return i=j has prescribed product +1.
                int i=first(p), j=first(q);
                assert(!(g[i]&bit(j)));
                int a=wedge[i][y], b=wedge[x][j], f=(i>y)^(x>j);
                auto [c,d,r]=ref[i][j];
                if (i==j || c) {
                    if (!sys.insert(a,b,c,d,f^r)) return false;
                    rows.push_back({a,b,c,d});
                } else ref[i][j]=ref[j][i]={a,b,f};
            }
        }
        h=sys.m-sys.rank-n;
        if (analyse) {
            // Column zero is free of constants in this extra copy.
            Parity basis, linear;
            basis.m=n;
            int triangles=0;
            linear.m=sys.m;
            for (auto [a,b,c,d] : rows) linear.insert(a,b,c,d,0);
            for (int i=0; i<n; i++) for (int j=0; j<i; j++) if (g[i]&bit(j)) {
                Mask t=g[i]&g[j];
                if (!t) continue;
                linear.insert(wedge[i][j],0,0,0,0);
                if (first(t)<j) {
                    triangles++;
                    basis.insert(i+1,j+1,first(t)+1,0,0);
                }
            }
            frame=linear.rank-sys.rank-basis.rank;
            even=triangles-basis.rank;
            assert(0<=frame && frame<=h);
        }
        for (int x=0; x<n; x++) {
            Mask a=g[x], b=a&(a-1), c=b&(b-1);
            int i=first(a), j=first(b), k=first(c);
            bool ok=sys.insert(wedge[i][j],wedge[j][k],wedge[i][k],0,0);
            assert(ok);
        }
        assert(h==sys.m-sys.rank);
        return true;
    }
    bool edge_tests() const {
        vector<array<int,3>> bases;
        for (int x=0; x<n; x++) for (Mask t=g[x]&(bit(x)-1); t; t&=t-1) {
            int y=first(t);
            for (Mask b=g[x]&g[y]&(bit(y)-1); b; b&=b-1)
                bases.push_back({x,y,first(b)});
        }
        for (int u=0; u<(1<<h); u++) {
            Bits r=sys.solution(u);
            auto val=[&](int i) { return int((r[i>>6]>>(i&63))&1); };
            int D[L][L];
            for (int i=0; i<n; i++) for (int j=0; j<n; j++) {
                auto [a,b,f]=ref[i][j];
                D[i][j]=!a ? 0 : (val(a)^val(b)^f) ? -1 : 1;
            }
            bool pass=true;
            for (int i=0; i<n && pass; i++) for (Mask t=g[i]&(bit(i)-1); t; t&=t-1) {
                int j=first(t);
                for (auto B : bases) {
                    int z=0;
                    for (int b : B) z += D[i][b]*D[j][b];
                    if (z==3 || z==-3) { pass=false; break; }
                }
            }
            if (pass) return true;
        }
        return false;
    }
    // 0 for full column rank, 1 if the lifted kernel forces adjacent right angles,
    // 2 if the test is inconclusive.
    int magnitude() const {
        vector<int> idx(sys.m+1);
        int m=0;
        for (int i=0; i<n; i++) for (int j=0; j<i; j++)
            if (wedge[i][j] && !(g[i]&bit(j))) idx[wedge[i][j]]=++m;
        using Row=vector<int>;
        vector<Row> table(m+1);
        int rank=0;
        for (auto [a,b,c,d] : rows) {
            Row z(m+1);
            z[idx[a]]++; z[idx[b]]++; z[idx[c]]--; z[idx[d]]--;
            for (int j=1; j<=m; j++) z[j]=(z[j]+5)%5;
            for (int i=m; i>0; i--) if (z[i]) {
                int f=z[i];
                if (table[i].empty()) {
                    int inverse=f*f*f%5;
                    for (int j=1; j<=i; j++) z[j]=z[j]*inverse%5;
                    table[i]=z;
                    rank++;
                    break;
                }
                for (int j=1; j<=i; j++) z[j]=(z[j]+(5-f)*table[i][j])%5;
            }
        }
        if (rank==m) return 0;
        if (rank+1!=m) return 2;
        for (int free_value : {1,2}) {
            Row v(m+1);
            bool neg=false;
            for (int i=1; i<=m; i++) {
                if (table[i].empty()) v[i]=free_value;
                else {
                    int t=0;
                    for (int j=1; j<i; j++) t-=v[j]*table[i][j];
                    v[i]=(t%5+7)%5-2;
                    if (v[i]<0) neg=true;
                }
            }
            bool ok=true;
            for (auto [a,b,c,d] : rows)
                if (v[idx[a]]+v[idx[b]]!=v[idx[c]]+v[idx[d]]) ok=false;
            if (!ok) continue;
            // Each neighbour i of x can be perpendicular to at most
            // one further neighbour. A mixed-sign kernel forces every
            // magnitude to equal one. Zero coordinates do so separately.
            for (int x=0; x<n; x++) for (Mask t=g[x]; t; t&=t-1) {
                int i=first(t), count=0;
                for (Mask q=g[x]&~bit(i); q; q&=q-1) {
                    int j=first(q);
                    if (neg || !v[idx[wedge[i][j]]]) count++;
                }
                if (count>=2) return 1;
            }
        }
        return 2;
    }
};

int main(int argc, char** argv) {
    bool ranks=argc==2 && string(argv[1])=="--ranks";
    assert(argc==1 || ranks);
    string s;
    map<int,map<int,int>> histogram;
    map<int,int> orders, frames, evens;
    map<int,array<int,5>> totals;
    while (cin>>s) {
        Graph G(s);
        bool ok=G.paths(ranks);
        histogram[G.n][G.h]++;
        if (ranks) { orders[G.h]++; frames[G.frame]++; evens[G.even]++; continue; }
        int kind=!ok ? 0 : G.h>8 ? 4 : !G.edge_tests() ? 1 : 2+G.magnitude();
        totals[G.n][kind]++;
        if (kind==4) cout<<s<<"\n";
    }
    for (auto [n,row] : histogram) {
        cerr<<n<<":";
        for (auto [h,t] : row) cerr<<" "<<h<<"/"<<t;
        cerr<<"\n";
    }
    if (ranks) {
        for (auto [h,t] : orders) cerr<<h<<"/"<<t<<" ";
        cerr<<"\n";
        for (auto [h,t] : frames) cerr<<h<<"/"<<t<<" ";
        cerr<<"\n";
        for (auto [h,t] : evens) cerr<<h<<"/"<<t<<" ";
        cerr<<"\n";
    } else {
        cerr<<"n parity edge rank lift open\n";
        for (auto [n,row] : totals) {
            cerr<<n;
            for (auto t : row) cerr<<" "<<t;
            cerr<<"\n";
        }
    }
}

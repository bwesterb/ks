// C++17 companion to equalities.py. Enumerate minimal sets of extra
// perpendicularities blocking every transversal that separates x and y.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Run the checker with assertions enabled.
#endif

using namespace std;
constexpr int N = 18, K = 6, Pairs = N*(N-1)/2, Rows = 729;
using Mask = unsigned;
using Hits = bitset<Pairs>;

struct Problem {
    int x,y, n=0, m=0, count=0;
    string code;
    int base[K][3];
    Mask adj[N]{}, mandatory[N]{};
    pair<int,int> edge[Pairs];
    Hits id[N][N], row[Rows];

    bool legal(int a, int b) const {
        if ((adj[a] >> b) & 1) return false;
        // A triangle using a mandatory pair has its third ray already.
        if ((adj[a] & mandatory[b]) || (adj[b] & mandatory[a])) return false;
        // A path a-i-j-b would close to a four-cycle.
        for (Mask t=adj[a]; t; t&=t-1)
            if (adj[__builtin_ctz(t)] & adj[b]) return false;
        return true;
    }

    void transversals(int i, Mask used) {
        if (i<K) {
            for (int a: base[i])
                if (!(adj[a]&used)) transversals(i+1,used|(1u<<a));
            return;
        }
        if (((used>>x)&1) == ((used>>y)&1)) return;
        assert(count < Rows);
        for (Mask s=used; s; s&=s-1)
            for (Mask t=s&(s-1); t; t&=t-1)
                row[count] |= id[__builtin_ctz(s)][__builtin_ctz(t)];
        ++count;
    }

    void visit(int len, const int *left, Hits available, Hits chosen) {
        if (!len) {
            // Every included edge needs a private transversal.
            Hits redundant=chosen;
            for (int i=0; i<count; ++i) {
                Hits intersection = row[i]&chosen;
                assert(intersection.any());
                if (intersection.count()==1) redundant &= ~intersection;
            }
            if (redundant.any()) return;
            cout << x << ' ' << y << ' ' << code << " :";
            for (int q=0; q<m; ++q)
                if (chosen[q]) cout << ' ' << char('A'+edge[q].first)
                                    << char('A'+edge[q].second);
            cout << '\n';
            return;
        }
        size_t best=Pairs+1;
        Hits options;
        for (int i=0; i<len; ++i) {
            Hits possible=row[left[i]]&available;
            if (possible.none()) return;
            if (possible.count()<best) {
                options=possible;
                best=possible.count();
            }
        }
        for (int q=0; q<m; ++q) if (options[q]) {
            auto [a,b]=edge[q];
            available[q]=false; // Also skip this option in later branches.
            adj[a]|=1u<<b;
            adj[b]|=1u<<a;
            Hits next=available;
            for (int j=0; j<m; ++j)
                if (available[j] && !legal(edge[j].first,edge[j].second))
                    next[j]=false;
            int dest[Rows], size=0;
            for (int i=0; i<len; ++i)
                if (!row[left[i]][q]) dest[size++]=left[i];
            chosen[q]=true;
            visit(size,dest,next,chosen);
            chosen[q]=false;
            adj[a]^=1u<<b;
            adj[b]^=1u<<a;
        }
    }

    void solve() {
        istringstream input(code);
        for (auto &triple: base) {
            string s;
            input >> s;
            assert(s.size()==3);
            for (int i=0; i<3; ++i) {
                int a=triple[i]=s[i]-'A';
                assert(0<=a && a<N);
                n=max(n,a+1);
                for (int j=0; j<i; ++j) {
                    int b=triple[j];
                    adj[a]|=1u<<b;
                    adj[b]|=1u<<a;
                }
            }
        }
        assert(0<=x && x<y && y<n && !(adj[x]>>y & 1));
        copy(adj,adj+n,mandatory);
        Hits available;
        for (int a=0; a<n; ++a) for (int b=a+1; b<n; ++b) {
            if ((a==x && b==y) || !legal(a,b)) continue;
            edge[m]={a,b};
            available[m]=id[a][b][m]=true;
            ++m;
        }
        transversals(0,0);
        int start[Rows];
        iota(start,start+count,0);
        visit(count,start,available,Hits());
    }
};

int main() {
    ios::sync_with_stdio(false);
    int number=0;
    for (string line; getline(cin,line); ++number) {
        Problem p;
        istringstream input(line);
        input >> p.x >> p.y >> ws;
        getline(input,p.code);
        p.solve();
    }
    assert(cin.eof());
    cout << "total " << number << '\n';
}

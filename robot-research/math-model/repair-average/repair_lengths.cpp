// 075. Enumerate independent selections missing one basis in graph6 input.
// Length counts newly missed bases on the shortest path, one per forced option.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>

using Mask = std::uint64_t;
using Key = std::array<int,3>;
using Counts = std::map<Key,long long>;

constexpr Mask bit(int i) { return Mask(1) << i; }

struct Graph {
    int n = 0, b = 0;
    Mask adj[64]{}, through[64]{}, basis[64]{};

    explicit Graph(const std::string& g) {
        n = g[0]-63;
        assert(0<n && n<=62 && g.size()==1u+(n*(n-1)/2+5)/6);
        for (int j=0,l=0;j<n;j++)
            for (int i=0;i<j;++i,++l) if ((g[1+l/6]-63)>>(5-l%6)&1) {
                for (Mask t=adj[i]&adj[j]; t; t&=t-1) {
                    int k=std::countr_zero(t);
                    assert(b<63);
                    basis[b]=bit(i)|bit(j)|bit(k);
                    through[k]|=bit(b);
                    through[i]|=bit(b);
                    through[j]|=bit(b);
                    b++;
                }
                adj[i]|=bit(j);
                adj[j]|=bit(i);
            }
        for (int i=0;i<n;++i) assert(through[i]);
    }

    int shortest(Mask S, int x) const {
        Mask C=adj[x]&S, T=S^C, seen=0, left=0, leaves=0;
        int queue[64], level[64], mate[64], length=0;
        for (Mask a=C;a;a&=a-1) left|=through[std::countr_zero(a)];
        left&=~through[x];
        for (Mask a=left;a;a&=a-1) {
            Mask pair=basis[std::countr_zero(a)]&~C;
            assert(std::popcount(pair)==2 && !(pair&leaves));
            leaves|=pair;
            for (Mask r=pair;r;r&=r-1) {
                int p=std::countr_zero(r), v=std::countr_zero(pair^bit(p));
                mate[p]=v;
                if (adj[v]&T) {
                    if (adj[p]&T) return 1;
                    seen|=bit(p);
                    level[p]=1;
                    queue[length++]=p;
                }
            }
        }
        for (int j=0;j<length;j++) {
            int p=queue[j];
            for (Mask a=adj[p]&leaves;a;a&=a-1) {
                int q=mate[std::countr_zero(a)];
                if (seen&bit(q)) continue;
                if (adj[q]&T) return level[p]+1;
                seen|=bit(q);
                level[q]=level[p]+1;
                queue[length++]=q;
            }
        }
        return 0;
    }

    void choices(Mask left, Mask banned, Mask S, Mask missed, Counts& totals) const {
        if (!left) {
            assert(!(S&missed));
            Key r{};
            int i=0;
            for (Mask a=missed;a;a&=a-1) r[i++]=shortest(S,std::countr_zero(a));
            std::sort(r.begin(),r.end());
            totals[r]++;
            return;
        }
        Mask options=0;
        int best=4;
        for (Mask a=left;a;a&=a-1) {
            Mask q=basis[std::countr_zero(a)]&~banned;
            int k=std::popcount(q);
            if (!k) return;
            if (k<best) best=k,options=q;
        }
        for (Mask a=options;a;a&=a-1) {
            int x=std::countr_zero(a);
            choices(left&~through[x],banned|adj[x],S|bit(x),missed,totals);
        }
    }
};

int main() {
    std::string line;
    Counts totals;
    int count=0;
    while (std::cin>>line) {
        Graph g(line);
        ++count;
        for (int i=0;i<g.b;i++)
            g.choices((bit(g.b)-1)^bit(i),g.basis[i],0,g.basis[i],totals);
    }
    std::cout<<count<<" graphs\n";
    for (auto [k,t]:totals) std::cout<<k[0]<<' '<<k[1]<<' '<<k[2]<<' '<<t<<'\n';
}

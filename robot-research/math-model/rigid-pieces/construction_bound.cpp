// See 072l, the one-mark construction. Relax all edges except the
// chosen predecessors and one remaining required perpendicularity.
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

constexpr int N=15, limit=128;
using Mask=unsigned;
constexpr Mask bit(int i) { return 1u<<i; }

struct Construction {
    Mask g[N]{}, marked=1;
    int d[N]{1}, largest_parent[N]{};
    std::uint64_t nodes=0, leaves=0, costly=0, left=0;

    // Adding the edge ij would close a 4-cycle if this is true.
    bool blocked(int i, int j) const {
        for (Mask t=g[i]; t; t&=t-1)
            if (g[std::countr_zero(t)]&g[j]) return true;
        return false;
    }

    void check() {
        ++leaves;
        if (std::popcount(marked)<3) return;
        Mask possible[N];
        for (int i=0;i<N;++i) possible[i]=g[i];
        for (int i=0;i<N;++i) for (int j=0;j<i;++j) {
            if (g[i]&bit(j)) continue;
            if (d[j]<largest_parent[i] || blocked(i,j)) continue;
            possible[i]|=bit(j);
            possible[j]|=bit(i);
        }
        // Each unmarked ray lies in an internal basis.
        for (int i=0;i<N;++i) {
            bool contact=marked&bit(i);
            if (std::popcount(possible[i])<3-int(contact)) return;
            if (!contact) {
                bool triangle=false;
                for (Mask t=possible[i]; t; t&=t-1)
                    if (possible[i]&possible[std::countr_zero(t)]) triangle=true;
                if (!triangle) return;
            }
        }
        for (int i=0;i<N;++i) for (int j=0;j<i;++j) {
            if (d[i]+d[j]<=limit || !(possible[i]&bit(j)) || (g[i]&bit(j))) continue;
            ++costly;
            g[i]|=bit(j); g[j]|=bit(i);
            // A crossing pair must be an edge between marks without
            // an internal common neighbour. With none, need nine marks.
            bool ok=std::popcount(marked)>=9;
            for (int a=0;a<N;++a) if (marked&bit(a)) {
                for (Mask t=possible[a]&marked; t; t&=t-1)
                    if (!(g[a]&g[std::countr_zero(t)])) ok=true;
            }
            if (ok) ++left;
            g[i]^=bit(j); g[j]^=bit(i);
        }
    }

    void visit(int n) {
        ++nodes;
        if (n>=2) {
            int a=d[n-1], b=d[n-2];
            for (int j=n;j<N;++j) {int c=a+b; b=a; a=c;}
            if (a+b<=limit) return;
        }
        if (n==N) { check(); return; }
        // A marked vertex copies an earlier cost and an unmarked
        // vertex adds two. Costs are in nondecreasing order.
        for (int i=0;i<n;++i) {
            largest_parent[n]=d[i];
            if (d[i]==d[n-1]) {
                d[n]=d[i]; g[n]=bit(i); g[i]|=bit(n);
                marked|=bit(n);
                visit(n+1);
                marked^=bit(n); g[i]^=bit(n);
            }
            for (int j=0;j<i;++j) {
                if (d[i]+d[j]<d[n-1] || (g[i]&g[j])) continue;
                d[n]=d[i]+d[j]; g[n]=bit(i)|bit(j);
                g[i]|=bit(n); g[j]|=bit(n);
                visit(n+1);
                g[i]^=bit(n); g[j]^=bit(n);
            }
        }
    }
};

int main() {
    Construction c;
    c.visit(1);
    std::cout<<c.nodes<<" "<<c.leaves<<" "<<c.costly<<" "<<c.left<<"\n";
    assert(c.nodes==6150947 && c.left==0);
}

// 064d. Matchings of the component O. Input is geng -cqfd2 in graph6.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>

#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using Mask = unsigned;
constexpr Mask bit(int i) { return 1u<<i; }
constexpr int limit = 20;
struct Outside {
    std::string line;
    Mask g[limit], frame, labels[limit], pairs[limit], matched;
    int n, count;
    std::uint64_t total=0, unique=0, matchings=0, unavailable=0, passes=0;

    // The chosen axis already satisfies F and its own pair. Each other
    // active pair has its own two vertices. Take one endpoint of each.
    bool fill(Mask need, Mask banned) const {
        if (!need) return true;
        int j = std::countr_zero(need);
        for (Mask t=need; t; t&=t-1) {
            int k = std::countr_zero(t);
            Mask p = labels[k]&~banned;
            if (!p) return false;
            if (std::has_single_bit(p)) j=k;
        }
        for (Mask t=labels[j]&~banned; t; t&=t-1)
            if (fill(need^bit(j),banned|g[std::countr_zero(t)])) return true;
        return false;
    }

    bool fails(Mask selected) const {
        for (int i=0; i<3; ++i) if (!(selected&bit(i))) {
            int f=std::countr_zero(frame&labels[i]);
            if (fill(matched&~(selected|bit(i)),g[f])) return false;
        }
        return true;
    }

    void test(int q) {
        ++matchings;
        Mask t=frame;
        for (int i=0; i<3; ++i,t&=t-1) labels[i]=t&-t;
        count=3;
        matched=0;
        for (int j=0; j<q; ++j) {
            Mask x=pairs[j]&frame;
            int k=x ? std::popcount(frame&(x-1)) : count++;
            matched|=bit(k);
            labels[k]=pairs[j];
        }
        if (!fails(0)) return;
        ++unavailable;
        // A word permitting a colouring of H must fail on O. If it has
        // a particular free label on, it still fails after turning all
        // other free labels off. Here we may split repeated labels.
        Mask seen=0;
        for (Mask v=0; v<7; ++v) if (fails(v)) seen|=v;
        if (seen!=7) return;
        for (int i=3; i<count; ++i) {
            bool found=false;
            for (Mask v=0; v<7 && !found; ++v) found=fails(v|bit(i));
            if (!found) return;
        }
        ++passes;
        std::cout << line;
        for (int i=0; i<count; ++i) std::cout << ' ' << labels[i];
        std::cout << " -";
        for (Mask word=0; word<bit(count); ++word)
            if ((word&7)!=7 && fails(word)) std::cout << ' ' << word;
        std::cout << '\n';
    }

    void grow(Mask need, Mask left, int q) {
        if (!need) { test(q); return; }
        int x=-1, best=n;
        for (Mask t=need; t; t&=t-1) {
            int i=std::countr_zero(t), d=std::popcount(g[i]&left);
            if (!d) return;
            if (d<best) { best=d; x=i; }
        }
        for (Mask t=g[x]&left; t; t&=t-1) {
            Mask p=bit(x)|(t&-t);
            pairs[q]=p;
            grow(need&~p,left&~p,q+1);
        }
    }

    void graph() {
        ++total;
        n=line[0]-63;
        assert(13<=n && n<=limit && line.size()==1u+(n*(n-1)/2+5)/6);
        std::fill_n(g,n,0u);
        int k=0;
        frame=0;
        for (int j=1; j<n; ++j) for (int i=0; i<j; ++i,++k) {
            if (!((line[k/6+1]-63)&bit(5-k%6))) continue;
            Mask common=g[i]&g[j];
            if (common) {
                if (frame) return;
                assert(std::has_single_bit(common));
                frame=bit(i)|bit(j)|common;
            }
            g[i]|=bit(j); g[j]|=bit(i);
        }
        if (!frame) return;
        ++unique;
        grow((bit(n)-1)^frame,bit(n)-1,0);
    }
};
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Outside o;
    while (std::cin>>o.line) o.graph();
    assert(std::cin.eof());
    std::cerr << "O " << o.total << ' ' << o.unique << ' ' << o.matchings
              << ' ' << o.unavailable << ' ' << o.passes << '\n';
}

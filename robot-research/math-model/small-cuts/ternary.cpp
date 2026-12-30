// Inspect all marked triples of a triangle-covered graph.
// Each bit of an output type is indexed by a 3-bit assignment.
// Input is the output of low_degree_mates.cpp --list 16.
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Run with assertions enabled
#endif

namespace {
using Mask = unsigned;
int n;
Mask g[16];
std::vector<Mask> bases, selections;
std::uint64_t totals[17][41]{}, hits[17][41]{};

Mask bit(int i) { return Mask(1)<<i; }

void colour(Mask ones, Mask off, unsigned start) {
    while (start<bases.size() && (ones&bases[start])) ++start;
    if (start==bases.size()) {
        selections.push_back(ones);
        return;
    }
    for (Mask q=bases[start]&~off; q; q&=q-1) {
        int x=std::countr_zero(q);
        colour(ones|bit(x),off|g[x],start+1);
    }
}

void inspect() {
    bases.clear();
    Mask cover=0;
    for (int i=1; i<n; ++i) for (Mask m=g[i]&(bit(i)-1); m; m&=m-1) {
        int j=std::countr_zero(m);
        Mask p=g[i]&g[j]&(bit(j)-1);
        if (!p) continue;
        assert(std::has_single_bit(p));
        bases.push_back(bit(i)|bit(j)|p);
        cover |= bases.back();
    }
    assert(cover==bit(n)-1 && bases.size()<=40);
    int count=int(bases.size());
    ++totals[n][count];
    if (n<15 || (n==16 && count>7)) return;
    selections.clear();
    colour(0,0,0);
    for (int i=0; i<n; ++i) for (int j=0; j<i; ++j) {
        if (g[i]&bit(j)) continue; // would forbid 11
        // ever[b] contains rays that can be 1 in the fibre b.
        // necessary[b] contains rays that cannot be 0 in that fibre.
        Mask ever[4]{}, necessary[4]{cover,cover,cover,cover};
        for (Mask s:selections) {
            unsigned b=2*((s>>i)&1)+((s>>j)&1);
            necessary[b]&=s;
            ever[b]|=s;
            if (!necessary[0]) break; // no k can exclude 000
        }
        Mask candidates = (bit(j)-1) & necessary[0] & ever[0] & ~ever[3]
            & ever[1] & ever[2] & ~necessary[1] & ~necessary[2] & ~necessary[3];
        for (; candidates; candidates&=candidates-1) {
            int k=std::countr_zero(candidates);
            ++hits[n][count];
            std::cout << n << ' ' << count << ' ' << k << ' ' << j << ' ' << i;
            for (int x=0; x<n; ++x) std::cout << ' ' << g[x];
            std::cout << '\n';
        }
    }
}
} // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::string line;
    while (std::getline(std::cin,line)) {
        std::istringstream input(line);
        n=0;
        Mask x;
        while (input>>x) {
            assert(n<16);
            g[n++]=x;
        }
        assert(input.eof() && n>=3);
        inspect();
    }
    assert(std::cin.eof());
    for (int i=15; i<=16; ++i) for (int t=1; t<=40; ++t) if (totals[i][t])
        std::cout << "total " << i << ' ' << t << ' ' << totals[i][t]
                  << ' ' << hits[i][t] << '\n';
}

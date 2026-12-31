// Count extra starting vertices for every triangle, using only adjacency.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#ifdef NDEBUG
#error Enable assertions
#endif

using Mask = unsigned long long;
Mask bit(int x) { return Mask(1)<<x; }
int low(Mask x) { assert(x); return __builtin_ctzll(x); }
int count(Mask x) { return __builtin_popcountll(x); }

struct Graph {
    Mask g[64]{}, all;
    int n, mindeg=64;
    explicit Graph(const std::string& s) {
        n = s.at(0)-63;
        assert(3<=n && n<=62);
        all = bit(n)-1;
        int k=0;
        for(int j=0; j<n; ++j) for(int i=0; i<j; ++i,++k) {
            if(((s.at(1+k/6)-63)>>(5-k%6))&1) {
                g[i] |= bit(j);
                g[j] |= bit(i);
            }
        }
        assert(s.size()==1+(k+5)/6);
        for(int j=0; j<n; ++j) {
            mindeg=std::min(mindeg,count(g[j]));
            for(int i=0; i<j; ++i) assert(count(g[i]&g[j])<=1);
        }
    }

    Mask close(Mask known, Mask touched, Mask add) const {
        // A vertex waiting in add already counts as known.
        known |= add;
        while(add) {
            int x=low(add);
            add &= add-1;
            Mask more = g[x] & touched & ~known;
            known |= more;
            add |= more;
            touched |= g[x];
        }
        return known;
    }

    int cost(Mask base) const {
        Mask touched=0;
        for(Mask r=base;r;r&=r-1) touched |= g[low(r)];
        // No outside vertex has two neighbours in this triangle.
        Mask room = all^base;
        for(Mask r=room;r;r&=r-1)
            if(close(base,touched,r&-r)==all) return 1;
        for(Mask r=room;r;r&=r-1) for(Mask q=r&(r-1);q;q&=q-1)
            if(close(base,touched,(r&-r)|(q&-q))==all) return 2;
        return 3;  // 3 means at least three, never an upper bound.
    }

    std::array<int,3> profile() const {
        int bases=0, best=4, worst=0;
        for(int i=0; i<n; ++i) for(int j=0; j<i; ++j) if(g[i]&bit(j)) {
            Mask third=g[i]&g[j]&(bit(j)-1);
            if(!third) continue;
            int k=cost(bit(i)|bit(j)|third);
            ++bases;
            best=std::min(best,k);
            worst=std::max(worst,k);
        }
        assert(bases);
        return {std::min(3,mindeg),best,worst};
    }
};

#ifndef KS_COST_LIBRARY
int main() {
    std::string s;
    std::map<std::array<int,3>,int> counts;
    int total=0;
    while(std::getline(std::cin,s)) {
        Graph g(s);
        ++counts[g.profile()];
        ++total;
    }
    assert(std::cin.eof());
    for(auto [k,v] : counts)
        std::cout << k[0] << " " << k[1] << " " << k[2] << " " << v << "\n";
    std::cout << "total " << total << "\n";
}
#endif

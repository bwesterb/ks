// 069b. Input from low_degree_mates --list 17.
// With argument --check the input is a list of assembled adjacency masks.
#include "../squared_intervals.hpp"
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>

#ifdef NDEBUG
#error Run with assertions enabled
#endif

namespace {
using M = unsigned;
M bit(int i) { return 1u << i; }
int first(M s) { assert(s); return std::countr_zero(s); }
int n;
M g[32], degree_two;
int k;
M bases[48];

bool extend(M on, M off, int start=0) {
    if (on & off) return false;
    while (start<k && (bases[start]&on)) ++start;
    if (start==k) return true;
    for (M r=bases[start]&~off; r; r&=r-1) {
        int i=first(r);
        if (extend(on|bit(i),off|g[i],start+1)) return true;
    }
    return false;
}

bool proper(M a, M b, M c, M rest) {
    if (!rest) return true;
    int i=first(rest);
    M h=g[i];
    rest ^= bit(i);
    return (!(h&a) && proper(a|bit(i),b,c,rest))
        || (!(h&b) && proper(a,b|bit(i),c,rest))
        || (!(h&c) && proper(a,b,c|bit(i),rest));
}

int lowest[256]{}, keep[256]{};
void inspect(M marks) {
    if (degree_two & ~marks) return;
    for (M r=marks; r; r&=r-1) if (g[first(r)]&marks) return;
    bool checked=false;
    for (M r=marks; r; r&=r-1) {
        int i=first(r);
        if (extend(bit(i),(marks^bit(i))|g[i])) continue;
        int j=first(marks^bit(i));
        int l=first(marks^bit(i)^bit(j));
        if (!checked) {
            if (!proper(marks,0,0,(bit(n)-1)^marks)) return;
            checked=true;
        }
        // 000 and 111 are witnessed by the proper three-colouring.
        int mask=129;
        for (int h=2; h<7; ++h) {
            M on=(h&1 ? bit(i) : 0)|(h&2 ? bit(j) : 0)|(h&4 ? bit(l) : 0);
            M off=marks^on;
            for (M s=on; s; s&=s-1) off |= g[first(s)];
            if (extend(on,off)) mask |= bit(h);
        }
        int rev=((mask&12)<<2)|((mask&48)>>2)|(mask&195);
        if (n>15) assert(mask==129);
        if (!lowest[mask] || lowest[mask]>n) lowest[mask]=lowest[rev]=n;
        if (n>keep[mask] && n>keep[rev]) continue;
        std::cout << "case " << n << ' ' << mask << ' ' << rev
                  << ' ' << i << ' ' << j << ' ' << l;
        for (int v=0; v<n; ++v) std::cout << ' ' << g[v];
        std::cout << '\n';
    }
}

// Add an uncovered mark. Choose as neighbours any independent subset of
// the unmarked core in which no two already have a common neighbour.
// This includes the empty set and accounts for earlier uncovered marks.
void attach(M marks, M available, int left) {
    if (!left) { inspect(marks); return; }
    auto subsets=[&](auto &self, M x, M pool)->void {
        if (left>1 || !(degree_two & ~marks & ~x)) {
            int w=n++;
            g[w]=x;
            for (M r=x; r; r&=r-1) g[first(r)] |= bit(w);
            M old=degree_two;
            degree_two &= ~x;
            attach(marks|bit(w),available,left-1);
            degree_two=old;
            --n;
            for (M r=x; r; r&=r-1) g[first(r)] ^= bit(w);
        }
        for (M r=pool; r; r&=r-1) {
            int i=first(r);
            M forbid=bit(i)|g[i];
            for (M s=g[i]; s; s&=s-1) forbid |= g[first(s)];
            self(self,x|bit(i),r&~forbid);
        }
    };
    subsets(subsets,0,available);
}

void mark(int left, M marks, M pool, int extra) {
    if (!left) { attach(marks,(bit(n)-1)^marks,extra); return; }
    for (M r=pool; r; r&=r-1) {
        int i=first(r);
        mark(left-1,marks|bit(i),(r^bit(i))&~g[i],extra);
    }
}

// For type 129, group vertices with identical values in all colourings.
// A block smaller than three cannot supply the three marks.
M block[20];
int blocks;
void refine(M on, M off, int start=0) {
    while (start<k && (bases[start]&on)) ++start;
    if (start==k) {
        // Process backwards. The processed suffix can be freely permuted.
        for (int i=blocks-1; i>=0; --i) {
            M a=block[i]&on, b=block[i]^a;
            block[i]=block[--blocks];
            if (std::popcount(a)>=3) block[blocks++]=a;
            if (std::popcount(b)>=3) block[blocks++]=b;
        }
        return;
    }
    for (M r=bases[start]&~off; r && blocks; r&=r-1) {
        int i=first(r);
        refine(on|bit(i),off|g[i],start+1);
    }
}

void process() {
    k=0;
    degree_two=0;
    for (int i=0; i<n; ++i) {
        if (std::popcount(g[i])==2) degree_two |= bit(i);
        for (M r=(bit(i)-1)&g[i]; r; r&=r-1) {
            int j=first(r);
            M p=g[i]&g[j]&(bit(j)-1);
            if (p) { assert(std::has_single_bit(p)); bases[k++]=p|bit(i)|bit(j); }
        }
    }
    if (n<=15) {
        for (int h=0; h<=2 && n+h<=15; ++h) mark(3-h,0,bit(n)-1,h);
    } else if (std::popcount(degree_two)<=3) {
        block[0]=bit(n)-1;
        blocks=1;
        refine(0,0);
        for (int h=0; h<blocks; ++h) mark(3,0,block[h],0);
    }
}
} // namespace

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc==2 && std::string(argv[1])=="--check") {
        int count=0;
        while (std::cin>>n) {
            assert(n<=31 && n>0);
            for (int i=0; i<n; ++i) { std::cin>>g[i]; assert(std::cin); }
            cosine::Test test;
            if (!test.refuted(n,g,8)) return 1;
            ++count;
        }
        std::cout << count << '\n';
        return 0;
    }
    // Storage cutoffs are checked against the computed prices by branches.py.
    for (int i=1; i<argc; i+=2) {
        assert(i+1<argc);
        keep[std::stoi(argv[i])]=std::stoi(argv[i+1]);
    }
    std::string row;
    std::uint64_t total[18]{};
    while (std::getline(std::cin,row)) {
        std::istringstream input(row);
        n=0;
        while (input>>g[n]) { ++n; assert(n<=17); }
        assert(n>=3);
        ++total[n];
        process();
    }
    for (int i=3; i<=17; ++i) std::cout << "core " << i << ' ' << total[i] << '\n';
    for (int i=0; i<256; ++i) if (lowest[i])
        std::cout << "low " << i << ' ' << lowest[i] << '\n';
}

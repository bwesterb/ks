// 057zzbu. Shared helpers for four extra positions. Raw rows have
// 16 bytes, read and written in the same machine representation.
#pragma once
#define KS_FOUR_HELPERS
#include "four_sides.cpp"
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
namespace {
using W=uint64_t;
W flag(int i) {return W(1)<<i;}
using Slots=array<unsigned char,6>;
struct Raw { W t; Slots slot; unsigned char forms; unsigned char pad; };
static_assert(sizeof(Raw)==16);
// A record with forms bit 0 can have neither centre copied.
// Bits 1,2 allow just the first, respectively second, centre
// to be a copy. Bit 3 allows both to be copies.
inline void output_raw(const vector<Raw>& raw) {
    if (raw.empty()) return;
    Mask size=raw.size();
    assert(size==raw.size());
    assert(fwrite(&n,4,1, stdout)==1);
    assert(fwrite(&size,4,1, stdout)==1);
    assert(fwrite(g,4, n, stdout)==size_t(n));
    assert(fwrite(raw.data(), sizeof(Raw), size, stdout)==size);
}
// A physical mark appears in an expanded extra mask if all
// its occurrences are present. A selected centre serving as
// an extra endpoint needs that occurrence too.
struct Multiplicity {
    int p;
    array<int,4>role;
    int pos[4][16];
    void init() {
        for (int j=0; j<4; j++) for (int x=0; x<16; x++) {
            int s=bit(p)-1;
            for (int a=0; a<4; a++) if (!(x&bit(a))) {
                if (role[a]>=p&&(j&bit(role[a]-p))) s=-1;
                if (role[a]<p&&s>=0) s&=~bit(role[a]);
            }
            pos[j][x]=s;
        }
    }
    W expand(W t) {
        W r=0;
        for (int j=0; j<4; j++) for (int x=0; x<16; x++) {
            if (pos[j][x]>=0&&t&flag(j*16+pos[j][x])) r|=flag(j*16+x);
        }
        return r;
    }
};
vector<Multiplicity>inc[7];
inline void start_expansion() {
    for (int r=3; r<=6; r++) {
        int p=r-2;
        for (int a=0; a<r; a++) for (int b=a; b<r; b++) for (int c=b; c<r; c++) for (int d=c; d<r; d++) {
            int m=bit(a)|bit(b)|bit(c)|bit(d);
            if ((m&(bit(p)-1))!=bit(p)-1||c>=p) continue;
            Multiplicity q{p,{a, b, c, d},{}};
            q.init();
            inc[r].push_back(q);
        }
    }
}
int check(W t) {
    // Feasible opposite side, plus three distinct centre patterns.
    constexpr W O=0x0001000100010001LL;
    W v=~t;
    if (popcount(v&O)<3) return 0;
    for (int i=0; i<4; i++) {
        W p=(v>>bit(i))&O;
        if (!(p&0x0000000100000001LL)||!(p&0x10001)) return 0;
        for (int j=0; j<i; j++) if (!((v>>(bit(i)|bit(j)))&O)) return 0;
    }
    return 1;
}
struct Block {
    W t; array<int,4>v;
};
inline vector<Block>& extend_type(int r, W s) {
    static unordered_map<W, vector<Block>> catalog[7];
    auto [it, add]=catalog[r].try_emplace(s);
    if (add) for (auto& incd:inc[r]) {
        auto t=incd.expand(s); int q=check(t);
        if (q) it->second.push_back({t, incd.role});
    }
    return it->second;
}
} // namespace

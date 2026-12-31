// 064d and 064e. Generate the covered part J, its selection and axis
// blockers, and all allowed extra neighbourhoods from R into J.
#ifndef KS_ISLAND_SUPPORTS_HPP
#define KS_ISLAND_SUPPORTS_HPP
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using namespace std;
using Mask=unsigned;
constexpr Mask bit(int i) { return 1u<<i; }
// Iterate over indices of the set bits, low bit first.
#define FOR(i,set) for (Mask t_##i=(set),i; t_##i && (i=countr_zero(t_##i),true); t_##i&=t_##i-1)
constexpr int N=17;
using Graph=array<Mask,N>;

struct SupportGenerator {
    int cap, minLabels, minPairs, maxNew;
    SupportGenerator(int limit,int labels,int pairs,int added)
      :cap(limit),minLabels(labels),minPairs(pairs),maxNew(added) {}
    virtual ~SupportGenerator()=default;
    virtual void finish(int p)=0;

    Graph g{}, far{}, more{};
    Mask low, vertices, rest, selection, axes;
    int n,k;
    vector<Mask> bases,colours,candidates;
    vector<pair<int,Mask>> need;
    uint64_t graphs=0, supports=0;

    bool read() {
        string line;
        if (!getline(cin,line)) return false;
        int j=0;
        const char *p=line.data(), *end=p+line.size();
        while (p<end) {
            if (*p==' ') { ++p; continue; }
            assert(j<N);
            auto t=from_chars(p,end,g[j++]);
            assert(t.ec==errc{});
            p=t.ptr;
        }
        n=j;
        assert(3<=n && n<=N);
        return true;
    }

    void colour(Mask chosen,Mask forbidden) {
        Mask u=0;
        for (Mask a:bases) if (!(a&chosen)) {
            Mask b=a&~forbidden;
            if (!b) return;
            if (!u || popcount(b)<popcount(u)) u=b;
        }
        if (!u) { colours.push_back(chosen); return; }
        FOR(i,u) colour(chosen|bit(i),forbidden|g[i]);
    }

    // Neighbours of one new blocker in the covered part.
    void descriptions(Mask left,Mask r) {
        candidates.push_back(r);
        FOR(i,left) descriptions(left&far[i]&(bit(i)-1),r|bit(i));
    }

    void prepare() {
        if (n>cap) return;
        ++graphs;
        vertices=bit(n)-1;
        bases.clear(); colours.clear(); low=0;
        for (int i=0; i<n; ++i) {
            if (popcount(g[i])==2) low|=bit(i);
            Mask t=bit(i)|g[i];
            FOR(j,g[i]) {
                t|=g[j];
                if (int(j)<i) FOR(h,g[i]&g[j]&(bit(j)-1))
                    bases.push_back(bit(i)|bit(j)|bit(h));
            }
            far[i]=vertices^t;
        }
        k=bases.size();
        if (k<3 || k>13-minPairs) return;
        colour(0,0);
        for (Mask s:colours) {
            if (popcount(s)<3 || popcount(s)+cap-n<minLabels) continue;
            selection=s;
            rest=vertices^s;
            if (cap==n && (rest&low)) continue;
            Mask possible=s;
            for (Mask c:colours) {
                Mask lost=s&~c;
                if (popcount(lost)+cap-n<3) possible&=~lost;
            }
            if (popcount(possible)<3) continue;
            candidates.clear();
            descriptions(rest,0);
            FOR(i,possible) FOR(j,possible&(bit(i)-1)) FOR(h,possible&(bit(j)-1)) {
                axes=bit(i)|bit(j)|bit(h);
                check();
            }
        }
    }

    void check() {
        need.clear();
        // Nonblockers of degree two must acquire a neighbour.
        FOR(i,low&rest) need.emplace_back(1,bit(i));
        // Any colouring losing an axis blocker must lose at least three
        // members of S. New blockers can be kept unless hit in the core.
        for (Mask c:colours) if ((c&axes)!=axes) {
            int d=3-popcount(selection&~c);
            if (d>0) need.emplace_back(d,c&rest);
        }
        for (int p=max(0,minLabels-popcount(selection)); p<=min(maxNew,cap-n); ++p)
            add(0,p,0);
    }

    void add(int i,int p,int lowIndex) {
        for (auto [d,m]:need) {
            for (int j=0; j<i && d; ++j) d-=bool(m&more[j]);
            if (d>p-i) return;
        }
        if (i==p) { finish(p); return; }
        for (int t=lowIndex; t<int(candidates.size()); ++t) {
            Mask e=candidates[t];
            bool ok=true;
            for (int j=0; j<i; ++j) if (popcount(e&more[j])>=2) { ok=false; break; }
            if (!ok) continue;
            more[i]=e;
            add(i+1,p,t);
        }
    }
};
}
#endif

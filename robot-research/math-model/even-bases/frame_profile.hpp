// Shared generation tools for systems of at most 26 bases on 31 rays.
// Each vertex represents a basis. Each ray installs its whole clique.
// The key always encodes a relabelling of the graph including sign loops.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;

using U = uint32_t;
constexpr int MAXT = 26;
using G = array<U,MAXT>;
int fst(U t) { assert(t); return countr_zero(t); }
int cnt(U t) { return popcount(t); }
U bit(int i) { return U(1)<<i; }
U adj(const G& g, U v) {
    U u=0;
    for (; v; v&=v-1) u |= g[fst(v)];
    return u;
}

// Component relabelling following 051k, using fixed arrays.
G part(const G& g, G cells, int n) {
    for (;;) {
        G out{};
        int nk=0;
        for (int j=0; j<n; j++) {
            if (cnt(cells[j])==1) {
                out[nk++]=cells[j];
                continue;
            }
            uint64_t scores[MAXT];
            U group[MAXT];
            int h=0;
            for (U q=cells[j]; q; q&=q-1) {
                int i=fst(q);
                uint64_t score=0;
                for (int k=0; k<n; k++) score=score*17+cnt(g[i]&cells[k]);
                int k=0;
                while (k<h && scores[k]!=score) k++;
                if (k==h) {
                    scores[h]=score;
                    group[h++]=0;
                }
                group[k] |= bit(i);
            }
            for (int a=0; a<h; a++) for (int b=a+1; b<h; b++) {
                if (scores[a]>scores[b]) {
                    swap(scores[a],scores[b]);
                    swap(group[a],group[b]);
                }
            }
            for (int a=0; a<h; a++) out[nk++]=group[a];
        }
        if (nk==n) break;
        cells=out;
        n=nk;
    }
    int p=-1;
    for (int k=0; k<n; k++)
        if (cnt(cells[k])>1 && (p<0 || cnt(cells[k])<cnt(cells[p]))) p=k;
    G result{};
    if (p<0) {
        for (int i=0; i<n; i++) for (int j=0; j<n; j++)
            if (g[fst(cells[i])]&cells[j]) result[i] |= bit(j);
        return result;
    }
    result.fill(~U(0));
    for (U t=cells[p]; t; t&=t-1) {
        int i=fst(t);
        auto child=cells;
        child[p]^=bit(i);
        child[n]=bit(i);
        result=min(result,part(g,child,n+1));
        for (U q=t&(t-1); q; q&=q-1) {
            int j=fst(q);
            if (!((g[i]^g[j])&~(bit(i)|bit(j)))) t^=bit(j);
        }
    }
    return result;
}
G key(G g, int T, U plus=0) {
    vector<pair<int,G>> all;
    U left=bit(T)-1;
    for (U q=plus; q; q&=q-1) g[fst(q)] |= bit(fst(q));
    while (left) {
        U z=bit(fst(left));
        while (adj(g,z)&~z) z |= adj(g,z);
        left^=z;
        G cells{};
        int k=0;
        if (z&plus) cells[k++]=z&plus;
        if (z&~plus) cells[k++]=z&~plus;
        all.push_back({cnt(z),part(g,cells,k)});
    }
    sort(all.begin(),all.end());
    G out{};
    int p=0;
    for (auto& [m,z] : all) {
        for (int i=0; i<m; i++) out[p+i]=z[i]<<p;
        p+=m;
    }
    return out;
}
struct KeyHash {
    size_t operator()(const G& g) const {
        uint64_t code=0;
        for (U a : g) code=(code+a)*0xc6a4a7935bd1e995ULL;
        return code;
    }
};
using Set=unordered_set<G,KeyHash>;

struct Node {
    G g{};
    array<int,MAXT> room{};
    array<U,31> rays{};
    int used=0, cost=0;

    Node() { room.fill(3); }

    U available(int T) const {
        U mask=0;
        for (int i=0; i<T; i++) if (room[i]) mask |= bit(i);
        return mask;
    }
    U far(int i) const {
        U z=g[i] | adj(g,g[i]);
        z |= adj(g,z);
        return ~z & ~bit(i);
    }
    // Weight of all rays already placed at i.
    int weight(int i) const { return cnt(g[i])+room[i]-3; }
    void add(U b) {
        int w=cnt(b)-2;
        rays[used++]=b;
        for (U t=b; t; t&=t-1) {
            int i=fst(t);
            assert(room[i] && !(g[i]&b));
            cost+=w*weight(i);
            g[i] |= b^bit(i);
            room[i]--;
        }
    }
    // During high-ray generation lower-bound every d_x.
    bool valid(int n, int T, int cap) const {
        if (cost>cap) return false;
        for (int j=0; j<used; j++) {
            int d=0, r=cnt(rays[j]);
            for (U u=rays[j]; u; u&=u-1) d+=weight(fst(u))-(r-2);
            if (5*r+2*d>T || 1+6*r+2*d>n) return false;
            if (5*r+2*d==T && 1+6*r+2*d<n) return false;
        }
        return true;
    }
    void emit(int n) const {
        assert(used==n);
        string s(1+(n*(n-1)+11)/12,'?');
        s[0]+=n;
        for (int i=1,b=0; i<n; i++) for (int j=0; j<i; j++,b++)
            if (rays[i]&rays[j]) s[1+b/6]+=1<<(5-b%6);
        cout<<s<<'\n';
    }
};

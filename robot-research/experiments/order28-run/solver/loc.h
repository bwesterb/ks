// D2: local reductions.  Z = set of rays in at least two bases that have no partner (no orthogonal ray outside their bases).
// Z is FORBIDDEN in a vertex-critical uncolourable graph if some ray q of the bases meeting Z can be left out: every colouring of G - q
// can be turned into one of G by changing only rays of Z and by turning loose rays (in one base) of these bases from 1 to 0.
#pragma once
#include <vector>
#include <cstdint>
#include <functional>
struct Loc {
    typedef uint64_t M; int n; std::vector<M> b; std::vector<int> k; std::vector<M> mate;
    Loc(int n_, const std::vector<M>& b_) : n(n_), b(b_), k(n_, 0), mate(n_, 0) { for (M x : b) for (int v = 0; v < n; v++) if (x >> v & 1) { k[v]++; mate[v] |= x & ~(1ull << v); } }
    bool ext(const std::vector<M>& g, size_t i, M on, M can) {        // one 1 in every base of g, new 1s only from can, independent
        while (i < g.size() && (g[i] & on)) i++;
        if (i == g.size()) return true;
        for (M t = g[i] & can; t; t &= t - 1) { int v = __builtin_ctzll(t); if (mate[v] & on) continue; if (ext(g, i + 1, on | 1ull << v, can)) return true; }
        return false;
    }
    bool forbidden(M Z) {
        std::vector<M> g; M R = 0; for (M x : b) if (x & Z) { g.push_back(x); R |= x; }
        M loose = 0, fix = 0; for (int v = 0; v < n; v++) if (R >> v & 1 && !(Z >> v & 1)) (k[v] == 1 ? loose : fix) |= 1ull << v;
        for (M q0 = R & (Z | loose); q0; q0 &= q0 - 1) { M q = q0 & -q0;
            bool all = true;
            std::function<void(size_t, M)> rec = [&](size_t i, M on) {            // colourings of G - q on R
                if (!all) return;
                if (i == g.size()) { if (!ext(g, 0, on & fix, Z | (on & loose))) all = false; return; }
                if (g[i] & on) { rec(i + 1, on); return; }
                for (M t = g[i] & ~q; t; t &= t - 1) { int v = __builtin_ctzll(t); if (!(mate[v] & on)) rec(i + 1, on | 1ull << v); }
                if (g[i] & q) rec2(g, i, on, rec);
            };
            rec(0, 0);
            if (all) return true;
        }
        return false;
    }
    // base i contains q and has no 1 so far: also the case that it keeps none (its other rays 0 for good)
    M dead = 0;
    void rec2(const std::vector<M>&, size_t i, M on, std::function<void(size_t, M)>& rec) { rec(i + 1, on); }
    std::vector<M> sets(int maxz) {
        std::vector<int> s; for (int v = 0; v < n; v++) if (k[v] >= 2) s.push_back(v);
        std::vector<M> out;
        for (int z = 1; z <= maxz; z++) { std::function<void(size_t, int, M)> go = [&](size_t i, int left, M Z) {
                if (!left) { for (M o : out) if ((o & Z) == o) return; if (forbidden(Z)) out.push_back(Z); return; }
                for (; i < s.size(); i++) go(i + 1, left - 1, Z | 1ull << s[i]); };
            go(0, z, 0); }
        return out;
    }
};

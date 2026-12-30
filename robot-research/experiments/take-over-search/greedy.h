// Greedy inequality (greedycert): the sum over the bases of U(d1,d2,d3) is at least 1, d = degree - 2; U certified upper bounds, 0 if some d = 0, 7 = seven or more.
#pragma once
#include <map>
#include <cstdlib>
#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
static const double GU[512] = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0.02497,0.040718,0.043371,0.046722,0.049979,0.05363,0.05363,0,0.040718,0.04994,0.052594,0.05606,0.059192,0.060676,0.060676,0,0.043371,0.052594,0.055518,0.059706,0.060676,0.060676,0.060676,0,0.046722,0.05606,0.059706,0.060676,0.060676,0.060676,0.060676,0,0.049979,0.059192,0.060676,0.060676,0.060676,0.060676,0.060676,0,0.05363,0.060676,0.060676,0.060676,0.060676,0.060676,0.060676,0,0.05363,0.060676,0.060676,0.060676,0.060676,0.060676,0.060676,0,0,0,0,0,0,0,0,0,0.040718,0.04994,0.052594,0.05606,0.059192,0.060676,0.060676,0,0.04994,0.093343,0.095419,0.097598,0.098975,0.100454,0.102674,0,0.052594,0.095419,0.097743,0.100204,0.10147,0.102838,0.105059,0,0.05606,0.097598,0.100204,0.10288,0.104077,0.105273,0.107494,0,0.059192,0.098975,0.10147,0.104077,0.105197,0.106393,0.108274,0,0.060676,0.100454,0.102838,0.105273,0.106393,0.107565,0.108274,0,0.060676,0.102674,0.105059,0.107494,0.108274,0.108274,0.108274,0,0,0,0,0,0,0,0,0,0.043371,0.052594,0.055518,0.059706,0.060676,0.060676,0.060676,0,0.052594,0.095419,0.097743,0.100204,0.10147,0.102838,0.105059,0,0.055518,0.097743,0.100304,0.103011,0.104182,0.10543,0.10765,0,0.059706,0.100204,0.103011,0.105921,0.107477,0.108112,0.110302,0,0.060676,0.10147,0.104182,0.107477,0.108043,0.109154,0.111344,0,0.060676,0.102838,0.10543,0.108112,0.109154,0.110264,0.112454,0,0.060676,0.105059,0.10765,0.110302,0.111344,0.112454,0.114632,0,0,0,0,0,0,0,0,0,0.046722,0.05606,0.059706,0.060676,0.060676,0.060676,0.060676,0,0.05606,0.097598,0.100204,0.10288,0.104077,0.105273,0.107494,0,0.059706,0.100204,0.103011,0.105921,0.107477,0.108112,0.110302,0,0.060676,0.10288,0.105921,0.1091,0.110996,0.11114,0.113179,0,0.060676,0.104077,0.107477,0.110996,0.111317,0.112427,0.114108,0,0.060676,0.105273,0.108112,0.11114,0.112427,0.113179,0.115219,0,0.060676,0.107494,0.110302,0.113179,0.114108,0.115219,0.117258,0,0,0,0,0,0,0,0,0,0.049979,0.059192,0.060676,0.060676,0.060676,0.060676,0.060676,0,0.059192,0.098975,0.10147,0.104077,0.105197,0.106393,0.108274,0,0.060676,0.10147,0.104182,0.107477,0.108043,0.109154,0.111344,0,0.060676,0.104077,0.107477,0.110996,0.111317,0.112427,0.114108,0,0.060676,0.105197,0.108043,0.111317,0.111888,0.112998,0.115038,0,0.060676,0.106393,0.109154,0.112427,0.112998,0.114108,0.116148,0,0.060676,0.108274,0.111344,0.114108,0.115038,0.116148,0.118187,0,0,0,0,0,0,0,0,0,0.05363,0.060676,0.060676,0.060676,0.060676,0.060676,0.060676,0,0.060676,0.100454,0.102838,0.105273,0.106393,0.107565,0.108274,0,0.060676,0.102838,0.10543,0.108112,0.109154,0.110264,0.112454,0,0.060676,0.105273,0.108112,0.11114,0.112427,0.113179,0.115219,0,0.060676,0.106393,0.109154,0.112427,0.112998,0.114108,0.116148,0,0.060676,0.107565,0.110264,0.113179,0.114108,0.115219,0.117258,0,0.060676,0.108274,0.112454,0.115219,0.116148,0.117258,0.119298,0,0,0,0,0,0,0,0,0,0.05363,0.060676,0.060676,0.060676,0.060676,0.060676,0.060676,0,0.060676,0.102674,0.105059,0.107494,0.108274,0.108274,0.108274,0,0.060676,0.105059,0.10765,0.110302,0.111344,0.112454,0.114632,0,0.060676,0.107494,0.110302,0.113179,0.114108,0.115219,0.117258,0,0.060676,0.108274,0.111344,0.114108,0.115038,0.116148,0.118187,0,0.060676,0.108274,0.112454,0.115219,0.116148,0.117258,0.119298,0,0.060676,0.108274,0.114632,0.117258,0.118187,0.119298,0.121321};
struct Greedy {
    // best[c1][c2][c3][t]: largest U with outside neighbours at most c_i per ray and t together, on top of the fixed ones f_i
    typedef std::vector<float> Tab; std::map<std::array<int,3>, Tab> memo;
    int T = 0, n = 0; bool take = getenv("TAKE") != nullptr; int ray[32][3], fx[32]; uint32_t bs[32], dis[32]; const Tab* tab[32]; const uint32_t* base;
    static int cap(int x) { return x < 7 ? x : 7; }
    const Tab& get(std::array<int,3> f) {
        auto it = memo.find(f); if (it != memo.end()) return it->second;
        Tab& t = memo[f]; t.assign(8 * 8 * 8 * 32, 0);
        for (int a = 0; a < 8; a++) for (int b = 0; b < 8; b++) for (int c = 0; c < 8; c++) for (int s = 0; s < 32; s++) {
            double m = 0;
            // a cap of 7 stands for any number, so there the total only bounds the other two
            for (int x = 0; x <= a; x++) for (int y = 0; y <= b; y++) for (int z = 0; z <= c; z++) if (x + y + z <= s) m = std::max(m, GU[cap(x + f[0]) * 64 + cap(y + f[1]) * 8 + cap(z + f[2])]);
            t[((a * 8 + b) * 8 + c) * 32 + s] = (float)m;
        }
        return t;
    }
    void init(const uint32_t* b, int T_, const uint32_t* base_, int n_) {
        T = T_; n = n_; base = base_;
        for (int i = 0; i < T; i++) { bs[i] = b[i]; int k = 0; std::array<int,3> f; for (uint32_t t = b[i]; t; t &= t - 1) { int r = __builtin_ctz(t); ray[i][k] = r; int d = __builtin_popcount(base[r]) - 2;
            // take-over (Lean: TakeOver, Private): a neighbour w of r in another base does not count if every base of w contains r
            if (take) for (uint32_t o = base[r] & ~b[i] & ~(1u << r); o; o &= o - 1) { int w = __builtin_ctz(o); bool priv = true; for (int j = 0; j < T; j++) if ((b[j] >> w & 1) && !(b[j] >> r & 1)) priv = false; d -= priv; }
            f[k++] = d; } tab[i] = &get(f); }
        for (int i = 0; i < T; i++) { dis[i] = 0; for (int j = 0; j < T; j++) if (!(b[i] & b[j])) dis[i] |= 1u << j; }
        initBow();
    }
    // BOW=FILE: lines "a1 a2 b1 b2 c U": two bases with a common ray c, arms with at most a1 a2 (first base) and b1 b2 counting neighbours, c with at most c (for either base):
    // the share of the directions where at least one of the two fails is at most U.  The bases are then cut into pairs and single ones (Lean: TakeOver, groups).
    std::vector<float> W; struct Pr { int i, j, r, ai[2], aj[2], fc, fi[2], fj[2]; }; std::vector<Pr> prs;
    int cnt(int i, int r) const { int d = 0; for (uint32_t o = fixedN(i, r); o; o &= o - 1) d++; return d; }
    uint32_t fixedN(int i, int r) const { uint32_t z = 0; for (uint32_t o = base[r] & ~bs[i] & ~(1u << r); o; o &= o - 1) { int w = __builtin_ctz(o); bool priv = take; for (int j = 0; j < T; j++) if ((bs[j] >> w & 1) && !(bs[j] >> r & 1)) priv = false; if (!priv) z |= 1u << w; } return z; }
    void initBow() {
        static const char* F = getenv("BOW"); prs.clear(); if (!F) return;
        if (W.empty()) {
            W.assign(32768, 9); FILE* f = fopen(F, "r"); if (!f) { perror(F); exit(1); } int a[5]; double u;
            while (fscanf(f, "%d %d %d %d %d %lf", a, a + 1, a + 2, a + 3, a + 4, &u) == 6) { if (*std::max_element(a, a + 5) > 6) continue;
                for (int m = 0; m < 8; m++) { int p[4] = {a[0], a[1], a[2], a[3]}; if (m & 1) std::swap(p[0], p[1]); if (m & 2) std::swap(p[2], p[3]); if (m & 4) { std::swap(p[0], p[2]); std::swap(p[1], p[3]); }
                    for (int x = 0; x <= p[0]; x++) for (int y = 0; y <= p[1]; y++) for (int z = 0; z <= p[2]; z++) for (int w = 0; w <= p[3]; w++) for (int c = 0; c <= a[4]; c++) { float& q = W[(((x * 8 + y) * 8 + z) * 8 + w) * 8 + c]; q = std::min(q, (float)u); } } }
            fclose(f); }
        for (int i = 0; i < T; i++) for (int j = 0; j < i; j++) if (bs[i] & bs[j]) { Pr p; p.i = i; p.j = j; p.r = __builtin_ctz(bs[i] & bs[j]); int k = 0;
            for (int x : ray[i]) if (x != p.r) { p.ai[k] = x; p.fi[k++] = cnt(i, x); } k = 0; for (int x : ray[j]) if (x != p.r) { p.aj[k] = x; p.fj[k++] = cnt(j, x); }
            p.fc = __builtin_popcount(fixedN(i, p.r) | fixedN(j, p.r)); prs.push_back(p); }
    }
    // av: neighbours still possible (or present)
    double sum(const uint32_t* av) const {
        uint32_t H[32];                                  // bases that the possible outside neighbours of a ray meet
        int c[32];
        for (int r = 0; r < n; r++) { uint32_t o = av[r] & ~base[r] & ~(1u << r); H[r] = 0; for (int j = 0; j < T; j++) H[r] |= (uint32_t)((bs[j] & o) != 0) << j; c[r] = std::min(7, std::min(__builtin_popcount(o), __builtin_popcount(H[r]))); }
        double S = 0; float g[32];
        for (int i = 0; i < T; i++) { const int* r = ray[i]; int t = __builtin_popcount((H[r[0]] | H[r[1]] | H[r[2]])); S += g[i] = (*tab[i])[((c[r[0]] * 8 + c[r[1]]) * 8 + c[r[2]]) * 32 + std::min(t, 31)]; }
        if (!prs.empty() && S >= .9999) {
            std::pair<float,int> z[96]; int k = 0;
            for (size_t q = 0; q < prs.size() && k < 96; q++) { const Pr& p = prs[q];
                float u = W[(((cap(p.fi[0] + c[p.ai[0]]) * 8 + cap(p.fi[1] + c[p.ai[1]])) * 8 + cap(p.fj[0] + c[p.aj[0]])) * 8 + cap(p.fj[1] + c[p.aj[1]])) * 8 + cap(p.fc + c[p.r])], d = g[p.i] + g[p.j] - u; if (d > 0) z[k++] = {-d, (int)q}; }
            std::sort(z, z + k); uint32_t used = 0;
            for (int q = 0; q < k; q++) { const Pr& p = prs[z[q].second]; uint32_t m = 1u << p.i | 1u << p.j; if (used & m) continue; used |= m; S += z[q].first; }
        }
        return S;
    }
};

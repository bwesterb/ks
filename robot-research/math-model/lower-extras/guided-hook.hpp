// Member declarations inserted into Mini by guided.py in a temporary copy.
open_pairs::Cover covering;
int preferred = 0, lazyNeed = 0;
bool propagated = false;
unsigned long long coverCalls = 0, coverCuts = 0, coverCycles = 0;
unsigned long long forced = 0, followed = 0, lazyCuts = 0;
unsigned long long stageCalls[3] = {}, stageCycles[3] = {};

// av contains exactly the still open and already chosen extra pairs.
// This replaces the sequential counter only on Mini-only runs.
bool tooFew() {
    if (lazyNeed <= 0) return false;
    int count = 0;
    for (int i = 0; i < n; ++i) count += __builtin_popcount(av[i]);
    if (count >= 2*lazyNeed) return false;
    cc.clear();
    for (int x = 1; x <= ne; ++x) if (val[2*x] < 0) cc.push_back(2*x);
    ++lazyCuts;
    return true;
}

static std::uint64_t compressBits(std::uint64_t x, std::uint64_t mask) {
#ifdef __BMI2__
    return _pext_u64(x,mask);
#else
    std::uint64_t r = 0, b = 1;
    for (; mask; mask &= mask-1, b <<= 1)
        if ((mask & -mask) & x) r |= b;
    return r;
#endif
}

bool shortClauses() {
    // At a propagated node each unmet positive clause has at least
    // two open alternatives. Take up to 80 clause ids at each width
    // from 2 through 7 using the existing bit-sliced counters.
    if (zw > 64) return false;
    Z active[64], vars = Z{};
    int source[128], size = 0;
    for (int w = 0; w < zw; ++w) {
        const Z *s = cs.p + w*(sl+1);
        Z skip = s[sl];
        for (int i = 3; i < sl; ++i) skip |= s[i];
        if (w == zw-1) skip |= tail;
        active[w] = ~skip;
    }
    // When all open pairs fit in one word, skip the per-row size check.
    int nvars = 0;
    for (int i = 0; i < 8; ++i) {
        int t = ne - 64*i;
        vars[i] = t < 0 ? 0 : fr[i] & (t >= 63 ? ~0ull : (1ull<<(t+1))-1);
        nvars += __builtin_popcountll(vars[i]);
    }
    if (nvars > 64) vars = Z{};
    for (int k = 2; k <= 7; ++k) {
        int count = 0;
        for (int w = 0; w < zw && count < 80; ++w) {
            const Z *s = cs.p + w*(sl+1);
            Z hi = sl > 2 ? s[2] : Z{};
            Z mask = active[w] & (k&4 ? hi : ~hi) & (k&2 ? s[1] : ~s[1])
                               & (k&1 ? s[0] : ~s[0]);
            for (unsigned q = nzLanes(mask); q && count < 80; q &= q-1) {
                int j = __builtin_ctz(q);
                for (std::uint64_t a = mask[j]; a && count < 80; a &= a-1, ++count) {
                    int c = w*512 + j*64 + __builtin_ctzll(a);
                    if (nvars > 64) {
                        Z combined = vars | (cm.p[c] & ~falseP);
                        int total = 0;
                        for (int i = 0; i < 8; ++i) total += __builtin_popcountll(combined[i]);
                        if (total > 64) goto collected;
                        vars = combined;
                    }
                    source[size++] = c;
                    if (size == 128) goto collected;
                }
            }
        }
    }
collected:
    if (size < 3) return false;
    int offset[8], mapping[64];
    open_pairs::begin_rows(covering);
    for (int j = 0; j < 8; ++j) {
        offset[j] = covering.variables;
        for (std::uint64_t a = vars[j]; a; a &= a-1) {
            int x = j*64 + __builtin_ctzll(a);
            assert(x > 0 && x <= ne && !val[2*x]);
            mapping[covering.add_variable(eu[x],ev[x])] = x;
        }
    }
    for (int j = 0; j < size; ++j) {
        std::uint64_t c = 0;
        // An offset of 64 can only occur for empty masks.
        Z row = cm.p[source[j]];
        #pragma GCC unroll 8
        for (int k = 0; k < 8; ++k)
            c |= compressBits(row[k],vars[k]) << (offset[k]&63);
        open_pairs::add_row(covering,source[j],c);
        if (covering.rows == 64) break;
    }
    if (covering.rows < 3) return false;
    covering.incompatible(G,n);
    auto result = open_pairs::guide(covering);
    using open_pairs::Action;
    if (result.action == Action::Skip) return false;
    if (result.action == Action::Prefer) {
        preferred = mapping[result.variable];
        return false;
    }

    // Same explanation as 029. If only the first branch was refuted
    // we will append the negative of that edge as a unit consequence.
    Z excluded = Z{};
    for (std::uint64_t m = covering.reasons; m; m &= m-1)
        excluded |= cm.p[covering.original[__builtin_ctzll(m)]];
    excluded &= falseP;
    cc.clear();
    for (unsigned t = nzLanes(excluded); t; t &= t-1) {
        int h = __builtin_ctz(t);
        for (std::uint64_t r = excluded[h]; r; r &= r-1) {
            int x = h*64 + __builtin_ctzll(r);
            // Level zero is fixed. The negative reason codes strictly
            // between CBASE and NOREASON here are a path, BBASE-r or
            // PBASE. Each follows solely from current positive edges.
            if (!level[x] || (CBASE < reason[x] && reason[x] < NOREASON)) continue;
            cc.push_back(2*x);
        }
    }
    for (int i = 0; i < n; ++i)
        BITS(j,G[i]^base[i]) if (j < unsigned(i)) cc.push_back(2*var[i][j]+1);
    for (int l : cc) assert(val[l] < 0);
    if (result.action == Action::Cut) return true;
    int literal = 2*mapping[result.variable]+1;
    assert(!val[literal]);
    cc.push_back(literal);
    fUnit(literal);
    propagated = val[literal] > 0;
    forced += propagated;
    return false;
}

bool coverConflict() {
    propagated = false;
    preferred = 0;
    if (!zw) return false;
    auto start = __rdtsc();
    bool cut = shortClauses();
    auto elapsed = __rdtsc()-start;
    coverCycles += elapsed;
    ++coverCalls;
    coverCuts += cut;
    int stage = lim.size() < 5 ? 0 : lim.size() < 15 ? 1 : 2;
    ++stageCalls[stage];
    stageCycles[stage] += elapsed;
    return cut;
}

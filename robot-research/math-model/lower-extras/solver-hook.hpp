// Member declarations inserted into Mini by bench.py. This is a local
// experiment on the tracked order-28 solver, not a change to that solver.
open_pairs::Cover covering;
unsigned long long coverCalls = 0, coverCuts = 0, coverCycles = 0;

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
    int ids[8][80], count[8] = {};
    for (int w = 0; w < zw; ++w) {
        const Z *s = cs.p + w*(sl+1);
        Z skip = s[sl];
        for (int i = 3; i < sl; ++i) skip |= s[i];
        if (w == zw-1) skip |= tail;
        Z high = sl > 2 ? s[2] : Z{};
        Z bits = ~skip & (s[1] | high);
        for (unsigned q = nzLanes(bits); q; q &= q-1) {
            int j = __builtin_ctz(q);
            for (std::uint64_t a = bits[j]; a; a &= a-1) {
                int l = __builtin_ctzll(a);
                int k = 4*((high[j]>>l)&1) + 2*((s[1][j]>>l)&1) + ((s[0][j]>>l)&1);
                if (count[k] < 80) ids[k][count[k]++] = w*512 + j*64 + l;
            }
        }
    }

    // Only the first 128 raw rows or the first 64 distinct open
    // pairs are considered. The final limit is 64 surviving rows.
    alignas(64) Z raw[128];
    int source[128], size = 0;
    Z vars = Z{};
    for (int k = 2; k <= 7; ++k) for (int j = 0; j < count[k]; ++j) {
        int c = ids[k][j];
        Z v = cm.p[c] & ~falseP;
        Z combined = vars | v;
        int nvars = 0;
        for (int i = 0; i < 8; ++i) nvars += __builtin_popcountll(combined[i]);
        if (nvars > 64) goto collected;
        vars = combined;
        raw[size] = v;
        source[size++] = c;
        if (size == 128) goto collected;
    }
collected:
    if (size < 3) return false;
    int offset[8];
    covering.clear();
    for (int j = 0; j < 8; ++j) {
        offset[j] = covering.variables;
        for (std::uint64_t a = vars[j]; a; a &= a-1) {
            int x = j*64 + __builtin_ctzll(a);
            assert(x <= ne && !val[2*x]);
            covering.add_variable(eu[x],ev[x]);
        }
    }
    for (int j = 0; j < size; ++j) {
        std::uint64_t c = 0;
        // An offset of 64 can only occur for empty masks.
        for (int k = 0; k < 8; ++k)
            c |= compressBits(raw[j][k],vars[k]) << (offset[k]&63);
        covering.add_clause(source[j],c);
        if (covering.rows == 64) break;
    }
    if (covering.rows < 3) return false;
    covering.incompatible(G,n);
    if (covering.possible(100)) return false;

    // Explain the cut by all current positive edges and just the
    // previously false alternatives of rows used in the proof.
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
    return true;
}

bool coverConflict() {
    if (!zw) return false;
    auto start = __rdtsc();
    bool cut = shortClauses();
    coverCycles += __rdtsc()-start;
    ++coverCalls;
    coverCuts += cut;
    return cut;
}

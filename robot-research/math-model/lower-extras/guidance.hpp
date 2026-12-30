#pragma once
// Local covering problem of 029. Only Cut and Reject are deductions.
#include "clauses.hpp"
#ifdef __AVX512F__
#include <immintrin.h>
#endif

namespace open_pairs {

enum class Action { Skip, Cut, Reject, Prefer };
struct Advice { Action action; int variable; };

// The live hook collects rows in increasing width. Among variables in
// the first 20 shortest rows, prefer a most frequent one over all rows.
inline int frequent(const Cover& p, Mask options) {
    int best = -1, score = 0;
    for (; options; options &= options - 1) {
        int i = first(options), h = count(p.hits[i]);
        if (h > score) { score = h; best = i; }
    }
    assert(best >= 0);
    return best;
}

inline Advice guide(Cover& p, int max_steps = 80) {
    if (!p.rows) return {Action::Skip, -1};
    int width = count(p.clause[0]);
    if (!width) { p.reasons = bit(0); return {Action::Cut, -1}; }
    Mask pool = 0;
    for (int j = 0; j < p.rows && j < 20 && count(p.clause[j]) == width; ++j)
        pool |= p.clause[j];
    int i = frequent(p,pool), root = first(p.hits[i]);
    Mask options = p.clause[root], allow = all(p.variables);
    int failed = -1;
    Mask evidence = 0;
    p.steps = 1;
    p.limit = max_steps;
    p.interrupted = false;
    p.reasons = bit(root);
    for (;;) {
        if (p.search<false>(allow & ~p.bad[i], all(p.rows) & ~p.hits[i], 63)) {
            // Either a local witness or a timeout. In both cases any
            // earlier complete refutation of the FIRST option is sound.
            if (failed >= 0) {
                p.reasons = evidence;
                return {Action::Reject, failed};
            }
            return {width <= 4 ? Action::Prefer : Action::Skip, i};
        }
        if (failed < 0) {
            failed = i;
            evidence = p.reasons;
        }
        allow &= ~bit(i);
        options &= ~bit(i);
        if (!options) return {Action::Cut, -1};
        i = frequent(p, options);
    }
}

// Same semantics as Cover::add_clause. The sentinel is not a subset of
// any row in the hook, where widths are at most seven. Use unaligned loads.
inline void begin_rows(Cover& p) {
    p.clear();
#ifdef __AVX512F__
    std::fill(p.clause, p.clause + 64, ~Mask(0));
#endif
}

inline void add_row(Cover& p, int id, Mask c) {
#ifdef __AVX512F__
    assert(p.rows < 64 && !(c & ~all(p.variables)) && c != ~Mask(0));
    auto absent = _mm512_set1_epi64(~c);
    __mmask8 found = 0;
    #pragma GCC unroll 8
    for (int i = 0; i < 64; i += 8)
        found |= _mm512_testn_epi64_mask(_mm512_loadu_si512(p.clause+i), absent);
    if (found) return;
    for (Mask t = c; t; t &= t-1) p.hits[first(t)] |= bit(p.rows);
    p.original[p.rows] = id;
    p.clause[p.rows++] = c;
#else
    p.add_clause(id,c);
#endif
}
}

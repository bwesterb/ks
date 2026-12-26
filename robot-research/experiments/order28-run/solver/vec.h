// 512-bit vectors through the compiler's vector type: AVX-512 if there is, pairs of AVX2 registers otherwise.
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <cstring>
typedef uint64_t Z __attribute__((vector_size(64)));
typedef uint32_t Y __attribute__((vector_size(64), may_alias));       // 16 words
static inline unsigned nzLanes(const Z& x) {               // the nonzero 64-bit lanes
#ifdef __AVX512F__
    return _mm512_test_epi64_mask((__m512i)x, (__m512i)x);
#else
    unsigned r = 0; for (int i = 0; i < 8; i++) r |= (unsigned)(x[i] != 0) << i; return r;
#endif
}

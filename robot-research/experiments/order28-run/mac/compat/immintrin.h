// Stand-in for <immintrin.h> and <x86intrin.h> on ARM (Apple silicon): the few x86 calls the solver uses outside its AVX-512 paths.
#pragma once
#include <cstdint>
typedef long long __m128i __attribute__((vector_size(16), may_alias));
static inline __m128i _mm_set_epi32(int d, int c, int b, int a) { typedef int V __attribute__((vector_size(16))); V v = {a, b, c, d}; return (__m128i)v; }
static inline __m128i _mm_or_si128(__m128i a, __m128i b) { return a | b; }
static inline __m128i _mm_load_si128(const __m128i* p) { return *p; }
static inline void _mm_store_si128(__m128i* p, __m128i a) { *p = a; }
static inline unsigned long long __rdtsc() { unsigned long long t; __asm__ volatile("mrs %0, cntvct_el0" : "=r"(t)); return t; }     // used for timing statistics only

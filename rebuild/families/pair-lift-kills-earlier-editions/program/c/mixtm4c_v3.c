/*

 */
#include <stdint.h>
#include <string.h>
typedef __int128 i128 __attribute__((aligned(8))); typedef unsigned __int128 u128 __attribute__((aligned(8))); typedef unsigned _BitInt(512) big;
static inline u128 ab(i128 x) { return x < 0 ? (u128)0 - (u128)x : (u128)x; }
static inline big rd(const uint8_t *p) { big r = 0; uint64_t q[4]; memcpy(q, p, 32); for (int i = 3; i >= 0; i--) r = (r << 64) | q[i]; return r; }
static inline void wr(uint8_t *p, big v) { uint64_t q[4]; for (int i = 0; i < 4; i++) { q[i] = (uint64_t)v; v >>= 64; } memcpy(p, q, 32); }
#define CA_(a, b, c) a##b##_##c
#define CA(a, b, c) CA_(a, b, c)
#define FN(x) CA(mt, ND, x)
#define ND 1
#include "mixtm4c_v3.inc"
#undef ND
#define ND 2
#include "mixtm4c_v3.inc"
#undef ND
#define ND 3
#include "mixtm4c_v3.inc"
#undef ND
#define ND 4
#include "mixtm4c_v3.inc"
#undef ND
#define ND 5
#include "mixtm4c_v3.inc"
#undef ND
#define ND 6
#include "mixtm4c_v3.inc"
#undef ND
#define ND 7
#include "mixtm4c_v3.inc"
#undef ND
#define ND 8
#include "mixtm4c_v3.inc"
#undef ND
#define ND 9
#include "mixtm4c_v3.inc"
#undef ND
#define ND 10
#include "mixtm4c_v3.inc"
#undef ND
#define ND 11
#include "mixtm4c_v3.inc"
#undef ND
#define ND 12
#include "mixtm4c_v3.inc"
#undef ND

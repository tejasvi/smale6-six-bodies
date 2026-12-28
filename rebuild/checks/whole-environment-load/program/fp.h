// fp.h: a second 64-bit number of a name, independent of Lean's hash: made from all its parts, the first one first: number of the prefix (FP0 for the empty name), kind (1 text, 2 number) and bytes of the part (at most 8192 of them). Lean's hash is not used in it, so two names whose prefixes agree in Lean's hash do not agree here. Used by fmap.c (while a file is read) and ftab.c (for an entry that stands in the table).
#include <stdint.h>
#include <string.h>
static inline uint64_t fp_bytes(const char *s, uint64_t n, uint64_t h) { h ^= n * 0x9FB21C651E98DF25ull; for (; n >= 8; n -= 8, s += 8) { uint64_t w; memcpy(&w, s, 8); h = (h ^ w) * 0xD6E8FEB86659FD93ull; h ^= h >> 32; } uint64_t w = 0; memcpy(&w, s, n); h = (h ^ w ^ (n << 56)) * 0xD6E8FEB86659FD93ull; h ^= h >> 29; h *= 0x9E3779B97F4A7C15ull; return h ^ (h >> 32); }
#define FPMAX 8192
#define FPDEEP 512                        /* most parts of a name */
#define FP0 0x243F6A8885A308D3ull
static inline uint64_t fp_name(uint64_t prefixnumber, int kind, const char *s, uint64_t n) { return fp_bytes(s, n < FPMAX ? n : FPMAX, prefixnumber * 0xA0761D6478BD642Full + (uint64_t)kind); }

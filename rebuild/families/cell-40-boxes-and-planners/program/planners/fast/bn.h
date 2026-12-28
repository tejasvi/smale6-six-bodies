/* bn.h: natural numbers of at most 32 limbs with their length, operators as in Lean (subtraction stops at 0, x / 0 = 0, x % 0 = x) */
#pragma once
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef uint64_t u64; typedef int64_t i64;
struct N {
  int n; u64 l[34];
  N() : n(0) {}
  N(const N &o) : n(o.n) { for (int i = 0; i < n; i++) l[i] = o.l[i]; }
  N &operator=(const N &o) { n = o.n; for (int i = 0; i < n; i++) l[i] = o.l[i]; return *this; }
  N(u64 v) : n(v != 0) { l[0] = v; }
  N(unsigned long long v) : n(v != 0) { l[0] = v; }
  N(int v) : n(v != 0) { l[0] = (u64)v; }
  N(u128 v) { l[0] = (u64)v; l[1] = (u64)(v >> 64); n = l[1] ? 2 : l[0] ? 1 : 0; }
  void nm() { while (n && !l[n - 1]) n--; }
  explicit operator u64() const { return n ? l[0] : 0; }
  explicit operator int() const { return n ? (int)l[0] : 0; }
  explicit operator u128() const { return n > 1 ? (u128)l[1] << 64 | l[0] : n ? l[0] : 0; }
  explicit operator bool() const { return n != 0; }
};
static inline int cmpN(const N &a, const N &b) { if (a.n != b.n) return a.n < b.n ? -1 : 1; for (int i = a.n - 1; i >= 0; i--) if (a.l[i] != b.l[i]) return a.l[i] < b.l[i] ? -1 : 1; return 0; }
static inline bool operator<=(const N &a, const N &b) { return cmpN(a, b) <= 0; }
static inline bool operator<(const N &a, const N &b) { return cmpN(a, b) < 0; }
static inline bool operator>=(const N &a, const N &b) { return cmpN(a, b) >= 0; }
static inline bool operator==(const N &a, const N &b) { return cmpN(a, b) == 0; }
static inline bool operator!=(const N &a, const N &b) { return cmpN(a, b) != 0; }
static inline N operator+(const N &a, const N &b) { const N &x = a.n >= b.n ? a : b, &y = a.n >= b.n ? b : a; N r; u64 c = 0; int i = 0; for (; i < y.n; i++) { u128 t = (u128)x.l[i] + y.l[i] + c; r.l[i] = (u64)t; c = (u64)(t >> 64); } for (; i < x.n; i++) { u128 t = (u128)x.l[i] + c; r.l[i] = (u64)t; c = (u64)(t >> 64); } if (c) r.l[i++] = c; r.n = i; return r; }
static inline N nsub(const N &a, const N &b) { if (cmpN(a, b) <= 0) return N(); N r; u64 c = 0; int i = 0; for (; i < b.n; i++) { u128 t = (u128)a.l[i] - b.l[i] - c; r.l[i] = (u64)t; c = (u64)(t >> 64) & 1; } for (; i < a.n; i++) { u128 t = (u128)a.l[i] - c; r.l[i] = (u64)t; c = (u64)(t >> 64) & 1; } r.n = a.n; r.nm(); return r; }
static inline N operator*(const N &a, const N &b) { N r; if (!a.n || !b.n) return r; if (a.n == 1 && b.n == 1) return N((u128)a.l[0] * b.l[0]); r.n = a.n + b.n; for (int i = 0; i < r.n; i++) r.l[i] = 0; for (int i = 0; i < a.n; i++) { u64 c = 0; for (int j = 0; j < b.n; j++) { u128 t = (u128)a.l[i] * b.l[j] + r.l[i + j] + c; r.l[i + j] = (u64)t; c = (u64)(t >> 64); } r.l[i + b.n] = c; } r.nm(); return r; }
static inline N operator&(const N &a, const N &b) { N r; r.n = a.n < b.n ? a.n : b.n; for (int i = 0; i < r.n; i++) r.l[i] = a.l[i] & b.l[i]; r.nm(); return r; }
static inline N operator|(const N &a, const N &b) { const N &x = a.n >= b.n ? a : b, &y = a.n >= b.n ? b : a; N r = x; for (int i = 0; i < y.n; i++) r.l[i] |= y.l[i]; return r; }
static inline N operator<<(const N &a, int s) { N r; if (!a.n) return r; int w = s >> 6, b = s & 63; for (int i = 0; i < w; i++) r.l[i] = 0; if (!b) { for (int i = 0; i < a.n; i++) r.l[i + w] = a.l[i]; r.n = a.n + w; return r; } u64 c = 0; for (int i = 0; i < a.n; i++) { r.l[i + w] = a.l[i] << b | c; c = a.l[i] >> (64 - b); } r.n = a.n + w; if (c) r.l[r.n++] = c; return r; }
static inline N operator>>(const N &a, int s) { N r; int w = s >> 6, b = s & 63; if (a.n <= w) return r; r.n = a.n - w; for (int i = 0; i < r.n; i++) r.l[i] = b ? a.l[i + w] >> b | (i + w + 1 < a.n ? a.l[i + w + 1] << (64 - b) : 0) : a.l[i + w]; r.nm(); return r; }
/* quotient and remainder (Knuth D) */
static void dm(const N &a, const N &b, N &q, N &r) {
  if (!b.n) { q = N(); r = a; return; } if (cmpN(a, b) < 0) { q = N(); r = a; return; }
  if (a.n <= 2) { u128 x = (u128)a, y = (u128)b; q = N((u128)(x / y)); r = N((u128)(x % y)); return; }
  if (b.n == 1) { u64 d = b.l[0], c = 0; q.n = a.n; for (int i = a.n - 1; i >= 0; i--) { u128 t = (u128)c << 64 | a.l[i]; u64 qq, rr; __asm__("divq %4" : "=a"(qq), "=d"(rr) : "a"((u64)t), "d"((u64)(t >> 64)), "r"(d)); q.l[i] = qq; c = rr; } q.nm(); r = N(c); return; }
  int s = __builtin_clzll(b.l[b.n - 1]); N u = a << s, v = b << s; int m = u.n, n = v.n; if (u.n == a.n) { u.l[u.n] = 0; m = u.n; } else m = u.n - 1; q.n = m - n + 1; for (int i = 0; i < q.n; i++) q.l[i] = 0;
  for (int j = m - n; j >= 0; j--) {
    u64 h = u.l[j + n], qh; u128 rh; if (h >= v.l[n - 1]) { qh = ~0ull; rh = ((u128)h << 64 | u.l[j + n - 1]) - (u128)qh * v.l[n - 1]; } else { u64 rr; __asm__("divq %4" : "=a"(qh), "=d"(rr) : "a"(u.l[j + n - 1]), "d"(h), "r"(v.l[n - 1])); rh = rr; }
    while (!(rh >> 64) && (u128)qh * v.l[n - 2] > (rh << 64 | u.l[j + n - 2])) { qh--; rh += v.l[n - 1]; }
    u64 c = 0, bw = 0; for (int i = 0; i < n; i++) { u128 p = (u128)qh * v.l[i] + c; c = (u64)(p >> 64); u128 t = (u128)u.l[i + j] - (u64)p - bw; u.l[i + j] = (u64)t; bw = (u64)(t >> 64) & 1; } u128 t = (u128)u.l[j + n] - c - bw; u.l[j + n] = (u64)t; bw = (u64)(t >> 64) & 1;
    if (bw) { qh--; u64 k = 0; for (int i = 0; i < n; i++) { u128 y = (u128)u.l[i + j] + v.l[i] + k; u.l[i + j] = (u64)y; k = (u64)(y >> 64); } u.l[j + n] += k; }
    q.l[j] = qh;
  }
  q.nm(); u.n = n; u.nm(); r = u >> s;
}
static inline N ndiv(const N &a, const N &b) { N q, r; dm(a, b, q, r); return q; }
static inline N nmod(const N &a, const N &b) { N q, r; dm(a, b, q, r); return r; }
static N hexN(const char *s) { N r; for (; *s; s++) { r = r << 4; u64 d = (u64)(*s <= '9' ? *s - '0' : *s - 'a' + 10); if (d) { if (!r.n) { r.n = 1; r.l[0] = 0; } r.l[0] |= d; } } return r; }

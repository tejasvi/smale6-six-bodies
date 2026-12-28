/* wide.h: whole numbers with sign of up to 1536 bits, as many operations as cells.c needs. The names are those of the GMP library, so that cells.c can also be
   compiled with <gmp.h> in place of this file; no line is taken from there. A number that grows too long ends the program with a sentence. */
#ifndef WIDE_H
#define WIDE_H
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define WIDE_LIMBS 24
typedef struct { int n, neg; uint64_t d[WIDE_LIMBS]; } wide;                 /* n limbs in use, the last one not zero; neg only when n > 0 */
typedef wide mpz_t[1];
typedef unsigned long mp_bitcnt_t;
typedef unsigned __int128 wide2;
static void wide_long(void) { fprintf(stderr, "wide.h: a number of more than %d bits\n", 64 * WIDE_LIMBS); exit(9); }
static inline void wide_trim(wide *z) { while (z->n > 0 && !z->d[z->n - 1]) z->n--; if (!z->n) z->neg = 0; }
static inline void mpz_init(wide *z) { z->n = z->neg = 0; }
static inline void mpz_clear(wide *z) { (void)z; }
static inline void mpz_inits(wide *z, ...) { va_list a; va_start(a, z); for (; z; z = va_arg(a, wide *)) mpz_init(z); va_end(a); }
#define mpz_clears(...) ((void)0)
static inline void mpz_set(wide *z, const wide *a) { if (z == a) return; z->n = a->n; z->neg = a->neg; for (int i = 0; i < a->n; i++) z->d[i] = a->d[i]; }
static inline void mpz_set_ui(wide *z, uint64_t v) { z->neg = 0; z->n = v != 0; z->d[0] = v; }
static inline void mpz_set_si(wide *z, long v) { mpz_set_ui(z, v < 0 ? -(uint64_t)v : (uint64_t)v); z->neg = v < 0; }
static inline int mpz_sgn(const wide *a) { return a->n ? (a->neg ? -1 : 1) : 0; }
static inline void mpz_neg(wide *z, const wide *a) { mpz_set(z, a); if (z->n) z->neg = !z->neg; }
static inline void mpz_abs(wide *z, const wide *a) { mpz_set(z, a); z->neg = 0; }
static inline uint64_t mpz_get_ui(const wide *a) { return a->n ? a->d[0] : 0; }
static inline int wide_cmp(const wide *a, const wide *b) {                   /* without the signs */
    if (a->n != b->n) return a->n < b->n ? -1 : 1;
    for (int i = a->n - 1; i >= 0; i--) if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
    return 0;
}
static inline int mpz_cmp(const wide *a, const wide *b) { if (a->neg != b->neg) return a->neg ? -1 : 1; int c = wide_cmp(a, b); return a->neg ? -c : c; }
static inline int mpz_cmp_ui(const wide *a, uint64_t v) { wide b[1]; mpz_set_ui(b, v); return mpz_cmp(a, b); }
static inline void wide_add(wide *z, const wide *a, const wide *b) {         /* |a| + |b| */
    if (a->n < b->n) { const wide *t = a; a = b; b = t; }
    uint64_t c = 0; int n = a->n, m = b->n, i = 0;
    for (; i < m; i++) { wide2 s = (wide2)a->d[i] + b->d[i] + c; z->d[i] = (uint64_t)s; c = (uint64_t)(s >> 64); }
    for (; i < n; i++) { wide2 s = (wide2)a->d[i] + c; z->d[i] = (uint64_t)s; c = (uint64_t)(s >> 64); }
    if (c) { if (n == WIDE_LIMBS) wide_long(); z->d[n++] = c; }
    z->n = n;
}
static inline void wide_sub(wide *z, const wide *a, const wide *b) {         /* |a| - |b|, |a| >= |b| */
    uint64_t c = 0; int n = a->n, m = b->n, i = 0;
    for (; i < m; i++) { wide2 s = (wide2)a->d[i] - b->d[i] - c; z->d[i] = (uint64_t)s; c = (uint64_t)(s >> 64) & 1; }
    for (; i < n; i++) { wide2 s = (wide2)a->d[i] - c; z->d[i] = (uint64_t)s; c = (uint64_t)(s >> 64) & 1; }
    z->n = n;
}
static inline void wide_sum(wide *z, const wide *a, const wide *b, int nb) { /* a + b, where b has the sign nb */
    int na = a->neg;
    if (na == nb) { wide_add(z, a, b); z->neg = na; }
    else if (wide_cmp(a, b) >= 0) { wide_sub(z, a, b); z->neg = na; }
    else { wide_sub(z, b, a); z->neg = nb; }
    wide_trim(z);
}
static inline void mpz_add(wide *z, const wide *a, const wide *b) { wide_sum(z, a, b, b->neg); }
static inline void mpz_sub(wide *z, const wide *a, const wide *b) { wide_sum(z, a, b, !b->neg); }
static inline void mpz_add_ui(wide *z, const wide *a, uint64_t v) { wide b[1]; mpz_set_ui(b, v); wide_sum(z, a, b, 0); }
static inline void mpz_sub_ui(wide *z, const wide *a, uint64_t v) { wide b[1]; mpz_set_ui(b, v); wide_sum(z, a, b, 1); }
static inline void mpz_mul(wide *z, const wide *a, const wide *b) {
    uint64_t t[2 * WIDE_LIMBS]; int n = a->n, m = b->n, neg = a->neg != b->neg;
    if (!n || !m) { z->n = z->neg = 0; return; }
    for (int i = 0; i < m; i++) t[i] = 0;
    for (int i = 0; i < n; i++) { uint64_t c = 0, x = a->d[i]; for (int j = 0; j < m; j++) { wide2 s = (wide2)x * b->d[j] + t[i + j] + c; t[i + j] = (uint64_t)s; c = (uint64_t)(s >> 64); } t[i + m] = c; }
    n += m; if (!t[n - 1]) n--;
    if (n > WIDE_LIMBS) wide_long();
    for (int i = 0; i < n; i++) z->d[i] = t[i];
    z->n = n; z->neg = neg;
}
static inline void mpz_mul_ui(wide *z, const wide *a, uint64_t v) { wide b[1]; mpz_set_ui(b, v); mpz_mul(z, a, b); }
static inline void mpz_mul_2exp(wide *z, const wide *a, unsigned long k) {
    int w = (int)(k >> 6), r = (int)(k & 63), n = a->n; if (!n) { z->n = z->neg = 0; return; }
    uint64_t top = r ? a->d[n - 1] >> (64 - r) : 0; if (n + w + (top != 0) > WIDE_LIMBS) wide_long();
    if (top) z->d[n + w] = top;
    for (int i = n - 1; i >= 0; i--) z->d[i + w] = r ? a->d[i] << r | (i ? a->d[i - 1] >> (64 - r) : 0) : a->d[i];
    for (int i = 0; i < w; i++) z->d[i] = 0;
    z->neg = a->neg; z->n = n + w + (top != 0);
}
static inline int wide_low(const wide *a, unsigned long k) {                 /* is one of the last k bits set? */
    int w = (int)(k >> 6), r = (int)(k & 63);
    for (int i = 0; i < w && i < a->n; i++) if (a->d[i]) return 1;
    return w < a->n && r && a->d[w] << (64 - r) != 0;
}
static inline void mpz_tdiv_q_2exp(wide *z, const wide *a, unsigned long k) {
    int w = (int)(k >> 6), r = (int)(k & 63), n = a->n - w; if (n <= 0) { z->n = z->neg = 0; return; }
    for (int i = 0; i < n; i++) z->d[i] = r ? a->d[i + w] >> r | (i + w + 1 < a->n ? a->d[i + w + 1] << (64 - r) : 0) : a->d[i + w];
    z->neg = a->neg; z->n = n; wide_trim(z);
}
static inline void mpz_fdiv_q_2exp(wide *z, const wide *a, unsigned long k) {
    int down = a->neg && wide_low(a, k); mpz_tdiv_q_2exp(z, a, k); if (down) mpz_sub_ui(z, z, 1);
}
static void wide_divide(wide *q, wide *r, const wide *a, const wide *b) {    /* |a| = q |b| + r; q and r are others than a and b */
    if (!b->n) { fprintf(stderr, "wide.h: division by zero\n"); exit(9); }
    q->neg = r->neg = 0;
    if (wide_cmp(a, b) < 0) { q->n = 0; mpz_abs(r, a); return; }
    if (b->n == 1) {
        uint64_t c = 0, v = b->d[0]; for (int i = a->n - 1; i >= 0; i--) { wide2 s = (wide2)c << 64 | a->d[i]; q->d[i] = (uint64_t)(s / v); c = (uint64_t)(s % v); }
        q->n = a->n; wide_trim(q); mpz_set_ui(r, c); return;
    }
    int m = b->n, n = a->n, sh = __builtin_clzll(b->d[m - 1]); uint64_t u[WIDE_LIMBS + 1], v[WIDE_LIMBS];
    for (int i = m - 1; i >= 0; i--) v[i] = sh ? b->d[i] << sh | (i ? b->d[i - 1] >> (64 - sh) : 0) : b->d[i];
    u[n] = sh ? a->d[n - 1] >> (64 - sh) : 0;
    for (int i = n - 1; i >= 0; i--) u[i] = sh ? a->d[i] << sh | (i ? a->d[i - 1] >> (64 - sh) : 0) : a->d[i];
    for (int j = n - m; j >= 0; j--) {
        wide2 t = (wide2)u[j + m] << 64 | u[j + m - 1], g, e; int big = u[j + m] >= v[m - 1];
        if (big) { g = ~(uint64_t)0; e = t - g * v[m - 1]; } else { g = t / v[m - 1]; e = t % v[m - 1]; }
        while (!(e >> 64) && g * v[m - 2] > (e << 64 | u[j + m - 2])) { g--; e += v[m - 1]; }
        uint64_t c = 0, k = 0;
        for (int i = 0; i < m; i++) { wide2 p = g * v[i] + c; c = (uint64_t)(p >> 64); wide2 s = (wide2)u[i + j] - (uint64_t)p - k; u[i + j] = (uint64_t)s; k = (uint64_t)(s >> 64) & 1; }
        wide2 s = (wide2)u[j + m] - c - k; u[j + m] = (uint64_t)s;
        if (s >> 64) { g--; c = 0; for (int i = 0; i < m; i++) { wide2 p = (wide2)u[i + j] + v[i] + c; u[i + j] = (uint64_t)p; c = (uint64_t)(p >> 64); } u[j + m] += c; }
        q->d[j] = (uint64_t)g;
    }
    q->n = n - m + 1; wide_trim(q);
    for (int i = 0; i < m; i++) r->d[i] = sh ? u[i] >> sh | u[i + 1] << (64 - sh) : u[i];
    r->n = m; wide_trim(r);
}
static inline void mpz_tdiv_q(wide *z, const wide *a, const wide *b) { wide q[1], r[1]; int neg = a->neg != b->neg; wide_divide(q, r, a, b); q->neg = q->n && neg; mpz_set(z, q); }
static inline void mpz_fdiv_q(wide *z, const wide *a, const wide *b) { wide q[1], r[1]; int neg = a->neg != b->neg; wide_divide(q, r, a, b); q->neg = q->n && neg; if (neg && r->n) mpz_sub_ui(q, q, 1); mpz_set(z, q); }
static inline void mpz_cdiv_q(wide *z, const wide *a, const wide *b) { wide q[1], r[1]; int neg = a->neg != b->neg; wide_divide(q, r, a, b); q->neg = q->n && neg; if (!neg && r->n) mpz_add_ui(q, q, 1); mpz_set(z, q); }
static inline uint64_t mpz_tdiv_q_ui(wide *z, const wide *a, uint64_t v) { wide b[1], q[1], r[1]; mpz_set_ui(b, v); wide_divide(q, r, a, b); q->neg = q->n && a->neg; mpz_set(z, q); return mpz_get_ui(r); }
static inline unsigned long mpz_sizeinbase(const wide *a, int base) { (void)base; return a->n ? 64UL * a->n - __builtin_clzll(a->d[a->n - 1]) : 1; }       /* base 2 */
static inline uint64_t wide_root2(wide2 v) {                                 /* the root of a number below 2^126, rounded down */
    uint64_t r = (uint64_t)sqrtl((long double)v); while ((wide2)r * r > v) r--; while ((wide2)(r + 1) * (r + 1) <= v) r++; return r;
}
static void mpz_sqrt(wide *z, const wide *a) {
    unsigned long b = mpz_sizeinbase(a, 2); if (b <= 126) { mpz_set_ui(z, wide_root2(((wide2)(a->n > 1 ? a->d[1] : 0) << 64) | mpz_get_ui(a))); return; }
    unsigned long k = (b - 125) / 2; wide x[1], y[1], r[1], t[1];            /* a first value above the root, then Newton's steps downwards */
    mpz_tdiv_q_2exp(t, a, 2 * k); mpz_set_ui(x, wide_root2((wide2)t->d[1] << 64 | t->d[0]) + 1); mpz_mul_2exp(x, x, k);
    for (;;) { wide_divide(y, r, a, x); mpz_add(y, y, x); mpz_tdiv_q_2exp(y, y, 1); if (wide_cmp(y, x) >= 0) break; mpz_set(x, y); }
    mpz_set(z, x);
}
static void mpz_sqrtrem(wide *z, wide *rem, const wide *a) { wide x[1], t[1]; mpz_sqrt(x, a); mpz_mul(t, x, x); mpz_sub(rem, a, t); mpz_set(z, x); }
static char *mpz_get_str(char *s, int base, const wide *a) {                 /* base 16 */
    (void)base; (void)s; char *t = malloc(16 * WIDE_LIMBS + 3), *p = t; if (!t) exit(9);
    if (!a->n) { strcpy(t, "0"); return t; }
    if (a->neg) *p++ = '-';
    p += sprintf(p, "%llx", (unsigned long long)a->d[a->n - 1]); for (int i = a->n - 2; i >= 0; i--) p += sprintf(p, "%016llx", (unsigned long long)a->d[i]);
    return t;
}
#endif

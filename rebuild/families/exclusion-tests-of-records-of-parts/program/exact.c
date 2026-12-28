/* Polynomials with whole numbers in three parameters (|z| <= 1), and Krawczyk's test for a tube around a solution of n equations.
   A model holds the complex coefficients up to degree DEG (84 of them for 6, 286 for 10) in units of 2^-60, L >= the sum of all |re| + |im|, and e, a bound for everything
   left out. All operations are the same, integer for integer, as those of the Lean check that reads the records: a product is rounded down to
   units of 2^-60, and what was cut off goes into e. Sums of products are kept in 192 bits; a guard on L shows that this is enough. Where L
   shows that 128 bits are enough, these are taken. A remainder above 2^125 is far beyond every number it is compared with; it stays at 2^125. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;
typedef int64_t i64;
typedef uint64_t u64;
#ifndef DEG
#define DEG 6
#endif
#define COUNT(d) (((d) + 1) * ((d) + 2) * ((d) + 3) / 6)      /* monomials of degree <= d in three variables */
enum { TOP = 2 * DEG, NK = COUNT(DEG), NA = COUNT(TOP), SC = 60, MARGIN = 2 * NK };
typedef struct { i128 c[2 * NK], L, e; } model;
typedef struct { u128 lo; u64 hi; } wide;                   /* 192 bits, two's complement */

static short place[NK][NK];                                 /* number of the product of two monomials; the first NK are kept */

static void places(void) {
    static short num[TOP + 1][TOP + 1][TOP + 1], mono[NK][3];
    int m = 0;
    for (int d = 0; d <= TOP; d++)
        for (int a = d; a >= 0; a--)
            for (int b = d - a; b >= 0; b--, m++) {
                num[a][b][d - a - b] = m;
                if (m < NK) { mono[m][0] = a; mono[m][1] = b; mono[m][2] = d - a - b; }
            }
    for (int i = 0; i < NK; i++)
        for (int j = 0; j < NK; j++) place[i][j] = num[mono[i][0] + mono[j][0]][mono[i][1] + mono[j][1]][mono[i][2] + mono[j][2]];
}

static inline void plus(wide *s, wide t) { s->lo += t.lo; s->hi += t.hi + (s->lo < t.lo); }

static inline void addmul(wide *s, i128 a, i128 b) {        /* s += a b */
    u64 al = (u64)a, bl = (u64)b, ah = (u64)(a >> 64), bh = (u64)(b >> 64);
    u128 p = (u128)al * bl, mid = (u128)(i128)(i64)ah * bl + (u128)(i128)(i64)bh * al;
    wide t = { p + (mid << 64), (u64)(mid >> 64) + ah * bh };
    t.hi += t.lo < p;
    plus(s, t);
}

static inline wide size(wide s) {                           /* |s| */
    if ((i64)s.hi >= 0) return s;
    wide t = { -s.lo, ~s.hi };
    t.hi += t.lo == 0;
    return t;
}

static inline i128 down(wide s) { return (i128)((u128)(i128)(i64)s.hi << (128 - SC) | s.lo >> SC); }          /* floor(s / 2^60) */

static inline i128 up(wide s) { wide t = { ((u128)1 << SC) - 1, 0 }; plus(&s, t); return down(s); }

static inline wide shifted(i128 a) { wide s = { (u128)a << SC, (u64)(a >> (128 - SC)) }; return s; }

static inline int less(wide a, wide b) { return a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo); }                /* both >= 0 */

static int bits(i128 a) { u64 h = (u64)(a >> 64), l = (u64)a; return h ? 128 - __builtin_clzll(h) : l ? 64 - __builtin_clzll(l) : 0; }

static int guard(i128 a, i128 b) {                          /* (a + 1)(b + 1) < 2^183 */
    int m = bits(a + 1) + bits(b + 1);
    if (m != 184) return m < 184;
    wide s = { 0, 0 };
    addmul(&s, a + 1, b + 1);
    return s.hi >> 55 == 0;
}

/* the sums of products for the coefficients of a b */
static void sums(wide s[2][NA], const model *a, const model *b) {
    memset(s, 0, 2 * sizeof *s);
    for (int i = 0; i < NK; i++) {
        i128 ar = a->c[i], ai = a->c[NK + i];
        if (!ar && !ai) continue;
        for (int j = 0; j < NK; j++) {
            i128 br = b->c[j], bi = b->c[NK + j];
            if (!br && !bi) continue;
            wide *re = s[0] + place[i][j], *im = s[1] + place[i][j];
            addmul(re, ar, br); addmul(re, -ai, bi); addmul(im, ar, bi); addmul(im, ai, br);
        }
    }
}

static void sums128(wide s[2][NA], const model *a, const model *b) {       /* the same, if every number has 64 bits and every sum 128 */
    i128 t[2][NA];
    i64 br[NK], bi[NK];
    memset(t, 0, sizeof t);
    for (int j = 0; j < NK; j++) { br[j] = (i64)b->c[j]; bi[j] = (i64)b->c[NK + j]; }
    for (int i = 0; i < NK; i++) {
        i64 ar = (i64)a->c[i], ai = (i64)a->c[NK + i];
        if (!ar && !ai) continue;
        for (int j = 0; j < NK; j++) {
            t[0][place[i][j]] += (i128)ar * br[j] - (i128)ai * bi[j];
            t[1][place[i][j]] += (i128)ar * bi[j] + (i128)ai * br[j];
        }
    }
    for (int p = 0; p < 2; p++) for (int k = 0; k < NA; k++) s[p][k] = (wide){ (u128)t[p][k], (u64)(t[p][k] >> 127) };
}

static inline i128 capped(i128 e) { i128 top = (i128)1 << 125; return e < 0 || e > top ? top : e; }

static int mul(model *r, const model *a, const model *b) {
    wide s[2][NA], kept = { 0, 0 }, cut = { 0, 0 };
    int la = bits(a->L), lb = bits(b->L);
    (la < 64 && lb < 64 && la + lb < 127 ? sums128 : sums)(s, a, b);
    int ok = guard(a->L, b->L);
    int large = bits(a->e) + bits(b->L + b->e) > 183 || bits(b->e) + bits(a->L) > 183;
    if (!large) { addmul(&cut, a->e, b->L + b->e); addmul(&cut, b->e, a->L); }
    for (int p = 0; p < 2; p++) {
        for (int k = 0; k < NK; k++) { plus(&kept, size(s[p][k])); r->c[p * NK + k] = down(s[p][k]); }
        for (int k = NK; k < NA; k++) plus(&cut, size(s[p][k]));
    }
    r->L = up(kept) + MARGIN;
    r->e = large ? (i128)1 << 125 : capped(up(cut) + MARGIN);
    return ok;
}

static void add(model *r, const model *a, const model *b, int sign) {
    for (int k = 0; k < 2 * NK; k++) r->c[k] = a->c[k] + sign * b->c[k];
    r->L = a->L + b->L;
    r->e = capped(a->e + b->e);
}

static i128 bound(const model *a) {                         /* a bound for the value of a on the whole box */
    i128 s = a->e;
    for (int k = 0; k < 2 * NK; k++) s += a->c[k] < 0 ? -a->c[k] : a->c[k];
    return s;
}

/* 1 / a, from an approximate inverse r without remainder: |1 - a r| < 1 on the box bounds what is missing */
static int inverse(model *v, const model *a, const model *r) {
    model p;
    int ok = mul(&p, a, r);
    for (int k = 0; k < 2 * NK; k++) p.c[k] = -p.c[k];
    p.c[0] += (i128)1 << SC;
    i128 rest = bound(&p), den = ((i128)1 << SC) - rest;
    *v = *r;
    if (den <= 0) return 0;
    v->e = (r->L * rest + den - 1) / den;
    return ok;
}

/* values of the nodes from .. m - 1 of a program: three numbers a node, operands counted backwards from it.
   0 unknown | 1 parameter | 2 constant | 3 add | 4 subtract | 5 minus | 6 multiply | 7 times the whole number p[2] > 0 | 8 inverse, seed p[2] */
int run(int from, int m, const int *p, const i128 *cst, const model *unknown, const model *par, const model *seeds, model *v) {
    int ok = 1;
    p += 3 * from;
    for (int i = from; i < m; i++, p += 3) {
        const model *x = v + i - p[1], *y = v + i - p[2];
        switch (p[0]) {
        case 0: v[i] = unknown[p[1]]; break;
        case 1: v[i] = par[p[1]]; break;
        case 2: memset(v + i, 0, sizeof *v); v[i].c[0] = cst[2 * p[1]]; v[i].c[NK] = cst[2 * p[1] + 1]; v[i].L = bound(v + i); break;
        case 3: add(v + i, x, y, 1); break;
        case 4: add(v + i, x, y, -1); break;
        case 5: for (int k = 0; k < 2 * NK; k++) v[i].c[k] = -x->c[k]; v[i].L = x->L; v[i].e = x->e; break;
        case 7: for (int k = 0; k < 2 * NK; k++) v[i].c[k] = p[2] * x->c[k]; v[i].L = p[2] * x->L; v[i].e = x->e >> 120 ? (i128)1 << 125 : capped(p[2] * x->e); break;
        case 8: ok &= inverse(v + i, x, seeds + p[2]); break;
        default: ok &= mul(v + i, x, y);
        }
    }
    return ok;
}

/* n equations: program fp with m nodes and outputs fo; program jp with mj nodes and outputs jo (n x n) for the derivatives. Finds radii of a tube
   around the centres cen that passes the test with the approximate inverse Y: starts with 2^20 and widens at most `most` times. Returns 1 or 0. */
int radii(int n, int m, const int *fp, const int *fo, int mj, const int *jp, const int *jo, const i128 *cst, const model *cen, const model *Y,
          const model *par, int most, i128 *rad)
{
    static int ready;
    if (!ready) { places(); ready = 1; }
    model *v = malloc((size_t)(m > mj ? m : mj) * sizeof *v), *wideset = malloc((size_t)n * sizeof *v), acc, t;
    i128 rho[8], B[8][8];
    int good = run(0, m, fp, cst, cen, par, 0, v), pass = 0;
    for (int i = 0; i < n; i++) {
        memset(&acc, 0, sizeof acc);
        for (int j = 0; j < n; j++) { good &= mul(&t, Y + i * n + j, v + fo[j]); add(&acc, &acc, &t, 1); }
        rho[i] = bound(&acc);
        rad[i] = (i128)1 << 20;
    }
    for (int round = 0; round < most && !pass; round++) {
        for (int i = 0; i < n; i++) { wideset[i] = cen[i]; wideset[i].e += rad[i]; }
        pass = run(0, mj, jp, cst, wideset, par, 0, v) & good;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                memset(&acc, 0, sizeof acc);
                if (i == j) { acc.c[0] = (i128)1 << SC; acc.L = acc.c[0]; }
                for (int k = 0; k < n; k++) { pass &= mul(&t, Y + i * n + k, v + jo[k * n + j]); add(&acc, &acc, &t, -1); }
                B[i][j] = bound(&acc);
            }
        i128 next[8];
        for (int i = 0; i < n; i++) {
            wide s = { 0, 0 }, all = shifted(rho[i]);
            for (int j = 0; j < n; j++) addmul(&s, B[i][j], rad[j]);
            next[i] = (rho[i] + down(s)) * 27 / 20 + 1;
            plus(&all, s);
            pass &= less(all, shifted(rad[i]));
        }
        if (pass) break;
        for (int i = 0; i < n; i++) { rad[i] = next[i]; if (next[i] > (i128)64 << SC) round = most; }
    }
    free(v);
    free(wideset);
    return pass;
}

/* r = a b (how = 0), a times the conjugate of b (1), or minus that (2) */
int product(const model *a, const model *b, int how, model *r) {
    model t = *b;
    if (how) for (int k = 0; k < NK; k++) { i128 *c = t.c + (how == 1 ? NK : 0) + k; *c = -*c; }
    return mul(r, a, &t);
}

static void bare(model *a) { a->e = 0; a->L = bound(a); }

/* r = a - w b, w a complex number in units of 2^-60 */
int remains(const model *a, const i128 *w, const model *b, model *r) {
    model c, t;
    memset(&c, 0, sizeof c);
    c.c[0] = w[0]; c.c[NK] = w[1];
    bare(&c);
    int ok = mul(&t, &c, b);
    add(r, a, &t, -1);
    return ok;
}

/* constant term, the sums of the sizes of all others (real, imaginary), and e */
void sizes(const model *a, i128 *out) {
    out[0] = a->c[0]; out[1] = a->c[NK]; out[2] = out[3] = 0; out[4] = a->e;
    for (int p = 0; p < 2; p++) for (int k = 1; k < NK; k++) { i128 c = a->c[p * NK + k]; out[2 + p] += c < 0 ? -c : c; }
}

/* an approximate inverse of a: Newton steps r -> r (2 - a r) from the constant start; r has no remainder */
void seed(const model *a, const i128 *start, int steps, model *r) {
    model b = *a, p;
    bare(&b);
    memset(r, 0, sizeof *r);
    r->c[0] = start[0]; r->c[NK] = start[1];
    bare(r);
    for (int i = 0; i < steps; i++) {
        mul(&p, &b, r);
        for (int k = 0; k < 2 * NK; k++) p.c[k] = -p.c[k];
        p.c[0] += (i128)2 << SC;
        bare(&p);
        model q;
        mul(&q, r, &p);
        *r = q;
        bare(r);
    }
}

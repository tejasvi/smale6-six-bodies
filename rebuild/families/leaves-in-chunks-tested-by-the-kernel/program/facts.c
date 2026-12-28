/* facts.c: enclosures of the registers of a program over a box of six real variables.   facts PROGRAMS < INPUT > OUTPUT

   A value is a second order model in the six symbols e0 .. e5, each between -1 and 1: real and imaginary part each have a middle, coefficients of e_i and of e_i e_j, and an error.
   All of them are whole numbers in units of 2^-64; a product is rounded down, errors are rounded up.  This is, step by step, the arithmetic of the Lean definition that the kernel
   evaluates (kvaluesC over the kit kopsT6), so the enclosures come out as the very same whole numbers.  Nothing here is a floating point number.

   PROGRAMS (data/programs.txt): "program NUMBER STEPS", then one step a line: v k (input k) | c a b (the number a + b i) | d a b e (the same over 2^e) | + a b | - a b | * a b | n a (minus)
   | k a u w (register a times u + w i) | p a m (power) | j a (conjugate) | i a (inverse) | s a (square root) | r a (cube root, principal).
   INPUT, one line a leaf:    program; e; eight labels; six middles; six half widths; the number of registers asked for and their numbers.
   OUTPUT, one line a leaf:   for every register four whole numbers: lower and upper end of the real part, lower and upper end of the imaginary part, each widened by one unit. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 whole; typedef unsigned __int128 natural;
enum { SYMBOLS = 6, STEPS = 2048, PROGRAMS = 16 };
static int line_number;
static void stop(const char *why) { fprintf(stderr, "facts: %s (line %d)\n", why, line_number); exit(4); }
static natural size(whole a) { return a < 0 ? -(natural)a : (natural)a; }

/* ---- products and quotients of long numbers: eight parts of 64 bits, lowest first ---- */
typedef struct { uint64_t p[8]; } big;
static big from(natural a) { big z = { { (uint64_t)a, (uint64_t)(a >> 64) } }; return z; }
static big plus(big a, big b) { natural c = 0; for (int i = 0; i < 8; i++) { c += (natural)a.p[i] + b.p[i]; a.p[i] = (uint64_t)c; c >>= 64; } if (c) stop("a number is too long"); return a; }
static int less(const big *a, const big *b) { for (int i = 7; i >= 0; i--) if (a->p[i] != b->p[i]) return a->p[i] < b->p[i]; return 0; }
static big minus(big a, big b) { natural c = 0; for (int i = 0; i < 8; i++) { natural d = (natural)a.p[i] - b.p[i] - c; a.p[i] = (uint64_t)d; c = d >> 64 ? 1 : 0; } return a; }
static big times(natural a, natural b) {
    uint64_t x[2] = { (uint64_t)a, (uint64_t)(a >> 64) }, y[2] = { (uint64_t)b, (uint64_t)(b >> 64) }; big z = { { 0 } };
    for (int i = 0; i < 2; i++) { natural c = 0; for (int j = 0; j < 2; j++) { c += (natural)x[i] * y[j] + z.p[i + j]; z.p[i + j] = (uint64_t)c; c >>= 64; } z.p[i + 2] = (uint64_t)c; }
    return z;
}
static big shifted(big a, int k) { big z = { { 0 } }; for (int i = 7; i >= k; i--) z.p[i] = a.p[i - k]; return z; }     /* times 2^(64 k) */
static int bits(const big *a) { for (int i = 7; i >= 0; i--) if (a->p[i]) return 64 * i + 64 - __builtin_clzll(a->p[i]); return 0; }
static natural small(const big *a) { for (int i = 2; i < 8; i++) if (a->p[i]) stop("a quotient is too long"); return (natural)a->p[1] << 64 | a->p[0]; }
static big quotient(big a, big b, int up) {                                 /* a / b, rounded down or up */
    big q = { { 0 } }; int n = bits(&a), m = bits(&b); if (!m) stop("division by zero");
    for (int s = n - m; s >= 0; s--) {
        big d = { { 0 } }; int w = s / 64, r = s % 64; for (int i = 7; i >= w; i--) d.p[i] = b.p[i - w] << r | (r && i > w ? b.p[i - w - 1] >> (64 - r) : 0);
        if (!less(&a, &d)) { a = minus(a, d); q.p[w] |= (uint64_t)1 << r; }
    }
    if (up && bits(&a)) q = plus(q, from(1));
    return q;
}
static natural root2(big n) {                                               /* the largest x with x x <= n */
    natural x = 0; for (int k = (bits(&n) + 1) / 2; k >= 0; k--) { natural y = x | (natural)1 << k; big z = times(y, y); if (!less(&n, &z)) x = y; } return x;
}
static natural root3(big n) {                                               /* the largest x with x x x <= n; x stays below 2^90 */
    natural x = 0; for (int k = (bits(&n) + 2) / 3; k >= 0; k--) {
        natural y = x | (natural)1 << k; big s = times(y, y), lo = times((natural)s.p[1] << 64 | s.p[0], y), hi = times((natural)s.p[3] << 64 | s.p[2], y), z = plus(lo, shifted(hi, 2)); if (!less(&n, &z)) x = y;
    }
    return x;
}
static whole down(whole a, whole b) {                                       /* a b / 2^64, rounded down */
    int64_t h = (int64_t)(a >> 64), k = (int64_t)(b >> 64); uint64_t l = (uint64_t)a, m = (uint64_t)b; whole c = (whole)h * k, limit = (whole)1 << 62;
    if (c >= limit || c <= -limit) stop("a product is too long");
    return c * ((whole)1 << 64) + (whole)h * m + (whole)k * l + (whole)((natural)l * m >> 64);
}
static whole down2(whole a, whole b, whole c, whole d) {                    /* (a b + c d) / 2^64, rounded down once */
    return down(a, b) + down(c, d) + (whole)(((natural)((uint64_t)a * (uint64_t)b) + (uint64_t)c * (uint64_t)d) >> 64);
}
static whole over(whole a, int b) { whole q = a / b; return q * b > a ? q - 1 : q; }

/* ---- second order models ---- */
typedef struct { whole c0, c1[SYMBOLS], c2[SYMBOLS][SYMBOLS]; int n, rows, len[SYMBOLS]; natural r; } model;            /* n coefficients of first order, rows of second order: row i belongs to e_i e_i, e_i e_(i+1), .. */
typedef struct { model re, im; } value;
static model number(whole c) { model z; memset(&z, 0, sizeof z); z.c0 = c; return z; }
static natural sum1(const model *a) { natural s = 0; for (int i = 0; i < a->n; i++) s += size(a->c1[i]); return s; }
static natural sum2(const model *a) { natural s = 0; for (int i = 0; i < a->rows; i++) for (int j = 0; j < a->len[i]; j++) s += size(a->c2[i][j]); return s; }
static void join(model *a, const model *b, int sign) {                      /* second order parts: a + sign b */
    for (int i = 0; i < b->rows; i++) { if (i >= a->rows) { a->len[i] = 0; a->rows = i + 1; } for (int j = 0; j < b->len[i]; j++) { if (j >= a->len[i]) { a->c2[i][j] = 0; a->len[i] = j + 1; } a->c2[i][j] += sign * b->c2[i][j]; } }
}
static model sum(const model *a, const model *b, int sign) {
    model z = *a; z.c0 += sign * b->c0; for (int i = 0; i < b->n; i++) { if (i >= z.n) { z.c1[i] = 0; z.n = i + 1; } z.c1[i] += sign * b->c1[i]; } join(&z, b, sign); z.r += b->r; return z;
}
static model negative(const model *a) { model z = number(0); z = sum(&z, a, -1); return z; }
static void squares(model *z, const whole *x, int n, const whole *y, int m, int sign) {                                    /* second order part of the product of two first order parts: z + sign x y */
    for (int i = 0; i < n && i < m; i++) {
        int k = n > m ? n : m; if (i >= z->rows) { z->len[i] = 0; z->rows = i + 1; }
        for (int j = i; j < k; j++) {
            whole v = j == i ? down(x[i], y[i]) : down2(x[i], j < m ? y[j] : 0, y[i], j < n ? x[j] : 0);
            if (j - i >= z->len[i]) { z->c2[i][j - i] = 0; z->len[i] = j - i + 1; }
            z->c2[i][j - i] += sign * v;
        }
    }
}
static int length(const model *a) { int s = 0; for (int i = 0; i < a->rows; i++) s += a->len[i]; return s; }
static model product(const model *a, const model *b) {
    natural la = sum1(a), qa = sum2(a), lb = sum1(b), qb = sum2(b), pa = size(a->c0) + la + qa, pb = size(b->c0) + lb + qb; model z = number(down(a->c0, b->c0)), s = number(0);
    z.n = a->n > b->n ? a->n : b->n; for (int i = 0; i < z.n; i++) z.c1[i] = down2(a->c0, i < b->n ? b->c1[i] : 0, b->c0, i < a->n ? a->c1[i] : 0);
    z.rows = a->rows > b->rows ? a->rows : b->rows;
    for (int i = 0; i < z.rows; i++) {
        int n = i < a->rows ? a->len[i] : 0, m = i < b->rows ? b->len[i] : 0; z.len[i] = n > m ? n : m;
        for (int j = 0; j < z.len[i]; j++) z.c2[i][j] = down2(a->c0, j < m ? b->c2[i][j] : 0, b->c0, j < n ? a->c2[i][j] : 0);
    }
    int terms = z.n + length(&z); squares(&s, a->c1, a->n, b->c1, b->n, 1); terms += length(&s); join(&z, &s, 1);
    big q = plus(plus(times(la, qb), times(qa, lb + qb)), plus(plus(times(pa, b->r), times(pb, a->r)), times(a->r, b->r))); int rest = q.p[0] != 0;
    big h = { { 0 } }; for (int i = 0; i < 7; i++) h.p[i] = q.p[i + 1];
    z.r = small(&h) + rest + terms + 1; return z;
}
static void range(const model *a, whole *lo, whole *hi) {
    natural s = sum1(a) + a->r; whole d = 0, u = 0;
    for (int i = 0; i < a->rows; i++) for (int j = 0; j < a->len[i]; j++) if (j) s += size(a->c2[i][j]); else if (a->c2[i][0] < 0) d -= a->c2[i][0]; else u += a->c2[i][0];
    *lo = a->c0 - (whole)s - d; *hi = a->c0 + (whole)s + u;
}
static natural largest(const model *a) { whole l, h; range(a, &l, &h); return size(l) > size(h) ? size(l) : size(h); }
static int empty(const model *a) { return a->c0 == 0 && a->n == 0 && a->rows == 0 && a->r == 0; }
static const natural ONE = (natural)1 << 64;

/* ---- complex models ---- */
static value sum_c(const value *a, const value *b, int sign) { value z; z.re = sum(&a->re, &b->re, sign); z.im = sum(&a->im, &b->im, sign); return z; }
static value product_c(const value *a, const value *b) {
    value z; model u, v; int p = empty(&a->im), q = empty(&b->im); z.re = product(&a->re, &b->re); z.im = number(0);
    if (p && q) return z;
    if (p) { z.im = product(&a->re, &b->im); return z; }
    if (q) { z.im = product(&a->im, &b->re); return z; }
    u = product(&a->im, &b->im); z.re = sum(&z.re, &u, -1); u = product(&a->re, &b->im); v = product(&a->im, &b->re); z.im = sum(&u, &v, 1); return z;
}
static value square_c(const value *a) {
    value z; z.re = product(&a->re, &a->re); z.im = number(0); if (empty(&a->im)) return z;
    model u = product(&a->im, &a->im), p = product(&a->re, &a->im); z.re = sum(&z.re, &u, -1); z.im = sum(&p, &p, 1); return z;
}
static natural bound(const value *a) { natural x = largest(&a->re), y = largest(&a->im); return root2(plus(times(x, x), times(y, y))) + 1; }
typedef struct { whole r, i; } point;
static point mul(point a, point b) { point z = { down(a.r, b.r) - down(a.i, b.i), down(a.r, b.i) + down(a.i, b.r) }; return z; }
static point inverse(point a) { big one2 = shifted(from(1), 2); big n = from((natural)(down(a.r, a.r) + down(a.i, a.i))); n = quotient(one2, n, 0); whole k = (whole)small(&n); point z = { down(a.r, k), -down(a.i, k) }; return z; }
static point opposite(point a) { point z = { -a.r, -a.i }; return z; }
static void scaled(model *z, const model *a, whole k, int sign) {           /* z + sign k a, first and second order parts only */
    for (int i = 0; i < a->n; i++) { if (i >= z->n) { z->c1[i] = 0; z->n = i + 1; } z->c1[i] += sign * down(k, a->c1[i]); }
    for (int i = 0; i < a->rows; i++) { if (i >= z->rows) { z->len[i] = 0; z->rows = i + 1; } for (int j = 0; j < a->len[i]; j++) { if (j >= z->len[i]) { z->c2[i][j] = 0; z->len[i] = j + 1; } z->c2[i][j] += sign * down(k, a->c2[i][j]); } }
}
static value taylor(const value *a, point c, point k1, point k2) {          /* c + k1 d + k2 d d, where d is a without its middle */
    value z; model hr = number(0), hi = number(0), s = number(0); z.re = number(c.r); z.im = number(c.i);
    scaled(&z.re, &a->re, k1.r, 1); scaled(&z.re, &a->im, k1.i, -1); scaled(&z.im, &a->im, k1.r, 1); scaled(&z.im, &a->re, k1.i, 1);
    squares(&hr, a->re.c1, a->re.n, a->re.c1, a->re.n, 1); squares(&s, a->im.c1, a->im.n, a->im.c1, a->im.n, 1); join(&hr, &s, -1);
    s = number(0); squares(&hi, a->re.c1, a->re.n, a->im.c1, a->im.n, 1); squares(&s, a->im.c1, a->im.n, a->re.c1, a->re.n, 1); join(&hi, &s, 1);
    scaled(&z.re, &hr, k2.r, 1); scaled(&z.re, &hi, k2.i, -1); scaled(&z.im, &hi, k2.r, 1); scaled(&z.im, &hr, k2.i, 1); return z;
}
static natural error(big top, big bottom) { big q = quotient(top, bottom, 1); return small(&q); }
static value inverse_c(const value *a) {
    value z, one, d; one.re = number((whole)ONE); one.im = number(0); z.im = number(0);
    if (empty(&a->im)) {
        big q = quotient(shifted(from(1), 2), from(size(a->re.c0)), 0); whole g = (whole)small(&q); if (a->re.c0 < 0) g = -g;
        whole g2 = down(g, g); model s = number(0); z.re = number(g); scaled(&z.re, &a->re, -g2, 1); squares(&s, a->re.c1, a->re.n, a->re.c1, a->re.n, 1); scaled(&z.re, &s, down(g2, g), 1);
        model p = product(&a->re, &z.re); p = sum(&one.re, &p, -1); natural e = largest(&p), m = largest(&z.re); if (e >= ONE) stop("no inverse"); z.re.r = error(times(m, e), from(ONE - e)); return z;
    }
    point c = { a->re.c0, a->im.c0 }, g = inverse(c), g2 = mul(g, g), g3 = mul(g2, g); z = taylor(a, g, opposite(g2), g3);
    d = product_c(a, &z); d = sum_c(&one, &d, -1); natural e = bound(&d), m = bound(&z); if (e >= ONE) stop("no inverse"); z.re.r = z.im.r = error(times(m, e), from(ONE - e)); return z;
}
static value root2_c(const value *a) {                                      /* the square root with positive real part */
    point w = { a->re.c0, a->im.c0 }, s; natural ai = size(w.i), md = root2(plus(times(size(w.r), size(w.r)), times(ai, ai))); whole t = (whole)md + w.r; if (t < 0) t = 0;
    natural sr = root2(shifted(from((natural)t / 2), 1)); big q = quotient(shifted(from(ai), 1), from(2 * sr), 0); s.r = (whole)sr; s.i = (whole)small(&q); if (w.i < 0) s.i = -s.i;
    point s2 = { 2 * s.r, 2 * s.i }, k = inverse(s2), k3 = mul(mul(k, k), k); value z = taylor(a, s, k, opposite(k3)), e = square_c(&z); e = sum_c(a, &e, -1);
    whole lo, hi; range(&z.re, &lo, &hi); if (lo <= 0) stop("no square root"); z.re.r = z.im.r = error(shifted(from(bound(&e)), 1), from((natural)lo)); return z;
}
static value root3_c(const value *a) {                                      /* the principal cube root, for a positive real part */
    point w = { a->re.c0, a->im.c0 }, s = { 0, 0 }; natural md = root2(plus(times(size(w.r), size(w.r)), times(size(w.i), size(w.i)))); s.r = (whole)root3(shifted(from(md), 2));
    for (int n = 0; n < 8; n++) { point q = mul(w, inverse(mul(s, s))); s.r = over(2 * s.r + q.r, 3); s.i = over(2 * s.i + q.i, 3); }
    point s2 = mul(s, s), t = { 3 * s2.r, 3 * s2.i }, k1 = inverse(t), k2 = mul(mul(k1, k1), inverse(s)); value z = taylor(a, s, k1, opposite(k2)), e = square_c(&z); e = product_c(&z, &e); e = sum_c(a, &e, -1);
    whole lo, hi, jl, jh; range(&z.re, &lo, &hi); range(&z.im, &jl, &jh); natural y = largest(&z.im); if (lo <= 0 || y >= (natural)lo) stop("no cube root");
    z.re.r = z.im.r = error(shifted(from(bound(&e)), 2), minus(times((natural)lo, (natural)lo), times(y, y))); return z;
}

/* ---- programs ---- */
typedef struct { char op; long a, b, c; } step;
static step program[PROGRAMS][STEPS]; static int steps[PROGRAMS]; static value reg[STEPS];
static value constant(long a, long b, int e) {                              /* a + b i over 2^e, for e up to 64 */
    value z; whole u = (whole)1 << (64 - e); z.re = number(a * u); z.im = number(b * u); return z;
}
static value symbol(int k, whole c, whole h) { value z; z.re = number(c); z.im = number(0); z.re.n = k + 1; z.re.c1[k] = h; return z; }
static value cube_unit(int k) {                                             /* the third root of unity to the power k, one unit of error on both parts */
    if (k % 3 == 0) return constant(1, 0, 0);
    natural q = root2(times((natural)3 << 62, (natural)1 << 64)); value z; z.re = number(-((whole)1 << 63)); z.im = number(k % 3 == 1 ? (whole)q : -(whole)q); z.re.r = z.im.r = 1; return z;
}
static void run(int p, const value *in, int upto) {
    for (int i = 0; i <= upto; i++) {
        const step *s = &program[p][i]; const value *x = &reg[s->a < i ? s->a : 0], *y = &reg[s->b < i && s->b >= 0 ? s->b : 0]; value z, u;
        switch (s->op) {
        case 'v': z = in[s->a]; break;
        case 'c': z = constant(s->a, s->b, 0); break;
        case 'd': z = constant(s->a, s->b, (int)s->c); break;
        case '+': z = sum_c(x, y, 1); break;
        case '-': z = sum_c(x, y, -1); break;
        case '*': z = product_c(x, y); break;
        case 'n': z.re = negative(&x->re); z.im = negative(&x->im); break;
        case 'j': z = *x; z.im = negative(&x->im); break;
        case 'k': u = constant(s->b, s->c, 0); z = product_c(&u, x); break;
        case 'p': z = *x; for (long m = 1; m < s->b || m == 1; m++) z = product_c(&z, x); break;
        case 'i': z = inverse_c(x); break;
        case 's': z = root2_c(x); break;
        default: z = root3_c(x);
        }
        reg[i] = z;
    }
}
static void put(whole v) { char b[48]; int n = 48; natural a = size(v); b[--n] = 0; do b[--n] = (char)('0' + (int)(a % 10)); while (a /= 10); if (v < 0) b[--n] = '-'; fputs(b + n, stdout); }
static int get(whole *v) {                                                  /* a whole number of up to 36 digits */
    char b[40]; int i = 0; if (scanf("%39s", b) != 1) return 0;
    int minus = b[0] == '-'; whole a = 0; if (minus) i = 1;
    if (!b[i] || strlen(b) > 37) return 0;
    for (; b[i]; i++) { if (b[i] < '0' || b[i] > '9') return 0; a = 10 * a + (b[i] - '0'); }
    *v = minus ? -a : a; return 1;
}
int main(int argc, char **argv) {
    FILE *f = argc > 1 ? fopen(argv[1], "r") : NULL; int p, n, l[8], e; whole c[SYMBOLS], h[SYMBOLS]; value in[16];
    if (!f) { fputs("facts: the programs were not read\n", stderr); return 2; }
    while (fscanf(f, " program %d %d", &p, &n) == 2) {
        if (p < 0 || p >= PROGRAMS || n > STEPS) return 2;
        steps[p] = n; for (int i = 0; i < n; i++) { step *s = &program[p][i]; char line[128]; s->a = s->b = s->c = 0; if (fscanf(f, " %127[^\n]", line) != 1 || sscanf(line, "%c %ld %ld %ld", &s->op, &s->a, &s->b, &s->c) < 2) return 2; }
    }
    fclose(f);
    while (scanf("%d %d", &p, &e) == 2) {
        int asked[64], last = 0; line_number++;
        for (int i = 0; i < 8; i++) if (scanf("%d", &l[i]) != 1) return 3;
        for (int i = 0; i < SYMBOLS; i++) if (!get(&c[i])) return 3;
        for (int i = 0; i < SYMBOLS; i++) if (!get(&h[i])) return 3;
        if (scanf("%d", &n) != 1 || n > 64 || p < 0 || p >= PROGRAMS || !steps[p]) return 3;
        for (int i = 0; i < n; i++) { if (scanf("%d", &asked[i]) != 1 || asked[i] < 0 || asked[i] >= steps[p]) return 3; if (asked[i] > last) last = asked[i]; }
        for (int i = 0; i < SYMBOLS; i++) in[i < 2 ? i : i + 1] = symbol(i, c[i], h[i]);
        in[2] = constant(e == 0 ? 1 : e == 2 ? -1 : 0, e == 1 ? 1 : e == 3 ? -1 : 0, 0);
        in[7] = constant(l[0] ? 1 : -1, 0, 0); in[8] = constant(l[1] ? 1 : -1, 0, 0); in[9] = constant(l[2] ? 1 : -1, 0, 0); in[10] = cube_unit(l[3]); in[11] = constant(l[4] ? 1 : -1, 0, 0);
        in[12] = l[4] ? constant(1, 0, 0) : constant(0, 1, 0); in[13] = constant(l[5] ? 1 : -1, 0, 0); in[14] = constant(l[6] ? 1 : -1, 0, 0); in[15] = cube_unit(l[7]);
        run(p, in, last);
        for (int i = 0; i < n; i++) { whole a, b, u, v; range(&reg[asked[i]].re, &a, &b); range(&reg[asked[i]].im, &u, &v); if (i) putchar(' '); put(a - 1); putchar(' '); put(b + 1); putchar(' '); put(u - 1); putchar(' '); put(v + 1); }
        putchar('\n');
    }
    return feof(stdin) ? 0 : 3;
}

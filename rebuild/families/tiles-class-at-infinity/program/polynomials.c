/* polynomials.c: straight-line programs of sums, differences and products over polynomials in three variables, in whole numbers.  A coefficient is a complex number times 2^60, its two parts whole
   numbers; a polynomial has the coefficients of total degree at most DEG (compile with -DDEG=8, 6, 4 .., at most 10; 165 for 8).  A product has those up to 2 DEG (969): the ones up to DEG are divided by 2^60, rounded down and kept, and
   the sums of the absolute values of all kept and of all dropped ones are given back with it.  This is what cm_mul() of lib/ptm_ref_v1.py does with one long packed integer for each polynomial; here the
   coefficients stand one by one, which is some thirty times faster.  Every function returns 1, and the caller goes the slow way, when a number is too long for the types used here.
   evaluate   all steps of a program            rows   the rows of  Y F  and of  Y J - 1            unpack, pack   from and to the packed integers */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
typedef unsigned __int128 U;
#ifndef DEG
#define DEG 8
#endif
enum { DIM = 2 * DEG + 1, NK = (DEG + 1) * (DEG + 2) * (DEG + 3) / 6, NF = DIM * (DIM + 1) * (DIM + 2) / 6, ROWS = (DEG + 1) * (DEG + 2) / 2, LOW = 57, BYTES = 23, PLACES = DEG * DIM * DIM + 1 };
typedef struct { I c[2][NK]; } Poly;                                       /* real parts, imaginary parts */
static const I LIMIT = (I)1 << 95;                                         /* so that LIMIT times an int still fits */

/* the coefficients in rows of equal second and third exponent */
static int e1[NK], e2[NK], e3[NK], first[ROWS], len[ROWS], r2[ROWS], r3[ROWS], full[DIM][DIM], place[NK], whole[NK], ready;
static unsigned char kept[NF], used[PLACES];
static void tables(void)
{
    int n = 0, r = 0, f = 0;
    if (ready) return;
    for (int c = 0; c < DIM; c++) for (int b = 0; b + c < DIM; b++) { full[b][c] = f; f += DIM - b - c; }
    for (int c = 0; c <= DEG; c++)
        for (int b = 0; b + c <= DEG; b++, r++) {
            first[r] = n; len[r] = DEG + 1 - b - c; r2[r] = b; r3[r] = c;
            for (int a = 0; a + b + c <= DEG; a++, n++) { e1[n] = a; e2[n] = b; e3[n] = c; place[n] = a + DIM * (b + DIM * c); used[place[n]] = 1; whole[n] = full[b][c] + a; kept[whole[n]] = 1; }
        }
    ready = 1;
}

/* a packed integer: 2313 places (for degree 8) of 184 bits, in each a coefficient + 2^183; size: sum of the absolute values */
int unpack(int cnt, const unsigned char *s, Poly *p, uint64_t *size)
{
    static const unsigned char none[BYTES] = {[BYTES - 1] = 0x80};
    tables();
    for (int q = 0; q < cnt; q++) {
        U sum = 0;
        for (int k = 0; k < 2; k++, s += BYTES * PLACES) {
            for (int j = 0; j < PLACES; j++) if (!used[j] && memcmp(s + BYTES * j, none, BYTES)) return 1;
            for (int n = 0; n < NK; n++) {
                U lo;
                uint64_t hi = 0;
                memcpy(&lo, s + BYTES * place[n], 16); memcpy(&hi, s + BYTES * place[n] + 16, 7);
                const I c = (I)lo;
                if (hi != ((uint64_t)1 << 55) - (c < 0) || c >= LIMIT || c <= -LIMIT) return 1;
                p[q].c[k][n] = c; sum += (U)(c < 0 ? -c : c);
            }
        }
        size[2 * q] = (uint64_t)sum; size[2 * q + 1] = (uint64_t)(sum >> 64);
    }
    return 0;
}
void pack(const Poly *p, unsigned char *s)
{
    tables();
    memset(s, 0, 2 * BYTES * PLACES);
    for (int k = 0; k < 2; k++, s += BYTES * PLACES) {
        for (int j = 0; j < PLACES; j++) s[BYTES * j + BYTES - 1] = 0x80;
        for (int n = 0; n < NK; n++) {
            const U lo = (U)p->c[k][n];
            const uint64_t hi = ((uint64_t)1 << 55) - (p->c[k][n] < 0);
            memcpy(s + BYTES * place[n], &lo, 16); memcpy(s + BYTES * place[n] + 16, &hi, 7);
        }
    }
}

/* a complex product from three:  b0 (a0 + a1),  a0 (b1 - b0),  a1 (b0 + b1).  A factor holds its side of the three, every number in two parts, h 2^57 + l with |l| <= 2^56 before the sums */
typedef struct { int64_t l[3][NK], h[3][NK]; int n, at[NK], nh, hat[NK]; double size; } Factor;
static int factor(const Poly *p, int second, Factor *f)
{
    f->n = f->nh = 0; f->size = 0;
    for (int i = 0; i < NK; i++) {
        const I x = p->c[0][i], y = p->c[1][i], half = (I)1 << (LOW - 1);
        if (x >= LIMIT || x <= -LIMIT || y >= LIMIT || y <= -LIMIT) return 1;
        const int64_t hx = (int64_t)((x + half) >> LOW), hy = (int64_t)((y + half) >> LOW), lx = (int64_t)(x - ((I)hx << LOW)), ly = (int64_t)(y - ((I)hy << LOW));
        if (second) { f->l[0][i] = lx; f->l[1][i] = ly - lx; f->l[2][i] = lx + ly; f->h[0][i] = hx; f->h[1][i] = hy - hx; f->h[2][i] = hx + hy; }
        else { f->l[0][i] = lx + ly; f->l[1][i] = lx; f->l[2][i] = ly; f->h[0][i] = hx + hy; f->h[1][i] = hx; f->h[2][i] = hy; }
        if (x || y) f->at[f->n++] = i;
        if (hx || hy) f->hat[f->nh++] = i;
        f->size += fabs((double)x) + fabs((double)y);
    }
    return 0;
}
/* sums of products: value = ll + 2^57 hl + 2^114 hh.  At most 14 products of 286 pairs: |ll| < 2^126, |hl| < 2^125, |hh| < 2^120 */
typedef struct { I ll[3][NF], hl[3][NF], hh[3][NF]; int high; double size; } Sum;
static void clear(Sum *s) { memset(s->ll, 0, sizeof s->ll); s->high = 0; s->size = 0; }
static void line(int i, int64_t x0, int64_t x1, int64_t x2, const Factor *b, I (*to)[NF])
{
    for (int r = 0; r < ROWS; r++) {
        const int o = full[e2[i] + r2[r]][e3[i] + r3[r]] + e1[i], m = len[r];
        const int64_t *y0 = b->l[0] + first[r], *y1 = b->l[1] + first[r], *y2 = b->l[2] + first[r];
        I *u = to[0] + o, *v = to[1] + o, *w = to[2] + o;
        for (int t = 0; t < m; t++) { u[t] += (I)x0 * y0[t]; v[t] += (I)x1 * y1[t]; }
        if (x2) for (int t = 0; t < m; t++) w[t] += (I)x2 * y2[t];
    }
}
static void add_product(const Factor *a, const Factor *b, Sum *s)
{
    for (int q = 0; q < a->n; q++) { const int i = a->at[q]; line(i, a->l[0][i], a->l[1][i], a->l[2][i], b, s->ll); }
    s->size += a->size * b->size;
    if (!a->nh && !b->nh) return;
    if (!s->high) { memset(s->hl, 0, sizeof s->hl); memset(s->hh, 0, sizeof s->hh); s->high = 1; }
    for (int q = 0; q < a->nh; q++) { const int i = a->hat[q]; line(i, a->h[0][i], a->h[1][i], a->h[2][i], b, s->hl); }
    for (int p = 0; p < b->nh; p++) {
        const int j = b->hat[p];
        for (int q = 0; q < a->n; q++) { const int i = a->at[q], o = full[e2[i] + e2[j]][e3[i] + e3[j]] + e1[i] + e1[j]; for (int k = 0; k < 3; k++) s->hl[k][o] += (I)a->l[k][i] * b->h[k][j]; }
        for (int q = 0; q < a->nh; q++) { const int i = a->hat[q], o = full[e2[i] + e2[j]][e3[i] + e3[j]] + e1[i] + e1[j]; for (int k = 0; k < 3; k++) s->hh[k][o] += (I)a->h[k][i] * b->h[k][j]; }
    }
}
/* one coefficient of the sum as hi 2^64 + lo */
static inline I part(I s[3][NF], int im, int o) { return im ? s[0][o] + s[1][o] : s[0][o] - s[2][o]; }
static inline I value(Sum *s, int im, int o, uint64_t *lo)
{
    const I p = part(s->ll, im, o);
    I hi = p >> 64;
    *lo = (uint64_t)p;
    if (s->high) {
        const I q = part(s->hl, im, o), r = part(s->hh, im, o);
        const uint64_t l = (uint64_t)((U)q << LOW);
        *lo += l;
        hi += (q >> (64 - LOW)) + (I)((U)r << (2 * LOW - 64)) + (*lo < l);
    }
    return hi;
}
typedef struct { U hi; uint64_t lo; } Long;
static inline void add_size(I hi, uint64_t lo, Long *z)
{
    if (hi < 0) { lo = -lo; hi = ~hi + (lo == 0); }
    z->lo += lo; z->hi += (U)hi + (z->lo < lo);
}
static void put(const Long *z, uint64_t *out) { out[0] = z->lo; out[1] = (uint64_t)z->hi; out[2] = (uint64_t)(z->hi >> 64); }

/* step t: op 0 = input x[t], 1 = sum, 2 = difference, 3 = negative, 4 = product of the steps x[t], y[t] (-1: zero), 5 = the whole number y[t] times step x[t]; v: all steps; sums: for a product, kept and dropped, three words each */
int evaluate(int np, const int *op, const int *x, const int *y, const Poly *in, Poly *v, uint64_t *sums)
{
    static const Poly zero;
    static Factor fa, fb;
    static Sum s;
    tables();
    for (int t = 0; t < np; t++) {
        const Poly *a = x[t] < 0 ? &zero : (op[t] ? v : in) + x[t], *b = op[t] == 5 || y[t] < 0 ? &zero : v + y[t];
        Poly *o = v + t;
        int high = 0;
        if (op[t] == 0) *o = *a;
        else if (op[t] == 1) for (int k = 0; k < 2; k++) for (int n = 0; n < NK; n++) o->c[k][n] = a->c[k][n] + b->c[k][n];
        else if (op[t] == 2) for (int k = 0; k < 2; k++) for (int n = 0; n < NK; n++) o->c[k][n] = a->c[k][n] - b->c[k][n];
        else if (op[t] == 3) for (int k = 0; k < 2; k++) for (int n = 0; n < NK; n++) o->c[k][n] = -a->c[k][n];
        else if (op[t] == 5) for (int k = 0; k < 2; k++) for (int n = 0; n < NK; n++) o->c[k][n] = a->c[k][n] * y[t];
        else {
            Long ke = {0, 0}, dr = {0, 0};
            int na = 0, nb = 0, n = 0;
            for (int i = 0; i < NK; i++) { na += a->c[0][i] || a->c[1][i]; nb += b->c[0][i] || b->c[1][i]; }
            if (na > nb) { const Poly *z = a; a = b; b = z; }
            if (factor(a, 0, &fa) || factor(b, 1, &fb)) return 1;
            clear(&s); add_product(&fa, &fb, &s);
            if (!(s.size < 0x1p181)) return 1;
            for (int k = 0; k < 2; k++) for (int f = 0; f < NF; f++) { uint64_t lo; const I hi = value(&s, k, f, &lo); add_size(hi, lo, kept[f] ? &ke : &dr); }
            for (n = 0; n < NK; n++) for (int k = 0; k < 2; k++) { uint64_t lo; const I hi = value(&s, k, whole[n], &lo); o->c[k][n] = (I)((U)hi << 4) + (I)(lo >> 60); }
            put(&ke, sums + 6 * t); put(&dr, sums + 6 * t + 3);
        }
        for (int k = 0; k < 2; k++) for (int n = 0; n < NK; n++) high |= o->c[k][n] >= LIMIT || o->c[k][n] <= -LIMIT;
        if (high) return 1;
    }
    return 0;
}
/* Y: n x n polynomials; F: n steps of vF; J: n x n steps of vJ; sums: for every row i the sum of the absolute values of all coefficients of  sum_k Y_ik F_k  and, for every j, of  sum_k Y_ik J_kj - (i = j) 2^120 */
int rows(int n, const Poly *Y, const Poly *vF, const int *F, const Poly *vJ, const int *J, uint64_t *sums)
{
    static const Poly zero;
    static Sum s;
    int bad = 0;
    Factor *y = malloc(sizeof(Factor) * n), *z = malloc(sizeof(Factor) * n * (n + 1));
    if (!y || !z || n > 14) { free(y); free(z); return 1; }
    tables();
    for (int k = 0; k < n; k++) for (int j = 0; j <= n; j++) { const int t = j ? J[k * n + j - 1] : F[k]; bad |= factor(t < 0 ? &zero : (j ? vJ : vF) + t, 1, z + j * n + k); }
    for (int i = 0; i < n && !bad; i++) {
        for (int k = 0; k < n; k++) bad |= factor(Y + i * n + k, 0, y + k);
        for (int j = 0; j <= n && !bad; j++) {
            Long all = {0, 0};
            clear(&s);
            for (int k = 0; k < n; k++) add_product(y + k, z + j * n + k, &s);
            if (!(s.size < 0x1p181)) bad = 1;
            for (int k = 0; k < 2; k++) for (int f = 0; f < NF; f++) { uint64_t lo; I hi = value(&s, k, f, &lo); if (!f && !k && j == i + 1) hi -= (I)1 << 56; add_size(hi, lo, &all); }
            put(&all, sums + 3 * (i * (n + 1) + j));
        }
    }
    free(y); free(z);
    return bad;
}

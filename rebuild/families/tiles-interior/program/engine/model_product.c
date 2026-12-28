/* model_product.c: models of polynomials in three variables in whole numbers, the same integers as cm_mul, cm_norm, cm_rcp and eval_prog of ptm_ref_v1.py.
A model is a polynomial of total degree <= d with complex coefficients in units of 2^-60, a bound L for the sum of |real part| + |imaginary part| of all coefficients, and a radius e. In Python the real and the imaginary part are packed into
one long integer each: the coefficient of the monomial (a0, a1, a2) stands at bit s (a0 + a1 D + a2 D^2), D = 2 d + 1, s = 8 sb. Only (d+1)(d+2)(d+3)/6 of the D^3 places are in use; here the coefficients are taken out and multiplied one by one.
Rule of a product: a coefficient c of degree <= d becomes floor(c / 2^60); K = sum of |c| over these, R = sum of |c| over the ones of higher degree; L = ceil(K / 2^60) + 2 n, e = ceil((R + ea (Lb + eb) + eb La) / 2^60) + 2 n, n = number of places.
Whatever does not fit (a bound or a radius of 2^113 or more, a condition of the format that fails) ends with the return value 1, and the caller goes the way of ptm_ref_v1.py. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128; typedef unsigned __int128 u128; typedef int64_t i64; typedef uint64_t u64;
#define DM 16
#define NKM ((DM + 1) * (DM + 2) * (DM + 3) / 6)
#define NFM ((2 * DM + 1) * (2 * DM + 2) * (2 * DM + 3) / 6)
#define NRM ((DM + 1) * (DM + 2) / 2)
#define BIG ((u128)1 << 113)
#define ONE ((i128)1 << 60)
typedef struct { int d, sb, NK, NF, NR; int at[NKM], row0[NRM], len[NRM], e1[NRM], e2[NRM], out0[2 * DM + 1][2 * DM + 1], deg[NKM], by[NKM], upto[DM + 2]; } lay;
typedef struct { const lay *y; int cap; i128 *c; u128 *L, *e; } space;      /* cap models: real parts, then imaginary parts */
typedef struct { u64 w[4]; } b256;

void *mp_new(int d, int sb) {
    if (d < 1 || d > DM || sb < 20 || sb > 32) return 0;
    lay *y = calloc(1, sizeof *y); if (!y) return 0;
    int D = 2 * d + 1, k = 0, r = 0, o = 0; y->d = d; y->sb = sb;
    for (int c = 0; c <= d; c++) for (int b = 0; b + c <= d; b++) { y->row0[r] = k; y->len[r] = d - b - c + 1; y->e1[r] = b; y->e2[r] = c; r++; for (int a = 0; a + b + c <= d; a++) y->at[k++] = a + D * (b + D * c); }
    for (int c = 0; c <= 2 * d; c++) for (int b = 0; b + c <= 2 * d; b++) { y->out0[c][b] = o; o += 2 * d - b - c + 1; }
    y->NK = k; y->NF = o; y->NR = r;
    for (int q = 0, i = 0; q <= d; q++) { for (int j = 0; j < r; j++) for (int a = 0; a < y->len[j]; a++) if (a + y->e1[j] + y->e2[j] == q) { y->deg[y->row0[j] + a] = q; y->by[i++] = y->row0[j] + a; } y->upto[q + 1] = i; }      /* by: the places in the order of the texts, by degree, then by place */
    return y;
}
int mp_bytes(void *y) { lay *q = y; return q->sb * (q->at[q->NK - 1] + 1) + 1; }
void *ws_new(void *y, int cap) {
    space *w = calloc(1, sizeof *w); if (!w) return 0; w->y = y; w->cap = cap; w->c = malloc(sizeof(i128) * 2 * w->y->NK * (size_t)cap); w->L = malloc(sizeof(u128) * cap); w->e = malloc(sizeof(u128) * cap);
    if (!w->c || !w->L || !w->e) { free(w->c); free(w->L); free(w->e); free(w); return 0; }
    return w;
}
void ws_free(void *p) { space *w = p; if (w) { free(w->c); free(w->L); free(w->e); free(w); } }

/* ---- whole numbers of 256 bits ---- */
static inline b256 wide(i128 v, int sh) {
    u64 s = v < 0 ? ~0ull : 0, a[4] = {(u64)v, (u64)((u128)v >> 64), s, s}; b256 r; int q = sh >> 6, m = sh & 63;
    for (int i = 3; i >= 0; i--) { u64 lo = i - q >= 0 ? a[i - q] : 0, un = i - q - 1 >= 0 ? a[i - q - 1] : 0; r.w[i] = m ? (lo << m) | (un >> (64 - m)) : lo; }
    return r;
}
static inline void add(b256 *x, const b256 *y) { u64 c = 0; for (int i = 0; i < 4; i++) { u128 t = (u128)x->w[i] + y->w[i] + c; x->w[i] = (u64)t; c = (u64)(t >> 64); } }
static inline void add_abs(b256 *s, const b256 *v) {
    b256 t = *v; if (t.w[3] >> 63) { u64 c = 1; for (int i = 0; i < 4; i++) { u128 q = (u128)(~t.w[i]) + c; t.w[i] = (u64)q; c = (u64)(q >> 64); } }
    add(s, &t);
}
static inline b256 times(u128 x, u128 y) {
    u64 a[2] = {(u64)x, (u64)(x >> 64)}, b[2] = {(u64)y, (u64)(y >> 64)}; b256 r = {{0, 0, 0, 0}};
    for (int i = 0; i < 2; i++) { u64 c = 0; for (int j = 0; j < 2; j++) { u128 t = (u128)a[i] * b[j] + r.w[i + j] + c; r.w[i + j] = (u64)t; c = (u64)(t >> 64); } r.w[i + 2] = c; }
    return r;
}
static inline int up60(b256 v, u128 plus, u128 *r) {         /* ceil(v / 2^60) + plus; 1 when it is too large */
    b256 m = {{(1ull << 60) - 1, 0, 0, 0}}; add(&v, &m); if ((v.w[2] >> 41) || v.w[3]) return 1;
    *r = (((u128)((v.w[1] >> 60) | (v.w[2] << 4))) << 64 | ((v.w[0] >> 60) | (v.w[1] << 4))) + plus; return *r >= BIG;
}
static inline int below(const b256 *v, int bits) { for (int i = 3; i >= 0; i--) { int lo = 64 * i; if (bits <= lo) { if (v->w[i]) return 0; } else if (bits < lo + 64) { if (v->w[i] >> (bits - lo)) return 0; } } return 1; }
static inline u128 absol(i128 v) { return v < 0 ? -(u128)v : (u128)v; }
static u128 norm1(const i128 *c, int n) { u128 s = 0; for (int i = 0; i < n; i++) s += absol(c[i]); return s; }

/* ---- long integers (two's complement, little endian) and coefficients: a place holds c minus the borrow of the place below, and that is the top bit of the place below ---- */
static int filled(const unsigned char *p, size_t n, unsigned char v) { u64 w, f = v ? ~0ull : 0; for (; n >= 8; n -= 8, p += 8) { memcpy(&w, p, 8); if (w != f) return 0; } for (; n; n--) if (*p++ != v) return 0; return 1; }
static int take(const lay *y, const unsigned char *p, i128 *c) {                     /* 1 when a coefficient is too large or a place that is not in use is not empty */
    int sb = y->sb, e = 8 * (sb - 16);
    for (int k = 0; k < y->NK; k++) {
        const unsigned char *q = p + (size_t)sb * y->at[k]; if (k && y->at[k] > y->at[k - 1] + 1) { const unsigned char *a = p + (size_t)sb * (y->at[k - 1] + 1); if (!filled(a, (size_t)(q - a), a[-1] >> 7 ? 255 : 0)) return 1; }
        u64 w[4] = {0, 0, 0, 0}; memcpy(w, q, sb); u64 top = (u64)((i64)w[1] >> 63);
        if (w[2] != (e >= 64 ? top : top & ((1ull << e) - 1)) || (e > 64 && w[3] != (e == 128 ? top : top & ((1ull << (e - 64)) - 1)))) return 1;
        c[k] = (i128)(((u128)w[1] << 64) | w[0]) + (y->at[k] ? q[-1] >> 7 : 0); if (absol(c[k]) >= BIG) return 1;
    }
    { const unsigned char *a = p + (size_t)sb * (y->at[y->NK - 1] + 1); if (*a != (a[-1] >> 7 ? 255 : 0)) return 1; }
    return 0;
}
static void give(const lay *y, const i128 *c, unsigned char *out) {
    int sb = y->sb, end = 0, borrow = 0;
    for (int k = 0; k < y->NK; k++) {
        int at = y->at[k]; if (at > end) memset(out + (size_t)sb * end, borrow ? 255 : 0, (size_t)sb * (at - end));
        i128 f = c[k] - borrow; borrow = f < 0; u64 s = borrow ? ~0ull : 0, w[4] = {(u64)f, (u64)((u128)f >> 64), s, s}; memcpy(out + (size_t)sb * at, w, sb); end = at + 1;
    }
    out[(size_t)sb * end] = borrow ? 255 : 0;
}

/* ---- products of coefficients ---- */
static inline void line(i128 *restrict o, i64 x, const i64 *restrict y, int n) { for (int i = 0; i < n; i++) o[i] += (i128)x * y[i]; }
static void conv(const lay *y, const i64 *x, const i64 *b, const char *full, i128 *o) {
    for (int i = 0; i < y->NR; i++) for (int a = 0; a < y->len[i]; a++) {
        i64 v = x[y->row0[i] + a]; if (!v) continue;
        for (int j = 0; j < y->NR; j++) if (full[j]) line(o + y->out0[y->e2[i] + y->e2[j]][y->e1[i] + y->e1[j]] + a, v, b + y->row0[j], y->len[j]);
    }
}
static void rows(const lay *y, const i128 *c, char *full, int *nz) {
    int n = 0; for (int j = 0; j < y->NR; j++) { int f = 0; for (int k = y->row0[j]; k < y->row0[j] + y->len[j]; k++) { int q = c[k] || c[k + y->NK]; f |= q; n += q; } full[j] = (char)f; }
    *nz = n;
}
/* splitting c = h 2^58 + l, |l| <= 2^57 */
static int split(const i128 *c, int n, i64 *l, i64 *h, int *wh) { int m = 0; for (int k = 0; k < n; k++) { i128 g = (c[k] + ((i128)1 << 57)) >> 58; h[k] = (i64)g; l[k] = (i64)(c[k] - (g << 58)); if (g) wh[m++] = k; } return m; }
static void conv_some(const lay *y, const i64 *h, const int *w, int n, const int *r, const i64 *b, i128 *o, int sign) {
    for (int t = 0; t < n; t++) { int k = w[t], i = r[k], a = k - y->row0[i]; i64 v = sign > 0 ? h[k] : -h[k]; for (int j = 0; j < y->NR; j++) line(o + y->out0[y->e2[i] + y->e2[j]][y->e1[i] + y->e1[j]] + a, v, b + y->row0[j], y->len[j]); }
}
static int sums(const lay *y, const i128 *o0, const i128 *o1, const i128 *o2, i128 *c, b256 *kept, b256 *drop) {   /* o0 + o1 2^58 + o2 2^116; o1, o2 may be 0 */
    int d = y->d, k = 0;
    for (int e2 = 0; e2 <= 2 * d; e2++) for (int e1 = 0; e1 + e2 <= 2 * d; e1++) for (int a = 0; a + e1 + e2 <= 2 * d; a++) {
        int q = y->out0[e2][e1] + a; b256 v = wide(o0[q], 0); if (o1) { b256 t = wide(o1[q], 58); add(&v, &t); } if (o2) { b256 t = wide(o2[q], 116); add(&v, &t); }
        if (a + e1 + e2 > d) { add_abs(drop, &v); continue; }
        add_abs(kept, &v); i128 f = (i128)(((u128)((v.w[1] >> 60) | (v.w[2] << 4)) << 64) | ((v.w[0] >> 60) | (v.w[1] << 4))); u64 s = (u64)((i64)v.w[3] >> 63);
        if (((v.w[2] >> 60) | (v.w[3] << 4)) != s || (u64)(f >> 127) != s) return 1;
        c[k++] = f;
    }
    return 0;
}

static int product(const lay *y, const i128 *a, u128 La, u128 ea, const i128 *b, u128 Lb, u128 eb, i128 *c, u128 *L, u128 *e) {
    static _Thread_local i64 A[3][NKM], B[3][NKM], H[4][NKM]; static _Thread_local i128 O[7][NFM]; int NK = y->NK, NF = y->NF, na, nb; char fa[NRM], fb[NRM]; size_t z = sizeof(i128) * NF;
    b256 P = times(La + 1, Lb + 1); if (!below(&P, 8 * y->sb - 1)) return 1;
    b256 T = times(ea, Lb + eb), T2 = times(eb, La), kept = {{0, 0, 0, 0}}, drop = {{0, 0, 0, 0}}; add(&T, &T2);
    rows(y, a, fa, &na); rows(y, b, fb, &nb); if (na > nb) { const i128 *t = a; a = b; b = t; memcpy(fb, fa, sizeof fb); }          /* the shorter one outside: a product does not care for the order */
    i128 *k1 = O[0], *k2 = O[1], *k3 = O[2]; memset(k1, 0, z); memset(k2, 0, z); memset(k3, 0, z);
    int small = below(&P, 125); if (small) { i128 m = (i128)1 << 62; for (int k = 0; k < 2 * NK; k++) if (a[k] >= m || a[k] <= -m || b[k] >= m || b[k] <= -m) { small = 0; break; } }
    if (small) {                                             /* all sums stay below (La + 1)(Lb + 1) 2 < 2^126 */
        for (int k = 0; k < NK; k++) { A[0][k] = (i64)(a[k] + a[k + NK]); A[1][k] = (i64)a[k]; A[2][k] = (i64)a[k + NK]; B[0][k] = (i64)b[k]; B[1][k] = (i64)(b[k + NK] - b[k]); B[2][k] = (i64)(b[k] + b[k + NK]); }
        conv(y, A[0], B[0], fb, k1); conv(y, A[1], B[1], fb, k2); conv(y, A[2], B[2], fb, k3); u128 K = 0, R = 0; int d = y->d, k = 0;
        for (int e2 = 0; e2 <= 2 * d; e2++) for (int e1 = 0; e1 + e2 <= 2 * d; e1++) {
            int q = y->out0[e2][e1], n = 2 * d - e1 - e2 + 1, in = d - e1 - e2 + 1; if (in < 0) in = 0;
            for (int i = 0; i < in; i++) { i128 u = k1[q + i] - k3[q + i], v = k1[q + i] + k2[q + i]; K += absol(u) + absol(v); c[k] = u >> 60; c[k + NK] = v >> 60; k++; }
            for (int i = in; i < n; i++) R += absol(k1[q + i] - k3[q + i]) + absol(k1[q + i] + k2[q + i]);
        }
        kept.w[0] = (u64)K; kept.w[1] = (u64)(K >> 64); drop.w[0] = (u64)R; drop.w[1] = (u64)(R >> 64);
    } else {
        static _Thread_local i64 l[4][NKM]; static _Thread_local int W[4][NKM], r[NKM]; int n[4]; char all[NRM]; memset(all, 1, sizeof all);
        n[0] = split(a, NK, l[0], H[0], W[0]); n[1] = split(a + NK, NK, l[1], H[1], W[1]); n[2] = split(b, NK, l[2], H[2], W[2]); n[3] = split(b + NK, NK, l[3], H[3], W[3]);
        for (int k = 0; k < NK; k++) { A[0][k] = l[0][k] + l[1][k]; B[1][k] = l[3][k] - l[2][k]; B[2][k] = l[2][k] + l[3][k]; }
        conv(y, A[0], l[2], all, k1); conv(y, l[0], B[1], all, k2); conv(y, l[1], B[2], all, k3);
        for (int q = 0; q < NF; q++) { i128 u = k1[q] - k3[q], v = k1[q] + k2[q]; k1[q] = u; k2[q] = v; }
        i128 *r1 = 0, *i1 = 0, *r2 = 0, *i2 = 0;
        if (n[0] | n[1] | n[2] | n[3]) {
            r1 = O[3]; i1 = O[4]; memset(r1, 0, z); memset(i1, 0, z); for (int i = 0; i < y->NR; i++) for (int t = 0; t < y->len[i]; t++) r[y->row0[i] + t] = i;
            conv_some(y, H[0], W[0], n[0], r, l[2], r1, 1); conv_some(y, H[0], W[0], n[0], r, l[3], i1, 1); conv_some(y, H[1], W[1], n[1], r, l[3], r1, -1); conv_some(y, H[1], W[1], n[1], r, l[2], i1, 1);
            conv_some(y, H[2], W[2], n[2], r, l[0], r1, 1); conv_some(y, H[3], W[3], n[3], r, l[0], i1, 1); conv_some(y, H[3], W[3], n[3], r, l[1], r1, -1); conv_some(y, H[2], W[2], n[2], r, l[1], i1, 1);
        }
        if ((n[0] | n[1]) && (n[2] | n[3])) {
            r2 = O[5]; i2 = O[6]; memset(r2, 0, z); memset(i2, 0, z);
            for (int p = 0; p < 2; p++) for (int q = 2; q < 4; q++) { i128 *o = p + q == 3 ? i2 : r2; int sg = p == 1 && q == 3 ? -1 : 1;
                for (int t = 0; t < n[p]; t++) for (int u = 0; u < n[q]; u++) { int k = W[p][t], m = W[q][u], i = r[k], j = r[m]; o[y->out0[y->e2[i] + y->e2[j]][y->e1[i] + y->e1[j]] + (k - y->row0[i]) + (m - y->row0[j])] += (i128)(sg * H[p][k]) * H[q][m]; } }
        }
        if (sums(y, k1, r1, r2, c, &kept, &drop) || sums(y, k2, i1, i2, c + NK, &kept, &drop)) return 1;
    }
    add(&drop, &T); return up60(kept, 2 * NK, L) || up60(drop, 2 * NK, e);
}

/* ---- models in a work space ---- */
#define AT(w, k) ((w)->c + (size_t)2 * (w)->y->NK * (k))
int ws_load(void *p, int k, const unsigned char *re, const unsigned char *im, const unsigned char *Le) {      /* Le: L and e, 16 bytes each; without it L is the sum itself and e = 0 */
    space *w = p; int n = w->y->NK; i128 *c = AT(w, k); if (take(w->y, re, c) || take(w->y, im, c + n)) return 1;
    u128 s = norm1(c, 2 * n); if (Le) { memcpy(&w->L[k], Le, 16); memcpy(&w->e[k], Le + 16, 16); } else { w->L[k] = s; w->e[k] = 0; }
    return w->L[k] >= BIG || w->e[k] >= BIG || s > w->L[k];
}
int ws_load_from(void *p, int k, void *of, const unsigned char *re, const unsigned char *im) {        /* a polynomial of another, smaller degree; L = the sum itself, e = 0 */
    space *w = p; const lay *y = w->y, *q = of; static _Thread_local i128 t[2 * NKM]; int n = y->NK, m = q->NK, u = 0; if (q->d > y->d || take(q, re, t) || take(q, im, t + m)) return 1;
    i128 *c = AT(w, k); memset(c, 0, sizeof(i128) * 2 * n);
    for (int r = 0, v = 0; r < y->NR; r++) if (y->e1[r] + y->e2[r] <= q->d) { (void)v; int l = q->d - y->e1[r] - y->e2[r] + 1; for (int a = 0; a < l; a++, u++) { c[y->row0[r] + a] = t[u]; c[y->row0[r] + a + n] = t[u + m]; } }
    w->L[k] = norm1(t, 2 * m); w->e[k] = 0; return w->L[k] >= BIG;
}
int ws_const(void *p, int k, const unsigned char *re, const unsigned char *im) {
    space *w = p; int n = w->y->NK; i128 *c = AT(w, k); memset(c, 0, sizeof(i128) * 2 * n); memcpy(&c[0], re, 16); memcpy(&c[n], im, 16); w->L[k] = absol(c[0]) + absol(c[n]); w->e[k] = 0; return absol(c[0]) >= BIG || absol(c[n]) >= BIG || w->L[k] >= BIG;
}
void ws_variable(void *p, int k, int i) { space *w = p; const lay *y = w->y; i128 *c = AT(w, k); memset(c, 0, sizeof(i128) * 2 * y->NK); int D = 2 * y->d + 1, at = i == 0 ? 1 : i == 1 ? D : D * D; for (int q = 0; q < y->NK; q++) if (y->at[q] == at) c[q] = ONE; w->L[k] = ONE; w->e[k] = 0; }
int ws_radius(void *p, int k, const unsigned char *e) { space *w = p; memcpy(&w->e[k], e, 16); return w->e[k] >= BIG; }
void ws_get(void *p, int k, unsigned char *re, unsigned char *im, unsigned char *Le) { space *w = p; give(w->y, AT(w, k), re); give(w->y, AT(w, k) + w->y->NK, im); memcpy(Le, &w->L[k], 16); memcpy(Le + 16, &w->e[k], 16); }

/* a program: n steps of four numbers (what, to, x, y); 0 add, 1 sub, 2 neg, 3 x = factor: smul, 4 mul, 5 rcp with the start y, 6 norm */
int ws_run(void *p, const i64 *op, int n) {
    space *w = p; int m = 2 * w->y->NK;
    for (int q = 0; q < n; q++, op += 4) {
        int t = (int)op[1]; i128 *c = AT(w, t); u128 *L = &w->L[t], *e = &w->e[t];
        if (op[0] == 3) { i64 f = op[2]; const i128 *x = AT(w, op[3]); u128 g = f < 0 ? -(u128)f : (u128)f; b256 a = times(g, w->L[op[3]]), b = times(g, w->e[op[3]]); if (!below(&a, 113) || !below(&b, 113)) return 1; for (int i = 0; i < m; i++) c[i] = x[i] * f; *L = g * w->L[op[3]]; *e = g * w->e[op[3]]; continue; }
        const i128 *x = AT(w, op[2]), *y = op[0] == 2 || op[0] == 6 ? 0 : AT(w, op[3]); u128 Lx = w->L[op[2]], ex = w->e[op[2]], Ly = y ? w->L[op[3]] : 0, ey = y ? w->e[op[3]] : 0;
        switch (op[0]) {
        case 0: for (int i = 0; i < m; i++) c[i] = x[i] + y[i]; *L = Lx + Ly; *e = ex + ey; break;
        case 1: for (int i = 0; i < m; i++) c[i] = x[i] - y[i]; *L = Lx + Ly; *e = ex + ey; break;
        case 2: for (int i = 0; i < m; i++) c[i] = -x[i]; *L = Lx; *e = ex; break;
        case 4: if (product(w->y, x, Lx, ex, y, Ly, ey, c, L, e)) return 1; break;
        case 5: {
            if (ey || product(w->y, x, Lx, ex, y, Ly, ey, c, L, e)) return 1;
            u128 s = 0; for (int i = 0; i < m; i++) s += absol(i ? -c[i] : ONE - c[i]);
            s += *e; if (s >= (u128)ONE) return 1; u64 den = (u64)ONE - (u64)s; b256 v = times(Ly, s), a = {{den - 1, 0, 0, 0}}; add(&v, &a); u128 r = 0; b256 u; for (int i = 3; i >= 0; i--) { r = (r << 64) | v.w[i]; u.w[i] = (u64)(r / den); r %= den; }
            if (!below(&u, 113)) return 1;
            memcpy(c, y, sizeof(i128) * m); *L = Ly; *e = ((u128)u.w[1] << 64) | u.w[0]; break; }
        case 6: if (c != x) memcpy(c, x, sizeof(i128) * m); *L = norm1(x, m); *e = ex; break;
        default: return 1; }
        if (*L >= BIG || *e >= BIG) return 1;
    }
    return 0;
}
/* the sum (1 when one is set) + sign times the products a[i] b[i]: L of the sum, taken anew, plus its radius */
int ws_dot(void *p, const int *a, const int *b, int n, int one, int sign, unsigned char *hi) {
    space *w = p; int m = 2 * w->y->NK; static _Thread_local i128 s[2 * NKM], c[2 * NKM]; memset(s, 0, sizeof(i128) * m); if (one) s[0] = ONE; u128 e = 0, L, r, all = one ? (u128)ONE : 0;
    for (int i = 0; i < n; i++) { if (product(w->y, AT(w, a[i]), w->L[a[i]], w->e[a[i]], AT(w, b[i]), w->L[b[i]], w->e[b[i]], c, &L, &r)) return 1; e += r; all += L; if (sign > 0) for (int k = 0; k < m; k++) s[k] += c[k]; else for (int k = 0; k < m; k++) s[k] -= c[k]; }
    if (all >= (u128)1 << 126 || e >= (u128)1 << 126) return 1;
    u128 h = norm1(s, m) + e; memcpy(hi, &h, 16); return 0;
}

/* ---- single long integers ---- */
int pl_size(void *p, const unsigned char *re, const unsigned char *im, unsigned char *L) { const lay *y = p; static _Thread_local i128 c[2 * NKM]; if (take(y, re, c) || take(y, im, c + y->NK)) return 1; u128 s = norm1(c, 2 * y->NK); memcpy(L, &s, 16); return 0; }
static inline i128 rounded(i128 v, int e) { return ((v + ((i128)1 << (e - 1))) >> e) * ((i128)1 << e); }
static int bits(u128 v) { return v >> 64 ? 128 - __builtin_clzll((u64)(v >> 64)) : (u64)v ? 64 - __builtin_clzll((u64)v) : 0; }
/* only the coefficients of degree <= t, rounded so that the largest one keeps k binary digits (k = 0: not rounded) */
int pl_round(void *p, const unsigned char *x, int t, int k, unsigned char *out) {
    const lay *y = p; static _Thread_local i128 c[NKM]; if (take(y, x, c)) return 1; int m = 0; for (int i = 0; i < y->NK; i++) { if (y->deg[i] > t) c[i] = 0; int b = bits(absol(c[i])); if (b > m) m = b; }
    if (k > 0 && m > k) for (int i = 0; i < y->NK; i++) if (c[i]) c[i] = rounded(c[i], m - k);
    give(y, c, out); return 0;
}
/* every place of a long integer of n places rounded to a multiple of 2^e, whatever its degree is */
int pl_multiple(int sb, const unsigned char *x, int n, int e, unsigned char *out) {
    int f = 8 * (sb - 16), borrow = 0; if (sb < 20 || sb > 24 || e < 1 || e > 100) return 1;
    for (int k = 0; k < n; k++) {
        const unsigned char *q = x + (size_t)sb * k; u64 w[3] = {0, 0, 0}; memcpy(w, q, sb); u64 top = (u64)((i64)w[1] >> 63); if (w[2] != (f == 64 ? top : top & ((1ull << f) - 1))) return 1;
        i128 c = (i128)(((u128)w[1] << 64) | w[0]) + (k ? q[-1] >> 7 : 0); if (absol(c) >= BIG) return 1;
        c = rounded(c, e) - borrow; borrow = c < 0; u64 s = borrow ? ~0ull : 0; w[0] = (u64)c; w[1] = (u64)((u128)c >> 64); w[2] = s; memcpy(out + (size_t)sb * k, w, sb);
    }
    out[(size_t)sb * n] = borrow ? 255 : 0; return 0;
}
static void put_bits(unsigned char *o, size_t at, u128 v, int n) { for (int i = 0; i < n;) { int b = (int)((at + i) & 7), m = 8 - b < n - i ? 8 - b : n - i; o[(at + i) >> 3] |= (unsigned char)(((unsigned)(v >> i) & ((1u << m) - 1)) << b); i += m; } }
static u128 get_bits(const unsigned char *o, size_t at, int n) { u128 v = 0; for (int i = 0; i < n;) { int b = (int)((at + i) & 7), m = 8 - b < n - i ? 8 - b : n - i; v |= (u128)((o[(at + i) >> 3] >> b) & ((1u << m) - 1)) << i; i += m; } return v; }
/* the short form of the texts: 8 bits e, 8 bits w, 10 bits m, then m numbers of w bits in the order by degree: 2 |c / 2^e| + (1 when c < 0). Returns the number of bytes, 0 for the polynomial 0, -1 when it is not taken */
int pl_short(void *p, const unsigned char *x, unsigned char *out, int room) {
    const lay *y = p; static _Thread_local i128 c[NKM]; if (take(y, x, c)) return -1; int last = -1, e = 255, b = 0;
    for (int i = 0; i < y->NK; i++) { u128 a = absol(c[y->by[i]]); if (a) { last = i; int z = (u64)a ? __builtin_ctzll((u64)a) : 64 + __builtin_ctzll((u64)(a >> 64)); if (z < e) e = z; } }
    if (last < 0) return 0;
    int m = 0; for (int q = 0; q <= y->d + 1; q++) if (y->upto[q] >= last + 1) { m = y->upto[q]; break; }
    for (int i = 0; i < m; i++) { int q = bits(absol(c[y->by[i]]) >> e); if (q > b) b = q; }
    int w = b + 1, n = (26 + m * w + 7) / 8; if (m >= 1024 || w >= 256 || n > room) return -1;
    memset(out, 0, n); out[0] = (unsigned char)e; out[1] = (unsigned char)w; put_bits(out, 16, (u128)m, 10);
    for (int i = 0; i < m; i++) { i128 v = c[y->by[i]]; put_bits(out, 26 + (size_t)i * w, ((absol(v) >> e) << 1) | (v < 0), w); }
    return n;
}
int pl_long(void *p, const unsigned char *x, int n, unsigned char *out) {                 /* back again */
    const lay *y = p; static _Thread_local i128 c[NKM]; if (n < 4) return 1; int e = x[0], w = x[1], m = (int)get_bits(x, 16, 10); if (m > y->NK || w > 115 || w < 1 || (26 + (size_t)m * w + 7) / 8 > (size_t)n) return 1;
    memset(c, 0, sizeof(i128) * y->NK); for (int i = 0; i < m; i++) { u128 v = get_bits(x, 26 + (size_t)i * w, w), g = v >> 1; if (!g) continue; if (bits(g) + e > 113) return 1; g <<= e; c[y->by[i]] = v & 1 ? -(i128)g : (i128)g; }
    give(y, c, out); return 0;
}
/* coefficients as doubles (real, imaginary part), rounded to units of 2^-60, halves to the even side: place[i] = number of the coefficient */
int pl_floats(void *p, const double *v, const int *place, int n, unsigned char *re, unsigned char *im, unsigned char *L) {
    const lay *y = p; static _Thread_local i128 c[2 * NKM]; int m = y->NK; memset(c, 0, sizeof(i128) * 2 * m);
    for (int i = 0; i < 2 * n; i++) { double t = rint(v[i] * 0x1p60); if (!(fabs(t) < 0x1p112)) return 1; c[place[i >> 1] + (i & 1) * m] = (i128)t; }
    u128 s = norm1(c, 2 * m); if (s >= BIG) return 1; memcpy(L, &s, 16); give(y, c, re); give(y, c + m, im); return 0;
}

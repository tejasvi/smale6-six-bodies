/* taylor.c: the sizes of  Y F  and of  Y J - 1  over a box (parts() of lib/gk_tm2_v1.py), with the same whole numbers.
   A number stands for itself times 2^80. A model in three parameters is  c + sum l_t x_t + sum q_st x_s x_t  with an error e; h: the half widths of the box. Every product is rounded down and the
   error raised by the same formulas as there. Numbers have 128 bits, products 256; when a number passes 2^118 the function gives up and Python does the work. */
#include <stdint.h>
#include <string.h>
typedef __int128 I;
typedef unsigned __int128 U;
typedef uint64_t W;
enum { K = 3, NQ = 6, BITS = 80 };
static const int S1[NQ] = {0, 0, 0, 1, 1, 2}, S2[NQ] = {0, 1, 2, 1, 2, 2};
static const I TOP = (I)1 << 118;
typedef struct { I c, l[K], q[NQ], e, la, qa; int known; } T;
typedef struct { U lo; I hi; } L;                                        /* 256 bits, signed */
static int bad;
static I h[K], extra;
static W hh[NQ][4];                                                      /* h_s h_t */

static inline I check(I x) { if (x >= TOP || x <= -TOP) bad = 1; return x; }
static inline U size(I x) { return x < 0 ? (U)-x : (U)x; }
static inline void umul(U a, U b, U *hi, U *lo)
{
    const W a0 = (W)a, a1 = (W)(a >> 64), b0 = (W)b, b1 = (W)(b >> 64);
    const U p = (U)a0 * b0, q = (U)a0 * b1, r = (U)a1 * b0, s = (U)a1 * b1, m = (p >> 64) + (W)q + (W)r;
    *lo = (m << 64) | (W)p; *hi = s + (q >> 64) + (r >> 64) + (m >> 64);
}
static inline void add(L *s, I a, I b)                                   /* s += a b */
{
    U hi, lo;
    umul(size(a), size(b), &hi, &lo);
    if ((a < 0) != (b < 0)) { lo = -lo; hi = ~hi + (lo == 0); }
    s->lo += lo; s->hi += (I)hi + (s->lo < lo);
}
static inline I down(const L *s) { const I x = (I)((s->lo >> BITS) | ((U)s->hi << (128 - BITS))); if ((s->hi >> (BITS - 1)) != 0 && (s->hi >> (BITS - 1)) != -1) bad = 1; return check(x); }
static inline I up(const L *s) { L t = *s; const U r = ((U)1 << BITS) - 1; t.lo += r; t.hi += t.lo < r; return down(&t); }

static I linear(const I *l) { L s = {0, 0}; for (int t = 0; t < K; t++) add(&s, l[t] < 0 ? -l[t] : l[t], h[t]); return up(&s); }
static I square(const I *q)
{
    W s[7] = {0};
    for (int p = 0; p < NQ; p++) {
        const U a = size(q[p]);
        const W x[2] = {(W)a, (W)(a >> 64)};
        if (!a) continue;
        for (int i = 0; i < 2; i++) { U c = 0; for (int j = 0; j < 4; j++) { c += (U)x[i] * hh[p][j] + s[i + j]; s[i + j] = (W)c; c >>= 64; } for (int j = i + 4; j < 7 && c; j++) { c += s[j]; s[j] = (W)c; c >>= 64; } }
    }
    /* divided by 2^160, rounded up */
    const int rest = s[0] || s[1] || (s[2] & 0xffffffffu);
    const U r = (U)(s[2] >> 32) | (U)s[3] << 32 | (U)s[4] << 96;
    if (s[4] >> 22 || s[5] || s[6]) { bad = 1; return 0; }
    return check((I)r + (rest != 0));
}
static void sizes(T *a) { if (!a->known) { a->la = linear(a->l); a->qa = square(a->q); a->known = 1; } }
static void product(T *a, T *b, T *z)
{
    T r;
    L s = {0, 0};
    sizes(a); sizes(b);
    add(&s, a->c, b->c); r.c = down(&s);
    for (int t = 0; t < K; t++) { L u = {0, 0}; add(&u, a->c, b->l[t]); add(&u, b->c, a->l[t]); r.l[t] = down(&u); }
    for (int p = 0; p < NQ; p++) {
        const int m = S1[p], n = S2[p];
        L u = {0, 0};
        add(&u, a->c, b->q[p]); add(&u, b->c, a->q[p]); add(&u, a->l[m], b->l[n]); if (m != n) add(&u, a->l[n], b->l[m]);
        r.q[p] = down(&u);
    }
    L u = {0, 0};
    add(&u, a->c < 0 ? -a->c : a->c, b->e); add(&u, b->c < 0 ? -b->c : b->c, a->e); add(&u, check(a->la + a->qa + a->e), check(b->la + b->qa + b->e)); add(&u, -a->la, b->la);
    r.e = check(up(&u) + extra); r.known = 0; *z = r;
}
static void plus(const T *a, const T *b, int minus, T *z)
{
    T r;
    r.c = check(minus ? a->c - b->c : a->c + b->c); r.e = check(a->e + b->e); r.known = 0;
    for (int t = 0; t < K; t++) r.l[t] = check(minus ? a->l[t] - b->l[t] : a->l[t] + b->l[t]);
    for (int p = 0; p < NQ; p++) r.q[p] = check(minus ? a->q[p] - b->q[p] : a->q[p] + b->q[p]);
    *z = r;
}
static void negative(const T *a, T *z) { static const T zero; plus(&zero, a, 1, z); }
static I whole(T *a) { sizes(a); return check((a->c < 0 ? -a->c : a->c) + a->la + a->qa + a->e); }

/* steps: op 0 constant (x, y: places in cst), 1 variable x, 2 sum, 3 difference, 4 product, 5 negative, 6 conjugate; the variables stand in var, two models each */
static void run(int n, const int *op, const int *x, const int *y, const I *cst, T *var, T *v)
{
    for (int i = 0; i < n && !bad; i++) {
        T *z = v + 2 * i, *a = v + 2 * x[i], *b = v + 2 * y[i];
        if (op[i] == 0) { memset(z, 0, 2 * sizeof(T)); z[0].c = check(cst[x[i]]); z[1].c = check(cst[y[i]]); }
        else if (op[i] == 1) memcpy(z, var + 2 * x[i], 2 * sizeof(T));
        else if (op[i] == 2) { plus(a, b, 0, z); plus(a + 1, b + 1, 0, z + 1); }
        else if (op[i] == 3) { plus(a, b, 1, z); plus(a + 1, b + 1, 1, z + 1); }
        else if (op[i] == 5) { negative(a, z); negative(a + 1, z + 1); }
        else if (op[i] == 6) { z[0] = a[0]; negative(a + 1, z + 1); }
        else { T p, q; product(a, b, &p); product(a + 1, b + 1, &q); plus(&p, &q, 1, z); T r, s; product(a, b + 1, &r); product(a + 1, b, &s); plus(&r, &s, 0, z + 1); }
    }
}
static T V[2 * 8192], G[2 * 8192];
static void box(const I *half, I more)
{
    bad = 0; extra = more;
    for (int t = 0; t < K; t++) { h[t] = half[t]; if (h[t] < 0 || h[t] >= (I)1 << 100) bad = 1; }
    for (int p = 0; p < NQ; p++) { U hi, lo; umul((U)h[S1[p]], (U)h[S2[p]], &hi, &lo); hh[p][0] = (W)lo; hh[p][1] = (W)(lo >> 64); hh[p][2] = (W)hi; hh[p][3] = (W)(hi >> 64); }
}
static void model(const I *s, T *z) { z->c = check(s[0]); for (int t = 0; t < K; t++) z->l[t] = check(s[1 + t]); for (int p = 0; p < NQ; p++) z->q[p] = check(s[4 + p]); z->e = check(s[10]); z->known = 0; }

/* half: h, more = 1 + hsum + qsum; the variables as 11 numbers a model, once without radii (varF, nF of them) and once with (varS); F: n steps, J: n x n steps; Y: m x m, Y1: 3 x m x m; out: m, then m x m */
int parts(const I *half, const I *more, int n, int nf, const int *opF, const int *xF, const int *yF, const I *cF, int nvF, const I *varF, const int *F,
          int ns, const int *opS, const int *xS, const int *yS, const I *cS, int nvS, const I *varS, const int *J, const I *Y, const I *Y1, I *out)
{
    static T A[128], Fr[32], S[32][32];
    const int m = 2 * n;
    if (n > 16 || nf > 8192 || ns > 8192 || nvF > 64 || nvS > 64) return 1;
    box(half, more[0]);
    for (int i = 0; i < 2 * nvF; i++) model(varF + 11 * i, A + i);
    run(nf, opF, xF, yF, cF, A, V);
    for (int i = 0; i < 2 * nvS; i++) model(varS + 11 * i, A + i);
    run(ns, opS, xS, yS, cS, A, G);
    if (bad) return 1;
    for (int c = 0; c < n; c++) { Fr[c] = V[2 * F[c]]; Fr[n + c] = V[2 * F[c] + 1]; }
    for (int c = 0; c < n; c++) for (int b = 0; b < n; b++) {
        const T *z = G + 2 * J[c * n + b];
        S[c][b] = z[0]; negative(z + 1, &S[c][n + b]); S[n + c][b] = z[1]; S[n + c][n + b] = z[0];
    }
    for (int c = 0; c < m; c++) { sizes(Fr + c); for (int b = 0; b < m; b++) sizes(&S[c][b]); }
    for (int a = 0; a < m && !bad; a++) {
        T y[32], s, p;
        for (int c = 0; c < m; c++) { memset(y + c, 0, sizeof(T)); y[c].c = check(Y[a * m + c]); for (int t = 0; t < K; t++) y[c].l[t] = check(Y1[(t * m + a) * m + c]); sizes(y + c); }
        memset(&s, 0, sizeof s);
        for (int c = 0; c < m; c++) { product(y + c, Fr + c, &p); plus(&s, &p, 0, &s); }
        out[a] = whole(&s);
        for (int b = 0; b < m; b++) {
            T one;
            memset(&s, 0, sizeof s); memset(&one, 0, sizeof one); one.c = a == b ? (I)1 << BITS : 0;
            for (int c = 0; c < m; c++) { product(y + c, &S[c][b], &p); plus(&s, &p, 0, &s); }
            plus(&one, &s, 1, &s); out[m + a * m + b] = whole(&s);
        }
    }
    return bad;
}
/* one tree: the model of its real part, 11 numbers */
int value(const I *half, const I *more, int ns, const int *op, const int *x, const int *y, const I *cst, int nv, const I *var, int last, I *out)
{
    static T A[128];
    if (ns > 8192 || nv > 64) return 1;
    box(half, more[0]);
    for (int i = 0; i < 2 * nv; i++) model(var + 11 * i, A + i);
    run(ns, op, x, y, cst, A, V);
    if (bad) return 1;
    const T *z = V + 2 * last;
    out[0] = z->c; for (int t = 0; t < K; t++) out[1 + t] = z->l[t]; for (int p = 0; p < NQ; p++) out[4 + p] = z->q[p]; out[10] = z->e;
    return 0;
}

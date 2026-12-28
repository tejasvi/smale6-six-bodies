/* lock_tree.c: writes the module files <slice>M<number>_v<edition>.lean of the lock trees from the tables of this folder.

   usage:  lock_tree TABLE OUTDIR [MODULE ...]        without a module name every module of the table is written
           lock_tree TABLE - [MODULE ...]             everything to the standard output, before each text a line: module, number of bytes

   One table holds one slice: some numbers of the block, the root box, the top of the tree and, for every module, the rest of
   the tree with the kinds of its leaves, the choices for the leaves x, X and Z, and the corrections (see below).  README.md
   lists the lines of a table.
   A module file holds one packed whole number for every shard: the box of the shard, the codes of its subtree and the numbers of
   its leaves.  A leaf L, K, R, S or P carries a rounded left inverse C (scale 2^40) of a matrix A and weights w (scale 2^30).
   A follows from the box of the leaf alone, so C and w are not stored but computed here again: A by interval arithmetic in the
   form centre + slopes + rest, C by Householder reflections, w by 30 steps of the power iteration on |1 - C A|.
   Where the first computation had other last digits the table holds a correction: mostly 1 in the last place, more where the
   matrix is nearly singular.
   A leaf x or Z carries five or six whole weights: the corner of a small linear program over the same enclosures.  The table
   holds the number of the corner (or r0 .. r3 for one of four least squares solutions), corrections behind a colon where the last
   place differs, and the weights themselves behind = where neither fits (always for the leaf X).

   Only + - * / sqrt and rint on IEEE double numbers are used, in a fixed order, so every machine gives the same bits.
   Compile with   cc -O2 -ffp-contract=off -o lock_tree lock_tree.c -lm      (no fused operations, no fast-math). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NG 6                                    /* six coordinates of a box: x2, t, Re rt, Im rt, Re v02, Im v02 */
#define U56 (1.0 / 72057594037927936.0)         /* 2^-56, the unit of the boxes */
#define S40 1099511627776.0                     /* 2^40, the scale of C */
#define S30 1073741824.0                        /* 2^30, the scale of w */

typedef __int128 wide;                          /* the entries of C can pass 63 bits */
typedef unsigned __int128 uwide;

static void die(const char *a, const char *b) { fprintf(stderr, "lock_tree: %s %s\n", a, b); exit(1); }
static void *need(void *p) { if (!p) die("no memory", ""); return p; }

/* ------------------------------------------------------------------ real numbers with an enclosure: c + sum g_k t_k, |t_k| <= 1, rest e */
typedef struct { double c, g[NG], e; } af;
typedef struct { af r, i; } cx;

static inline double gsum(const af *a) { double s = 0; for (int k = 0; k < NG; k++) s += fabs(a->g[k]); return s; }
static inline af a_const(double c) { af r; r.c = c; for (int k = 0; k < NG; k++) r.g[k] = 0; r.e = 0; return r; }
static inline af a_add(const af *a, const af *b) { af r; r.c = a->c + b->c; for (int k = 0; k < NG; k++) r.g[k] = a->g[k] + b->g[k]; r.e = a->e + b->e; return r; }
static inline af a_sub(const af *a, const af *b) { af r; r.c = a->c - b->c; for (int k = 0; k < NG; k++) r.g[k] = a->g[k] - b->g[k]; r.e = a->e + b->e; return r; }
static inline af a_neg(const af *a) { af r; r.c = -a->c; for (int k = 0; k < NG; k++) r.g[k] = -a->g[k]; r.e = a->e; return r; }
static inline af a_imul(const af *a, double m) { af r; r.c = a->c * m; for (int k = 0; k < NG; k++) r.g[k] = a->g[k] * m; r.e = a->e * fabs(m); return r; }
static inline af a_cmul(const af *a, double m) { af r; r.c = a->c * m; for (int k = 0; k < NG; k++) r.g[k] = a->g[k] * m; r.e = a->e * fabs(m) + 8 * U56; return r; }
static inline af a_mul(const af *a, const af *b) {
    double sa = gsum(a), sb = gsum(b); af r;
    r.c = a->c * b->c;
    for (int k = 0; k < NG; k++) r.g[k] = a->c * b->g[k] + b->c * a->g[k];
    r.e = sa * sb + a->e * (fabs(b->c) + sb) + b->e * (fabs(a->c) + sa) + a->e * b->e + 8 * U56;
    return r;
}
static inline af a_sq(const af *a) {
    double sa = gsum(a), h = sa * sa * 0.5; af r;
    r.c = a->c * a->c + h;
    for (int k = 0; k < NG; k++) r.g[k] = 2 * (a->c * a->g[k]);
    r.e = h + a->e * (2 * fabs(a->c) + 2 * sa) + a->e * a->e + 8 * U56;
    return r;
}
static inline double a_rad(const af *a) { return gsum(a) + a->e; }
static inline double a_max(const af *a) { return fabs(a->c) + a_rad(a); }
static inline double a_min(const af *a) { double m = fabs(a->c) - a_rad(a); return m > 0 ? m : 0; }

/* ------------------------------------------------------------------ complex numbers of this kind */
static inline cx c_const(double r, double i) { cx z; z.r = a_const(r); z.i = a_const(i); return z; }
static inline cx c_add(const cx *a, const cx *b) { cx z; z.r = a_add(&a->r, &b->r); z.i = a_add(&a->i, &b->i); return z; }
static inline cx c_sub(const cx *a, const cx *b) { cx z; z.r = a_sub(&a->r, &b->r); z.i = a_sub(&a->i, &b->i); return z; }
static inline cx c_neg(const cx *a) { cx z; z.r = a_neg(&a->r); z.i = a_neg(&a->i); return z; }
static inline cx c_conj(const cx *a) { cx z; z.r = a->r; z.i = a_neg(&a->i); return z; }
static inline cx c_imul(const cx *a, double m) { cx z; z.r = a_imul(&a->r, m); z.i = a_imul(&a->i, m); return z; }
static inline cx c_muli(const cx *a) { cx z; z.r = a_neg(&a->i); z.i = a->r; return z; }              /* times i */
static inline cx c_mul(const cx *a, const cx *b) {
    af p = a_mul(&a->r, &b->r), q = a_mul(&a->i, &b->i), s = a_mul(&a->r, &b->i), t = a_mul(&a->i, &b->r); cx z;
    z.r = a_sub(&p, &q); z.i = a_add(&s, &t); return z;
}
static inline cx c_rmul(const af *a, const cx *b) { cx z; z.r = a_mul(a, &b->r); z.i = a_mul(a, &b->i); return z; }
static inline cx c_cmul(const cx *a, double mr, double mi) {
    af p = a_cmul(&a->r, mr), q = a_cmul(&a->i, mi), s = a_cmul(&a->r, mi), t = a_cmul(&a->i, mr); cx z;
    z.r = a_sub(&p, &q); z.i = a_add(&s, &t); return z;
}
static inline cx c_sq(const cx *a) {
    af p = a_sq(&a->r), q = a_sq(&a->i), s = a_mul(&a->r, &a->i); cx z;
    z.r = a_sub(&p, &q); z.i = a_imul(&s, 2); return z;
}
static inline double c_e2max(const cx *a) { double p = a_max(&a->r), q = a_max(&a->i); return p * p + q * q; }
static inline double lowmod(double r, double i) { double m = r > i ? r : i, s = (r + i) * 70 / 99; return m > s ? m : s; }

static int c_recip(cx *out, const cx *z) {
    double cr = z->r.c, ci = z->i.c, n = cr * cr + ci * ci, m = lowmod(a_min(&z->r), a_min(&z->i));
    if (!(n > 0) || !(m > 0)) return 0;
    double q0 = cr / n, q1 = -ci / n;
    cx qz = c_cmul(z, q0, q1), s, b;
    s.r = a_neg(&qz.r); s.r.c = 1 - qz.r.c;
    s.i = a_neg(&qz.i);
    double add = c_e2max(&s) / m + U56;
    b = s; b.r.c = s.r.c + 1;
    *out = c_cmul(&b, q0, q1);
    out->r.e += add; out->i.e += add;
    return 1;
}
static int c_div(cx *out, const cx *a, const cx *b) { cx r; if (!c_recip(&r, b)) return 0; *out = c_mul(a, &r); return 1; }

/* the square root of X on the branch of the start value */
static int c_sqrt(cx *out, const cx *X, double vr, double vi) {
    for (int it = 0; it < 5; it++) {
        double n = vr * vr + vi * vi;
        if (!(n > 0)) return 0;
        double q0 = vr / n, q1 = -vi / n, tr = X->r.c * q0 - X->i.c * q1, ti = X->r.c * q1 + X->i.c * q0;
        vr = (vr + tr) * 0.5; vi = (vi + ti) * 0.5;
    }
    double m0 = lowmod(fabs(vr), fabs(vi));
    if (!(m0 > 0)) return 0;
    cx w = *X;
    w.r.c = X->r.c - (vr * vr - vi * vi); w.i.c = X->i.c - 2 * vr * vi;
    w.r.e += U56; w.i.e += U56;
    double W1 = a_max(&w.r) + a_max(&w.i), W2 = c_e2max(&w), D = 2 * m0 - W1 / m0;
    if (!(D > 0)) return 0;
    double hr = 2 * vr, hi = 2 * vi, n = hr * hr + hi * hi;
    *out = c_cmul(&w, hr / n, -hi / n);
    out->r.c += vr; out->i.c += vi;
    double add = W2 / (2 * m0 * D * D) + U56;
    out->r.e += add; out->i.e += add;
    return 1;
}
static int outside(const cx *z, double c0, double c1, double r) {
    return z->r.c + a_rad(&z->r) < c0 - r || z->r.c - a_rad(&z->r) > c0 + r || z->i.c + a_rad(&z->i) < c1 - r || z->i.c - a_rad(&z->i) > c1 + r;
}

/* ------------------------------------------------------------------ the point of a box: W3, v12, n03, n13 from x2, t, rt, v02 */
enum { SMALL, CLOSED, LARGE };                  /* how n03 and n13 are found: small root of a quadratic, closed form, large root of the quadratic */
typedef struct { double v02c[2], n03c[2], rn03; int roots; } block;
typedef struct { af x2, t; cx rt, v02, eta, W2, W3, v12, n03, n13, s03, s13, v03, v13; int roots; } point;

static int closed_root(const cx *v, const cx *A, const af *t, const double nc[2], double rn, cx *n, cx *v3, cx *other) {
    double er = v->r.c + t->c * nc[0], ei = v->i.c + t->c * nc[1], m = er * er + ei * ei;
    if (!(m > 0)) return 0;
    double q0 = er / m, q1 = -ei / m; cx p, q, V[2], N[2], T; int out[2];
    if (!c_sqrt(&p, A, -2 * q1, 2 * q0) || !c_recip(&q, &p)) return 0;
    V[0] = c_muli(&q); V[0] = c_imul(&V[0], 2); V[1] = c_neg(&V[0]);
    T.r = *t; T.i = a_const(0);
    for (int k = 0; k < 2; k++) {
        cx d = c_sub(&V[k], v);
        if (!c_div(&N[k], &d, &T)) return 0;
        out[k] = outside(&N[k], nc[0], nc[1], rn);
    }
    if (!out[0] && !out[1]) return 0;
    int u = out[0] && !out[1];
    *n = N[u]; *v3 = V[u]; *other = N[1 - u];
    return 1;
}

/* the root of t A n^2 + 2 v A n + C = 0 that stays finite for t = 0 */
static int small_root(const cx *v, const cx *A, const cx *C, const af *t, cx *n) {
    cx vA = c_mul(v, A), q = c_sq(&vA), k = c_mul(A, C), X, S, den;
    k = c_rmul(t, &k); X = c_sub(&q, &k);
    if (!c_sqrt(&S, &X, vA.r.c, vA.i.c)) return 0;
    den = c_add(&vA, &S); q = c_neg(C);
    return c_div(n, &q, &den);
}
/* the large root of the same equation, its value v3 = v + t n, and the small root */
static int large_root(const cx *v, const cx *A, const cx *C, const af *t, cx *n, cx *v3, cx *other) {
    cx vA = c_mul(v, A), q = c_sq(&vA), k = c_mul(A, C), X, S, den, T, d;
    k = c_rmul(t, &k); X = c_sub(&q, &k);
    if (!c_sqrt(&S, &X, vA.r.c, vA.i.c)) return 0;
    den = c_add(&vA, &S); q = c_neg(C);
    if (!c_div(other, &q, &den) || !c_div(&q, &S, A)) return 0;
    *v3 = c_neg(&q); d = c_sub(v3, v);
    T.r = *t; T.i = a_const(0);
    return c_div(n, &d, &T);
}

static int point_of_box(point *p, const block *B, const int64_t *box) {
    af a[6];
    for (int k = 0; k < 6; k++) { a[k] = a_const((double)box[2 * k] * U56); a[k].g[k] = (double)box[2 * k + 1] * U56; }
    p->x2 = a[0]; p->t = a[1]; p->rt.r = a[2]; p->rt.i = a[3]; p->v02.r = a[4]; p->v02.i = a[5];
    cx q = c_sq(&p->rt); p->eta = c_imul(&q, 4);
    cx teta = c_rmul(&p->t, &p->eta), ip, im, r, X, IW, mIW, A, Am, d;
    ip.r = a_neg(&p->x2); ip.i = a_const(1); im.r = ip.r; im.i = a_const(-1);
    q = c_sq(&p->v02); X = c_mul(&q, &ip);
    if (!c_recip(&r, &X)) return 0;
    q = c_imul(&r, 4); d = c_const(0, 1); p->roots = B->roots;
    if (B->roots == CLOSED) { p->W2 = c_add(&d, &q); p->W3 = c_sub(&p->W2, &teta); }
    else { d = c_sub(&d, &teta); p->W3 = c_add(&d, &q); p->W2 = c_add(&p->W3, &teta); }
    d = c_const(0, -1); q = c_sub(&d, &p->W2); X = c_mul(&im, &q);
    double m = B->v02c[0] * B->v02c[0] + B->v02c[1] * B->v02c[1];                      /* v12 lies in the mirrored square of v02 */
    if (!c_sqrt(&q, &X, -2 * (B->v02c[1] / m), 2 * (B->v02c[0] / m)) || !c_recip(&r, &q)) return 0;
    q = c_muli(&r); p->v12 = c_imul(&q, 2);
    d = c_const(0, 1); IW = c_sub(&d, &p->W3); d = c_const(0, -1); mIW = c_sub(&d, &p->W3);
    cx C, Cm;
    if (B->roots != CLOSED) {
        q = c_mul(&ip, &p->eta); d = c_sub(&q, &IW); q = c_sq(&p->v02); C = c_mul(&q, &d);
        q = c_mul(&im, &p->eta); d = c_sub(&q, &mIW); q = c_sq(&p->v12); Cm = c_mul(&q, &d);
    }
    ip.r = a_sub(&ip.r, &p->t); im.r = ip.r;
    A = c_mul(&ip, &IW); Am = c_mul(&im, &mIW);
    if (B->roots == LARGE) return large_root(&p->v02, &A, &C, &p->t, &p->n03, &p->v03, &p->s03) && large_root(&p->v12, &Am, &Cm, &p->t, &p->n13, &p->v13, &p->s13);
    if (B->roots == SMALL) {
        if (!small_root(&p->v02, &A, &C, &p->t, &p->n03) || !small_root(&p->v12, &Am, &Cm, &p->t, &p->n13)) return 0;
        q = c_rmul(&p->t, &p->n13); p->v13 = c_add(&p->v12, &q);
        return 1;
    }
    double n13c[2] = { B->n03c[0], -B->n03c[1] };
    return closed_root(&p->v02, &A, &p->t, B->n03c, B->rn03, &p->n03, &p->v03, &p->s03) &&
           closed_root(&p->v12, &Am, &p->t, n13c, B->rn03, &p->n13, &p->v13, &p->s13);
}

/* ------------------------------------------------------------------ products at a point, in the order of the first computation */
typedef struct { cx l1, l0, l10, a3, b3, d3, Nt, Kt, num, den; } products;             /* mass = num / den */
static cx cube(const cx *z) { cx q = c_sq(z); return c_mul(&q, z); }
static void products_of(const point *p, products *k) {
    cx bd = p->eta, IB, a, b; af x3 = a_add(&p->x2, &p->t);
    bd.r.c += 1;
    if (p->roots == CLOSED) { a = c_rmul(&p->x2, &p->eta); a = c_add(&p->W2, &a); } else { a = c_rmul(&x3, &p->eta); a = c_add(&p->W3, &a); }
    IB = c_muli(&a); k->l1 = c_add(&bd, &IB); k->l0 = c_sub(&bd, &IB); k->l10 = c_imul(&IB, 2);
    k->a3 = cube(&p->v02); k->b3 = cube(&p->v12); k->d3 = cube(&p->v13);
    a = c_mul(&k->l1, &k->a3); b = c_mul(&k->l0, &k->b3); k->Nt = c_sub(&a, &b);
    a = c_mul(&k->l10, &k->a3); a = c_mul(&a, &k->d3); b = c_add(&k->a3, &k->d3); b.r.c -= 1; b = c_mul(&k->Nt, &b); k->Kt = c_sub(&a, &b);
    a = cube(&p->rt); b = p->W3; b.r = a_sub(&p->W3.r, &x3); a = c_mul(&a, &b); a = c_mul(&a, &k->Kt); k->num = c_imul(&a, 2);
    a = c_mul(&k->a3, &k->l10); a = c_sub(&a, &k->Nt); k->den = c_mul(&k->l1, &a);
}

/* ------------------------------------------------------------------ values at z, at the mirrored point, and divided differences */
typedef struct { cx z, s, d[7]; unsigned m; } dd;                                      /* m: which of the d are not zero */

static void d_var(dd *r, const cx *z, const cx *s, int j) { r->z = *z; r->s = *s; r->m = 1u << j; r->d[j] = c_const(1, 0); }
static void d_add(dd *r, const dd *a, const dd *b) {
    dd t; t.m = a->m | b->m; t.z = c_add(&a->z, &b->z); t.s = c_add(&a->s, &b->s);
    for (int j = 0; j < 7; j++) if (t.m >> j & 1) t.d[j] = !(b->m >> j & 1) ? a->d[j] : !(a->m >> j & 1) ? b->d[j] : c_add(&a->d[j], &b->d[j]);
    *r = t;
}
static void d_sub(dd *r, const dd *a, const dd *b) {
    dd t; t.m = a->m | b->m; t.z = c_sub(&a->z, &b->z); t.s = c_sub(&a->s, &b->s);
    for (int j = 0; j < 7; j++) if (t.m >> j & 1) t.d[j] = !(b->m >> j & 1) ? a->d[j] : !(a->m >> j & 1) ? c_neg(&b->d[j]) : c_sub(&a->d[j], &b->d[j]);
    *r = t;
}
static void d_mul(dd *r, const dd *a, const dd *b) {
    dd t; t.m = a->m | b->m; t.z = c_mul(&a->z, &b->z); t.s = c_mul(&a->s, &b->s);
    for (int j = 0; j < 7; j++) if (t.m >> j & 1) {
        cx p, q;
        if (a->m >> j & 1) p = c_mul(&a->d[j], &b->z);
        if (b->m >> j & 1) q = c_mul(&a->s, &b->d[j]);
        t.d[j] = !(b->m >> j & 1) ? p : !(a->m >> j & 1) ? q : c_add(&p, &q);
    }
    *r = t;
}
static void d_times(dd *r, const dd *a, double k) { dd t = *a; t.z = c_imul(&a->z, k); t.s = c_imul(&a->s, k); for (int j = 0; j < 7; j++) if (a->m >> j & 1) t.d[j] = c_imul(&a->d[j], k); *r = t; }
static void d_scale(dd *r, const cx *k, const dd *a) { dd t; t.m = a->m; t.z = c_mul(k, &a->z); t.s = c_mul(k, &a->s); for (int j = 0; j < 7; j++) if (a->m >> j & 1) t.d[j] = c_mul(k, &a->d[j]); *r = t; }
static void d_real(dd *r, const af *k, const dd *a) { dd t; t.m = a->m; t.z = c_rmul(k, &a->z); t.s = c_rmul(k, &a->s); for (int j = 0; j < 7; j++) if (a->m >> j & 1) t.d[j] = c_rmul(k, &a->d[j]); *r = t; }
static void d_i(dd *r, const dd *a) { dd t; t.m = a->m; t.z = c_muli(&a->z); t.s = c_muli(&a->s); for (int j = 0; j < 7; j++) if (a->m >> j & 1) t.d[j] = c_muli(&a->d[j]); *r = t; }
static void d_cminus(dd *r, const cx *k, const dd *a) { dd t; t.m = a->m; t.z = c_sub(k, &a->z); t.s = c_sub(k, &a->s); for (int j = 0; j < 7; j++) if (a->m >> j & 1) t.d[j] = c_neg(&a->d[j]); *r = t; }
static void d_addc(dd *r, const dd *a, double k) { *r = *a; r->z.r.c = a->z.r.c + k; r->s.r.c = a->s.r.c + k; }

/* the matrix A of a leaf of kind ch: nr rows (first the real parts, then the imaginary parts), nu columns; 0 if a quotient fails */
static int matrix_of_leaf(char ch, const point *p, af A[14][7], int *nr, int *nu) {
    int full = ch == 'K' || ch == 'R', n = full ? 7 : 6, kp = ch == 'P', two = p->roots != SMALL;           /* two: the other root is known too */
    if (!two && ch != 'L' && ch != 'K') return 0;
    dd W3, v02, v12, n03, n13, P, Q, eta, W2, B0, B1, t1, t2, t3, row[7];
    cx c1 = c_conj(&p->W3), c2 = c_conj(&p->v12), c3 = c_conj(&p->v02), c4 = c_conj(&p->n13), c5 = c_conj(&p->n03), q;
    d_var(&W3, &p->W3, &c1, 0); d_var(&v02, &p->v02, &c2, 1); d_var(&v12, &p->v12, &c3, 2); d_var(&n03, &p->n03, &c4, 3); d_var(&n13, &p->n13, &c5, 4);
    if (full || kp) {
        cx Pz = c_sq(&p->rt), Qz = c_mul(&Pz, &p->rt);
        q = c_conj(&Pz); d_var(&P, &Pz, &q, 5);
        if (full) { q = c_conj(&Qz); d_var(&Q, &Qz, &q, 6); }
    } else {
        dd rt; q = c_conj(&p->rt); d_var(&rt, &p->rt, &q, 5);
        d_mul(&P, &rt, &rt); d_mul(&Q, &P, &rt);
    }
    cx A0, A1, A0T, A1T, I = c_const(0, 1), mI = c_const(0, -1);
    af x3 = a_add(&p->x2, &p->t);
    A0.r = a_neg(&p->x2); A0.i = a_const(1); A1.r = A0.r; A1.i = a_const(-1);
    A0T = A0; A0T.r = a_sub(&A0.r, &p->t); A1T = A1; A1T.r = A0T.r;
    d_times(&eta, &P, 4); d_real(&t1, &p->t, &eta); d_add(&W2, &W3, &t1);
    d_cminus(&B0, &I, &W3); d_cminus(&B1, &mI, &W3);
    dd v02q, v12q, s, s1;
    d_mul(&v02q, &v02, &v02); d_mul(&v12q, &v12, &v12);
    d_cminus(&t1, &I, &W2); d_scale(&t1, &A0, &t1); d_mul(&t2, &v02q, &t1); d_addc(&row[0], &t2, 4);
    d_cminus(&t1, &mI, &W2); d_scale(&t1, &A1, &t1); d_mul(&t2, &v12q, &t1); d_addc(&row[1], &t2, 4);
    if (two) {                                  /* s = v03 + v02 = 2 v02 + t n03 with its value from the other root of the same equation */
    q = c_rmul(&p->t, &p->s03); s.z = c_neg(&q); q = c_conj(&p->s13); q = c_rmul(&p->t, &q); s.s = c_neg(&q);
    s.m = 1u << 1 | 1u << 3; s.d[1] = c_const(2, 0); s.d[3].r = p->t; s.d[3].i = a_const(0);
    q = c_rmul(&p->t, &p->s13); s1.z = c_neg(&q); q = c_conj(&p->s03); q = c_rmul(&p->t, &q); s1.s = c_neg(&q);
    s1.m = 1u << 2 | 1u << 4; s1.d[2] = c_const(2, 0); s1.d[4].r = p->t; s1.d[4].i = a_const(0);
    }
    d_scale(&t1, &A0, &eta); d_sub(&t1, &t1, &B0); d_mul(&t1, &v02q, &t1);
    if (two) d_mul(&t2, &n03, &s); else { d_mul(&t2, &v02, &n03); d_times(&t2, &t2, 2); d_real(&t3, &p->t, &n03); d_mul(&t3, &t3, &n03); d_add(&t2, &t2, &t3); }
    d_scale(&t2, &A0T, &t2); d_mul(&t2, &t2, &B0); d_add(&row[2], &t1, &t2);
    d_scale(&t1, &A1, &eta); d_sub(&t1, &t1, &B1); d_mul(&t1, &v12q, &t1);
    if (two) d_mul(&t2, &n13, &s1); else { d_mul(&t2, &v12, &n13); d_times(&t2, &t2, 2); d_real(&t3, &p->t, &n13); d_mul(&t3, &t3, &n13); d_add(&t2, &t2, &t3); }
    d_scale(&t2, &A1T, &t2); d_mul(&t2, &t2, &B1); d_add(&row[3], &t1, &t2);
    dd bd, IB, l1, l0, l10, a3, b3, v13, d3, Nt, Kt, v03, q03, q13, W3x, md;
    cx X3; X3.r = x3; X3.i = a_const(0);
    d_addc(&bd, &eta, 1);
    d_real(&t1, &x3, &eta); d_add(&t1, &W3, &t1); d_i(&IB, &t1);
    d_add(&l1, &bd, &IB); d_sub(&l0, &bd, &IB); d_times(&l10, &IB, 2);
    d_mul(&a3, &v02q, &v02); d_mul(&b3, &v12q, &v12);
    d_real(&t1, &p->t, &n13); d_add(&v13, &v12, &t1); d_real(&t1, &p->t, &n03); d_add(&v03, &v02, &t1);
    d_mul(&t1, &l1, &a3); d_mul(&t2, &l0, &b3); d_sub(&Nt, &t1, &t2);
    if (two) {
        d_mul(&t1, &v03, &v03); d_mul(&t2, &v03, &v02); d_sub(&t1, &t1, &t2); d_add(&q03, &t1, &v02q);
        d_mul(&t1, &v13, &v13); d_mul(&t2, &v13, &v12); d_sub(&t1, &t1, &t2); d_add(&q13, &t1, &v12q);
        d_mul(&t1, &s, &q03); d_mul(&t1, &l1, &t1); d_mul(&t2, &s1, &q13); d_mul(&t2, &l0, &t2); d_sub(&t3, &t1, &t2);
    } else {                                    /* the difference quotient 3 v^2 n + 3 v t n^2 + t^2 n^3 for v02, n03 and for v12, n13 */
        af t2q = a_mul(&p->t, &p->t);
        d_mul(&t1, &v02q, &n03); d_times(&t1, &t1, 3); d_real(&t2, &p->t, &v02); d_mul(&t2, &t2, &n03); d_mul(&t2, &t2, &n03); d_times(&t2, &t2, 3); d_add(&t1, &t1, &t2);
        d_real(&t2, &t2q, &n03); d_mul(&t2, &t2, &n03); d_mul(&t2, &t2, &n03); d_add(&q03, &t1, &t2);
        d_mul(&t1, &v12q, &n13); d_times(&t1, &t1, 3); d_real(&t2, &p->t, &v12); d_mul(&t2, &t2, &n13); d_mul(&t2, &t2, &n13); d_times(&t2, &t2, 3); d_add(&t1, &t1, &t2);
        d_real(&t2, &t2q, &n13); d_mul(&t2, &t2, &n13); d_mul(&t2, &t2, &n13); d_add(&q13, &t1, &t2);
        d_mul(&t1, &l1, &q03); d_mul(&t2, &l0, &q13); d_sub(&t3, &t1, &t2);
    }
    W3x = W3; W3x.z = c_sub(&W3.z, &X3); W3x.s = c_sub(&W3.s, &X3);                    /* W3 - x3 */
    d_mul(&md, &a3, &l10); d_sub(&md, &md, &Nt);                                       /* a3 l10 - Nt */
    af tt = a_mul(&p->t, &p->t); tt = a_mul(&tt, &p->t);
    dd num, den; cx M; int k6 = kp ? 5 : 6;
    if (kp) {
        d_times(&t1, &Nt, 2); d_sub(&row[4], &t3, &t1);
        d_mul(&den, &l1, &md);
        d_sub(&t1, &Nt, &l10); d_mul(&t1, &W3x, &t1); d_times(&num, &t1, 2);
        products k; products_of(p, &k);
        if (!c_div(&M, &k.num, &k.den)) return 0;
        af f = a_mul(&tt, &M.r);
        d_real(&t1, &f, &den); d_add(&row[5], &t1, &num);
    } else {
        d_mul(&t1, &v13, &v13); d_mul(&d3, &t1, &v13);
        d_mul(&t1, &l10, &a3); d_mul(&t1, &t1, &d3); d_times(&t1, &t1, 2);
        d_add(&t2, &a3, &d3); d_addc(&t2, &t2, -1); d_mul(&t2, &Nt, &t2); d_times(&t2, &t2, 2); d_sub(&Kt, &t1, &t2);
        dd tq, tail; d_real(&tq, &tt, &Q); d_mul(&tail, &tq, &Kt);
        if (two) { d_times(&t1, &l10, 2); d_sub(&t1, &t3, &t1); d_add(&row[4], &t1, &tail); } else row[4] = t3;
        d_sub(&t1, &Nt, &l10); d_times(&t1, &t1, 2); d_add(&row[5], &t1, &tail);
        if (ch == 'R') {
            dd c3d; d_mul(&t1, &v03, &v03); d_mul(&c3d, &t1, &v03);
            t1 = W2; q.r = p->x2; q.i = a_const(0); d_cminus(&t1, &q, &W2); d_mul(&den, &md, &t1);
            d_mul(&t1, &c3d, &l10); d_sub(&t1, &t1, &Nt); d_mul(&num, &t1, &W3x);
        } else if (ch == 'S') {
            d_mul(&t1, &Nt, &tq); d_sub(&t1, &l10, &t1); d_real(&den, &p->t, &t1);
            q.r = p->x2; q.i = a_const(0); d_cminus(&t1, &q, &W2); d_sub(&t2, &b3, &a3); d_mul(&t1, &t1, &t2); d_mul(&t1, &t1, &tq); d_times(&num, &t1, 2);
        } else {
            d_mul(&t1, &Q, &W3x); d_mul(&num, &t1, &Kt);
            d_mul(&den, &l1, &md);
        }
        if (!c_div(&M, &num.z, &den.z)) return 0;
        d_real(&t1, &M.r, &den); d_sub(&row[6], &t1, &num);
    }
    int R = k6 + 1;
    for (int k = 0; k < R; k++) {
        cx D[7], c[7];
        for (int j = 0; j < 7; j++) D[j] = row[k].m >> j & 1 ? row[k].d[j] : c_const(0, 0);
        q = c_muli(&D[0]); c[0] = c_imul(&q, 2);
        c[1] = c_sub(&D[1], &D[2]); q = c_add(&D[1], &D[2]); c[2] = c_muli(&q);
        c[3] = c_sub(&D[3], &D[4]); q = c_add(&D[3], &D[4]); c[4] = c_muli(&q);
        q = c_muli(&D[5]); c[5] = c_imul(&q, 2); q = c_muli(&D[6]); c[6] = c_imul(&q, 2);
        for (int j = 0; j < n; j++) { A[k][j] = c[j].r; A[R + k][j] = c[j].i; }
    }
    *nr = 2 * R; *nu = n;
    return 1;
}

/* ------------------------------------------------------------------ left inverse of the centres of A, rounded at 2^40 */
static int inverse_of_centres(af A[14][7], int nr, int nu, wide C[7][14]) {
    double a[14][7], b[14][14];
    for (int i = 0; i < nr; i++) { for (int j = 0; j < nu; j++) a[i][j] = A[i][j].c; for (int j = 0; j < nr; j++) b[i][j] = i == j; }
    for (int k = 0; k < nu; k++) {
        double s = 0, v[14], h;
        for (int i = k; i < nr; i++) s += a[i][k] * a[i][k];
        s = sqrt(s);
        if (!(s > 0)) return 0;
        for (int i = k; i < nr; i++) v[i] = a[i][k];
        v[k] += a[k][k] >= 0 ? s : -s;
        h = 0; for (int i = k; i < nr; i++) h += v[i] * v[i];
        for (int j = k; j < nu; j++) { double t = 0; for (int i = k; i < nr; i++) t += v[i] * a[i][j]; t = 2 * t / h; for (int i = k; i < nr; i++) a[i][j] -= t * v[i]; }
        for (int j = 0; j < nr; j++) { double t = 0; for (int i = k; i < nr; i++) t += v[i] * b[i][j]; t = 2 * t / h; for (int i = k; i < nr; i++) b[i][j] -= t * v[i]; }
    }
    for (int j = 0; j < nr; j++) for (int i = nu - 1; i >= 0; i--) {
        double t = b[i][j];
        for (int l = i + 1; l < nu; l++) t -= a[i][l] * b[l][j];
        b[i][j] = t / a[i][i];
        if (!(fabs(b[i][j]) < 1e20)) return 0;
    }
    for (int i = 0; i < nu; i++) for (int j = 0; j < nr; j++) C[i][j] = (wide)rint(b[i][j] * S40);
    return 1;
}

/* A nearly singular matrix has one long row in C, and an error of that row comes back in every other row in the ratio of their
   products with it.  So the longest row is corrected first, and what it was wrong by is carried over before the others are looked at. */
static int longest_row(int nr, int nu, wide C[7][14], double ratio[7]) {
    double p[7], m = -1; int l = 0;
    for (int i = 0; i < nu; i++) { p[i] = 0; for (int j = 0; j < nr; j++) p[i] += (double)C[i][j] * (double)C[i][j]; if (p[i] > m) { m = p[i]; l = i; } }
    for (int i = 0; i < nu; i++) { double s = 0; for (int j = 0; j < nr; j++) s += (double)C[i][j] * (double)C[l][j]; ratio[i] = m > 0 ? s / m : 0; }
    return l;
}

/* weights: 30 steps of the power iteration on the bounds of |1 - C A|, rounded at 2^30 */
static void weights(af A[14][7], int nr, int nu, wide C[7][14], int64_t w[7]) {
    double M[7][7], x[7], y[7];
    for (int i = 0; i < nu; i++) for (int j = 0; j < nu; j++) {
        double c = i == j, g[NG] = { 0 }, e = 0, s = 0;
        for (int k = 0; k < nr; k++) if (C[i][k]) {
            double m = (double)C[i][k] / S40;
            c -= A[k][j].c * m;
            for (int l = 0; l < NG; l++) g[l] -= A[k][j].g[l] * m;
            e += A[k][j].e * fabs(m) + 8 * U56;
        }
        for (int l = 0; l < NG; l++) s += fabs(g[l]);
        M[i][j] = fabs(c) + s + e;
    }
    for (int i = 0; i < nu; i++) x[i] = 1;
    for (int it = 0; it < 30; it++) {
        double m = 0;
        for (int i = 0; i < nu; i++) { double s = 0; for (int j = 0; j < nu; j++) s += M[i][j] * x[j]; y[i] = s + 1e-12; if (y[i] > m) m = y[i]; }
        for (int i = 0; i < nu; i++) x[i] = y[i] / m;
    }
    for (int i = 0; i < nu; i++) { double v = rint(x[i] * S30); w[i] = v >= 1 ? (int64_t)v : 1; }
}

/* ------------------------------------------------------------------ the weights of the leaves x and Z */
/* the five (x) or six (Z) real parts whose combination leaves out 0 */
static void parts_of_leaf(const point *p, int n, af *f) {
    products k; products_of(p, &k);
    cx tail, E, G, a, b, c;
    a = c_rmul(&p->t, &p->rt); a = cube(&a); tail = c_mul(&a, &k.Kt);
    if (p->roots == CLOSED) {
        a = cube(&p->v03); a = c_add(&a, &k.a3); a = c_mul(&k.l1, &a); b = c_add(&k.d3, &k.b3); b = c_mul(&k.l0, &b); E = c_sub(&a, &b);
        a = c_imul(&k.l10, 2); E = c_sub(&E, &a); a = c_imul(&tail, 2); E = c_add(&E, &a);
    } else if (p->roots == LARGE) {
        cx q0, q1;
        a = c_sq(&p->v03); b = c_mul(&p->v03, &p->v02); a = c_sub(&a, &b); b = c_sq(&p->v02); q0 = c_add(&a, &b);
        a = c_sq(&p->v13); b = c_mul(&p->v13, &p->v12); a = c_sub(&a, &b); b = c_sq(&p->v12); q1 = c_add(&a, &b);
        a = c_mul(&k.l1, &p->s03); a = c_mul(&a, &q0); b = c_mul(&k.l0, &p->s13); b = c_mul(&b, &q1); a = c_sub(&a, &b); a = c_rmul(&p->t, &a); E = c_neg(&a);
        a = c_imul(&k.l10, 2); E = c_sub(&E, &a); a = c_imul(&tail, 2); E = c_add(&E, &a);
    } else {
        cx tn = c_rmul(&p->t, &p->n03), q0, q1;
        a = c_sq(&p->v02); a = c_mul(&a, &p->n03); a = c_imul(&a, 3); b = c_mul(&p->v02, &tn); b = c_mul(&b, &p->n03); b = c_imul(&b, 3); a = c_add(&a, &b);
        b = c_sq(&tn); b = c_mul(&b, &p->n03); q0 = c_add(&a, &b); tn = c_rmul(&p->t, &p->n13);
        a = c_sq(&p->v12); a = c_mul(&a, &p->n13); a = c_imul(&a, 3); b = c_mul(&p->v12, &tn); b = c_mul(&b, &p->n13); b = c_imul(&b, 3); a = c_add(&a, &b);
        b = c_sq(&tn); b = c_mul(&b, &p->n13); q1 = c_add(&a, &b);
        a = c_mul(&k.l1, &q0); b = c_mul(&k.l0, &q1); E = c_sub(&a, &b);
    }
    G = c_sub(&k.Nt, &k.l10); G = c_add(&G, &tail);
    b = c_conj(&k.den); a = c_mul(&k.num, &b);
    f[0] = E.r; f[1] = E.i; f[2] = G.r; f[3] = G.i; f[4] = a.i;
    if (n == 6) {
        cx num, den;
        c = cube(&p->v03);
        a.r = a_sub(&p->x2, &p->W2.r); a.i = a_neg(&p->W2.i); b = c_sub(&k.l10, &k.Nt); a = c_mul(&a, &b); num = c_imul(&a, 2);
        a = c_mul(&c, &k.l10); a = c_sub(&a, &k.Nt); a = c_mul(&k.l1, &a); den = c_rmul(&p->t, &a);
        b = c_conj(&den); a = c_mul(&num, &b); f[5] = a.i;
    }
}
static int solve(int n, double M[6][6], double *x) {                                    /* elimination with row pivots; x holds the right side */
    for (int k = 0; k < n; k++) {
        int p = k; for (int i = k + 1; i < n; i++) if (fabs(M[i][k]) > fabs(M[p][k])) p = i;
        if (M[p][k] == 0) return 0;
        if (p != k) { for (int j = 0; j < n; j++) { double t = M[p][j]; M[p][j] = M[k][j]; M[k][j] = t; } double t = x[p]; x[p] = x[k]; x[k] = t; }
        for (int i = k + 1; i < n; i++) { double l = M[i][k] / M[k][k]; for (int j = k + 1; j < n; j++) M[i][j] -= l * M[k][j]; x[i] -= l * x[k]; }
    }
    for (int i = n - 1; i >= 0; i--) { double t = x[i]; for (int j = i + 1; j < n; j++) t -= M[i][j] * x[j]; x[i] = t / M[i][i]; }
    return 1;
}
static int whole_weights(int n, const double *x, int64_t *w) {                         /* the largest one becomes 2^24 */
    double m = 0; for (int j = 0; j < n; j++) if (fabs(x[j]) > m) m = fabs(x[j]);
    if (!(m > 0) || !(m < 1e300)) return 0;
    for (int j = 0; j < n; j++) w[j] = (int64_t)rint(x[j] / m * 16777216.0);
    return 1;
}
/* the rows of the linear program: the slopes in every coordinate that occurs, then the unit rows */
static int rows_of(const af *f, int n, double R[12][6]) {
    int N = 0;
    for (int k = 0; k < NG; k++) { int any = 0; for (int j = 0; j < n; j++) { R[N][j] = f[j].g[k]; any |= f[j].g[k] != 0; } N += any; }
    for (int i = 0; i < n; i++, N++) for (int j = 0; j < n; j++) R[N][j] = i == j;
    return N;
}
static int corner(const af *f, int n, double R[12][6], const int *S, int64_t *w) {     /* sum w f(centre) = 1 and the n - 1 rows S are 0 */
    double M[6][6], x[6] = { 1 };
    for (int j = 0; j < n; j++) M[0][j] = f[j].c;
    for (int i = 1; i < n; i++) for (int j = 0; j < n; j++) M[i][j] = R[S[i - 1]][j];
    return solve(n, M, x) && whole_weights(n, x, w);
}
static long choose(int n, int k) { long r = 1; if (k < 0 || k > n) return 0; for (int i = 1; i <= k; i++) r = r * (n - k + i) / i; return r; }
static int corner_number(int N, int k, long idx, int *S) {                             /* the idx-th choice of k rows out of N, in the order of the alphabet */
    for (int i = 0, a = 0; i < k; i++, a++) { for (;; a++) { long c = choose(N - a - 1, k - i - 1); if (a >= N) return 0; if (idx < c) break; idx -= c; } S[i] = a; }
    return 1;
}
static int least_squares(const af *f, int n, int which, int64_t *w) {
    static const double MU[4] = { 1e-9, 1e-6, 1e-3, 1e-1 };
    double M[6][6], x[6], s = 0;
    for (int j = 0; j < n; j++) for (int k = 0; k < NG; k++) if (fabs(f[j].g[k]) > s) s = fabs(f[j].g[k]);
    if (s < 1e-300) s = 1e-300;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { double t = 0; for (int k = 0; k < NG; k++) t += f[i].g[k] * f[j].g[k]; if (i == j) { t += f[i].e * f[i].e; t += MU[which] * s * s; } M[i][j] = t; }
    for (int j = 0; j < n; j++) x[j] = f[j].c;
    return solve(n, M, x) && whole_weights(n, x, w);
}

/* ------------------------------------------------------------------ boxes and tree letters */
static const char LETTERS[] = "onmxLKPqZRNOMXQS";                                      /* codes 6, 7, 8, ... */
static int code_of(char c) { if (c >= '0' && c <= '9') return c - '0'; const char *p = strchr(LETTERS, c); if (!p || !c) die("unknown letter in a tree", ""); return 6 + (int)(p - LETTERS); }
static int is_lock(char c) { return c == 'L' || c == 'K' || c == 'R' || c == 'P' || c == 'S'; }
static int n_weights(char c) { return c == 'x' || c == 'X' ? 5 : c == 'Z' ? 6 : 0; }
static void halves(const int64_t *b, int k, int64_t *lo, int64_t *hi) {
    int64_t h = b[2 * k + 1] / 2;
    memcpy(lo, b, 96); memcpy(hi, b, 96);
    lo[2 * k] -= h; hi[2 * k] += h; lo[2 * k + 1] = hi[2 * k + 1] = h;
}

/* walks a tree in preorder and calls f(letter, box) at every leaf */
typedef void (*leaf_call)(void *arg, char ch, const int64_t *box);
static const char *walk_tree(const char *s, const int64_t *root, leaf_call f, void *arg) {
    static int64_t st[4096][12]; int n = 1;
    memcpy(st[0], root, 96);
    while (n) {
        int64_t b[12]; memcpy(b, st[--n], 96);
        char c = *s++;
        if (c >= '0' && c <= '5') {
            if (n + 2 > 4096) die("tree too deep", "");
            halves(b, c - '0', st[n + 1], st[n]); n += 2;
        } else if (!c) die("tree ends too early", ""); else f(arg, c, b);
    }
    return s;
}

/* ------------------------------------------------------------------ growing text and packed whole numbers */
typedef struct { char *p; size_t n, cap; } text;
static void t_room(text *t, size_t k) { if (t->n + k + 1 > t->cap) { t->cap = 2 * t->cap + k + 4096; t->p = need(realloc(t->p, t->cap)); } }
static void t_put(text *t, const char *s) { size_t k = strlen(s); t_room(t, k); memcpy(t->p + t->n, s, k + 1); t->n += k; }
static void t_num(text *t, long v) { char b[32]; snprintf(b, sizeof b, "%ld", v); t_put(t, b); }

typedef struct { unsigned char *b; size_t pos, cap; } bits;                            /* little end first */
static void b_put(bits *w, uwide u) {
    uint64_t top = (uint64_t)(u >> 64), low = (uint64_t)u;
    int len = top ? 128 - __builtin_clzll(top) : low ? 64 - __builtin_clzll(low) : 0;
    if (w->pos / 8 + 24 > w->cap) { size_t o = w->cap; w->cap = 2 * w->cap + 4096; w->b = need(realloc(w->b, w->cap)); memset(w->b + o, 0, w->cap - o); }
    for (int part = 0; part < 2; part++) {
        uwide v = part ? u : (uwide)len + 1; int k = part ? len : 8;
        while (k > 0) { int o = w->pos & 7, m = 8 - o < k ? 8 - o : k; w->b[w->pos >> 3] |= (unsigned char)((v & ((1u << m) - 1)) << o); v >>= m; w->pos += m; k -= m; }
    }
}
static uwide zig(wide v) { return v >= 0 ? 2 * (uwide)v : 2 * (uwide)-(v + 1) + 1; }
static void t_hex(text *t, bits *w) {
    static const char H[] = "0123456789abcdef";
    size_t n = (w->pos + 7) / 8; while (n && !w->b[n - 1]) n--;
    t_room(t, 2 * n + 2); t->p[t->n++] = '0'; t->p[t->n++] = 'x';
    for (size_t i = n; i-- > 0;) { if (i + 1 < n || w->b[i] >> 4) t->p[t->n++] = H[w->b[i] >> 4]; t->p[t->n++] = H[w->b[i] & 15]; }
    t->p[t->n] = 0; memset(w->b, 0, n); w->pos = 0;
}

/* ------------------------------------------------------------------ one slice and one module */
typedef struct { char *name, *edition, *words[3], *top; block B; int64_t root[12]; int nm; int64_t (*mbox)[12]; } slice;
typedef struct { int num; char *msk, *trees, *wt, *cor; } module;                      /* the four fields of a module, as in the table */

static void leaf_mbox(void *arg, char ch, const int64_t *b) { slice *S = arg; if (ch != '9') die("bad top of the tree", S->name); memcpy(S->mbox[S->nm++], b, 96); }
static void boxes_of_modules(slice *S) {
    size_t n = 0; for (char *p = S->top; *p; p++) n += *p == '9';
    S->mbox = need(malloc((n + 1) * 96)); S->nm = 0;
    if (*walk_tree(S->top, S->root, leaf_mbox, S)) die("bad top of the tree", S->name);
}

/* gives the numbers of a leaf: C and w as computed, with the corrections of the table added */
typedef struct { const slice *S; bits *w; const char *wt, *cor; long gap; wide diff; } filler;
static void next_correction(filler *f) {
    const char *p = f->cor; char *e;
    while (*p == ' ') p++;
    if (!*p) { f->gap = -1; f->cor = p; return; }
    f->gap = strtol(p, &e, 10); p = e;
    int neg = *p == '-'; if (*p != '-' && *p != '+') die("bad correction in", f->S->name);
    p++; f->diff = 1;
    if (*p >= '0' && *p <= '9') for (f->diff = 0; *p >= '0' && *p <= '9'; p++) f->diff = 10 * f->diff + (*p - '0');
    if (neg) f->diff = -f->diff;
    f->cor = p;
}
static wide corrected(filler *f, wide v) { if (f->gap == 0) { v += f->diff; next_correction(f); } else if (f->gap > 0) f->gap--; return v; }
static int computed(const slice *S, char ch, const int64_t *box, af A[14][7], int *nr, int *nu, wide C[7][14]) {
    point p;
    *nr = ch == 'P' ? 12 : 14; *nu = ch == 'K' || ch == 'R' ? 7 : 6;
    if (point_of_box(&p, &S->B, box) && matrix_of_leaf(ch, &p, A, nr, nu) && inverse_of_centres(A, *nr, *nu, C)) return 1;
    memset(C, 0, 7 * 14 * sizeof(wide));                                                          /* no value: the table holds the whole numbers */
    return 0;
}
static void leaf_numbers(void *arg, char ch, const int64_t *box) {
    filler *f = arg; int k = n_weights(ch);
    if (k) {                                                                           /* one word: 17   17:0,1,0,0,0   r2   =5,6,7,8,9 */
        const char *q = f->wt; char *e; int64_t v[6] = { 0 }; int more = 1;
        while (*q == ' ') q++;
        if (!*q) die("weights missing in", f->S->name);
        if (*q != '=') {
            point p; af part[6]; double R[12][6]; int S[5], ok, r = *q == 'r';
            long c = strtol(q + r, &e, 10); q = e;
            ok = point_of_box(&p, &f->S->B, box);
            if (ok) parts_of_leaf(&p, k, part);
            if (!ok || !(r ? least_squares(part, k, c & 3, v) : corner_number(rows_of(part, k, R), k - 1, c, S) && corner(part, k, R, S, v))) die("no weights for a leaf of", f->S->name);
            more = *q == ':';
        }
        if (more) { q++; for (int i = 0; i < k; i++) { v[i] += strtoll(q, &e, 10); if (e == q) die("weights missing in", f->S->name); q = e + (*e == ','); } }
        f->wt = q;
        b_put(f->w, 0); b_put(f->w, k);
        for (int i = 0; i < k; i++) b_put(f->w, zig(v[i]));
    } else if (is_lock(ch)) {
        af A[14][7]; int nr, nu; wide C[7][14]; int64_t w[7] = { 0 };
        int ok = computed(f->S, ch, box, A, &nr, &nu, C);
        b_put(f->w, ch == 'P' ? 2 : 1); b_put(f->w, nu);
        double ratio[7]; wide off[14]; int l = longest_row(nr, nu, C, ratio);
        for (int j = 0; j < nr; j++) { wide v = corrected(f, C[l][j]); off[j] = v - C[l][j]; C[l][j] = v; }
        for (int i = 0; i < nu; i++) if (i != l) for (int j = 0; j < nr; j++) C[i][j] = corrected(f, C[i][j] + (wide)rint(ratio[i] * (double)off[j]));
        for (int i = 0; i < nu; i++) for (int j = 0; j < nr; j++) b_put(f->w, zig(C[i][j]));
        if (ok) weights(A, nr, nu, C, w);
        for (int i = 0; i < nu; i++) b_put(f->w, zig(corrected(f, w[i])));
    }
}

typedef struct { int64_t (*box)[12]; int n; } shards;
static void leaf_shard(void *arg, char ch, const int64_t *b) { shards *h = arg; if (ch != '9') die("bad skeleton", ""); memcpy(h->box[h->n++], b, 96); }

/* the text of a module; fill = the function that puts the numbers of a leaf behind the codes */
static void module_text(text *t, const slice *S, const module *M, leaf_call fill, void *arg, bits *w) {
    char m[16], line[512]; shards h; size_t n = 0;
    if (M->num >= S->nm) die("no such module in", S->name);
    snprintf(m, sizeof m, "%d", M->num);
    for (char *p = M->msk; *p; p++) n += *p == '9';
    h.box = need(malloc((n + 1) * 96)); h.n = 0;
    if (*walk_tree(M->msk, S->mbox[M->num], leaf_shard, &h)) die("bad skeleton in", S->name);
    char *tr = need(strdup(M->trees)), **sh = need(malloc((n + 1) * sizeof *sh)), *p = tr;
    for (size_t j = 0; j < n; j++) { sh[j] = p; if (j + 1 < n) { p = strchr(p, ','); if (!p) die("shards missing in", S->name); *p++ = 0; } }
    snprintf(line, sizeof line, "import %sBlk%s\nset_option maxRecDepth 100000\nset_option Elab.async false\n\nnamespace %s\nopen BwF\n\n", S->name, S->edition, S->name); t_put(t, line);
    snprintf(line, sizeof line, "noncomputable def MD%s : List Nat := [", m); t_put(t, line);
    for (size_t j = 0; j < n; j++) {
        if (j) t_put(t, ", ");
        for (int k = 0; k < 12; k++) b_put(w, zig(h.box[j][k]));
        b_put(w, strlen(sh[j]));
        for (char *q = sh[j]; *q; q++) b_put(w, code_of(*q));
        if (*walk_tree(sh[j], h.box[j], fill, arg)) die("bad subtree in", S->name);
        t_hex(t, w);
    }
    snprintf(line, sizeof line, "]\nnoncomputable def MSK%s : List Nat := [", m); t_put(t, line);
    for (char *q = M->msk; *q; q++) { if (q > M->msk) t_put(t, ", "); t_num(t, *q - '0'); }
    snprintf(line, sizeof line, "]\n#print \"MARK msk%s 0\"\ntheorem msk%s : skelOk MSK%s MBOX%s (MD%s.map shardBox) = true := by decide +kernel\n", m, m, m, m, m); t_put(t, line);
    for (size_t j = 0; j < n; j++) {
        long cnt[128] = { 0 };
        for (char *q = sh[j]; *q; q++) if (*q > '9') cnt[(int)*q]++;
        snprintf(line, sizeof line, "#print \"MARK s%s_%zu ", m, j); t_put(t, line);
        for (int c = 'A'; c <= 'z'; c++) if (cnt[c]) { char x[2] = { (char)c, 0 }; t_put(t, x); t_num(t, cnt[c]); }
        snprintf(line, sizeof line, "\"\ntheorem s%s_%zu : %s BLK (MD%s.getD %zu 0) = true := by decide +kernel\n", m, j, S->words[0], m, j); t_put(t, line);
    }
    snprintf(line, sizeof line, "#print \"MARK mod%s 0\"\ntheorem mod%s : %s BLK MBOX%s MSK%s MD%s :=\n  \xe2\x9f\xa8msk%s, %s BLK MD%s %zu rfl \xe2\x9f\xa8", m, m, S->words[1], m, m, m, m, S->words[2], m, n); t_put(t, line);
    for (size_t j = 0; j < n; j++) { snprintf(line, sizeof line, "s%s_%zu, ", m, j); t_put(t, line); }
    snprintf(line, sizeof line, "trivial\xe2\x9f\xa9\xe2\x9f\xa9\n\nend %s\n", S->name); t_put(t, line);
    free(h.box); free(tr); free(sh);
}

/* ------------------------------------------------------------------ table and program */
#ifndef LOCK_TREE_PARTS_ONLY
static char *file_text(const char *path) {
    FILE *f = fopen(path, "rb"); text t = { 0 }; size_t k;
    if (!f) die("cannot read", path);
    do { t_room(&t, 1 << 20); k = fread(t.p + t.n, 1, 1 << 20, f); t.n += k; } while (k);
    if (ferror(f)) die("cannot read", path);
    fclose(f); t.p[t.n] = 0; return t.p;
}
static char *word(char **p) { char *s = *p; while (*s == ' ') s++; char *e = s; while (*e && *e != ' ') e++; if (*e) *e++ = 0; *p = e; return s; }
static void whole(int64_t *v, int n, char *p, const char *what) { for (int i = 0; i < n; i++) { char *e; v[i] = strtoll(p, &e, 10); if (e == p) die("numbers missing in the line", what); p = e; } }

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: lock_tree TABLE OUTDIR [MODULE ...]\n"); return 2; }
    slice S; memset(&S, 0, sizeof S);
    size_t cap = 1024, nm = 0; module *M = need(calloc(cap, sizeof *M));
    char *p = file_text(argv[1]);
    while (*p) {
        char *e = strchr(p, '\n'); if (!e) die("last line without an end in", argv[1]);
        *e = 0; char *q = p, *k = word(&q);
        if (!strcmp(k, "slice")) S.name = q;
        else if (!strcmp(k, "words")) { S.edition = word(&q); for (int i = 0; i < 3; i++) S.words[i] = word(&q); }
        else if (!strcmp(k, "block")) {                                                /* v02 centre, n03 centre, radius of the n03 square */
            double v[5]; for (int i = 0; i < 5; i++) { char *z; v[i] = strtod(q, &z); if (z == q) die("numbers missing in the line", "block"); q = z; }
            S.B.v02c[0] = v[0] * U56; S.B.v02c[1] = v[1] * U56; S.B.n03c[0] = v[2] * U56; S.B.n03c[1] = v[3] * U56; S.B.rn03 = v[4] * U56;
        } else if (!strcmp(k, "roots")) S.B.roots = !strcmp(q, "closed") ? CLOSED : !strcmp(q, "large") ? LARGE : SMALL;
        else if (!strcmp(k, "root")) whole(S.root, 12, q, "root");
        else if (!strcmp(k, "top")) { S.top = q; boxes_of_modules(&S); }
        else if (!strcmp(k, "t")) {
            if (nm == cap) { M = need(realloc(M, 2 * cap * sizeof *M)); memset(M + cap, 0, cap * sizeof *M); cap *= 2; }
            M[nm].num = atoi(word(&q)); M[nm].msk = word(&q); M[nm].trees = word(&q); M[nm].wt = M[nm].cor = ""; nm++;
        } else if (!strcmp(k, "w") || !strcmp(k, "c")) {                               /* weights, corrections: only for modules that have them */
            int n = atoi(word(&q)); size_t lo = 0, hi = nm;
            while (lo < hi) { size_t c = (lo + hi) / 2; if (M[c].num < n) lo = c + 1; else hi = c; }
            if (lo == nm || M[lo].num != n) die("line for a module that is not there in", argv[1]);
            if (*k == 'w') M[lo].wt = q; else M[lo].cor = q;
        } else die("unknown line in", argv[1]);
        p = e + 1;
    }
    if (!S.name || !S.top || !S.edition) die("not a table:", argv[1]);
    text t = { 0 }; bits w = { 0 }; long done = 0;
    for (size_t i = 0; i < nm; i++) {
        char name[256], path[4096]; snprintf(name, sizeof name, "%sM%03d%s", S.name, M[i].num, S.edition);
        int want = argc == 3; for (int a = 3; a < argc; a++) want |= !strcmp(argv[a], name);
        if (!want) continue;
        filler f = { &S, &w, M[i].wt, M[i].cor, 0, 0 };
        next_correction(&f); t.n = 0;
        module_text(&t, &S, &M[i], leaf_numbers, &f, &w);
        if (f.gap >= 0) die("corrections left over in", name);
        done++;
        if (!strcmp(argv[2], "-")) { printf("%s %zu\n", name, t.n); if (fwrite(t.p, 1, t.n, stdout) != t.n) die("cannot write", name); continue; }
        snprintf(path, sizeof path, "%s/%s.lean", argv[2], name);
        FILE *o = fopen(path, "wb");
        if (!o || fwrite(t.p, 1, t.n, o) != t.n || fclose(o)) die("cannot write", path);
    }
    if (argc > 3 && done != argc - 3) die("a module is not in", argv[1]);
    return 0;
}
#endif

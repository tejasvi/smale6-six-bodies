/* follow.c: the numbers of one tree of boxes, when its shape is known.
   shape: preorder string, '/' = split into four quarters (sw se nw ne), else one character a leaf: '0' + 8 * mode + code (radius of the first pass) or 'a' + 8 * mode + code (radius of the second pass);
   mode 0 / 1 / 2 = constant / linear / quadratic approximate inverse; code = the test that settles the leaf (1 = real centre).
   A node: Newton step from the start value, a quadratic model of the six unknowns over the box out of the derivatives of the equations; a leaf keeps the model rounded to multiples of 2^-60, the approximate inverse
   of the Jacobian (cleared) and six radii; a split node gives its four quarters their start values. At the end the radii of neighbouring leaves are raised until one ball lies in the other along every common edge. */
#include "taylor.h"
#include <pthread.h>
int nm_eval_FJ(int what, tm2_t *F, tm2_t (*J)[6], const tm2_t *y, const tm2_t *m2, const tm2_t *m3, int chart, slong prec, tm2_scratch_t *sc);
int nm_newton(acb_t *y, const acb_t m2, const acb_t m3, int chart, int is_real, int steps, slong prec);
int nm_jnz(int chart, int k, int j);
typedef __int128 i128; typedef unsigned __int128 u128;
static const int D_M3[6] = { 2, 0, 2, 0, 1, 2 }, D_ZERO[6] = { 0, 0, 0, 0, 0, 0 };
typedef struct { mpz_t re, im; } zcint_t;
typedef struct { zcint_t c[6][6], Y[6][6][6]; } scratch_t;                                   /* working space for one leaf: c[term][unknown], Y[term][row][column] */
typedef struct { int chart, code, mode; i128 rad[6], c[6][6][2], Y[]; } leaf_t;               /* a leaf as it is kept: 2 to 8 KB */
typedef struct node { leaf_t *leaf; struct node *ch[4]; } node_t;                             /* 0 = sw, 1 = se, 2 = nw, 3 = ne */
static void node_free(node_t *n) { if (!n) return; if (n->leaf) free(n->leaf); else for (int k = 0; k < 4; k++) node_free(n->ch[k]); free(n); }
static _Thread_local int g_large = 0;                                                                       /* set when a number does not fit into 126 bits */
static i128 to_i128(const mpz_t v) { if (mpz_sizeinbase(v, 2) > 120) { g_large = 1; return 0; } u128 u = mpz_size(v) > 0 ? mpz_getlimbn(v, 0) : 0; if (mpz_size(v) > 1) u |= (u128)mpz_getlimbn(v, 1) << 64; return mpz_sgn(v) < 0 ? -(i128)u : (i128)u; }

/* Round arb midpoint * 2^60 to nearest mpz_t */
static void arb_to_scaled_mpz(mpz_t out, const arb_t x) {
    arf_t t; arf_init(t);
    arf_mul_2exp_si(t, arb_midref(x), 60);
    fmpz_t fz; fmpz_init(fz);
    arf_get_fmpz(fz, t, ARF_RND_NEAR);
    fmpz_get_mpz(out, fz);
    fmpz_clear(fz); arf_clear(t);
}

/* Round positive double * 2^60 UP to mpz_t */
static void double_ceil_scaled_mpz(mpz_t out, double v) {
    if (v <= 0.0) { mpz_set_ui(out, 1); return; }
    arf_t t; arf_init(t);
    arf_set_d(t, v);
    arf_mul_2exp_si(t, t, 60);
    fmpz_t fz; fmpz_init(fz);
    arf_get_fmpz(fz, t, ARF_RND_CEIL);
    fmpz_get_mpz(out, fz);
    if (mpz_cmp_ui(out, 1) < 0) mpz_set_ui(out, 1);
    fmpz_clear(fz); arf_clear(t);
}

static void acb_to_zcint(zcint_t *out, const acb_t z, int is_real) {
    arb_to_scaled_mpz(out->re, acb_realref(z));
    if (is_real) mpz_set_ui(out->im, 0);
    else arb_to_scaled_mpz(out->im, acb_imagref(z));
}

static void mpz_to_arb_scaled(arb_t out, const mpz_t v, slong prec) {
    fmpz_t fz; fmpz_init(fz);
    fmpz_set_mpz(fz, v);
    arb_set_fmpz(out, fz);
    arb_mul_2exp_si(out, out, -60);
    fmpz_clear(fz);
}

static void zcint_to_acb(acb_t out, const zcint_t *z, slong prec) {
    mpz_to_arb_scaled(acb_realref(out), z->re, prec);
    mpz_to_arb_scaled(acb_imagref(out), z->im, prec);
}

static double arb_ub_d_safe(const arb_t x) {
    mag_t m; mag_init(m);
    arb_get_mag(m, x);
    double v = mag_get_d(m);
    mag_clear(m);
    return v;
}

/* one-dimensional models on an edge: a0 + a1 t + a3 t^2 with rounding errors r, in units of 2^-60, exactly as the Lean check computes them */
typedef struct { i128 a0[2], a1[2], a3[2], r[2]; } edge_t;
static void edge_of(edge_t o[6], const leaf_t *L, int side) {                                 /* side 0 = west, 1 = east, 2 = south, 3 = north */
    for (int i = 0; i < 6; i++) for (int k = 0; k < 2; k++) { const i128 c0 = L->c[0][i][k], c1 = L->c[1][i][k], c2 = L->c[2][i][k], c3 = L->c[3][i][k], c4 = L->c[4][i][k], c5 = L->c[5][i][k]; o[i].r[k] = 0;
        if (side == 0) { o[i].a0[k] = c0 - c1 + c3; o[i].a1[k] = c2 - c4; o[i].a3[k] = c5; } else if (side == 1) { o[i].a0[k] = c0 + c1 + c3; o[i].a1[k] = c2 + c4; o[i].a3[k] = c5; }
        else if (side == 2) { o[i].a0[k] = c0 - c2 + c5; o[i].a1[k] = c1 - c4; o[i].a3[k] = c3; } else { o[i].a0[k] = c0 + c2 + c5; o[i].a1[k] = c1 + c4; o[i].a3[k] = c3; } } }
static void edge_half(edge_t o[6], const edge_t in[6], int right) {                           /* >> 2 rounds down, as in the check */
    for (int i = 0; i < 6; i++) for (int k = 0; k < 2; k++) { i128 a0 = in[i].a0[k], a1 = in[i].a1[k], a3 = in[i].a3[k]; o[i].a0[k] = (4 * a0 + (right ? 2 * a1 : -2 * a1) + a3) >> 2; o[i].a1[k] = (2 * a1 + (right ? 2 * a3 : -2 * a3)) >> 2; o[i].a3[k] = a3 >> 2; o[i].r[k] = in[i].r[k] + 3; } }
static i128 abs_i(i128 x) { return x < 0 ? -x : x; }
static i128 edge_dist(const edge_t *x, const edge_t *y) { i128 out = 0; for (int k = 0; k < 2; k++) { i128 d0 = x->a0[k] - y->a0[k], d1 = x->a1[k] - y->a1[k], d3 = x->a3[k] - y->a3[k], s = abs_i(d1) + x->r[k] + y->r[k], lo = d0, hi = d0; if (d3 < 0) lo += d3; else hi += d3; lo = abs_i(lo - s); hi = abs_i(hi + s); out += lo >= hi ? lo : hi; } return out; }
static int g_changed = 0;
static void pair(leaf_t *A, const edge_t a[6], leaf_t *B, const edge_t b[6]) {                /* A before B in the order sw, se, nw, ne: if neither ball lies in the other, B grows */
    i128 d[6]; int ab = 1, ba = 1; for (int i = 0; i < 6; i++) { d[i] = edge_dist(&a[i], &b[i]); if (d[i] + A->rad[i] > B->rad[i]) ab = 0; if (d[i] + B->rad[i] > A->rad[i]) ba = 0; }
    if (!ab && !ba) for (int i = 0; i < 6; i++) if (d[i] + A->rad[i] > B->rad[i]) { B->rad[i] = d[i] + A->rad[i]; g_changed = 1; } }
static void leaf_tree(leaf_t *A, const edge_t a[6], int horiz, node_t *t) { if (t->leaf) { edge_t b[6]; edge_of(b, t->leaf, horiz ? 2 : 0); pair(A, a, t->leaf, b); return; } edge_t h[6]; edge_half(h, a, 0); leaf_tree(A, h, horiz, t->ch[0]); edge_half(h, a, 1); leaf_tree(A, h, horiz, horiz ? t->ch[1] : t->ch[2]); }
static void tree_leaf(node_t *t, int horiz, leaf_t *B, const edge_t b[6]) { if (t->leaf) { edge_t a[6]; edge_of(a, t->leaf, horiz ? 3 : 1); pair(t->leaf, a, B, b); return; } edge_t h[6]; edge_half(h, b, 0); tree_leaf(horiz ? t->ch[2] : t->ch[1], horiz, B, h); edge_half(h, b, 1); tree_leaf(t->ch[3], horiz, B, h); }
static void edge_pair(node_t *a, node_t *b, int horiz) {
    if (a->leaf) { edge_t e[6]; edge_of(e, a->leaf, horiz ? 3 : 1); leaf_tree(a->leaf, e, horiz, b); }
    else if (b->leaf) { edge_t e[6]; edge_of(e, b->leaf, horiz ? 2 : 0); tree_leaf(a, horiz, b->leaf, e); }
    else if (horiz) { edge_pair(a->ch[2], b->ch[0], 1); edge_pair(a->ch[3], b->ch[1], 1); } else { edge_pair(a->ch[1], b->ch[0], 0); edge_pair(a->ch[3], b->ch[2], 0); } }
static void edges(node_t *t) { if (t->leaf) return; for (int q = 0; q < 4; q++) edges(t->ch[q]); edge_pair(t->ch[0], t->ch[1], 0); edge_pair(t->ch[0], t->ch[2], 1); edge_pair(t->ch[1], t->ch[3], 1); edge_pair(t->ch[2], t->ch[3], 0); }

/* the packed number of a leaf: 8 bits slot width W, then the slots chart, code, mode, and the integers zigzag-coded, W bits each */
static int g_n; static u128 g_s[3 + 72 + 6 + 432]; static uint64_t g_w[1100];
static u128 zig(i128 v) { return v >= 0 ? (u128)v << 1 : ((u128)-v << 1) - 1; }
static int bits(u128 x) { uint64_t h = x >> 64, l = x; return h ? 128 - __builtin_clzll(h) : l ? 64 - __builtin_clzll(l) : 0; }
static int terms(int mode) { return mode == 0 ? 1 : mode == 1 ? 3 : 6; }
static int pack(const leaf_t *L) { int n = 0; g_s[n++] = L->chart; g_s[n++] = L->code; g_s[n++] = L->mode; for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) for (int k = 0; k < 2; k++) g_s[n++] = zig(L->c[t][i][k]); for (int i = 0; i < 6; i++) g_s[n++] = zig(L->rad[i]); for (int i = 0; i < 72 * terms(L->mode); i++) g_s[n++] = zig(L->Y[i]);
    int W = 1; for (int i = 0; i < n; i++) { int b = bits(g_s[i]); if (b > W) W = b; } int nw = (8 + W * n + 63) / 64; memset(g_w, 0, 8 * (nw + 2)); g_w[0] = W;
    for (int i = 0; i < n; i++) { size_t p = 8 + (size_t)W * i; int k = p >> 6, sh = p & 63; g_w[k] |= (uint64_t)g_s[i] << sh; u128 r = sh ? g_s[i] >> (64 - sh) : g_s[i] >> 64; g_w[k + 1] |= (uint64_t)r; g_w[k + 2] |= (uint64_t)(r >> 64); }
    while (nw > 0 && !g_w[nw - 1]) nw--; g_n = nw; return nw; }
static uint64_t mix(uint64_t h, uint64_t x) { h ^= x; h *= 0x9E3779B97F4A7C15ull; return h ^ (h >> 32); }
static uint64_t hash_packed(void) { uint64_t h = 1469598103934665603ull; for (int k = 0; k < g_n; k++) h = mix(h, g_w[k]); return h; }
static uint32_t hash_cy(const leaf_t *L) { uint64_t h = 1469598103934665603ull; for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) for (int k = 0; k < 2; k++) { u128 z = zig(L->c[t][i][k]); h = mix(mix(h, (uint64_t)z), (uint64_t)(z >> 64)); } for (int i = 0; i < 72 * terms(L->mode); i++) { u128 z = zig(L->Y[i]); h = mix(mix(h, (uint64_t)z), (uint64_t)(z >> 64)); } return (uint32_t)(h ^ (h >> 32)); }

typedef struct { int chart, is_real, derive, nl, bad_hc, second; double minrad; const char *shape; size_t pos; const unsigned char *fp; char *flag; leaf_t **leaf; tm2_scratch_t *sc; const char *why; double (*rr)[13]; char *sure; size_t cut; struct task *task; int ntask, atask; } follow_t;   /* rr: both radii of a leaf when the flags are looked for */
static int radq_d(double R, double minrad) { double x = ceil(R * 0x1p60); if (x < 1) x = 1; if (minrad > 0 && x < minrad) x = minrad; int q = (int)lround(256 * log2(x)); return q > 65535 ? 65535 : q; }
static _Thread_local double g_ratio;   /* largest ratio new radius / first radius of the last leaf whose second radius was computed */
static int leaf_numbers(const acb_t y_mid_in[6], int64_t m2c_i, int64_t h2_i, int64_t m3c_i, int64_t h3_i, int chart, int is_real, slong prec, tm2_scratch_t *sc, scratch_t *out_leaf, acb_t quad_out[5][6], int model_only, int ym, double R0[6], double R1[6], int want_second, const uint16_t *q, double minrad) {   /* q: stored radii; the second radius is then computed only if the first does not give them */
    tm2_t m2_tm, m3_tm, im3_tm, m3_p[3], im3_p[3]; tm2_init(&m2_tm); tm2_init(&m3_tm); tm2_init(&im3_tm); for (int k = 0; k < 3; k++) { tm2_init(&m3_p[k]); tm2_init(&im3_p[k]); }
    tm2_zero(&m2_tm); arb_set_si(acb_realref(m2_tm.a[0]), m2c_i); arb_mul_2exp_si(acb_realref(m2_tm.a[0]), acb_realref(m2_tm.a[0]), -60); arb_set_si(acb_realref(m2_tm.a[1]), h2_i); arb_mul_2exp_si(acb_realref(m2_tm.a[1]), acb_realref(m2_tm.a[1]), -60);
    tm2_zero(&m3_tm); arb_set_si(acb_realref(m3_tm.a[0]), m3c_i); arb_mul_2exp_si(acb_realref(m3_tm.a[0]), acb_realref(m3_tm.a[0]), -60); arb_set_si(acb_realref(m3_tm.a[2]), h3_i); arb_mul_2exp_si(acb_realref(m3_tm.a[2]), acb_realref(m3_tm.a[2]), -60);
    const int *DD = (chart >= 7) ? D_ZERO : D_M3; if (chart < 7 && !tm2_inv(&im3_tm, &m3_tm, prec)) return 0;
    tm2_set_si(&m3_p[0], 1); tm2_set(&m3_p[1], &m3_tm); tm2_sq_s(&m3_p[2], &m3_tm, prec, sc); tm2_set_si(&im3_p[0], 1); tm2_set(&im3_p[1], &im3_tm); tm2_sq_s(&im3_p[2], &im3_tm, prec, sc);
    tm2_t y0[6], y_lin[6], y_quad[6], U_tm[6], F0[6], F1[6], Fq[6], J0[6][6], Jq[6][6], J_U[6][6], Y_tm[6][6], Y_lean[6][6], Y_try[6][6];
    for (int i = 0; i < 6; i++) { tm2_init(&y0[i]); tm2_init(&y_lin[i]); tm2_init(&y_quad[i]); tm2_init(&U_tm[i]); tm2_init(&F0[i]); tm2_init(&F1[i]); tm2_init(&Fq[i]); acb_t tmp; acb_init(tmp); acb_set_mid(tmp, y_mid_in[i], is_real); tm2_set_acb(&y0[i], tmp); acb_clear(tmp);
        for (int j = 0; j < 6; j++) { tm2_init(&J0[i][j]); tm2_init(&Jq[i][j]); tm2_init(&J_U[i][j]); tm2_init(&Y_tm[i][j]); tm2_init(&Y_lean[i][j]); tm2_init(&Y_try[i][j]); } }
    int ok = 0; acb_mat_t Jc, Yc, Jm[5], Ym[5], tmpM, tmpM2, vF, vA[5]; acb_mat_init(Jc, 6, 6); acb_mat_init(Yc, 6, 6); acb_mat_init(tmpM, 6, 6); acb_mat_init(tmpM2, 6, 6); acb_mat_init(vF, 6, 1); for (int k = 0; k < 5; k++) { acb_mat_init(Jm[k], 6, 6); acb_mat_init(Ym[k], 6, 6); acb_mat_init(vA[k], 6, 1); }
    tm2_level = 1; int e0ok = nm_eval_FJ(2, F0, J0, y0, &m2_tm, &m3_tm, chart, prec, sc); tm2_level = 0; if (!e0ok) goto cleanup;
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) acb_set_mid(acb_mat_entry(Jc, i, j), J0[i][j].a[0], is_real);
    if (!acb_mat_inv(Yc, Jc, prec)) goto cleanup;
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) acb_set_mid(acb_mat_entry(Yc, i, j), acb_mat_entry(Yc, i, j), is_real);
    for (int k = 0; k < 2; k++) { for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vF, i, 0), F0[i].a[k + 1], is_real); acb_mat_mul(vA[k], Yc, vF, prec); acb_mat_neg(vA[k], vA[k]); for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vA[k], i, 0), acb_mat_entry(vA[k], i, 0), is_real); }
    for (int i = 0; i < 6; i++) { tm2_zero(&y_lin[i]); acb_set_mid(y_lin[i].a[0], y_mid_in[i], is_real); acb_set(y_lin[i].a[1], acb_mat_entry(vA[0], i, 0)); acb_set(y_lin[i].a[2], acb_mat_entry(vA[1], i, 0)); }
    tm2_level = 1; e0ok = nm_eval_FJ(1, F1, J0, y_lin, &m2_tm, &m3_tm, chart, prec, sc); tm2_level = 0; if (!e0ok) goto cleanup;
    for (int k = 2; k < 5; k++) { for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vF, i, 0), F1[i].a[k + 1], is_real); acb_mat_mul(vA[k], Yc, vF, prec); acb_mat_neg(vA[k], vA[k]); for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vA[k], i, 0), acb_mat_entry(vA[k], i, 0), is_real); }
    for (int i = 0; i < 6; i++) { tm2_zero(&y_quad[i]); acb_set_mid(y_quad[i].a[0], y_mid_in[i], is_real); for (int k = 0; k < 5; k++) { acb_set(y_quad[i].a[k + 1], acb_mat_entry(vA[k], i, 0)); acb_set(quad_out[k][i], acb_mat_entry(vA[k], i, 0)); } }
    if (model_only) { ok = 1; goto cleanup; }
    for (int i = 0; i < 6; i++) { for (int t = 0; t < 6; t++) { acb_to_zcint(&out_leaf->c[t][i], y_quad[i].a[t], is_real); zcint_to_acb(y_quad[i].a[t], &out_leaf->c[t][i], prec); } arb_zero(y_quad[i].e); }
    if (!nm_eval_FJ(ym == 0 ? 1 : 3, Fq, Jq, y_quad, &m2_tm, &m3_tm, chart, prec, sc)) goto cleanup;
    int nk = ym == 0 ? 0 : ym == 1 ? 2 : 5;
    for (int k = 0; k < nk; k++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) acb_set_mid(acb_mat_entry(Jm[k], i, j), Jq[i][j].a[k + 1], is_real);
    if (ym >= 1) { acb_mat_mul(tmpM, Jm[0], Yc, prec); acb_mat_mul(Ym[0], Yc, tmpM, prec); acb_mat_neg(Ym[0], Ym[0]); acb_mat_mul(tmpM, Jm[1], Yc, prec); acb_mat_mul(Ym[1], Yc, tmpM, prec); acb_mat_neg(Ym[1], Ym[1]); }
    if (ym == 2) { acb_mat_mul(tmpM, Jm[2], Yc, prec); acb_mat_mul(tmpM2, Jm[0], Ym[0], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(Ym[2], Yc, tmpM, prec); acb_mat_neg(Ym[2], Ym[2]);
        acb_mat_mul(tmpM, Jm[3], Yc, prec); acb_mat_mul(tmpM2, Jm[0], Ym[1], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(tmpM2, Jm[1], Ym[0], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(Ym[3], Yc, tmpM, prec); acb_mat_neg(Ym[3], Ym[3]);
        acb_mat_mul(tmpM, Jm[4], Yc, prec); acb_mat_mul(tmpM2, Jm[1], Ym[1], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(Ym[4], Yc, tmpM, prec); acb_mat_neg(Ym[4], Ym[4]); }
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { tm2_zero(&Y_tm[i][j]); acb_set_mid(Y_tm[i][j].a[0], acb_mat_entry(Yc, i, j), is_real); for (int k = 0; k < nk; k++) acb_set_mid(Y_tm[i][j].a[k + 1], acb_mat_entry(Ym[k], i, j), is_real);
        if (chart >= 7) tm2_set(&Y_lean[i][j], &Y_tm[i][j]); else tm2_mul_s(&Y_lean[i][j], &Y_tm[i][j], &im3_p[DD[j]], prec, sc); arb_zero(Y_lean[i][j].e); for (int t = 0; t < 6; t++) acb_to_zcint(&out_leaf->Y[t][i][j], Y_lean[i][j].a[t], is_real); }
    tm2_t Fq_lean[6]; for (int j = 0; j < 6; j++) { tm2_init(&Fq_lean[j]); if (chart >= 7) tm2_set(&Fq_lean[j], &Fq[j]); else tm2_mul_s(&Fq_lean[j], &Fq[j], &m3_p[DD[j]], prec, sc); }
    double y_abs[6], r0[6]; arb_t ta; arb_init(ta); for (int i = 0; i < 6; i++) { acb_abs(ta, y_mid_in[i], 53); double d = arb_ub_d_safe(ta); y_abs[i] = (d > 1e-12) ? d : 1e-12; }
    tm2_t s_tm, p_tm; tm2_init(&s_tm); tm2_init(&p_tm); int nterms = (ym == 0) ? 1 : ((ym == 1) ? 3 : 6);
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { tm2_zero(&Y_try[i][j]); for (int t = 0; t < nterms; t++) zcint_to_acb(Y_try[i][j].a[t], &out_leaf->Y[t][i][j], prec); }
    ok = 1;
    for (int i = 0; i < 6; i++) { tm2_zero(&s_tm); for (int j = 0; j < 6; j++) { tm2_mul_s(&p_tm, &Y_try[i][j], &Fq_lean[j], prec, sc); tm2_add(&s_tm, &s_tm, &p_tm, prec); } r0[i] = 2.0 * tm2_abs_ub(&s_tm, prec); if (!isfinite(r0[i])) { ok = 0; break; } R0[i] = fma(r0[i], 2.8, 1e-12 * y_abs[i]);   /* fused as in the compiled program that made our files */
     }
    if (ok && q) { int e = 0; for (int i = 0; i < 6; i++) { int d = q[i] - radq_d(R0[i], minrad); if (d >= -1 && d <= 1) e++; } want_second = e < 6; if (!want_second) R1[0] = -1; }
    if (ok && want_second) {
        for (int i = 0; i < 6; i++) { tm2_set(&U_tm[i], &y_quad[i]); arb_set_d(ta, R0[i]); arb_add(U_tm[i].e, U_tm[i].e, ta, prec); }
        if (!nm_eval_FJ(4, Fq, J_U, U_tm, &m2_tm, &m3_tm, chart, prec, sc)) ok = 2;
        if (ok == 1 && ym == 0) { arb_t ta2; arb_init(ta2); for (int ii = 0; ii < 6; ii++) for (int jj = 0; jj < 6; jj++) for (int t = 3; t < 6; t++) { acb_abs(ta2, J_U[ii][jj].a[t], prec); arb_add(J_U[ii][jj].e, J_U[ii][jj].e, ta2, prec); acb_zero(J_U[ii][jj].a[t]); } arb_clear(ta2); }
        if (ok == 1 && chart < 7) for (int k = 0; k < 6; k++) for (int j = 0; j < 6; j++) if (nm_jnz(chart, k, j)) tm2_mul_s(&J_U[k][j], &J_U[k][j], &m3_p[DD[k]], prec, sc);
        if (ok == 1) for (int i = 0; i < 6; i++) { double mr = 0.0; for (int j = 0; j < 6; j++) { tm2_set_si(&s_tm, (i == j) ? 1 : 0); for (int k = 0; k < 6; k++) { if (!nm_jnz(chart, k, j)) continue; tm2_mul_s(&p_tm, &Y_try[i][k], &J_U[k][j], prec, sc); tm2_sub(&s_tm, &s_tm, &p_tm, prec); } mr = fma(2.6 * tm2_abs_ub(&s_tm, prec), R0[j], mr); }
            double nx = r0[i] + mr; if (!isfinite(nx)) { ok = 2; break; } R1[i] = fma(y_abs[i], 1e-13, 2.2 * nx); { double rt = nx / R0[i]; if (i == 0 || rt > g_ratio) g_ratio = rt; } } }
    tm2_clear(&s_tm); tm2_clear(&p_tm); for (int j = 0; j < 6; j++) tm2_clear(&Fq_lean[j]); arb_clear(ta);
cleanup:
    tm2_clear(&m2_tm); tm2_clear(&m3_tm); tm2_clear(&im3_tm); for (int k = 0; k < 3; k++) { tm2_clear(&m3_p[k]); tm2_clear(&im3_p[k]); }
    acb_mat_clear(Jc); acb_mat_clear(Yc); acb_mat_clear(tmpM); acb_mat_clear(tmpM2); acb_mat_clear(vF); for (int k = 0; k < 5; k++) { acb_mat_clear(Jm[k]); acb_mat_clear(Ym[k]); acb_mat_clear(vA[k]); }
    for (int i = 0; i < 6; i++) { tm2_clear(&y0[i]); tm2_clear(&y_lin[i]); tm2_clear(&y_quad[i]); tm2_clear(&U_tm[i]); tm2_clear(&F0[i]); tm2_clear(&F1[i]); tm2_clear(&Fq[i]); for (int j = 0; j < 6; j++) { tm2_clear(&J0[i][j]); tm2_clear(&Jq[i][j]); tm2_clear(&J_U[i][j]); tm2_clear(&Y_tm[i][j]); tm2_clear(&Y_lean[i][j]); tm2_clear(&Y_try[i][j]); } }
    return ok; }

static i128 rad_i(double R, double minrad) { if (R <= 0) return minrad > 1 ? (i128)minrad : 1; double x = ceil(R * 0x1p60); i128 r = x < 1 ? 1 : (i128)x; if (minrad > 0 && r < (i128)minrad) r = (i128)minrad; return r; }
static void set_rad(leaf_t *L, const double R[6], double minrad) { for (int i = 0; i < 6; i++) L->rad[i] = rad_i(R[i], minrad); }
static int radq(i128 r) { double x = (double)r; int q = x >= 1 ? (int)lround(256 * log2(x)) : 0; return q > 65535 ? 65535 : q; }

/* a large tree is computed by several threads: the upper nodes first, every subtree with at most f->cut leaves becomes a task */
struct task { node_t *hole; acb_t y[6]; int64_t m2c, h2, m3c, h3; slong prec; size_t pos; int k; };
static size_t subtree_end(const char *s, size_t p, size_t *leaves) { size_t open = 1, n = 0; while (open && s[p]) if (s[p++] == '/') open += 3; else { open--; n++; } *leaves = n; return p; }
static node_t *follow_node(follow_t *f, const acb_t y_init[6], int64_t m2c_i, int64_t h2_i, int64_t m3c_i, int64_t h3_i, slong prec) {
    slong prec0 = prec; acb_t y_cur[6], m2a, m3a, quad[5][6], t1; acb_init(m2a); acb_init(m3a); acb_init(t1); int is_real = f->is_real, chart = f->chart; node_t *res = NULL;
    arb_set_si(acb_realref(m2a), m2c_i); arb_mul_2exp_si(acb_realref(m2a), acb_realref(m2a), -60); arb_zero(acb_imagref(m2a)); arb_set_si(acb_realref(m3a), m3c_i); arb_mul_2exp_si(acb_realref(m3a), acb_realref(m3a), -60); arb_zero(acb_imagref(m3a));
    for (int i = 0; i < 6; i++) { acb_init(y_cur[i]); acb_set(y_cur[i], y_init[i]); } for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_init(quad[k][i]);
    if (!nm_newton(y_cur, m2a, m3a, chart, is_real, 10, prec)) { prec = 128; if (!nm_newton(y_cur, m2a, m3a, chart, is_real, 12, prec)) { prec = 256; if (!nm_newton(y_cur, m2a, m3a, chart, is_real, 16, prec)) { f->why = "newton"; goto done; } } }
    if (f->cut) { size_t n, e = subtree_end(f->shape, f->pos, &n); if (n <= f->cut) { if (f->ntask == f->atask) { f->atask = f->atask ? 2 * f->atask : 256; f->task = realloc(f->task, f->atask * sizeof(struct task)); } struct task *t = &f->task[f->ntask++]; t->hole = res = (node_t *)calloc(1, sizeof(node_t));
        for (int i = 0; i < 6; i++) { acb_init(t->y[i]); acb_set(t->y[i], y_init[i]); } t->m2c = m2c_i; t->h2 = h2_i; t->m3c = m3c_i; t->h3 = h3_i; t->prec = prec0; t->pos = f->pos; t->k = f->nl; f->pos = e; f->nl += n; goto done; } }
    char ch = f->shape[f->pos]; if (!ch) { f->why = "shape too short"; goto done; } f->pos++; node_t *node = (node_t *)calloc(1, sizeof(node_t));
    if (ch != '/') { int code = ch >= 'a' ? ch - 'a' : ch - '0', second = ch >= 'a', ym = code >> 3; double R0[6], R1[6]; uint16_t stored[6]; static _Thread_local scratch_t S; static _Thread_local int init = 0; if (!init) { init = 1; for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) { mpz_init(S.c[t][i].re); mpz_init(S.c[t][i].im); for (int j = 0; j < 6; j++) { mpz_init(S.Y[t][i][j].re); mpz_init(S.Y[t][i][j].im); } } }
        int nt = terms(ym), k = f->nl++; leaf_t *L = (leaf_t *)malloc(sizeof(leaf_t) + sizeof(i128) * 72 * nt); node->leaf = L; if (f->derive) memcpy(stored, f->fp + 24 * (size_t)k + 12, 12); f->leaf[k] = L;
        int ok = leaf_numbers(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, prec, f->sc, &S, quad, 0, ym, R0, R1, second, f->derive ? stored : NULL, f->minrad); if (!ok || (!f->derive && second && ok != 1)) { f->why = "leaf"; node_free(node); goto done; }
        L->chart = chart; L->code = code & 7; L->mode = ym; for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) { L->c[t][i][0] = to_i128(S.c[t][i].re); L->c[t][i][1] = to_i128(S.c[t][i].im); } for (int t = 0; t < nt; t++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { L->Y[72 * t + 12 * i + 2 * j] = to_i128(S.Y[t][i][j].re); L->Y[72 * t + 12 * i + 2 * j + 1] = to_i128(S.Y[t][i][j].im); }
        if (g_large) { g_large = 0; f->why = "number above 2^120"; node_free(node); goto done; }
        set_rad(L, second ? R1 : R0, f->minrad);
        if (f->derive) { const unsigned char *p = f->fp + 24 * (size_t)k; uint32_t hc; uint16_t q[6]; memcpy(&hc, p + 8, 4); memcpy(q, p + 12, 12); if (hash_cy(L) != hc) f->bad_hc++;
            int e0 = 0, below = 1, have1 = 0, sure = 0; for (int i = 0; i < 6; i++) { int d = q[i] - radq(L->rad[i]); if (d >= -1 && d <= 1) e0++; if (d < -1) below = 0; }
            if (e0 < 6) { int e1 = 0, below1 = 1; have1 = ok == 1; if (ok == 1) { set_rad(L, R1, f->minrad); for (int i = 0; i < 6; i++) { int d = q[i] - radq(L->rad[i]); if (d >= -1 && d <= 1) e1++; if (d < -1) below1 = 0; } }
                /* a radius that no neighbour raised tells which pass it came from; a leaf raised in all six is decided afterwards by the limits of its tree */
                sure = ok != 1 || !below1 || !below || (e0 > 0) != (e1 > 0); if (ok == 1 && below1 && (!below || e1 > e0 || (e1 == e0 && !(g_ratio < 0.97)))) { second = 1; f->second++; } else set_rad(L, R0, f->minrad); f->rr[k][12] = g_ratio; } else { sure = 1; f->rr[k][12] = 0; } f->sure[k] = sure;
            for (int i = 0; i < 6; i++) { f->rr[k][i] = R0[i]; f->rr[k][6 + i] = have1 ? R1[i] : -1; }
            f->flag[k] = second; }
        res = node; goto done; }
    if ((h2_i & 1) || (h3_i & 1)) { f->why = "odd half width"; free(node); goto done; }
    { scratch_t dummy; if (!leaf_numbers(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, prec, f->sc, &dummy, quad, 1, 0, NULL, NULL, 0, NULL, 0)) { f->why = "model"; free(node); goto done; }
      if (prec < 128) { prec = 128; nm_newton(y_cur, m2a, m3a, chart, is_real, 6, 128); if (!leaf_numbers(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, prec, f->sc, &dummy, quad, 1, 0, NULL, NULL, 0, NULL, 0)) { f->why = "model"; free(node); goto done; } } }
    int64_t hh2 = h2_i / 2, hh3 = h3_i / 2; const int sx[4] = { -1, 1, -1, 1 }, sy[4] = { -1, -1, 1, 1 };
    for (int q = 0; q < 4; q++) { double s2 = 0.5 * sx[q], s3 = 0.5 * sy[q]; acb_t y_ch[6];
        for (int i = 0; i < 6; i++) { acb_init(y_ch[i]); acb_set(y_ch[i], y_cur[i]); acb_set_d(t1, s2); acb_addmul(y_ch[i], quad[0][i], t1, prec); acb_set_d(t1, s3); acb_addmul(y_ch[i], quad[1][i], t1, prec); acb_set_d(t1, s2 * s2); acb_addmul(y_ch[i], quad[2][i], t1, prec); acb_set_d(t1, s2 * s3); acb_addmul(y_ch[i], quad[3][i], t1, prec); acb_set_d(t1, s3 * s3); acb_addmul(y_ch[i], quad[4][i], t1, prec); acb_set_mid(y_ch[i], y_ch[i], is_real); }
        node->ch[q] = follow_node(f, y_ch, m2c_i + sx[q] * hh2, hh2, m3c_i + sy[q] * hh3, hh3, prec); for (int i = 0; i < 6; i++) acb_clear(y_ch[i]);
        if (!node->ch[q]) { node_free(node); goto done; } }
    res = node;
done:
    for (int i = 0; i < 6; i++) acb_clear(y_cur[i]); for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_clear(quad[k][i]); acb_clear(m2a); acb_clear(m3a); acb_clear(t1); return res; }

int follow_threads = 1;        /* set by the caller; trees with more than 2000 leaves are shared among so many threads */
typedef struct { follow_t *f; int next, fault; pthread_mutex_t lock; } pool_t;
static void *work(void *v) { pool_t *p = v; tm2_scratch_t sc; tm2_scratch_init(&sc); for (;;) { pthread_mutex_lock(&p->lock); int i = p->next++; pthread_mutex_unlock(&p->lock); if (i >= p->f->ntask || p->fault) break; struct task *t = &p->f->task[i]; follow_t g = *p->f; g.sc = &sc; g.cut = 0; g.task = NULL; g.pos = t->pos; g.nl = t->k; g.bad_hc = g.second = 0;
        node_t *n = follow_node(&g, t->y, t->m2c, t->h2, t->m3c, t->h3, t->prec); pthread_mutex_lock(&p->lock); if (!n) { p->fault = 1; p->f->why = g.why; } else { *t->hole = *n; free(n); p->f->bad_hc += g.bad_hc; p->f->second += g.second; } pthread_mutex_unlock(&p->lock); }
    tm2_scratch_clear(&sc); flint_cleanup(); return NULL; }
static int run_tasks(follow_t *f) { pool_t p = { f, 0, 0, PTHREAD_MUTEX_INITIALIZER }; int n = follow_threads; pthread_t *h = malloc(n * sizeof(pthread_t)); for (int i = 0; i < n; i++) pthread_create(&h[i], NULL, work, &p); for (int i = 0; i < n; i++) pthread_join(h[i], NULL); free(h); for (int i = 0; i < f->ntask; i++) for (int k = 0; k < 6; k++) acb_clear(f->task[i].y[k]); free(f->task); f->task = NULL; f->ntask = f->atask = 0; return !p.fault; }

static int differs(const follow_t *f, int k) { uint64_t h; memcpy(&h, f->fp + 24 * (size_t)k, 8); pack(f->leaf[k]); return h != hash_packed(); }
static int fits(const follow_t *f, int k, int second) { uint16_t q[6]; memcpy(q, f->fp + 24 * (size_t)k + 12, 12); for (int i = 0; i < 6; i++) { double r = f->rr[k][(second ? 6 : 0) + i]; if (r < 0) return 0; if (lround(256 * log2(fmax(1, ceil(r * 0x1p60)))) > q[i] + 1) return 0; } return 1; }
/* radii by the flags, repair of the edges until nothing changes, packed numbers; returns how many differ from the stored ones */
static int settle(follow_t *f, node_t *t) { if (f->fp) for (int k = 0; k < f->nl; k++) set_rad(f->leaf[k], f->rr[k] + (f->flag[k] ? 6 : 0), f->minrad); int fpass = 0; do { g_changed = 0; edges(t); fpass++; } while (g_changed && fpass < 256);
    int bad = 0; if (f->fp) for (int k = 0; k < f->nl; k++) bad += differs(f, k); return bad; }

/* corrections: entries between blanks, k:r0,..,r5 = the six radii of leaf k as they are (its rim was raised by a neighbour outside of this tree), k=NUMBER = the whole packed number (nearly singular place: the last digits depend on the first start value) */
static void fix_radii(const follow_t *f, const char *s) { while (s && *s) { char *e; long k = strtol(s, &e, 10); if (*e == ':' && k < f->nl) for (int i = 0; i < 6; i++) f->leaf[k]->rad[i] = strtoull(e + 1, &e, 10); s = strchr(e, ' '); if (s) s++; } }
static void fix_numbers(const char *s, mpz_t *N, int n) { while (s && *s) { char *e; long k = strtol(s, &e, 10); const char *z = strchr(e, ' '); if (*e == '=' && k < n) { size_t l = z ? (size_t)(z - e - 1) : strlen(e + 1); char *t = malloc(l + 1); memcpy(t, e + 1, l); t[l] = 0; mpz_set_str(N[k], t, 10); free(t); } s = z ? z + 1 : NULL; } }
/* one whole tree. fp != NULL: the flags are found by comparing with 24 bytes a leaf (hash of the packed number, hash of centre and inverse, six radii) and written to flag; N[k] gets the packed numbers. returns the number of leaves whose packed number differs, -1 = not built (why) */
int follow_tree(int chart, int is_real, const double start[12], int64_t m2c, int64_t h2, int64_t m3c, int64_t h3, const char *shape, int nleaf, const unsigned char *fp, char *flag, double minrad, const char *fix, mpz_t *N, int *bad_hc, int *second, const char **why) {
    static tm2_scratch_t sc; static int init = 0; if (!init) { init = 1; tm2_scratch_init(&sc); }
    follow_t f; memset(&f, 0, sizeof f); f.chart = chart; f.is_real = is_real; f.shape = shape; f.fp = fp; f.derive = fp != NULL; f.flag = flag; f.minrad = minrad; f.sc = &sc; f.leaf = (leaf_t **)calloc(nleaf + 1, sizeof(leaf_t *)); f.sure = (char *)calloc(nleaf + 1, 1); f.rr = fp ? malloc(sizeof(double[13]) * (nleaf + 1)) : NULL; f.why = "";
    acb_t y0[6]; for (int i = 0; i < 6; i++) { acb_init(y0[i]); acb_set_d_d(y0[i], start[2 * i], is_real ? 0.0 : start[2 * i + 1]); } if (follow_threads > 1 && nleaf > 2000) { f.cut = nleaf / (24 * follow_threads); if (f.cut < 100) f.cut = 100; }
    node_t *t = follow_node(&f, y0, m2c, h2, m3c, h3, chart == 0 ? 96 : 128); if (f.cut) { f.cut = 0; if (t && !run_tasks(&f)) { node_free(t); t = NULL; } } for (int i = 0; i < 6; i++) acb_clear(y0[i]);
    int bad = 0; if (t && (f.shape[f.pos] || f.nl != nleaf)) { f.why = "shape too long"; node_free(t); t = NULL; }
    if (!t) { free(f.leaf); free(f.rr); free(f.sure); *why = f.why; *bad_hc = f.bad_hc; *second = f.second; return -1; }
    bad = settle(&f, t);
    if (fp && bad > 0) { static const double lim[3][2] = { { 0.97, 0.97 }, { 0.97, 0.75 }, { 0.52, 0.60 } }; char *keep = (char *)malloc(nleaf); memcpy(keep, flag, nleaf);      /* the pairs of limits (constant, linear) of the searches */
        for (int q = 0; q < 6 && bad > 0; q++) { for (int k = 0; k < nleaf; k++) if (q < 3 ? !f.sure[k] : (fits(&f, k, 0) && fits(&f, k, 1) && f.rr[k][12] > 0)) flag[k] = !(f.rr[k][12] < lim[q % 3][f.leaf[k]->mode > 0]); int b2 = settle(&f, t); if (b2 < bad) { bad = b2; memcpy(keep, flag, nleaf); } }
        memcpy(flag, keep, nleaf); settle(&f, t); f.second = 0; for (int k = 0; k < nleaf; k++) f.second += flag[k]; free(keep); }
    if (fp && bad > 0) { char *best = (char *)malloc(nleaf), *cand = (char *)malloc(nleaf), *no = (char *)calloc(nleaf, 1); int tries = 0, lim = nleaf < 3000 ? 400 : nleaf < 30000 ? 60 : 12; memcpy(best, flag, nleaf);
        for (int all = 1; bad > 0 && tries < lim; ) { memcpy(cand, best, nleaf); int n = 0; for (int k = 0; k < nleaf; k++) { if (!differs(&f, k)) continue; if (!all && no[k]) continue; if (f.rr[k][6] < 0) { double R0[6], R1[6]; (void)R0; (void)R1; if (!all) no[k] = 1; continue; } if (!fits(&f, k, !best[k])) { if (!all) no[k] = 1; continue; } cand[k] = !best[k]; n++; if (!all) { no[k] = 1; break; } }
            if (!n) { if (!all) break; all = 0; continue; } tries++; memcpy(flag, cand, nleaf); int b2 = settle(&f, t); if (b2 < bad) { bad = b2; memcpy(best, cand, nleaf); memset(no, 0, nleaf); all = 1; } else { memcpy(flag, best, nleaf); settle(&f, t); all = 0; } }
        memcpy(flag, best, nleaf); settle(&f, t);
        for (int k = 0; k < nleaf && bad > 0 && tries < 4 * lim; k++) { if (!fits(&f, k, 0) || !fits(&f, k, 1)) continue; tries++; flag[k] = !flag[k]; int b2 = settle(&f, t); if (b2 < bad) { bad = b2; memcpy(best, flag, nleaf); } else flag[k] = !flag[k]; }
        memcpy(flag, best, nleaf); bad = settle(&f, t); f.second = 0; for (int k = 0; k < nleaf; k++) f.second += flag[k];
        if (getenv("FOLLOW_DEBUG")) for (int k = 0, m = 0; k < nleaf && m < 12; k++) if (differs(&f, k)) { m++; uint16_t q[6]; memcpy(q, f.fp + 24 * (size_t)k + 12, 12); fprintf(stderr, "leaf %d flag %d text", k, flag[k]); for (int i = 0; i < 6; i++) fprintf(stderr, " %d", q[i]); fprintf(stderr, " | R0"); for (int i = 0; i < 6; i++) fprintf(stderr, " %d", (int)lround(256 * log2(ceil(f.rr[k][i] * 0x1p60)))); fprintf(stderr, " | R1"); for (int i = 0; i < 6; i++) fprintf(stderr, " %d", f.rr[k][6 + i] < 0 ? -1 : (int)lround(256 * log2(ceil(f.rr[k][6 + i] * 0x1p60)))); fprintf(stderr, " | now"); for (int i = 0; i < 6; i++) fprintf(stderr, " %d", radq(f.leaf[k]->rad[i])); fputc(10, stderr); }
        free(best); free(cand); free(no); }
    fix_radii(&f, fix); for (int k = 0; k < nleaf; k++) { int n = pack(f.leaf[k]); mpz_import(N[k], n, -1, 8, 0, 0, g_w); }
    fix_numbers(fix, N, nleaf);
    node_free(t); free(f.leaf); free(f.rr); free(f.sure); *why = ""; *bad_hc = f.bad_hc; *second = f.second; return bad; }

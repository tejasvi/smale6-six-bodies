/* leaf_emit.c: writes trees of enclosures over boxes in two masses again, from the split pattern of every tree and its solution in the middle of the box.
   Build: gcc -O3 -march=x86-64-v3 leaf_emit.c -o leaf_emit -lflint -lgmp -lm   (FLINT 3, GMP) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>
#include <time.h>
#include <gmp.h>
#include <flint/flint.h>
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/acb_mat.h>

#include "taylor.h"
#include "system.h"

static double g_const_lim = 0.52, g_lin_lim = 0.60;
static long long g_kill5_h = 400000000000000LL;

typedef struct { int tree; char path[32]; char rule; } path_rule_t;
static path_rule_t g_rules[4096]; static int g_nrules = 0; static int g_cur_tree = -1;
static char rule_at(const char *path) {
    for (int k = 0; k < g_nrules; k++) if (g_rules[k].tree == g_cur_tree && strcmp(g_rules[k].path, path) == 0) return g_rules[k].rule;
    return 0;
}
static const int D_M3[6] = { 2, 0, 2, 0, 1, 2 };
static const int D_ZERO[6] = { 0, 0, 0, 0, 0, 0 };
static int jnz_any(int chart, int k, int j) { if (chart == 7) return J_NZ_c7[k][j]; if (chart == 8) return J_NZ_c8[k][j]; if (chart == 71) return J_NZ_c71[k][j];
    if (chart == 101) return J_NZ_c101[k][j]; if (chart == 102) return J_NZ_c102[k][j]; if (chart == 111) return J_NZ_c111[k][j]; if (chart == 112) return J_NZ_c112[k][j]; if (chart == 113) return J_NZ_c113[k][j]; if (chart == 114) return J_NZ_c114[k][j]; return J_NZ[chart][k][j]; }

typedef struct { double m2, m3; double complex sh[444][6]; } anchor_t;

typedef struct { mpz_t re, im; } zcint_t;

typedef struct {
    int chart;
    int kill_code;
    int y_mode;
    zcint_t c[6][6];
    mpz_t rad[6];
    zcint_t Y[6][6][6];
} leaf_cert_t;

typedef struct sheet_node {
    int is_leaf;
    leaf_cert_t leaf;
    struct sheet_node *ch[4];
} sheet_node_t;

static void leaf_init(leaf_cert_t *L) {
    L->chart = 0; L->kill_code = 0; L->y_mode = 0;
    for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) { mpz_init(L->c[t][i].re); mpz_init(L->c[t][i].im); }
    for (int i = 0; i < 6; i++) mpz_init(L->rad[i]);
    for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
        mpz_init(L->Y[t][i][j].re); mpz_init(L->Y[t][i][j].im);
    }
}

static void node_free(sheet_node_t *n) {
    if (!n) return;
    if (n->is_leaf) {
        for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) { mpz_clear(n->leaf.c[t][i].re); mpz_clear(n->leaf.c[t][i].im); }
        for (int i = 0; i < 6; i++) mpz_clear(n->leaf.rad[i]);
        for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
            mpz_clear(n->leaf.Y[t][i][j].re); mpz_clear(n->leaf.Y[t][i][j].im);
        }
    } else {
        for (int k = 0; k < 4; k++) node_free(n->ch[k]);
    }
    free(n);
}

static void arb_to_scaled_mpz(mpz_t out, const arb_t x) {
    arf_t t; arf_init(t);
    arf_mul_2exp_si(t, arb_midref(x), 60);
    fmpz_t fz; fmpz_init(fz);
    arf_get_fmpz(fz, t, ARF_RND_NEAR);
    fmpz_get_mpz(out, fz);
    fmpz_clear(fz); arf_clear(t);
}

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

static int pick_sheet_chart_upper(const double complex x[6]) {
    double d0 = cabs(x[0]), d1 = cabs(x[1]);

    static int no_ch3small = -1; if (no_ch3small < 0) no_ch3small = getenv("C143_NO_CH3SMALL") ? 1 : 0;
    if (!no_ch3small && d0 > 0.3 && d1 < 0.02 * d0) return 3;
    if (d1 < 0.25 && d1 < d0) return 1;
    if (d0 < 0.25 && d0 <= d1) return 2;
    if ((d0 > 3.0 && d1 > 3.0) || (d0 > 2.0 && d1 > 4.0)) return 3;
    if (cabs(x[3]) > 2.5 && cabs(x[4]) > 2.5 && cabs(x[5]) > 2.5) return 5;
    return 0;
}

static int g_split = 0;   /* a split node: only the second order part of the solution is needed, the children start from it */
static int g_want_kill = -1, g_want_y = -1, g_second = 0; static double g_ratio = 0;   /* prescribed leaf: exclusion code, class of the inverse, second radii; contraction with the first radii */
/* One leaf: over the whole box one quadratic polynomial for each unknown, an approximate inverse of the Jacobian (constant, linear or quadratic in the masses)
   and six radii, so that a Krawczyk step maps the polydisc into itself. Everything is rounded to integers in units of 2^-60; the tests are those that the kernel repeats. Returns 0 if they fail.
   kill_code says how the kernel sees that the solution is no central configuration with positive masses at the place. */
/* The norms of a Taylor model and the product of two with known norms: the same steps as tm2_mul_s. */
typedef struct { arb_t a0, r1, r2; } tm2_norm_t;
static void tm2_norms(tm2_norm_t *n, const tm2_t *x, slong prec, tm2_scratch_t *sc) {
    acb_abs(n->r1, x->a[1], prec); acb_abs(sc->t1, x->a[2], prec); arb_add(n->r1, n->r1, sc->t1, prec);
    acb_abs(n->r2, x->a[3], prec); acb_abs(sc->t1, x->a[4], prec); arb_add(n->r2, n->r2, sc->t1, prec); acb_abs(sc->t1, x->a[5], prec); arb_add(n->r2, n->r2, sc->t1, prec);
    acb_abs(n->a0, x->a[0], prec);
}
static void tm2_mul_n(tm2_t *r, const tm2_t *x, const tm2_t *y, const tm2_norm_t *nx, const tm2_norm_t *ny, slong prec, tm2_scratch_t *sc) {
    acb_mul(r->a[0], x->a[0], y->a[0], prec);
    acb_mul(r->a[1], x->a[0], y->a[1], prec); acb_addmul(r->a[1], x->a[1], y->a[0], prec);
    acb_mul(r->a[2], x->a[0], y->a[2], prec); acb_addmul(r->a[2], x->a[2], y->a[0], prec);
    acb_mul(r->a[3], x->a[0], y->a[3], prec); acb_addmul(r->a[3], x->a[3], y->a[0], prec); acb_addmul(r->a[3], x->a[1], y->a[1], prec);
    acb_mul(r->a[4], x->a[0], y->a[4], prec); acb_addmul(r->a[4], x->a[4], y->a[0], prec); acb_addmul(r->a[4], x->a[1], y->a[2], prec); acb_addmul(r->a[4], x->a[2], y->a[1], prec);
    acb_mul(r->a[5], x->a[0], y->a[5], prec); acb_addmul(r->a[5], x->a[5], y->a[0], prec); acb_addmul(r->a[5], x->a[2], y->a[2], prec);
    arb_mul(r->e, nx->a0, y->e, prec); arb_addmul(r->e, ny->a0, x->e, prec);
    arb_add(sc->t1, nx->r2, x->e, prec); arb_add(sc->t2, ny->r2, y->e, prec);
    arb_addmul(r->e, nx->r1, sc->t2, prec); arb_addmul(r->e, sc->t1, ny->r1, prec); arb_addmul(r->e, sc->t1, sc->t2, prec);
}
static int try_build_leaf(const acb_t y_mid_in[6], int64_t m2c_i, int64_t h2_i, int64_t m3c_i, int64_t h3_i,
                          int chart, int is_real, double rad_mult, slong prec, tm2_scratch_t *sc,
                          leaf_cert_t *out_leaf, acb_t quad_out[5][6]) {
    tm2_t m2_tm, m3_tm, im3_tm, m3_p[3], im3_p[3];
    tm2_init(&m2_tm); tm2_init(&m3_tm); tm2_init(&im3_tm);
    for (int k = 0; k < 3; k++) { tm2_init(&m3_p[k]); tm2_init(&im3_p[k]); }
    tm2_zero(&m2_tm);
    arb_set_si(acb_realref(m2_tm.a[0]), m2c_i); arb_mul_2exp_si(acb_realref(m2_tm.a[0]), acb_realref(m2_tm.a[0]), -60);
    arb_set_si(acb_realref(m2_tm.a[1]), h2_i);  arb_mul_2exp_si(acb_realref(m2_tm.a[1]), acb_realref(m2_tm.a[1]), -60);
    tm2_zero(&m3_tm);
    arb_set_si(acb_realref(m3_tm.a[0]), m3c_i); arb_mul_2exp_si(acb_realref(m3_tm.a[0]), acb_realref(m3_tm.a[0]), -60);
    arb_set_si(acb_realref(m3_tm.a[2]), h3_i);  arb_mul_2exp_si(acb_realref(m3_tm.a[2]), acb_realref(m3_tm.a[2]), -60);
    const int *DD = (chart >= 7) ? D_ZERO : D_M3;
    if (chart < 7 && !tm2_inv(&im3_tm, &m3_tm, prec)) return 0;
    tm2_set_si(&m3_p[0], 1); tm2_set(&m3_p[1], &m3_tm); tm2_sq_s(&m3_p[2], &m3_tm, prec, sc);
    tm2_set_si(&im3_p[0], 1); tm2_set(&im3_p[1], &im3_tm); tm2_sq_s(&im3_p[2], &im3_tm, prec, sc);

    tm2_t y0[6], y_lin[6], y_quad[6], U_tm[6], F0[6], F1[6], Fq[6], J0[6][6], Jq[6][6], J_U[6][6];
    tm2_t Y_tm[6][6], Y_lean[6][6], Y_try[6][6];
    for (int i = 0; i < 6; i++) {
        tm2_init(&y0[i]); tm2_init(&y_lin[i]); tm2_init(&y_quad[i]); tm2_init(&U_tm[i]);
        tm2_init(&F0[i]); tm2_init(&F1[i]); tm2_init(&Fq[i]);
        acb_t tmp; acb_init(tmp); acb_set_mid(tmp, y_mid_in[i], is_real); tm2_set_acb(&y0[i], tmp); acb_clear(tmp);
        for (int j = 0; j < 6; j++) {
            tm2_init(&J0[i][j]); tm2_init(&Jq[i][j]); tm2_init(&J_U[i][j]);
            tm2_init(&Y_tm[i][j]); tm2_init(&Y_lean[i][j]); tm2_init(&Y_try[i][j]);
        }
    }
    int ok = 0;
    acb_mat_t Jc, Yc, Jm[5], Ym[5], tmpM, tmpM2, vF, vA[5];
    acb_mat_init(Jc, 6, 6); acb_mat_init(Yc, 6, 6); acb_mat_init(tmpM, 6, 6); acb_mat_init(tmpM2, 6, 6); acb_mat_init(vF, 6, 1);
    for (int k = 0; k < 5; k++) { acb_mat_init(Jm[k], 6, 6); acb_mat_init(Ym[k], 6, 6); acb_mat_init(vA[k], 6, 1); }

    g_order = 1; g_errors = 0; int e0 = eval_FJ_tm2(F0, J0, y0, &m2_tm, &m3_tm, chart, prec, sc); g_order = 2; g_errors = 1; if (!e0) goto cleanup;
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) acb_set_mid(acb_mat_entry(Jc, i, j), J0[i][j].a[0], is_real);
    if (!acb_mat_inv(Yc, Jc, prec)) goto cleanup;
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) acb_set_mid(acb_mat_entry(Yc, i, j), acb_mat_entry(Yc, i, j), is_real);
    for (int k = 0; k < 2; k++) {
        for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vF, i, 0), F0[i].a[k + 1], is_real);
        acb_mat_mul(vA[k], Yc, vF, prec); acb_mat_neg(vA[k], vA[k]);
        for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vA[k], i, 0), acb_mat_entry(vA[k], i, 0), is_real);
    }
    for (int i = 0; i < 6; i++) {
        tm2_zero(&y_lin[i]); acb_set_mid(y_lin[i].a[0], y_mid_in[i], is_real);
        acb_set(y_lin[i].a[1], acb_mat_entry(vA[0], i, 0)); acb_set(y_lin[i].a[2], acb_mat_entry(vA[1], i, 0));
    }
    g_errors = 0; int e1 = eval_FJ_tm2(F1, J0, y_lin, &m2_tm, &m3_tm, chart, prec, sc); g_errors = 1; if (!e1) goto cleanup;
    for (int k = 2; k < 5; k++) {
        for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vF, i, 0), F1[i].a[k + 1], is_real);
        acb_mat_mul(vA[k], Yc, vF, prec); acb_mat_neg(vA[k], vA[k]);
        for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vA[k], i, 0), acb_mat_entry(vA[k], i, 0), is_real);
    }
    for (int i = 0; i < 6; i++) {
        tm2_zero(&y_quad[i]); acb_set_mid(y_quad[i].a[0], y_mid_in[i], is_real);
        for (int k = 0; k < 5; k++) { acb_set(y_quad[i].a[k + 1], acb_mat_entry(vA[k], i, 0)); acb_set(quad_out[k][i], acb_mat_entry(vA[k], i, 0)); }
    }
    if (g_split) goto cleanup;

    for (int i = 0; i < 6; i++) {
        for (int t = 0; t < 6; t++) {
            acb_to_zcint(&out_leaf->c[t][i], y_quad[i].a[t], is_real);
            zcint_to_acb(y_quad[i].a[t], &out_leaf->c[t][i], prec);
        }
        arb_zero(y_quad[i].e);
    }

    if (!eval_FJ_tm2(Fq, Jq, y_quad, &m2_tm, &m3_tm, chart, prec, sc)) goto cleanup;
    for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++)
        acb_set_mid(acb_mat_entry(Jm[k], i, j), Jq[i][j].a[k + 1], is_real);
    acb_mat_mul(tmpM, Jm[0], Yc, prec); acb_mat_mul(Ym[0], Yc, tmpM, prec); acb_mat_neg(Ym[0], Ym[0]);
    acb_mat_mul(tmpM, Jm[1], Yc, prec); acb_mat_mul(Ym[1], Yc, tmpM, prec); acb_mat_neg(Ym[1], Ym[1]);
    acb_mat_mul(tmpM, Jm[2], Yc, prec); acb_mat_mul(tmpM2, Jm[0], Ym[0], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(Ym[2], Yc, tmpM, prec); acb_mat_neg(Ym[2], Ym[2]);
    acb_mat_mul(tmpM, Jm[3], Yc, prec); acb_mat_mul(tmpM2, Jm[0], Ym[1], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(tmpM2, Jm[1], Ym[0], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(Ym[3], Yc, tmpM, prec); acb_mat_neg(Ym[3], Ym[3]);
    acb_mat_mul(tmpM, Jm[4], Yc, prec); acb_mat_mul(tmpM2, Jm[1], Ym[1], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(Ym[4], Yc, tmpM, prec); acb_mat_neg(Ym[4], Ym[4]);
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
        tm2_zero(&Y_tm[i][j]); acb_set_mid(Y_tm[i][j].a[0], acb_mat_entry(Yc, i, j), is_real);
        for (int k = 0; k < 5; k++) acb_set_mid(Y_tm[i][j].a[k + 1], acb_mat_entry(Ym[k], i, j), is_real);

        g_errors = 0; tm2_mul_s(&Y_lean[i][j], &Y_tm[i][j], &im3_p[DD[j]], prec, sc); g_errors = 1;
        arb_zero(Y_lean[i][j].e);
        for (int t = 0; t < 6; t++) acb_to_zcint(&out_leaf->Y[t][i][j], Y_lean[i][j].a[t], is_real);
    }

    tm2_t Fq_lean[6];
    for (int j = 0; j < 6; j++) { tm2_init(&Fq_lean[j]); tm2_mul_s(&Fq_lean[j], &Fq[j], &m3_p[DD[j]], prec, sc); }

    double y_abs[6], r0[6], R[6], next_R[6];
    arb_t ta; arb_init(ta);
    for (int i = 0; i < 6; i++) {
        acb_abs(ta, y_mid_in[i], 53); double d = arb_ub_d_safe(ta);
        y_abs[i] = (d > 1e-12) ? d : 1e-12;
    }
    tm2_t s_tm, p_tm; tm2_init(&s_tm); tm2_init(&p_tm);
    static tm2_t JL[6][6]; static tm2_norm_t JN[6][6], YN[6][6]; static int in_ = 0;
    if (!in_) { in_ = 1; for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { tm2_init(&JL[i][j]); arb_init(JN[i][j].a0); arb_init(JN[i][j].r1); arb_init(JN[i][j].r2); arb_init(YN[i][j].a0); arb_init(YN[i][j].r1); arb_init(YN[i][j].r2); } }
    int best_ymode = -1;
    for (int ym = (g_want_y >= 0) ? g_want_y : 0; ym <= ((g_want_y >= 0) ? g_want_y : 2); ym++) {
        int nterms = (ym == 0) ? 1 : ((ym == 1) ? 3 : 6);
        for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
            tm2_zero(&Y_try[i][j]);
            for (int t = 0; t < nterms; t++) zcint_to_acb(Y_try[i][j].a[t], &out_leaf->Y[t][i][j], prec);
        }
        int r0_ok = 1;
        for (int i = 0; i < 6; i++) {
            tm2_zero(&s_tm);
            for (int j = 0; j < 6; j++) { tm2_mul_s(&p_tm, &Y_try[i][j], &Fq_lean[j], prec, sc); tm2_add(&s_tm, &s_tm, &p_tm, prec); }

            r0[i] = 2.0 * tm2_abs_ub(&s_tm, prec);
            if (!isfinite(r0[i])) { r0_ok = 0; break; }
            R[i] = rad_mult * (2.8 * r0[i] + 1e-12 * y_abs[i]);
        }
        if (!r0_ok) continue;
        double max_rat = 1e9;
        for (int kpass = 0; kpass < 2; kpass++) {
            for (int i = 0; i < 6; i++) {
                tm2_set(&U_tm[i], &y_quad[i]); arb_set_d(ta, R[i]); arb_add(U_tm[i].e, U_tm[i].e, ta, prec);
            }
            if (!eval_FJ_tm2(Fq, J_U, U_tm, &m2_tm, &m3_tm, chart, prec, sc)) { max_rat = 1e9; break; }
            if (ym == 0) {
                arb_t ta2; arb_init(ta2);
                for (int ii = 0; ii < 6; ii++) for (int jj = 0; jj < 6; jj++) {
                    for (int t = 3; t < 6; t++) {
                        acb_abs(ta2, J_U[ii][jj].a[t], prec);
                        arb_add(J_U[ii][jj].e, J_U[ii][jj].e, ta2, prec);
                        acb_zero(J_U[ii][jj].a[t]);
                    }
                }
                arb_clear(ta2);
            }
            max_rat = 0.0;
            int all_fin = 1;
            for (int k = 0; k < 6; k++) for (int j = 0; j < 6; j++) if (jnz_any(chart, k, j)) { tm2_mul_s(&JL[k][j], &J_U[k][j], &m3_p[DD[k]], prec, sc); tm2_norms(&JN[k][j], &JL[k][j], prec, sc); }
            for (int i = 0; i < 6; i++) {
                double mr = 0.0;
                if (kpass == 0) for (int k = 0; k < 6; k++) tm2_norms(&YN[i][k], &Y_try[i][k], prec, sc);
                for (int j = 0; j < 6; j++) {
                    tm2_set_si(&s_tm, (i == j) ? 1 : 0);
                    for (int k = 0; k < 6; k++) {
                        if (!jnz_any(chart, k, j)) continue;
                        tm2_mul_n(&p_tm, &Y_try[i][k], &JL[k][j], &YN[i][k], &JN[k][j], prec, sc);
                        tm2_sub(&s_tm, &s_tm, &p_tm, prec);
                    }
                    mr += 2.6 * tm2_abs_ub(&s_tm, prec) * R[j];
                }
                next_R[i] = r0[i] + mr;
                if (!isfinite(next_R[i])) { all_fin = 0; max_rat = 1e9; break; }
                double rat = next_R[i] / R[i];
                if (rat > max_rat) max_rat = rat;
            }
            double lim = (ym == 0) ? g_const_lim : g_lin_lim;
            if (g_want_y >= 0) { lim = 0.97; if (kpass == 0) { g_ratio = max_rat; if (g_second) lim = (max_rat < 0.97) ? 0 : 1e300; } }
            if (isfinite(max_rat) && max_rat < lim) break;
            if (kpass == 0 && all_fin && max_rat < 1e4) {
                int sane = 1;
                for (int i = 0; i < 6; i++) if (!(next_R[i] < 0.20 * (y_abs[i] + 1.0))) { sane = 0; break; }
                if (!sane) break;
                for (int i = 0; i < 6; i++) R[i] = 2.2 * next_R[i] + 1e-13 * y_abs[i];
            } else break;
        }
        double lim2 = (g_want_y >= 0) ? ((g_second && g_ratio >= 0.97) ? 1e300 : 0.97) : (ym == 0) ? g_const_lim : g_lin_lim;
        if (isfinite(max_rat) && max_rat < lim2) { best_ymode = ym; break; }
    }
    tm2_clear(&s_tm); tm2_clear(&p_tm);
    for (int j = 0; j < 6; j++) tm2_clear(&Fq_lean[j]);
    arb_clear(ta);
    if (best_ymode < 0) goto cleanup;

    int kcode = 0;
    if (g_want_kill >= 0) kcode = g_want_kill;   /* given by the pattern; no other number of the leaf depends on it */
    else if (is_real) {
        kcode = 1;
    } else if (chart >= 7) {

        tm2_t km5, km5sq, kd; acb_t encc; tm2_init(&km5); tm2_init(&km5sq); tm2_init(&kd); acb_init(encc);
        int okk = (chart == 7) ? eval_Km5_tm2_c7(&km5, U_tm, &m2_tm, &m3_tm, prec, sc) : (chart == 71) ? eval_Km5_tm2_c71(&km5, U_tm, &m2_tm, &m3_tm, prec, sc) : eval_Km5_tm2_c8(&km5, U_tm, &m2_tm, &m3_tm, prec, sc);
        if (okk) {
            tm2_sq_s(&km5sq, &km5, prec, sc); tm2_enc(encc, &km5sq, prec);
            if (!arb_contains_zero(acb_imagref(encc))) kcode = 2;
            else if (arb_is_nonpositive(acb_realref(encc))) kcode = 3;
        }
        if (!kcode) {
            int okd = (chart == 7) ? eval_Kdetms_tm2_c7(&kd, U_tm, &m2_tm, &m3_tm, prec, sc) : (chart == 71) ? eval_Kdetms_tm2_c71(&kd, U_tm, &m2_tm, &m3_tm, prec, sc) : eval_Kdetms_tm2_c8(&kd, U_tm, &m2_tm, &m3_tm, prec, sc);
            if (okd) { tm2_enc(encc, &kd, prec); if (!acb_contains_zero(encc)) kcode = 4; }
        }
        tm2_clear(&km5); tm2_clear(&km5sq); tm2_clear(&kd); acb_clear(encc);
    } else {

        acb_t enc_z; acb_init(enc_z);
        tm2_t W3, OMW2, OMW3, q12, q13, q23, q12_3, q13_3, m5, m5_sq, t1, t2;
        tm2_init(&W3); tm2_init(&OMW2); tm2_init(&OMW3); tm2_init(&q12); tm2_init(&q13); tm2_init(&q23);
        tm2_init(&q12_3); tm2_init(&q13_3); tm2_init(&m5); tm2_init(&m5_sq); tm2_init(&t1); tm2_init(&t2);
        tm2_mul_s(&t1, &m2_tm, &U_tm[2], prec, sc); tm2_add_si(&t1, &t1, 1, prec); tm2_neg(&W3, &t1);
        tm2_si_sub(&OMW2, 1, &U_tm[2], prec);
        tm2_sub(&OMW3, &m3_tm, &W3, prec);
        if (chart == 5) {
            tm2_t r12_3, r13_3, S23_3, num5, den5, cden5;
            tm2_init(&r12_3); tm2_init(&r13_3); tm2_init(&S23_3); tm2_init(&num5); tm2_init(&den5); tm2_init(&cden5);
            tm2_cb_s(&r12_3, &U_tm[3], prec, sc); tm2_cb_s(&r13_3, &U_tm[4], prec, sc); tm2_cb_s(&S23_3, &U_tm[5], prec, sc);
            tm2_mul_s(&t1, &m2_tm, &r13_3, prec, sc); tm2_mul_s(&t1, &t1, &OMW2, prec, sc);
            tm2_mul_s(&t2, &r12_3, &OMW3, prec, sc); tm2_add(&t1, &t1, &t2, prec); tm2_sq_s(&num5, &t1, prec, sc);
            tm2_mul_s(&t1, &r12_3, &r13_3, prec, sc); tm2_sq_s(&t1, &t1, prec, sc); tm2_mul_s(&den5, &t1, &S23_3, prec, sc);
            tm2_set(&cden5, &den5);
            for (int k = 0; k < 6; k++) acb_conj(cden5.a[k], cden5.a[k]);
            tm2_mul_s(&m5_sq, &num5, &cden5, prec, sc);
            tm2_enc(enc_z, &m5_sq, prec);
            tm2_clear(&r12_3); tm2_clear(&r13_3); tm2_clear(&S23_3); tm2_clear(&num5); tm2_clear(&den5); tm2_clear(&cden5);
        } else {
            if (chart == 2) tm2_mul_s(&q12, &U_tm[0], &U_tm[3], prec, sc); else tm2_set(&q12, &U_tm[3]);
            if (chart == 1) tm2_mul_s(&q13, &U_tm[1], &U_tm[4], prec, sc); else tm2_set(&q13, &U_tm[4]);
            tm2_cb_s(&q12_3, &q12, prec, sc); tm2_cb_s(&q13_3, &q13, prec, sc);
            tm2_mul_s(&t1, &m2_tm, &q12_3, prec, sc); tm2_mul_s(&t1, &t1, &OMW2, prec, sc);
            tm2_mul_s(&t2, &q13_3, &OMW3, prec, sc); tm2_add(&m5, &t1, &t2, prec); tm2_neg(&m5, &m5);
            tm2_sq_s(&m5_sq, &m5, prec, sc);
            tm2_enc(enc_z, &m5_sq, prec);
        }

        if (!arb_contains_zero(acb_imagref(enc_z))) {
            kcode = 2;
        } else if (arb_is_nonpositive(acb_realref(enc_z))) {
            kcode = 3;
        } else if (chart < 3 || chart == 3) {

            if (chart == 3) {

                double m2cd = (double)m2c_i / (double)(1ULL << 60);
                double m3cd = (double)m3c_i / (double)(1ULL << 60);
                double h2d  = (double)h2_i  / (double)(1ULL << 60);
                double h3d  = (double)h3_i  / (double)(1ULL << 60);
                box2d_t dummy_b[9]; acb_t dummy_q[5][6];
                for (int kk = 0; kk < 5; kk++) for (int ii = 0; ii < 6; ii++) acb_init(dummy_q[kk][ii]);
                int wcode = try_cert_sheet_chart(y_mid_in, m2cd, m3cd, h2d, h3d, chart, is_real, prec, sc, dummy_b, dummy_q);
                for (int kk = 0; kk < 5; kk++) for (int ii = 0; ii < 6; ii++) acb_clear(dummy_q[kk][ii]);
                if (wcode == CODE_DETM_NZ) {

                    if (h2_i <= g_kill5_h) kcode = 5;
                }
            } else {

                tm2_t z_tm[6];
                for (int i = 0; i < 6; i++) { tm2_init(&z_tm[i]); tm2_set(&z_tm[i], &U_tm[i]); }
                if (chart == 1) { tm2_mul_s(&z_tm[4], &U_tm[1], &U_tm[4], prec, sc); tm2_mul_s(&z_tm[5], &U_tm[1], &U_tm[5], prec, sc); }
                else if (chart == 2) { tm2_mul_s(&z_tm[3], &U_tm[0], &U_tm[3], prec, sc); tm2_mul_s(&z_tm[5], &U_tm[0], &U_tm[5], prec, sc); }

                tm2_enc(enc_z, &m5, prec);
                arb_t am5; arb_init(am5); acb_abs(am5, enc_z, 53);
                int m5_has_zero = acb_contains_zero(enc_z) || (arb_ub_d_safe(am5) < 0.08);
                arb_clear(am5);
                double m2cd = (double)m2c_i / (double)(1ULL << 60);
                double m3cd = (double)m3c_i / (double)(1ULL << 60);
                double h2d  = (double)h2_i  / (double)(1ULL << 60);
                double h3d  = (double)h3_i  / (double)(1ULL << 60);
                box2d_t dummy_b[9]; acb_t dummy_q[5][6];
                for (int kk = 0; kk < 5; kk++) for (int ii = 0; ii < 6; ii++) acb_init(dummy_q[kk][ii]);
                int wcode = try_cert_sheet_chart(y_mid_in, m2cd, m3cd, h2d, h3d, chart, is_real, prec, sc, dummy_b, dummy_q);
                for (int kk = 0; kk < 5; kk++) for (int ii = 0; ii < 6; ii++) acb_clear(dummy_q[kk][ii]);
                if (wcode == CODE_DETM_NZ) kcode = (m5_has_zero || chart == 1 || chart == 2) ? 5 : 4;
                for (int i = 0; i < 6; i++) tm2_clear(&z_tm[i]);
            }
        }
        acb_clear(enc_z);
        tm2_clear(&W3); tm2_clear(&OMW2); tm2_clear(&OMW3); tm2_clear(&q12); tm2_clear(&q13); tm2_clear(&q23);
        tm2_clear(&q12_3); tm2_clear(&q13_3); tm2_clear(&m5); tm2_clear(&m5_sq); tm2_clear(&t1); tm2_clear(&t2);
    }
    if (kcode == 0) goto cleanup;

    out_leaf->chart = chart;
    out_leaf->kill_code = kcode;
    out_leaf->y_mode = best_ymode;
    for (int i = 0; i < 6; i++) double_ceil_scaled_mpz(out_leaf->rad[i], R[i]);
    { const char *mr = getenv("C143_MIN_RAD");
      if (mr) { long long m = atoll(mr); for (int i = 0; i < 6; i++) if (mpz_cmp_si(out_leaf->rad[i], m) < 0) mpz_set_si(out_leaf->rad[i], m); }
      const char *rr = getenv("C143_MIN_RAD_REL");
      if (rr) { double rel = atof(rr); mpz_t a, b; mpz_init(a); mpz_init(b);
        for (int i = 0; i < 6; i++) {
          mpz_abs(a, out_leaf->c[0][i].re); mpz_abs(b, out_leaf->c[0][i].im); mpz_add(a, a, b);
          double v = mpz_get_d(a) * rel; mpz_set_d(b, v + 1.0);
          if (mpz_cmp(out_leaf->rad[i], b) < 0) mpz_set(out_leaf->rad[i], b);
        }
        mpz_clear(a); mpz_clear(b); } }
    ok = 1;

cleanup:
    tm2_clear(&m2_tm); tm2_clear(&m3_tm); tm2_clear(&im3_tm);
    for (int k = 0; k < 3; k++) { tm2_clear(&m3_p[k]); tm2_clear(&im3_p[k]); }
    acb_mat_clear(Jc); acb_mat_clear(Yc); acb_mat_clear(tmpM); acb_mat_clear(tmpM2); acb_mat_clear(vF);
    for (int k = 0; k < 5; k++) { acb_mat_clear(Jm[k]); acb_mat_clear(Ym[k]); acb_mat_clear(vA[k]); }
    for (int i = 0; i < 6; i++) {
        tm2_clear(&y0[i]); tm2_clear(&y_lin[i]); tm2_clear(&y_quad[i]); tm2_clear(&U_tm[i]);
        tm2_clear(&F0[i]); tm2_clear(&F1[i]); tm2_clear(&Fq[i]);
        for (int j = 0; j < 6; j++) {
            tm2_clear(&J0[i][j]); tm2_clear(&Jq[i][j]); tm2_clear(&J_U[i][j]);
            tm2_clear(&Y_tm[i][j]); tm2_clear(&Y_lean[i][j]); tm2_clear(&Y_try[i][j]);
        }
    }
    return ok;
}

/* The pattern of the tree that is being built: S = split into four quarters, else one letter a leaf, a + 3 * kill_code + class of the inverse; ! before it: the other radii (first pass: contraction below .97, else second pass; the mark turns this). */
static const char *g_shape = NULL; static int g_other = 0, g_missed = 0;
/* A tree over a box: solve in the middle, try one leaf, else split into quarters (lower left, lower right, upper left, upper right). */
typedef struct { long leaf; char *x; } cen_t;   /* middles of single leaves given in the table: twelve whole numbers of any length */
static const char *cen_num(arb_t r, const char *p) {
    char b[64]; int n = 0; while (*p == ' ') p++; while (*p && *p != ' ' && *p != '\n' && n < 63) b[n++] = *p++; b[n] = 0;
    fmpz_t f; fmpz_init(f); if (!n || fmpz_set_str(f, b, 10)) { fprintf(stderr, "bad number in a CEN line\n"); exit(2); }
    arb_set_fmpz(r, f); arb_mul_2exp_si(r, r, -60); fmpz_clear(f); return p;
}
static cen_t *g_cen = NULL; static long g_ncen = 0, g_ccen = 0, g_icen = 0;
typedef struct { char *path; double x[12]; } beg_t;   /* start values given for single nodes */
static beg_t *g_beg = NULL; static long g_nbeg = 0, g_cbeg = 0, g_used = 0;
static sheet_node_t *build_sheet_tree_p(const acb_t y_init[6], int64_t m2c_i, int64_t h2_i, int64_t m3c_i, int64_t h3_i,
                                      int chart, int is_real, double rad_mult, int dep, int max_dep,
                                      slong prec, tm2_scratch_t *sc, int *n_leaves_out, const char *path) {
    acb_t y_cur[6], m2a, m3a, quad[5][6], t1;
    acb_init(m2a); acb_init(m3a); acb_init(t1);
    arb_set_si(acb_realref(m2a), m2c_i); arb_mul_2exp_si(acb_realref(m2a), acb_realref(m2a), -60); arb_zero(acb_imagref(m2a));
    arb_set_si(acb_realref(m3a), m3c_i); arb_mul_2exp_si(acb_realref(m3a), acb_realref(m3a), -60); arb_zero(acb_imagref(m3a));
    for (int i = 0; i < 6; i++) { acb_init(y_cur[i]); acb_set(y_cur[i], y_init[i]); }
    for (long b = 0; b < g_nbeg; b++) if (!strcmp(g_beg[b].path, path)) { for (int i = 0; i < 6; i++) { arb_set_d(acb_realref(y_cur[i]), g_beg[b].x[2 * i]); arb_set_d(acb_imagref(y_cur[i]), g_beg[b].x[2 * i + 1]); } g_used++; }
    for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_init(quad[k][i]);

    if (!newton_chart(y_cur, m2a, m3a, chart, is_real, 10, prec)) {
        prec = 128;
        if (!newton_chart(y_cur, m2a, m3a, chart, is_real, 12, prec)) {
            prec = 256;
            if (!newton_chart(y_cur, m2a, m3a, chart, is_real, 16, prec)) {
                for (int i = 0; i < 6; i++) acb_clear(y_cur[i]);
                for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_clear(quad[k][i]);
                acb_clear(m2a); acb_clear(m3a); acb_clear(t1);
                return NULL;
            }
        }
    }

    sheet_node_t *node = (sheet_node_t *)calloc(1, sizeof(sheet_node_t));
    leaf_init(&node->leaf);
    char rule = 0; int want = -1;
    int second = 0;
    if (g_shape) { char c = *g_shape; if (c) g_shape++; if (c == '!') { second = 1; c = *g_shape; if (c) g_shape++; } if (c == 'S') rule = 'S'; else want = c ? c - 'a' : 99; } else rule = rule_at(path);
    double save_c = g_const_lim, save_l = g_lin_lim;
    if (rule == 'C') { g_const_lim = 0.52; g_lin_lim = 0.60; }
    int ok = 0;
    if (want >= 0) {
        g_want_kill = want / 3; g_want_y = want % 3; g_second = second;
        if (g_icen < g_ncen && g_cen[g_icen].leaf == *n_leaves_out) { const char *q = g_cen[g_icen].x; for (int i = 0; i < 6; i++) { q = cen_num(acb_realref(y_cur[i]), q); q = cen_num(acb_imagref(y_cur[i]), q); } g_icen++; }
        ok = try_build_leaf(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, rad_mult, prec, sc, &node->leaf, quad);
        if (!ok && !second && g_ratio >= 0.97 && g_ratio < 1e6) { g_second = 1; ok = try_build_leaf(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, rad_mult, prec, sc, &node->leaf, quad); }
        g_want_kill = g_want_y = -1; g_second = 0; if (!ok) g_missed++;
    } else { g_split = (rule == 'S'); ok = try_build_leaf(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, rad_mult, prec, sc, &node->leaf, quad); g_split = 0; }
    if (!ok && prec < 128) {
        prec = 128; newton_chart(y_cur, m2a, m3a, chart, is_real, 6, 128); g_split = (rule == 'S');
        ok = try_build_leaf(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, rad_mult, 128, sc, &node->leaf, quad); g_split = 0;
    }
    g_const_lim = save_c; g_lin_lim = save_l;
    if (rule == 'S') ok = 0;
    if (want >= 0 && !ok) max_dep = -1;
    if (ok) {
        node->is_leaf = 1;
        (*n_leaves_out)++;
        for (int i = 0; i < 6; i++) acb_clear(y_cur[i]);
        for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_clear(quad[k][i]);
        acb_clear(m2a); acb_clear(m3a); acb_clear(t1);
        return node;
    }

    node->is_leaf = 1; node_free(node);
    if (dep >= max_dep || (h2_i & 1) || (h3_i & 1)) {
        for (int i = 0; i < 6; i++) acb_clear(y_cur[i]);
        for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_clear(quad[k][i]);
        acb_clear(m2a); acb_clear(m3a); acb_clear(t1);
        return NULL;
    }
    sheet_node_t *sp = (sheet_node_t *)calloc(1, sizeof(sheet_node_t));
    sp->is_leaf = 0;
    int64_t hh2 = h2_i / 2, hh3 = h3_i / 2;

    const int sx[4] = { -1, 1, -1, 1 };
    const int sy[4] = { -1, -1, 1, 1 };
    const double rm[4] = { 1.0, 2.0, 2.0, 4.0 };
    for (int q = 0; q < 4; q++) {
        double s2 = 0.5 * sx[q], s3 = 0.5 * sy[q];
        acb_t y_ch[6];
        for (int i = 0; i < 6; i++) {
            acb_init(y_ch[i]); acb_set(y_ch[i], y_cur[i]);
            acb_set_d(t1, s2); acb_addmul(y_ch[i], quad[0][i], t1, prec);
            acb_set_d(t1, s3); acb_addmul(y_ch[i], quad[1][i], t1, prec);
            acb_set_d(t1, s2*s2); acb_addmul(y_ch[i], quad[2][i], t1, prec);
            acb_set_d(t1, s2*s3); acb_addmul(y_ch[i], quad[3][i], t1, prec);
            acb_set_d(t1, s3*s3); acb_addmul(y_ch[i], quad[4][i], t1, prec);
            acb_set_mid(y_ch[i], y_ch[i], is_real);
        }
        char cpath[40]; snprintf(cpath, sizeof(cpath), "%s%d", path, q);
        sp->ch[q] = build_sheet_tree_p(y_ch, m2c_i + sx[q]*hh2, hh2, m3c_i + sy[q]*hh3, hh3,
                                     chart, is_real, 1.0, dep + 1, max_dep, prec, sc, n_leaves_out, cpath);
        for (int i = 0; i < 6; i++) acb_clear(y_ch[i]);
        if (!sp->ch[q]) { node_free(sp); sp = NULL; break; }
    }
    for (int i = 0; i < 6; i++) acb_clear(y_cur[i]);
    for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_clear(quad[k][i]);
    acb_clear(m2a); acb_clear(m3a); acb_clear(t1);
    return sp;
}

static sheet_node_t *build_sheet_tree(const acb_t y_init[6], int64_t m2c_i, int64_t h2_i, int64_t m3c_i, int64_t h3_i,
                                      int chart, int is_real, double rad_mult, int dep, int max_dep,
                                      slong prec, tm2_scratch_t *sc, int *n_leaves_out) {
    return build_sheet_tree_p(y_init, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, rad_mult, dep, max_dep, prec, sc, n_leaves_out, "r");
}

/* Neighbouring leaves have to agree on their common edge: the polydisc of one lies in that of the other along the whole edge. fix_tree_edges enlarges radii until this holds. */
typedef struct { zcint_t a0, a1, a3; mpz_t rre, rim; } ctm1d_t;
static void ctm1d_init(ctm1d_t *x) {
    mpz_init(x->a0.re); mpz_init(x->a0.im); mpz_init(x->a1.re); mpz_init(x->a1.im);
    mpz_init(x->a3.re); mpz_init(x->a3.im); mpz_init(x->rre); mpz_init(x->rim);
}
static void ctm1d_clear(ctm1d_t *x) {
    mpz_clear(x->a0.re); mpz_clear(x->a0.im); mpz_clear(x->a1.re); mpz_clear(x->a1.im);
    mpz_clear(x->a3.re); mpz_clear(x->a3.im); mpz_clear(x->rre); mpz_clear(x->rim);
}
static void ctm1d_restrict(ctm1d_t out[6], const leaf_cert_t *L, int side) {
    for (int i = 0; i < 6; i++) {
        mpz_set_ui(out[i].rre, 0); mpz_set_ui(out[i].rim, 0);
        if (side == 0) {
            mpz_sub(out[i].a0.re, L->c[0][i].re, L->c[1][i].re); mpz_add(out[i].a0.re, out[i].a0.re, L->c[3][i].re);
            mpz_sub(out[i].a0.im, L->c[0][i].im, L->c[1][i].im); mpz_add(out[i].a0.im, out[i].a0.im, L->c[3][i].im);
            mpz_sub(out[i].a1.re, L->c[2][i].re, L->c[4][i].re); mpz_sub(out[i].a1.im, L->c[2][i].im, L->c[4][i].im);
            mpz_set(out[i].a3.re, L->c[5][i].re); mpz_set(out[i].a3.im, L->c[5][i].im);
        } else if (side == 1) {
            mpz_add(out[i].a0.re, L->c[0][i].re, L->c[1][i].re); mpz_add(out[i].a0.re, out[i].a0.re, L->c[3][i].re);
            mpz_add(out[i].a0.im, L->c[0][i].im, L->c[1][i].im); mpz_add(out[i].a0.im, out[i].a0.im, L->c[3][i].im);
            mpz_add(out[i].a1.re, L->c[2][i].re, L->c[4][i].re); mpz_add(out[i].a1.im, L->c[2][i].im, L->c[4][i].im);
            mpz_set(out[i].a3.re, L->c[5][i].re); mpz_set(out[i].a3.im, L->c[5][i].im);
        } else if (side == 2) {
            mpz_sub(out[i].a0.re, L->c[0][i].re, L->c[2][i].re); mpz_add(out[i].a0.re, out[i].a0.re, L->c[5][i].re);
            mpz_sub(out[i].a0.im, L->c[0][i].im, L->c[2][i].im); mpz_add(out[i].a0.im, out[i].a0.im, L->c[5][i].im);
            mpz_sub(out[i].a1.re, L->c[1][i].re, L->c[4][i].re); mpz_sub(out[i].a1.im, L->c[1][i].im, L->c[4][i].im);
            mpz_set(out[i].a3.re, L->c[3][i].re); mpz_set(out[i].a3.im, L->c[3][i].im);
        } else {
            mpz_add(out[i].a0.re, L->c[0][i].re, L->c[2][i].re); mpz_add(out[i].a0.re, out[i].a0.re, L->c[5][i].re);
            mpz_add(out[i].a0.im, L->c[0][i].im, L->c[2][i].im); mpz_add(out[i].a0.im, out[i].a0.im, L->c[5][i].im);
            mpz_add(out[i].a1.re, L->c[1][i].re, L->c[4][i].re); mpz_add(out[i].a1.im, L->c[1][i].im, L->c[4][i].im);
            mpz_set(out[i].a3.re, L->c[3][i].re); mpz_set(out[i].a3.im, L->c[3][i].im);
        }
    }
}
static void mpz_fdiv4(mpz_t out, const mpz_t x) { mpz_fdiv_q_2exp(out, x, 2); }
static void ctm1d_half(ctm1d_t out[6], const ctm1d_t in[6], int right_half) {
    mpz_t t1, t2; mpz_init(t1); mpz_init(t2);
    for (int i = 0; i < 6; i++) {
        for (int is_im = 0; is_im < 2; is_im++) {
            const mpz_t *a0 = is_im ? &in[i].a0.im : &in[i].a0.re;
            const mpz_t *a1 = is_im ? &in[i].a1.im : &in[i].a1.re;
            const mpz_t *a3 = is_im ? &in[i].a3.im : &in[i].a3.re;
            mpz_t *b0 = is_im ? &out[i].a0.im : &out[i].a0.re;
            mpz_t *b1 = is_im ? &out[i].a1.im : &out[i].a1.re;
            mpz_t *b3 = is_im ? &out[i].a3.im : &out[i].a3.re;
            mpz_mul_si(t1, *a0, 4); mpz_mul_si(t2, *a1, 2);
            if (right_half) mpz_add(t1, t1, t2); else mpz_sub(t1, t1, t2);
            mpz_add(t1, t1, *a3); mpz_fdiv4(*b0, t1);
            mpz_mul_si(t1, *a1, 2); mpz_mul_si(t2, *a3, 2);
            if (right_half) mpz_add(t1, t1, t2); else mpz_sub(t1, t1, t2);
            mpz_fdiv4(*b1, t1);
            mpz_fdiv4(*b3, *a3);
        }
        mpz_add_ui(out[i].rre, in[i].rre, 3);
        mpz_add_ui(out[i].rim, in[i].rim, 3);
    }
    mpz_clear(t1); mpz_clear(t2);
}
static void ctm1d_diff_norm_ub(mpz_t out, const ctm1d_t *x, const ctm1d_t *y) {
    mpz_t d0, d1, d3, rr, lo, hi, a, b, s;
    mpz_init(d0); mpz_init(d1); mpz_init(d3); mpz_init(rr);
    mpz_init(lo); mpz_init(hi); mpz_init(a); mpz_init(b); mpz_init(s);
    mpz_set_ui(out, 0);
    for (int is_im = 0; is_im < 2; is_im++) {
        mpz_sub(d0, is_im ? x->a0.im : x->a0.re, is_im ? y->a0.im : y->a0.re);
        mpz_sub(d1, is_im ? x->a1.im : x->a1.re, is_im ? y->a1.im : y->a1.re);
        mpz_sub(d3, is_im ? x->a3.im : x->a3.re, is_im ? y->a3.im : y->a3.re);
        mpz_add(rr, is_im ? x->rim : x->rre, is_im ? y->rim : y->rre);
        mpz_abs(a, d1); mpz_add(s, a, rr);
        mpz_set(lo, d0); mpz_set(hi, d0);
        if (mpz_sgn(d3) < 0) mpz_add(lo, lo, d3); else mpz_add(hi, hi, d3);
        mpz_sub(lo, lo, s); mpz_add(hi, hi, s);
        mpz_abs(a, lo); mpz_abs(b, hi);
        mpz_add(out, out, (mpz_cmp(a, b) >= 0) ? a : b);
    }
    mpz_clear(d0); mpz_clear(d1); mpz_clear(d3); mpz_clear(rr);
    mpz_clear(lo); mpz_clear(hi); mpz_clear(a); mpz_clear(b); mpz_clear(s);
}
static int g_edge_changed = 0;
static void fix_leaf_pair_edge(leaf_cert_t *A, const ctm1d_t yA[6], leaf_cert_t *B, const ctm1d_t yB[6]) {
    mpz_t d[6], lhs; mpz_init(lhs);
    int a_in_b = 1, b_in_a = 1;
    for (int i = 0; i < 6; i++) {
        mpz_init(d[i]); ctm1d_diff_norm_ub(d[i], &yA[i], &yB[i]);
        mpz_add(lhs, d[i], A->rad[i]); if (mpz_cmp(lhs, B->rad[i]) > 0) a_in_b = 0;
        mpz_add(lhs, d[i], B->rad[i]); if (mpz_cmp(lhs, A->rad[i]) > 0) b_in_a = 0;
    }
    if (!a_in_b && !b_in_a) {

        for (int i = 0; i < 6; i++) {
            mpz_add(lhs, d[i], A->rad[i]);
            if (mpz_cmp(lhs, B->rad[i]) > 0) { mpz_set(B->rad[i], lhs); g_edge_changed = 1; }
        }
    }
    for (int i = 0; i < 6; i++) mpz_clear(d[i]);
    mpz_clear(lhs);
}
static void fix_leaf_vs_tree(leaf_cert_t *A, const ctm1d_t yA[6], int horiz, sheet_node_t *tB) {
    if (tB->is_leaf) {
        ctm1d_t yB[6]; for (int i = 0; i < 6; i++) ctm1d_init(&yB[i]);
        ctm1d_restrict(yB, &tB->leaf, horiz ? 2 : 0);
        fix_leaf_pair_edge(A, yA, &tB->leaf, yB);
        for (int i = 0; i < 6; i++) ctm1d_clear(&yB[i]);
    } else {
        ctm1d_t h0[6], h1[6]; for (int i = 0; i < 6; i++) { ctm1d_init(&h0[i]); ctm1d_init(&h1[i]); }
        ctm1d_half(h0, yA, 0); ctm1d_half(h1, yA, 1);
        fix_leaf_vs_tree(A, h0, horiz, tB->ch[0]);
        fix_leaf_vs_tree(A, h1, horiz, horiz ? tB->ch[1] : tB->ch[2]);
        for (int i = 0; i < 6; i++) { ctm1d_clear(&h0[i]); ctm1d_clear(&h1[i]); }
    }
}
static void fix_tree_vs_leaf(sheet_node_t *tA, int horiz, leaf_cert_t *B, const ctm1d_t yB[6]) {
    if (tA->is_leaf) {
        ctm1d_t yA[6]; for (int i = 0; i < 6; i++) ctm1d_init(&yA[i]);
        ctm1d_restrict(yA, &tA->leaf, horiz ? 3 : 1);
        fix_leaf_pair_edge(&tA->leaf, yA, B, yB);
        for (int i = 0; i < 6; i++) ctm1d_clear(&yA[i]);
    } else {
        ctm1d_t h0[6], h1[6]; for (int i = 0; i < 6; i++) { ctm1d_init(&h0[i]); ctm1d_init(&h1[i]); }
        ctm1d_half(h0, yB, 0); ctm1d_half(h1, yB, 1);
        fix_tree_vs_leaf(horiz ? tA->ch[2] : tA->ch[1], horiz, B, h0);
        fix_tree_vs_leaf(tA->ch[3], horiz, B, h1);
        for (int i = 0; i < 6; i++) { ctm1d_clear(&h0[i]); ctm1d_clear(&h1[i]); }
    }
}
static void fix_tree_edge_compat(sheet_node_t *tA, sheet_node_t *tB, int horiz) {
    if (tA->is_leaf && tB->is_leaf) {
        ctm1d_t yA[6], yB[6]; for (int i = 0; i < 6; i++) { ctm1d_init(&yA[i]); ctm1d_init(&yB[i]); }
        ctm1d_restrict(yA, &tA->leaf, horiz ? 3 : 1); ctm1d_restrict(yB, &tB->leaf, horiz ? 2 : 0);
        fix_leaf_pair_edge(&tA->leaf, yA, &tB->leaf, yB);
        for (int i = 0; i < 6; i++) { ctm1d_clear(&yA[i]); ctm1d_clear(&yB[i]); }
    } else if (tA->is_leaf && !tB->is_leaf) {
        ctm1d_t yA[6], h0[6], h1[6];
        for (int i = 0; i < 6; i++) { ctm1d_init(&yA[i]); ctm1d_init(&h0[i]); ctm1d_init(&h1[i]); }
        ctm1d_restrict(yA, &tA->leaf, horiz ? 3 : 1);
        ctm1d_half(h0, yA, 0); ctm1d_half(h1, yA, 1);
        fix_leaf_vs_tree(&tA->leaf, h0, horiz, tB->ch[0]);
        fix_leaf_vs_tree(&tA->leaf, h1, horiz, horiz ? tB->ch[1] : tB->ch[2]);
        for (int i = 0; i < 6; i++) { ctm1d_clear(&yA[i]); ctm1d_clear(&h0[i]); ctm1d_clear(&h1[i]); }
    } else if (!tA->is_leaf && tB->is_leaf) {
        ctm1d_t yB[6], h0[6], h1[6];
        for (int i = 0; i < 6; i++) { ctm1d_init(&yB[i]); ctm1d_init(&h0[i]); ctm1d_init(&h1[i]); }
        ctm1d_restrict(yB, &tB->leaf, horiz ? 2 : 0);
        ctm1d_half(h0, yB, 0); ctm1d_half(h1, yB, 1);
        fix_tree_vs_leaf(horiz ? tA->ch[2] : tA->ch[1], horiz, &tB->leaf, h0);
        fix_tree_vs_leaf(tA->ch[3], horiz, &tB->leaf, h1);
        for (int i = 0; i < 6; i++) { ctm1d_clear(&yB[i]); ctm1d_clear(&h0[i]); ctm1d_clear(&h1[i]); }
    } else {
        if (horiz) {
            fix_tree_edge_compat(tA->ch[2], tB->ch[0], 1);
            fix_tree_edge_compat(tA->ch[3], tB->ch[1], 1);
        } else {
            fix_tree_edge_compat(tA->ch[1], tB->ch[0], 0);
            fix_tree_edge_compat(tA->ch[3], tB->ch[2], 0);
        }
    }
}
static void fix_tree_edges(sheet_node_t *t) {
    if (!t || t->is_leaf) return;
    for (int q = 0; q < 4; q++) fix_tree_edges(t->ch[q]);

    fix_tree_edge_compat(t->ch[0], t->ch[1], 0);
    fix_tree_edge_compat(t->ch[0], t->ch[2], 1);
    fix_tree_edge_compat(t->ch[1], t->ch[3], 1);
    fix_tree_edge_compat(t->ch[2], t->ch[3], 0);
}

/* A tree as one line of integers. */
static void frec_node(FILE *f, const sheet_node_t *n) {
    if (!n->is_leaf) { fputs(" S", f); for (int k = 0; k < 4; k++) frec_node(f, n->ch[k]); return; }
    const leaf_cert_t *L = &n->leaf;
    fprintf(f, " L %d %d %d", L->chart, L->kill_code, L->y_mode);
    for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) { fputc(' ', f); mpz_out_str(f, 10, L->c[t][i].re); fputc(' ', f); mpz_out_str(f, 10, L->c[t][i].im); }
    for (int i = 0; i < 6; i++) { fputc(' ', f); mpz_out_str(f, 10, L->rad[i]); }
    int nterms = (L->y_mode == 0) ? 1 : ((L->y_mode == 1) ? 3 : 6);
    for (int t = 0; t < nterms; t++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
        fputc(' ', f); mpz_out_str(f, 10, L->Y[t][i][j].re); fputc(' ', f); mpz_out_str(f, 10, L->Y[t][i][j].im);
    }
}

static double g_seed_m2 = 0.5, g_seed_m3 = 0.5;
/* The start of the Newton steps: the given numbers are already coordinates of the chart. */
static void chart_seed(acb_t y0[6], const double complex x[6], int chart, int is_r, slong *prec) {
    acb_t xs[6];
    for (int i = 0; i < 6; i++) {
        acb_init(xs[i]);
        arb_set_d(acb_realref(xs[i]), creal(x[i])); arb_set_d(acb_imagref(xs[i]), is_r ? 0.0 : cimag(x[i]));
        acb_set(y0[i], xs[i]);
    }
    *prec = 96;
    if (chart == 1) { acb_div(y0[4], xs[4], xs[1], 128); acb_div(y0[5], xs[5], xs[1], 128); *prec = 128; }
    else if (chart == 2) { acb_div(y0[3], xs[3], xs[0], 128); acb_div(y0[5], xs[5], xs[0], 128); *prec = 128; }
    else if (chart == 3) { acb_inv(y0[0], xs[0], 128); acb_div(y0[1], xs[0], xs[1], 128); acb_div(y0[5], xs[5], xs[0], 128); *prec = 128; }
    else if (chart == 5) { acb_div(y0[3], xs[5], xs[3], 128); acb_div(y0[4], xs[5], xs[4], 128); acb_mul(y0[5], xs[5], xs[5], 128); acb_inv(y0[5], y0[5], 128); *prec = 128; }
    else if (chart >= 7) {
        *prec = 128;
        if (!getenv("C143_SEED_CHART")) {
            acb_t m2a, m3a; acb_init(m2a); acb_init(m3a);
            acb_set_d(m2a, g_seed_m2); acb_set_d(m3a, g_seed_m3);
            if (chart == 7) std_to_chart_acb_c7(y0, xs, m2a, m3a, 128); else if (chart == 71) std_to_chart_acb_c71(y0, xs, m2a, m3a, 128); else std_to_chart_acb_c8(y0, xs, m2a, m3a, 128);
            acb_clear(m2a); acb_clear(m3a);
        }
    }
    for (int i = 0; i < 6; i++) acb_clear(xs[i]);
}

/* Radii given in the table for single leaves (number of the leaf in the order of the pattern, six radii in units of 2^-60), set after the step over the edges. */
typedef struct { long long v[7]; } set_t;
static set_t *g_set = NULL; static long g_nset = 0, g_cset = 0;
static void set_radii(sheet_node_t *t, long *i, long *k) {
    if (!t->is_leaf) { for (int q = 0; q < 4; q++) set_radii(t->ch[q], i, k); return; }
    if (*k < g_nset && g_set[*k].v[0] == *i) { for (int j = 0; j < 6; j++) mpz_set_si(t->leaf.rad[j], g_set[*k].v[j + 1]); (*k)++; }
    (*i)++;
}

/* leaf_emit < TABLE > RECORDS
 * TABLE    BOX name chart m2 h2 m3 h3          middle and half width of the box in both masses, in units of 2^-60
 *          BEG path x0 .. x11                  before a TREE line: start of Newton's method at one node (path = r and the quarters from the root)
 *          CEN leaf x0 .. x11                  before a TREE line: the middle of one leaf (six complex numbers in units of 2^-60) as it is, in the place of the solution by Newton's method
 *          TREE number pattern x0 .. x11       the solution in the middle of the box, six complex numbers, some digits are enough;
 *                                              the pattern as above, or - for a free search down to depth 8
 * RECORDS  BOX name m2 h2 m3 h3 0
 *          T number node                       node = S node node node node | L chart kill_code class integers.. */
int main(void) {
    tm2_scratch_t sc; tm2_scratch_init(&sc); static char line[1 << 24], pat[1 << 23]; char name[256] = "-"; int chart = 7, bad = 0; long long a = 0, b = 0, c = 0, d = 0;
    setenv("C143_SEED_CHART", "1", 1);
    while (fgets(line, sizeof line, stdin)) {
        if (!strncmp(line, "BOX ", 4)) { if (sscanf(line + 4, "%255s %d %lld %lld %lld %lld", name, &chart, &a, &b, &c, &d) != 6) return 2; printf("BOX %s %lld %lld %lld %lld 0\n", name, a, b, c, d); g_seed_m2 = a / 1152921504606846976.0; g_seed_m3 = c / 1152921504606846976.0; if (chart == 8) g_seed_m3 *= g_seed_m3;
            if (b == 0 && d == 0) setenv("C143_MIN_RAD_REL", "1e-6", 1); else unsetenv("C143_MIN_RAD_REL");   /* a single point: radii at least 10^-6 of the value */
            continue; }
        if (!strncmp(line, "BEG ", 4)) { char w[256]; int o = 0; if (sscanf(line + 4, "%255s%n", w, &o) != 1) return 2; char *p = line + 4 + o; if (g_nbeg == g_cbeg) { g_cbeg = g_cbeg ? 2 * g_cbeg : 64; g_beg = realloc(g_beg, g_cbeg * sizeof(beg_t)); } g_beg[g_nbeg].path = strdup(w); for (int i = 0; i < 12; i++) g_beg[g_nbeg].x[i] = strtod(p, &p); g_nbeg++; continue; }
        if (!strncmp(line, "CEN ", 4)) { char *p = line + 4; if (g_ncen == g_ccen) { g_ccen = g_ccen ? 2 * g_ccen : 256; g_cen = realloc(g_cen, g_ccen * sizeof(cen_t)); } g_cen[g_ncen].leaf = strtol(p, &p, 10); g_cen[g_ncen++].x = strdup(p); continue; }
        if (!strncmp(line, "SET ", 4)) { char *p = line + 4; if (g_nset == g_cset) { g_cset = g_cset ? 2 * g_cset : 1024; g_set = realloc(g_set, g_cset * sizeof(set_t)); } for (int i = 0; i < 7; i++) g_set[g_nset].v[i] = strtoll(p, &p, 10); g_nset++; continue; }
        if (strncmp(line, "TREE ", 5)) continue;
        int no, off = 0; if (sscanf(line + 5, "%d %8388607s%n", &no, pat, &off) != 2) return 2;
        char *p = line + 5 + off, *e; double v[12]; for (int i = 0; i < 12; i++) { v[i] = strtod(p, &e); if (e == p) return 2; p = e; }
        double complex x[6]; int real = 1; for (int i = 0; i < 6; i++) { x[i] = v[2 * i] + v[2 * i + 1] * I; if (v[2 * i + 1] != 0) real = 0; }
        acb_t y0[6]; for (int i = 0; i < 6; i++) acb_init(y0[i]); slong prec = (chart == 0 || chart == 4) ? 96 : 128; int nl = 0; for (int i = 0; i < 6; i++) { arb_set_d(acb_realref(y0[i]), creal(x[i])); arb_set_d(acb_imagref(y0[i]), real ? 0.0 : cimag(x[i])); }
        int plain = pat[0] == '='; g_shape = pat[0] == '-' ? NULL : pat + plain; g_other = g_missed = 0; g_cur_tree = no;
        sheet_node_t *t = build_sheet_tree(y0, a, b, c, d, chart, real, 1.0, 0, g_shape ? 24 : 8, prec, &sc, &nl);
        for (int i = 0; i < 6; i++) acb_clear(y0[i]);
        if (g_icen != g_ncen) { fprintf(stderr, "box %s tree %d: CEN lines do not fit\n", name, no); bad++; } if (g_used != g_nbeg) { fprintf(stderr, "box %s tree %d: BEG lines do not fit\n", name, no); bad++; } for (long i = 0; i < g_nbeg; i++) free(g_beg[i].path); g_nbeg = g_used = 0; for (long i = 0; i < g_ncen; i++) free(g_cen[i].x); g_ncen = g_icen = 0;
        if (!t) { fprintf(stderr, "box %s tree %d: not found (%d leaves in another class)\n", name, no, g_other); bad++; continue; }
        if (!plain) for (int k = 0; k < 256; k++) { g_edge_changed = 0; fix_tree_edges(t); if (!g_edge_changed) break; }
        if (g_nset) { long i = 0, k = 0; set_radii(t, &i, &k); if (k != g_nset) { fprintf(stderr, "box %s tree %d: SET lines do not fit\n", name, no); bad++; } g_nset = 0; }
        printf("T %d", no); frec_node(stdout, t); putchar('\n'); node_free(t);
    }
    tm2_scratch_clear(&sc); return bad ? 3 : 0;
}

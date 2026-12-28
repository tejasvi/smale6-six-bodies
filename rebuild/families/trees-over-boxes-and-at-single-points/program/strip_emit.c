/* strip_emit.c: computes the numbers of trees of leaves over boxes in two masses, from the pattern of each tree and its solution in the middle of the box.
   Build: cc -O2 -ffp-contract=off strip_emit.c -o strip_emit -lflint -lgmp -lm   (FLINT 3, GMP)
   Without -ffp-contract=off a compiler may join a product and a sum into one rounding of its own accord; the places where that is wanted say fma. */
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

static const int D_M3[6] = { 2, 0, 2, 0, 1, 2 };
static const int D_ZERO[6] = { 0, 0, 0, 0, 0, 0 };
static int jnz_any(int chart, int k, int j) { if (chart == 7) return J_NZ_c7[k][j]; if (chart == 8) return J_NZ_c8[k][j]; if (chart == 71) return J_NZ_c71[k][j];
    if (chart == 93) return J_NZ_c93[k][j]; if (chart == 96) return J_NZ_c96[k][j]; if (chart == 103) return J_NZ_c103[k][j]; if (chart == 55) return J_NZ_c55[k][j];
    return J_NZ[chart][k][j]; }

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

/* Options of a tree, behind its solution.  Every tree was made with one setting of the following:
   L<a>,<b>          limits of the contraction, for a constant and for another inverse: below the limit a leaf keeps its first radii, else it takes the second ones; without L 0.97,0.97
   R<a>,<b>          factors of the residual and of the matrix term in the bounds; without R 2,2.6
   F<v0>,..,<v5>     least radii of the six unknowns, set before the tests of a leaf
   M<v>              no radius below v, set after the tests
   V<f>              at a single point: no radius below f times the value; without V 0.000001
   D                 the constant terms of the polynomials are rounded to doubles
   P                 2.2 a + 10^-13 b in the second radii: the first product goes into the sum unrounded; without P both products are rounded
   <leaf>.<place>:<d>     this one number plus d at the very end (leaves counted from 0 in the order of the pattern, places from 0 in the order of a record: 72 of the polynomials, 6 radii, then the inverse)
   Radii in units of 2^-60. */
static long long g_min_rad = 0; static double g_floor[6], g_factor[2] = { 2.0, 2.6 }, g_limit[2] = { 0.97, 0.97 }; static double g_point = 1e-6; static int g_unrounded = 0, g_doubles = 0;
typedef struct { int leaf, place; long long d; } change_t;
static change_t *g_change = NULL; static int g_nchange = 0;
static void floor_radii(double R[6]) { for (int i = 0; i < 6; i++) if (R[i] < g_floor[i]) R[i] = g_floor[i]; }
static int read_options(char *p) {
    static int cap = 0;
    g_min_rad = 0; g_nchange = 0; g_unrounded = 0; g_doubles = 0; g_point = 1e-6; g_factor[0] = 2.0; g_factor[1] = 2.6; g_limit[0] = g_limit[1] = 0.97; for (int i = 0; i < 6; i++) g_floor[i] = 0;
    for (char *w = strtok(p, " \n"); w; w = strtok(NULL, " \n")) {
        long long v[6]; change_t c;
        if (sscanf(w, "L%lf,%lf", &g_limit[0], &g_limit[1]) == 2 || sscanf(w, "R%lf,%lf", &g_factor[0], &g_factor[1]) == 2 || sscanf(w, "M%lld", &g_min_rad) == 1 || sscanf(w, "V%lf", &g_point) == 1) ;
        else if (!strcmp(w, "P")) g_unrounded = 1;
        else if (!strcmp(w, "D")) g_doubles = 1;
        else if (sscanf(w, "F%lld,%lld,%lld,%lld,%lld,%lld", v, v + 1, v + 2, v + 3, v + 4, v + 5) == 6) for (int i = 0; i < 6; i++) g_floor[i] = v[i] / 1152921504606846976.0;
        else if (sscanf(w, "%d.%d:%lld", &c.leaf, &c.place, &c.d) == 3 && c.place >= 0 && c.place < 510) {
            if (g_nchange == cap) g_change = realloc(g_change, (cap = 2 * cap + 16) * sizeof *g_change);
            g_change[g_nchange++] = c;
        } else return 0;
    }
    return 1;
}
static int g_want_kill = 0, g_want_y = -1, g_second = 0; static double g_ratio = 0;   /* the leaf that is wanted: kill code, class of the inverse (-1: only the polynomials, for a split), the other radii; contraction with the first radii */
/* One leaf: over the whole box one quadratic polynomial for each unknown, an approximate inverse of the Jacobian (constant, linear or quadratic in the masses)
   and six radii, so that a Krawczyk step maps the polydisc into itself. Everything is rounded to integers in units of 2^-60; the tests are those that the kernel repeats. Returns 0 if they fail.
   kill_code says how the kernel sees that the solution is no central configuration with positive masses at the place. */
static int try_build_leaf(const acb_t y_mid_in[6], int64_t m2c_i, int64_t h2_i, int64_t m3c_i, int64_t h3_i,
                          int chart, int is_real, slong prec, tm2_scratch_t *sc,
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

    if (!eval_FJ_tm2(F0, J0, y0, &m2_tm, &m3_tm, chart, prec, sc)) goto cleanup;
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
    if (!eval_FJ_tm2(F1, J0, y_lin, &m2_tm, &m3_tm, chart, prec, sc)) goto cleanup;
    for (int k = 2; k < 5; k++) {
        for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vF, i, 0), F1[i].a[k + 1], is_real);
        acb_mat_mul(vA[k], Yc, vF, prec); acb_mat_neg(vA[k], vA[k]);
        for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vA[k], i, 0), acb_mat_entry(vA[k], i, 0), is_real);
    }
    for (int i = 0; i < 6; i++) {
        tm2_zero(&y_quad[i]); acb_set_mid(y_quad[i].a[0], y_mid_in[i], is_real);
        for (int k = 0; k < 5; k++) { acb_set(y_quad[i].a[k + 1], acb_mat_entry(vA[k], i, 0)); acb_set(quad_out[k][i], acb_mat_entry(vA[k], i, 0)); }
    }

    if (g_want_y < 0) goto cleanup;                             /* a split: the quarters start from these polynomials */

    for (int i = 0; i < 6; i++) {
        for (int t = 0; t < 6; t++) {
            acb_to_zcint(&out_leaf->c[t][i], y_quad[i].a[t], is_real);
            if (g_doubles && t == 0) { mpz_set_d(out_leaf->c[0][i].re, rint(ldexp(arf_get_d(arb_midref(acb_realref(y_quad[i].a[0])), ARF_RND_NEAR), 60))); mpz_set_d(out_leaf->c[0][i].im, rint(ldexp(arf_get_d(arb_midref(acb_imagref(y_quad[i].a[0])), ARF_RND_NEAR), 60))); }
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

        tm2_mul_s(&Y_lean[i][j], &Y_tm[i][j], &im3_p[DD[j]], prec, sc);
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
    tm2_t s_tm, p_tm, J_lean_kj; tm2_init(&s_tm); tm2_init(&p_tm); tm2_init(&J_lean_kj);
    int ok_radii = 0, ym = g_want_y;
    {
        int nterms = (ym == 0) ? 1 : ((ym == 1) ? 3 : 6);
        for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
            tm2_zero(&Y_try[i][j]);
            for (int t = 0; t < nterms; t++) zcint_to_acb(Y_try[i][j].a[t], &out_leaf->Y[t][i][j], prec);
        }
        int r0_ok = 1;
        for (int i = 0; i < 6; i++) {
            tm2_zero(&s_tm);
            for (int j = 0; j < 6; j++) { tm2_mul_s(&p_tm, &Y_try[i][j], &Fq_lean[j], prec, sc); tm2_add(&s_tm, &s_tm, &p_tm, prec); }

            r0[i] = g_factor[0] * tm2_abs_ub(&s_tm, prec);
            if (!isfinite(r0[i])) { r0_ok = 0; break; }
            R[i] = fma(2.8, r0[i], 1e-12 * y_abs[i]);
        }
        floor_radii(R);
        if (!r0_ok) goto no_radii;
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
            for (int i = 0; i < 6; i++) {
                double mr = 0.0;
                for (int j = 0; j < 6; j++) {
                    tm2_set_si(&s_tm, (i == j) ? 1 : 0);
                    for (int k = 0; k < 6; k++) {
                        if (!jnz_any(chart, k, j)) continue;
                        tm2_mul_s(&J_lean_kj, &J_U[k][j], &m3_p[DD[k]], prec, sc);
                        tm2_mul_s(&p_tm, &Y_try[i][k], &J_lean_kj, prec, sc);
                        tm2_sub(&s_tm, &s_tm, &p_tm, prec);
                    }
                    mr = fma(g_factor[1] * tm2_abs_ub(&s_tm, prec), R[j], mr);
                }
                next_R[i] = r0[i] + mr;
                if (!isfinite(next_R[i])) { all_fin = 0; max_rat = 1e9; break; }
                double rat = next_R[i] / R[i];
                if (rat > max_rat) max_rat = rat;
            }
            double lim = 0.97;
            if (kpass == 0) { lim = g_limit[ym > 0]; g_ratio = max_rat; if (g_second) lim = (max_rat < lim) ? 0 : 1e300; }
            if (isfinite(max_rat) && max_rat < lim) break;
            if (kpass == 0 && all_fin && max_rat < 1e4) {
                int sane = 1;
                for (int i = 0; i < 6; i++) if (!(next_R[i] < 0.20 * (y_abs[i] + 1.0))) { sane = 0; break; }
                if (!sane) break;
                for (int i = 0; i < 6; i++) R[i] = g_unrounded ? fma(2.2, next_R[i], 1e-13 * y_abs[i]) : 2.2 * next_R[i] + 1e-13 * y_abs[i];
                floor_radii(R);
            } else break;
        }
        double lim2 = (g_second && g_ratio >= g_limit[ym > 0]) ? 1e300 : 0.97;
        if (isfinite(max_rat) && max_rat < lim2) ok_radii = 1;
    }
no_radii:
    tm2_clear(&s_tm); tm2_clear(&p_tm); tm2_clear(&J_lean_kj);
    for (int j = 0; j < 6; j++) tm2_clear(&Fq_lean[j]);
    arb_clear(ta);
    if (!ok_radii) goto cleanup;

    out_leaf->chart = chart;
    out_leaf->kill_code = g_want_kill;                          /* no other number of the leaf depends on it */
    out_leaf->y_mode = ym;
    for (int i = 0; i < 6; i++) double_ceil_scaled_mpz(out_leaf->rad[i], R[i]);
    for (int i = 0; i < 6; i++) if (mpz_cmp_si(out_leaf->rad[i], g_min_rad) < 0) mpz_set_si(out_leaf->rad[i], g_min_rad);
    if (h2_i == 0 && h3_i == 0) {                               /* a single point: radii at least a part of the value */
        double rel = g_point; mpz_t a, b; mpz_init(a); mpz_init(b);
        for (int i = 0; i < 6; i++) {
          mpz_abs(a, out_leaf->c[0][i].re); mpz_abs(b, out_leaf->c[0][i].im); mpz_add(a, a, b);
          double v = mpz_get_d(a) * rel; mpz_set_d(b, v + 1.0);
          if (mpz_cmp(out_leaf->rad[i], b) < 0) mpz_set(out_leaf->rad[i], b);
        }
        mpz_clear(a); mpz_clear(b);
    }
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

/* The pattern of the tree that is being built: S = split into four quarters, else one letter a leaf, 'a' + 3 * kill code + class of the inverse; ! before it: the radii of the other pass. */
static const char *g_shape = NULL;
/* A tree over a box: solve in the middle, then one leaf or four quarters (lower left, lower right, upper left, upper right). */
static sheet_node_t *build_sheet_tree(const acb_t y_init[6], int64_t m2c_i, int64_t h2_i, int64_t m3c_i, int64_t h3_i,
                                      int chart, int is_real, int dep, slong prec, tm2_scratch_t *sc) {
    acb_t y_cur[6], m2a, m3a, quad[5][6], t1;
    acb_init(m2a); acb_init(m3a); acb_init(t1);
    arb_set_si(acb_realref(m2a), m2c_i); arb_mul_2exp_si(acb_realref(m2a), acb_realref(m2a), -60); arb_zero(acb_imagref(m2a));
    arb_set_si(acb_realref(m3a), m3c_i); arb_mul_2exp_si(acb_realref(m3a), acb_realref(m3a), -60); arb_zero(acb_imagref(m3a));
    for (int i = 0; i < 6; i++) { acb_init(y_cur[i]); acb_set(y_cur[i], y_init[i]); }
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
    int second = 0, ok = 0;
    if (*g_shape == '!') { second = 1; g_shape++; }
    char c = *g_shape; if (c) g_shape++;
    if (c == 'S') {
        if (prec < 128) { prec = 128; newton_chart(y_cur, m2a, m3a, chart, is_real, 6, prec); }
        g_want_y = -1;
        try_build_leaf(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, prec, sc, &node->leaf, quad);
    } else if (c) {
        g_want_kill = (c - 'a') / 3; g_want_y = (c - 'a') % 3; g_second = second;
        ok = try_build_leaf(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, prec, sc, &node->leaf, quad);
        if (!ok && !second && g_ratio >= g_limit[g_want_y > 0] && g_ratio < 1e6) { g_second = 1; ok = try_build_leaf(y_cur, m2c_i, h2_i, m3c_i, h3_i, chart, is_real, prec, sc, &node->leaf, quad); }
    }
    if (ok) {
        node->is_leaf = 1;
        for (int i = 0; i < 6; i++) acb_clear(y_cur[i]);
        for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_clear(quad[k][i]);
        acb_clear(m2a); acb_clear(m3a); acb_clear(t1);
        return node;
    }

    node->is_leaf = 1; node_free(node);
    if (c != 'S' || dep >= 24 || (h2_i & 1) || (h3_i & 1)) {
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
        sp->ch[q] = build_sheet_tree(y_ch, m2c_i + sx[q]*hh2, hh2, m3c_i + sy[q]*hh3, hh3, chart, is_real, dep + 1, prec, sc);
        for (int i = 0; i < 6; i++) acb_clear(y_ch[i]);
        if (!sp->ch[q]) { node_free(sp); sp = NULL; break; }
    }
    for (int i = 0; i < 6; i++) acb_clear(y_cur[i]);
    for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_clear(quad[k][i]);
    acb_clear(m2a); acb_clear(m3a); acb_clear(t1);
    return sp;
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

/* the single corrections of a tree */
static void change_numbers(sheet_node_t *t, int *k) {
    if (!t->is_leaf) { for (int q = 0; q < 4; q++) change_numbers(t->ch[q], k); return; }
    leaf_cert_t *L = &t->leaf;
    for (int m = 0; m < g_nchange; m++) if (g_change[m].leaf == *k) {
        int p = g_change[m].place, q = p - 78; zcint_t *z = p < 72 ? &L->c[p / 12][p % 12 / 2] : q >= 0 ? &L->Y[q / 72][q % 72 / 12][q % 12 / 2] : NULL;
        mpz_ptr x = !z ? L->rad[p - 72] : p % 2 ? z->im : z->re; mpz_t d; mpz_init_set_si(d, g_change[m].d); mpz_add(x, x, d); mpz_clear(d);
    }
    ++*k;
}

/* strip_emit < TABLE > RECORDS
 * TABLE    BOX name chart m2 h2 m3 h3                    middle and half width of the box in both masses, in units of 2^-60
 *          TREE number pattern x0 .. x11 [options]       pattern as above; the solution in the middle of the box, six complex numbers, some digits are enough
 * RECORDS  T number node                                 node = S node node node node | L chart kill_code class integers..
 * A solution whose imaginary parts are all 0 is computed as a real one. */
int main(void) {
    tm2_scratch_t sc; tm2_scratch_init(&sc); static char line[1 << 24], pat[1 << 23]; char name[256] = "-"; int chart = 7, bad = 0; long long a = 0, b = 0, c = 0, d = 0;
    while (fgets(line, sizeof line, stdin)) {
        if (!strncmp(line, "BOX ", 4)) { if (sscanf(line + 4, "%255s %d %lld %lld %lld %lld", name, &chart, &a, &b, &c, &d) != 6) return 2; continue; }
        if (strncmp(line, "TREE ", 5)) continue;
        int no, off = 0; if (sscanf(line + 5, "%d %8388607s%n", &no, pat, &off) != 2) return 2;
        char *p = line + 5 + off, *e; double v[12]; for (int i = 0; i < 12; i++) { v[i] = strtod(p, &e); if (e == p) return 2; p = e; }
        if (!read_options(p)) return 2;
        int real = 1; for (int i = 0; i < 6; i++) if (v[2 * i + 1] != 0) real = 0;
        acb_t y0[6]; for (int i = 0; i < 6; i++) { acb_init(y0[i]); arb_set_d(acb_realref(y0[i]), v[2 * i]); arb_set_d(acb_imagref(y0[i]), v[2 * i + 1]); }
        g_shape = pat;
        sheet_node_t *t = build_sheet_tree(y0, a, b, c, d, chart, real, 0, (chart == 0 || chart == 4) ? 96 : 128, &sc);
        for (int i = 0; i < 6; i++) acb_clear(y0[i]);
        if (!t || *g_shape) { fprintf(stderr, "box %s tree %d: no such tree\n", name, no); bad++; if (t) node_free(t); continue; }
        for (int k = 0; k < 256; k++) { g_edge_changed = 0; fix_tree_edges(t); if (!g_edge_changed) break; }
        if (g_nchange) { int k = 0; change_numbers(t, &k); }
        printf("T %d", no); frec_node(stdout, t); putchar('\n'); node_free(t);
    }
    tm2_scratch_clear(&sc); return bad ? 3 : 0;
}

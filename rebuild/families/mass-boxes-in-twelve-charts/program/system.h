/* The system of six equations and its Jacobian in every chart, Newton steps in a chart (newton_chart). */
#include "chart7.h"
#include "chart8.h"
#include "chart71.h"
#include "chart92.h"
#include "chart93.h"
#include "chart101.h"
#include "chart102.h"
#include "chart55.h"
static void eval_FJ_acb(acb_t F[6], acb_mat_t J, const acb_t x[6], const acb_t m2, const acb_t m3, int chart, slong prec) {
    if (chart == 7) { eval_FJ_acb_c7(F, J, x, m2, m3, prec); return; }
    if (chart == 8) { eval_FJ_acb_c8(F, J, x, m2, m3, prec); return; }
    if (chart == 71) { eval_FJ_acb_c71(F, J, x, m2, m3, prec); return; }
    if (chart == 92 || chart == 97 || chart == 98) { eval_FJ_acb_c92(F, J, x, m2, m3, prec); return; }
    if (chart == 93) { eval_FJ_acb_c93(F, J, x, m2, m3, prec); return; }
    if (chart == 101) { eval_FJ_acb_c101(F, J, x, m2, m3, prec); return; }
    if (chart == 102) { eval_FJ_acb_c102(F, J, x, m2, m3, prec); return; }
    if (chart == 55) { eval_FJ_acb_c55(F, J, x, m2, m3, prec); return; }
    acb_t im3, dw3, w3, p2_2, p2_3, p3_2, p3_3, u2, u3, v2, v3, omw2, omw3, w23, u32;
    acb_t c3_2, c3_3, c4_2, c4_3, c5_2, c5_3, w2_2, w3_2, du2_dp2, du3_dp3, du3_dw2, dv2_dp2, dv2_dw2, dv3_dp3, dv3_dw2, t1, t2, t3, t4, one;
    acb_init(im3); acb_init(dw3); acb_init(w3); acb_init(p2_2); acb_init(p2_3); acb_init(p3_2); acb_init(p3_3);
    acb_init(u2); acb_init(u3); acb_init(v2); acb_init(v3); acb_init(omw2); acb_init(omw3); acb_init(w23); acb_init(u32);
    acb_init(c3_2); acb_init(c3_3); acb_init(c4_2); acb_init(c4_3); acb_init(c5_2); acb_init(c5_3); acb_init(w2_2); acb_init(w3_2);
    acb_init(du2_dp2); acb_init(du3_dp3); acb_init(du3_dw2); acb_init(dv2_dp2); acb_init(dv2_dw2); acb_init(dv3_dp3); acb_init(dv3_dw2);
    acb_init(t1); acb_init(t2); acb_init(t3); acb_init(t4); acb_init(one); acb_one(one);
    const acb_struct *p2 = x[0], *p3 = x[1], *w2 = x[2], *x3 = x[3], *x4 = x[4], *x5 = x[5];
    acb_inv(im3, m3, prec); acb_mul(dw3, m2, im3, prec); acb_neg(dw3, dw3);
    acb_mul(t1, m2, w2, prec); acb_add_si(t1, t1, 1, prec); acb_mul(w3, t1, im3, prec); acb_neg(w3, w3);
    acb_mul(p2_2, p2, p2, prec); acb_mul(p2_3, p2_2, p2, prec); acb_mul(p3_2, p3, p3, prec); acb_mul(p3_3, p3_2, p3, prec);
    acb_mul(u2, p2_2, w2, prec); acb_mul(u3, p3_2, w3, prec); acb_mul(v2, u2, w2, prec); acb_mul(v3, u3, w3, prec);
    acb_mul(w2_2, w2, w2, prec); acb_mul(w3_2, w3, w3, prec);
    acb_mul(c3_2, x3, x3, prec); acb_mul(c3_3, c3_2, x3, prec); acb_mul(c4_2, x4, x4, prec); acb_mul(c4_3, c4_2, x4, prec); acb_mul(c5_2, x5, x5, prec); acb_mul(c5_3, c5_2, x5, prec);
    acb_sub(omw2, one, w2, prec); acb_sub(omw3, one, w3, prec); acb_sub(w23, w2, w3, prec); acb_sub(u32, u3, u2, prec);
    acb_mul(du2_dp2, p2, w2, prec); acb_mul_2exp_si(du2_dp2, du2_dp2, 1); acb_mul(du3_dp3, p3, w3, prec); acb_mul_2exp_si(du3_dp3, du3_dp3, 1);
    acb_mul(du3_dw2, p3_2, dw3, prec); acb_mul(dv2_dp2, du2_dp2, w2, prec); acb_mul_2exp_si(dv2_dw2, u2, 1);
    acb_mul(dv3_dp3, du3_dp3, w3, prec); acb_mul(dv3_dw2, u3, dw3, prec); acb_mul_2exp_si(dv3_dw2, dv3_dw2, 1);
    acb_mat_zero(J);
    acb_mul(t1, m2, p2_3, prec); acb_mul(t1, t1, w2, prec); acb_mul(t2, m3, p3_3, prec); acb_mul(t2, t2, w3, prec); acb_add(F[3], t1, t2, prec); acb_add_si(F[3], F[3], 1, prec);
    acb_mul(t1, m2, u2, prec); acb_mul_si(acb_mat_entry(J, 3, 0), t1, 3, prec); acb_mul(t1, m3, u3, prec); acb_mul_si(acb_mat_entry(J, 3, 1), t1, 3, prec);
    acb_sub(t1, p2_3, p3_3, prec); acb_mul(acb_mat_entry(J, 3, 2), m2, t1, prec);
    if (chart == 0) {
        acb_mul(t1, c5_2, u32, prec); acb_mul(t1, t1, w23, prec); acb_mul(t2, u2, u3, prec); acb_sub(F[0], t1, t2, prec);
        acb_sub(t3, u2, one, prec); acb_mul(t1, c3_2, t3, prec); acb_mul(t1, t1, omw2, prec); acb_sub(F[1], t1, u2, prec);
        acb_sub(t4, u3, one, prec); acb_mul(t1, c4_2, t4, prec); acb_mul(t1, t1, omw3, prec); acb_sub(F[2], t1, u3, prec);
        acb_mul(F[4], w23, c5_3, prec); acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, p3_3, prec); acb_addmul(F[4], t1, c3_3, prec);
        acb_mul(t2, w2, omw3, prec); acb_mul(t2, t2, p2_3, prec); acb_submul(F[4], t2, c4_3, prec);
        acb_sub(t1, v2, v3, prec); acb_mul(F[5], t1, c5_3, prec); acb_sub(t1, one, v2, prec); acb_mul(t1, v3, t1, prec); acb_addmul(F[5], t1, c3_3, prec);
        acb_sub(t2, one, v3, prec); acb_mul(t2, v2, t2, prec); acb_submul(F[5], t2, c4_3, prec);
        acb_mul(t1, c5_2, w23, prec); acb_neg(t2, t1); acb_sub(t2, t2, u3, prec); acb_mul(acb_mat_entry(J, 0, 0), t2, du2_dp2, prec);
        acb_sub(t2, t1, u2, prec); acb_mul(acb_mat_entry(J, 0, 1), t2, du3_dp3, prec);
        acb_sub(t1, du3_dw2, p2_2, prec); acb_mul(t1, t1, w23, prec); acb_sub(t2, one, dw3, prec); acb_addmul(t1, u32, t2, prec); acb_mul(t1, c5_2, t1, prec);
        acb_mul(t2, p2_2, u3, prec); acb_addmul(t2, u2, du3_dw2, prec); acb_sub(acb_mat_entry(J, 0, 2), t1, t2, prec);
        acb_mul(t1, x5, u32, prec); acb_mul(t1, t1, w23, prec); acb_mul_2exp_si(acb_mat_entry(J, 0, 5), t1, 1);
        acb_mul(t1, c3_2, omw2, prec); acb_sub(t1, t1, one, prec); acb_mul(acb_mat_entry(J, 1, 0), t1, du2_dp2, prec);
        acb_mul(t1, p2_2, omw2, prec); acb_sub(t1, t1, t3, prec); acb_mul(t1, c3_2, t1, prec); acb_sub(acb_mat_entry(J, 1, 2), t1, p2_2, prec);
        acb_mul(t1, x3, t3, prec); acb_mul(t1, t1, omw2, prec); acb_mul_2exp_si(acb_mat_entry(J, 1, 3), t1, 1);
        acb_mul(t1, c4_2, omw3, prec); acb_sub(t1, t1, one, prec); acb_mul(acb_mat_entry(J, 2, 1), t1, du3_dp3, prec);
        acb_mul(t1, p3_2, omw3, prec); acb_sub(t1, t1, t4, prec); acb_mul(t1, c4_2, t1, prec); acb_sub(t1, t1, p3_2, prec); acb_mul(acb_mat_entry(J, 2, 2), t1, dw3, prec);
        acb_mul(t1, x4, t4, prec); acb_mul(t1, t1, omw3, prec); acb_mul_2exp_si(acb_mat_entry(J, 2, 4), t1, 1);
        acb_mul(t1, w2, omw3, prec); acb_mul(t1, t1, p2_2, prec); acb_mul(t1, t1, c4_3, prec); acb_mul_si(acb_mat_entry(J, 4, 0), t1, -3, prec);
        acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, p3_2, prec); acb_mul(t1, t1, c3_3, prec); acb_mul_si(acb_mat_entry(J, 4, 1), t1, 3, prec);
        acb_sub(t1, one, dw3, prec); acb_mul(acb_mat_entry(J, 4, 2), t1, c5_3, prec);
        acb_mul(t1, dw3, omw2, prec); acb_sub(t1, t1, w3, prec); acb_mul(t1, t1, p3_3, prec); acb_addmul(acb_mat_entry(J, 4, 2), t1, c3_3, prec);
        acb_mul(t2, w2, dw3, prec); acb_sub(t1, omw3, t2, prec); acb_mul(t1, t1, p2_3, prec); acb_submul(acb_mat_entry(J, 4, 2), t1, c4_3, prec);
        acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, p3_3, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 4, 3), t1, 3, prec);
        acb_mul(t1, w2, omw3, prec); acb_mul(t1, t1, p2_3, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 4, 4), t1, -3, prec);
        acb_mul(t1, w23, c5_2, prec); acb_mul_si(acb_mat_entry(J, 4, 5), t1, 3, prec);
        acb_set(t1, c5_3); acb_submul(t1, v3, c3_3, prec); acb_sub(t3, one, v3, prec); acb_submul(t1, t3, c4_3, prec);
        acb_neg(t2, c5_3); acb_sub(t4, one, v2, prec); acb_addmul(t2, t4, c3_3, prec); acb_addmul(t2, v2, c4_3, prec);
        acb_mul(acb_mat_entry(J, 5, 0), t1, dv2_dp2, prec); acb_mul(acb_mat_entry(J, 5, 1), t2, dv3_dp3, prec);
        acb_mul(acb_mat_entry(J, 5, 2), t1, dv2_dw2, prec); acb_addmul(acb_mat_entry(J, 5, 2), t2, dv3_dw2, prec);
        acb_mul(t1, v3, t4, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 5, 3), t1, 3, prec);
        acb_mul(t1, v2, t3, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 5, 4), t1, -3, prec);
        acb_sub(t1, v2, v3, prec); acb_mul(t1, t1, c5_2, prec); acb_mul_si(acb_mat_entry(J, 5, 5), t1, 3, prec);
    } else if (chart == 1) {
        acb_mul(t1, c5_2, u32, prec); acb_mul(t1, t1, w23, prec); acb_mul(t2, u2, w3, prec); acb_sub(F[0], t1, t2, prec);
        acb_sub(t3, u2, one, prec); acb_mul(t1, c3_2, t3, prec); acb_mul(t1, t1, omw2, prec); acb_sub(F[1], t1, u2, prec);
        acb_sub(t4, u3, one, prec); acb_mul(t1, c4_2, t4, prec); acb_mul(t1, t1, omw3, prec); acb_sub(F[2], t1, w3, prec);
        acb_mul(F[4], w23, c5_3, prec); acb_mul(t1, w3, omw2, prec); acb_addmul(F[4], t1, c3_3, prec);
        acb_mul(t2, w2, omw3, prec); acb_mul(t2, t2, p2_3, prec); acb_submul(F[4], t2, c4_3, prec);
        acb_sub(t1, v2, v3, prec); acb_mul(t1, t1, p3, prec); acb_mul(F[5], t1, c5_3, prec);
        acb_sub(t1, one, v2, prec); acb_mul(t1, w3_2, t1, prec); acb_addmul(F[5], t1, c3_3, prec);
        acb_sub(t2, one, v3, prec); acb_mul(t2, v2, t2, prec); acb_mul(t2, t2, p3, prec); acb_submul(F[5], t2, c4_3, prec);
        acb_mul(t1, c5_2, w23, prec); acb_neg(t2, t1); acb_sub(t2, t2, w3, prec); acb_mul(acb_mat_entry(J, 0, 0), t2, du2_dp2, prec);
        acb_mul(acb_mat_entry(J, 0, 1), t1, du3_dp3, prec);
        acb_sub(t1, du3_dw2, p2_2, prec); acb_mul(t1, t1, w23, prec); acb_sub(t2, one, dw3, prec); acb_addmul(t1, u32, t2, prec); acb_mul(t1, c5_2, t1, prec);
        acb_mul(t2, p2_2, w3, prec); acb_addmul(t2, u2, dw3, prec); acb_sub(acb_mat_entry(J, 0, 2), t1, t2, prec);
        acb_mul(t1, x5, u32, prec); acb_mul(t1, t1, w23, prec); acb_mul_2exp_si(acb_mat_entry(J, 0, 5), t1, 1);
        acb_mul(t1, c3_2, omw2, prec); acb_sub(t1, t1, one, prec); acb_mul(acb_mat_entry(J, 1, 0), t1, du2_dp2, prec);
        acb_mul(t1, p2_2, omw2, prec); acb_sub(t1, t1, t3, prec); acb_mul(t1, c3_2, t1, prec); acb_sub(acb_mat_entry(J, 1, 2), t1, p2_2, prec);
        acb_mul(t1, x3, t3, prec); acb_mul(t1, t1, omw2, prec); acb_mul_2exp_si(acb_mat_entry(J, 1, 3), t1, 1);
        acb_mul(t1, c4_2, omw3, prec); acb_mul(acb_mat_entry(J, 2, 1), t1, du3_dp3, prec);
        acb_mul(t1, du3_dw2, omw3, prec); acb_submul(t1, t4, dw3, prec); acb_mul(t1, c4_2, t1, prec); acb_sub(acb_mat_entry(J, 2, 2), t1, dw3, prec);
        acb_mul(t1, x4, t4, prec); acb_mul(t1, t1, omw3, prec); acb_mul_2exp_si(acb_mat_entry(J, 2, 4), t1, 1);
        acb_mul(t1, w2, omw3, prec); acb_mul(t1, t1, p2_2, prec); acb_mul(t1, t1, c4_3, prec); acb_mul_si(acb_mat_entry(J, 4, 0), t1, -3, prec);
        acb_sub(t1, one, dw3, prec); acb_mul(acb_mat_entry(J, 4, 2), t1, c5_3, prec);
        acb_mul(t1, dw3, omw2, prec); acb_sub(t1, t1, w3, prec); acb_addmul(acb_mat_entry(J, 4, 2), t1, c3_3, prec);
        acb_mul(t2, w2, dw3, prec); acb_sub(t1, omw3, t2, prec); acb_mul(t1, t1, p2_3, prec); acb_submul(acb_mat_entry(J, 4, 2), t1, c4_3, prec);
        acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 4, 3), t1, 3, prec);
        acb_mul(t1, w2, omw3, prec); acb_mul(t1, t1, p2_3, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 4, 4), t1, -3, prec);
        acb_mul(t1, w23, c5_2, prec); acb_mul_si(acb_mat_entry(J, 4, 5), t1, 3, prec);
        acb_sub(t3, one, v3, prec); acb_sub(t4, one, v2, prec);
        acb_mul(t1, p3, c5_3, prec); acb_submul(t1, w3_2, c3_3, prec); acb_mul(t2, t3, p3, prec); acb_submul(t1, t2, c4_3, prec);
        acb_mul(acb_mat_entry(J, 5, 0), t1, dv2_dp2, prec);
        acb_sub(t2, v2, v3, prec); acb_submul(t2, p3, dv3_dp3, prec); acb_mul(acb_mat_entry(J, 5, 1), t2, c5_3, prec);
        acb_mul(t2, p3, dv3_dp3, prec); acb_sub(t2, t2, t3, prec); acb_mul(t2, v2, t2, prec); acb_addmul(acb_mat_entry(J, 5, 1), t2, c4_3, prec);
        acb_mul(acb_mat_entry(J, 5, 2), t1, dv2_dw2, prec); acb_mul(t2, dv3_dw2, p3, prec); acb_submul(acb_mat_entry(J, 5, 2), t2, c5_3, prec);
        acb_mul(t1, v2, t2, prec); acb_addmul(acb_mat_entry(J, 5, 2), t1, c4_3, prec);
        acb_mul(t1, w3, dw3, prec); acb_mul_2exp_si(t1, t1, 1); acb_mul(t1, t1, t4, prec); acb_addmul(acb_mat_entry(J, 5, 2), t1, c3_3, prec);
        acb_mul(t1, w3_2, t4, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 5, 3), t1, 3, prec);
        acb_mul(t1, v2, t3, prec); acb_mul(t1, t1, p3, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 5, 4), t1, -3, prec);
        acb_sub(t1, v2, v3, prec); acb_mul(t1, t1, p3, prec); acb_mul(t1, t1, c5_2, prec); acb_mul_si(acb_mat_entry(J, 5, 5), t1, 3, prec);
    } else if (chart == 2) {
        acb_mul(t1, c5_2, u32, prec); acb_mul(t1, t1, w23, prec); acb_mul(t2, w2, u3, prec); acb_sub(F[0], t1, t2, prec);
        acb_sub(t3, u2, one, prec); acb_mul(t1, c3_2, t3, prec); acb_mul(t1, t1, omw2, prec); acb_sub(F[1], t1, w2, prec);
        acb_sub(t4, u3, one, prec); acb_mul(t1, c4_2, t4, prec); acb_mul(t1, t1, omw3, prec); acb_sub(F[2], t1, u3, prec);
        acb_mul(F[4], w23, c5_3, prec); acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, p3_3, prec); acb_addmul(F[4], t1, c3_3, prec);
        acb_mul(t2, w2, omw3, prec); acb_submul(F[4], t2, c4_3, prec);
        acb_sub(t1, v2, v3, prec); acb_mul(t1, t1, p2, prec); acb_mul(F[5], t1, c5_3, prec);
        acb_sub(t1, one, v2, prec); acb_mul(t1, v3, t1, prec); acb_mul(t1, t1, p2, prec); acb_addmul(F[5], t1, c3_3, prec);
        acb_sub(t2, one, v3, prec); acb_mul(t2, w2_2, t2, prec); acb_submul(F[5], t2, c4_3, prec);
        acb_mul(t1, c5_2, w23, prec); acb_neg(t2, t1); acb_mul(acb_mat_entry(J, 0, 0), t2, du2_dp2, prec);
        acb_sub(t2, t1, w2, prec); acb_mul(acb_mat_entry(J, 0, 1), t2, du3_dp3, prec);
        acb_sub(t1, du3_dw2, p2_2, prec); acb_mul(t1, t1, w23, prec); acb_sub(t2, one, dw3, prec); acb_addmul(t1, u32, t2, prec); acb_mul(t1, c5_2, t1, prec);
        acb_mul(t2, w2, du3_dw2, prec); acb_add(t2, t2, u3, prec); acb_sub(acb_mat_entry(J, 0, 2), t1, t2, prec);
        acb_mul(t1, x5, u32, prec); acb_mul(t1, t1, w23, prec); acb_mul_2exp_si(acb_mat_entry(J, 0, 5), t1, 1);
        acb_mul(t1, c3_2, omw2, prec); acb_mul(acb_mat_entry(J, 1, 0), t1, du2_dp2, prec);
        acb_mul(t1, p2_2, omw2, prec); acb_sub(t1, t1, t3, prec); acb_mul(t1, c3_2, t1, prec); acb_sub(acb_mat_entry(J, 1, 2), t1, one, prec);
        acb_mul(t1, x3, t3, prec); acb_mul(t1, t1, omw2, prec); acb_mul_2exp_si(acb_mat_entry(J, 1, 3), t1, 1);
        acb_mul(t1, c4_2, omw3, prec); acb_sub(t1, t1, one, prec); acb_mul(acb_mat_entry(J, 2, 1), t1, du3_dp3, prec);
        acb_mul(t1, p3_2, omw3, prec); acb_sub(t1, t1, t4, prec); acb_mul(t1, c4_2, t1, prec); acb_sub(t1, t1, p3_2, prec); acb_mul(acb_mat_entry(J, 2, 2), t1, dw3, prec);
        acb_mul(t1, x4, t4, prec); acb_mul(t1, t1, omw3, prec); acb_mul_2exp_si(acb_mat_entry(J, 2, 4), t1, 1);
        acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, p3_2, prec); acb_mul(t1, t1, c3_3, prec); acb_mul_si(acb_mat_entry(J, 4, 1), t1, 3, prec);
        acb_sub(t1, one, dw3, prec); acb_mul(acb_mat_entry(J, 4, 2), t1, c5_3, prec);
        acb_mul(t1, dw3, omw2, prec); acb_sub(t1, t1, w3, prec); acb_mul(t1, t1, p3_3, prec); acb_addmul(acb_mat_entry(J, 4, 2), t1, c3_3, prec);
        acb_mul(t2, w2, dw3, prec); acb_sub(t1, omw3, t2, prec); acb_submul(acb_mat_entry(J, 4, 2), t1, c4_3, prec);
        acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, p3_3, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 4, 3), t1, 3, prec);
        acb_mul(t1, w2, omw3, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 4, 4), t1, -3, prec);
        acb_mul(t1, w23, c5_2, prec); acb_mul_si(acb_mat_entry(J, 4, 5), t1, 3, prec);
        acb_sub(t3, one, v3, prec); acb_sub(t4, one, v2, prec);
        acb_mul(t1, p2, c5_3, prec); acb_neg(t1, t1); acb_mul(t2, t4, p2, prec); acb_addmul(t1, t2, c3_3, prec); acb_addmul(t1, w2_2, c4_3, prec);
        acb_sub(t2, v2, v3, prec); acb_addmul(t2, p2, dv2_dp2, prec); acb_mul(acb_mat_entry(J, 5, 0), t2, c5_3, prec);
        acb_mul(t2, p2, dv2_dp2, prec); acb_sub(t2, t4, t2, prec); acb_mul(t2, v3, t2, prec); acb_addmul(acb_mat_entry(J, 5, 0), t2, c3_3, prec);
        acb_mul(acb_mat_entry(J, 5, 1), t1, dv3_dp3, prec); acb_mul(acb_mat_entry(J, 5, 2), t1, dv3_dw2, prec);
        acb_mul(t2, dv2_dw2, p2, prec); acb_addmul(acb_mat_entry(J, 5, 2), t2, c5_3, prec);
        acb_mul(t1, v3, t2, prec); acb_submul(acb_mat_entry(J, 5, 2), t1, c3_3, prec);
        acb_mul(t1, w2, t3, prec); acb_mul_2exp_si(t1, t1, 1); acb_submul(acb_mat_entry(J, 5, 2), t1, c4_3, prec);
        acb_mul(t1, v3, t4, prec); acb_mul(t1, t1, p2, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 5, 3), t1, 3, prec);
        acb_mul(t1, w2_2, t3, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 5, 4), t1, -3, prec);
        acb_sub(t1, v2, v3, prec); acb_mul(t1, t1, p2, prec); acb_mul(t1, t1, c5_2, prec); acb_mul_si(acb_mat_entry(J, 5, 5), t1, 3, prec);
    } else if (chart == 3) {

        const acb_struct *P2 = x[0], *rho = x[1];
        acb_t P2_2, P2_3, rho_2, rho_3, wr, t5;
        acb_init(P2_2); acb_init(P2_3); acb_init(rho_2); acb_init(rho_3); acb_init(wr); acb_init(t5);
        acb_mul(P2_2, P2, P2, prec); acb_mul(P2_3, P2_2, P2, prec);
        acb_mul(rho_2, rho, rho, prec); acb_mul(rho_3, rho_2, rho, prec);

        acb_mul(t1, rho_2, w2, prec); acb_sub(wr, w3, t1, prec);

        acb_mul(t1, c5_2, wr, prec); acb_mul(t1, t1, w23, prec); acb_mul(t2, w2, w3, prec); acb_sub(F[0], t1, t2, prec);

        acb_sub(t3, w2, P2_2, prec); acb_mul(t1, c3_2, t3, prec); acb_mul(t1, t1, omw2, prec); acb_sub(F[1], t1, w2, prec);

        acb_mul(t1, P2_2, rho_2, prec); acb_sub(t4, w3, t1, prec); acb_mul(t1, c4_2, t4, prec); acb_mul(t1, t1, omw3, prec); acb_sub(F[2], t1, w3, prec);

        acb_mul(F[3], P2_3, rho_3, prec); acb_mul(t1, m2, rho_3, prec); acb_addmul(F[3], t1, w2, prec); acb_addmul(F[3], m3, w3, prec);

        acb_mul(t1, w23, rho_3, prec); acb_mul(F[4], t1, c5_3, prec);
        acb_mul(t1, w3, omw2, prec); acb_addmul(F[4], t1, c3_3, prec);
        acb_mul(t1, w2, omw3, prec); acb_mul(t1, t1, rho_3, prec); acb_submul(F[4], t1, c4_3, prec);

        acb_mul(t1, w2_2, rho_2, prec); acb_sub(t1, t1, w3_2, prec); acb_mul(F[5], t1, c5_3, prec);
        acb_sub(t2, P2_2, w2_2, prec); acb_mul(t2, P2, t2, prec); acb_mul(t2, t2, w3_2, prec); acb_addmul(F[5], t2, c3_3, prec);
        acb_mul(t5, P2_2, rho_2, prec); acb_sub(t5, t5, w3_2, prec); acb_mul(t5, P2, t5, prec); acb_mul(t5, t5, w2_2, prec); acb_submul(F[5], t5, c4_3, prec);

        acb_zero(acb_mat_entry(J, 3, 0)); acb_zero(acb_mat_entry(J, 3, 1)); acb_zero(acb_mat_entry(J, 3, 2));

        acb_mul(t1, rho, w2, prec); acb_mul(t1, t1, c5_2, prec); acb_mul(t1, t1, w23, prec); acb_mul_si(acb_mat_entry(J, 0, 1), t1, -2, prec);
        acb_sub(t1, dw3, rho_2, prec); acb_mul(t1, t1, w23, prec); acb_sub(t2, one, dw3, prec); acb_addmul(t1, wr, t2, prec);
        acb_mul(t1, c5_2, t1, prec); acb_set(t2, w3); acb_addmul(t2, w2, dw3, prec); acb_sub(acb_mat_entry(J, 0, 2), t1, t2, prec);
        acb_mul(t1, x5, wr, prec); acb_mul(t1, t1, w23, prec); acb_mul_2exp_si(acb_mat_entry(J, 0, 5), t1, 1);

        acb_mul(t1, P2, c3_2, prec); acb_mul(t1, t1, omw2, prec); acb_mul_si(acb_mat_entry(J, 1, 0), t1, -2, prec);
        acb_sub(t1, omw2, t3, prec); acb_mul(t1, c3_2, t1, prec); acb_sub(acb_mat_entry(J, 1, 2), t1, one, prec);
        acb_mul(t1, x3, t3, prec); acb_mul(t1, t1, omw2, prec); acb_mul_2exp_si(acb_mat_entry(J, 1, 3), t1, 1);

        acb_mul(t1, P2, rho_2, prec); acb_mul(t1, t1, c4_2, prec); acb_mul(t1, t1, omw3, prec); acb_mul_si(acb_mat_entry(J, 2, 0), t1, -2, prec);
        acb_mul(t1, P2_2, rho, prec); acb_mul(t1, t1, c4_2, prec); acb_mul(t1, t1, omw3, prec); acb_mul_si(acb_mat_entry(J, 2, 1), t1, -2, prec);
        acb_sub(t1, omw3, t4, prec); acb_mul(t1, c4_2, t1, prec); acb_sub(t1, t1, one, prec); acb_mul(acb_mat_entry(J, 2, 2), t1, dw3, prec);
        acb_mul(t1, x4, t4, prec); acb_mul(t1, t1, omw3, prec); acb_mul_2exp_si(acb_mat_entry(J, 2, 4), t1, 1);

        acb_mul(t1, P2_2, rho_3, prec); acb_mul_si(acb_mat_entry(J, 3, 0), t1, 3, prec);
        acb_set(t1, P2_3); acb_addmul(t1, m2, w2, prec); acb_mul(t1, t1, rho_2, prec); acb_mul_si(acb_mat_entry(J, 3, 1), t1, 3, prec);
        acb_sub(t1, rho_3, one, prec); acb_mul(acb_mat_entry(J, 3, 2), m2, t1, prec);

        acb_mul(t1, w23, c5_3, prec); acb_mul(t2, w2, omw3, prec); acb_submul(t1, t2, c4_3, prec);
        acb_mul(t1, t1, rho_2, prec); acb_mul_si(acb_mat_entry(J, 4, 1), t1, 3, prec);
        acb_sub(t1, one, dw3, prec); acb_mul(t1, t1, rho_3, prec); acb_mul(acb_mat_entry(J, 4, 2), t1, c5_3, prec);
        acb_mul(t1, dw3, omw2, prec); acb_sub(t1, t1, w3, prec); acb_addmul(acb_mat_entry(J, 4, 2), t1, c3_3, prec);
        acb_mul(t2, w2, dw3, prec); acb_sub(t1, omw3, t2, prec); acb_mul(t1, t1, rho_3, prec); acb_submul(acb_mat_entry(J, 4, 2), t1, c4_3, prec);
        acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 4, 3), t1, 3, prec);
        acb_mul(t1, w2, omw3, prec); acb_mul(t1, t1, rho_3, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 4, 4), t1, -3, prec);
        acb_mul(t1, w23, rho_3, prec); acb_mul(t1, t1, c5_2, prec); acb_mul_si(acb_mat_entry(J, 4, 5), t1, 3, prec);

        acb_mul_si(t1, P2_2, 3, prec); acb_sub(t1, t1, w2_2, prec); acb_mul(t1, t1, w3_2, prec); acb_mul(acb_mat_entry(J, 5, 0), t1, c3_3, prec);
        acb_mul(t1, P2_2, rho_2, prec); acb_mul_si(t1, t1, 3, prec); acb_sub(t1, t1, w3_2, prec); acb_mul(t1, t1, w2_2, prec); acb_submul(acb_mat_entry(J, 5, 0), t1, c4_3, prec);
        acb_set(t1, c5_3); acb_submul(t1, P2_3, c4_3, prec); acb_mul(t1, t1, w2_2, prec); acb_mul(t1, t1, rho, prec); acb_mul_2exp_si(acb_mat_entry(J, 5, 1), t1, 1);

        acb_mul(t1, w2, rho_2, prec); acb_submul(t1, w3, dw3, prec); acb_mul_2exp_si(t1, t1, 1); acb_mul(acb_mat_entry(J, 5, 2), t1, c5_3, prec);
        acb_sub(t2, P2_2, w2_2, prec); acb_mul(t2, P2, t2, prec); acb_mul(t1, w3, dw3, prec); acb_mul(t1, t1, t2, prec);
        acb_mul(t5, P2, w2, prec); acb_submul(t1, t5, w3_2, prec); acb_mul_2exp_si(t1, t1, 1); acb_addmul(acb_mat_entry(J, 5, 2), t1, c3_3, prec);
        acb_mul(t2, P2_2, rho_2, prec); acb_sub(t2, t2, w3_2, prec); acb_mul(t2, P2, t2, prec); acb_mul(t1, w2, t2, prec);
        acb_mul(t5, P2, w3, prec); acb_mul(t5, t5, dw3, prec); acb_submul(t1, t5, w2_2, prec); acb_mul_2exp_si(t1, t1, 1); acb_submul(acb_mat_entry(J, 5, 2), t1, c4_3, prec);

        acb_sub(t1, P2_2, w2_2, prec); acb_mul(t1, P2, t1, prec); acb_mul(t1, t1, w3_2, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 5, 3), t1, 3, prec);
        acb_mul(t1, P2_2, rho_2, prec); acb_sub(t1, t1, w3_2, prec); acb_mul(t1, P2, t1, prec); acb_mul(t1, t1, w2_2, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 5, 4), t1, -3, prec);
        acb_mul(t1, w2_2, rho_2, prec); acb_sub(t1, t1, w3_2, prec); acb_mul(t1, t1, c5_2, prec); acb_mul_si(acb_mat_entry(J, 5, 5), t1, 3, prec);
        acb_clear(P2_2); acb_clear(P2_3); acb_clear(rho_2); acb_clear(rho_3); acb_clear(wr); acb_clear(t5);
    } else if (chart == 4) {

        const acb_struct *P3 = x[1], *u3c = x[2];
        acb_t im2, m3im2, w3c, w2c, dw3_dP3, dw3_du3, dw2_dP3, dw2_du3, u2c, v2c, v3c;
        acb_t omw2c, omw3c, w23c, u32c, du2_dp2c, du2_dP3, du2_du3, dv2_dp2c, dv2_dP3, dv2_du3, dv3_dP3, dv3_du3;
        acb_t dw23_dP3, dw23_du3, du32_dP3, du32_du3, P3_2, t5;
        acb_init(im2); acb_init(m3im2); acb_init(w3c); acb_init(w2c); acb_init(dw3_dP3); acb_init(dw3_du3);
        acb_init(dw2_dP3); acb_init(dw2_du3); acb_init(u2c); acb_init(v2c); acb_init(v3c);
        acb_init(omw2c); acb_init(omw3c); acb_init(w23c); acb_init(u32c);
        acb_init(du2_dp2c); acb_init(du2_dP3); acb_init(du2_du3); acb_init(dv2_dp2c); acb_init(dv2_dP3); acb_init(dv2_du3);
        acb_init(dv3_dP3); acb_init(dv3_du3); acb_init(dw23_dP3); acb_init(dw23_du3); acb_init(du32_dP3); acb_init(du32_du3);
        acb_init(P3_2); acb_init(t5);

        acb_inv(im2, m2, prec); acb_mul(m3im2, m3, im2, prec);
        acb_mul(P3_2, P3, P3, prec);
        acb_mul(w3c, P3_2, u3c, prec);
        acb_mul(dw3_dP3, P3, u3c, prec); acb_mul_2exp_si(dw3_dP3, dw3_dP3, 1);
        acb_set(dw3_du3, P3_2);
        acb_mul(t1, m3, w3c, prec); acb_add_si(t1, t1, 1, prec); acb_mul(w2c, t1, im2, prec); acb_neg(w2c, w2c);
        acb_mul(dw2_dP3, m3im2, dw3_dP3, prec); acb_neg(dw2_dP3, dw2_dP3);
        acb_mul(dw2_du3, m3im2, dw3_du3, prec); acb_neg(dw2_du3, dw2_du3);
        acb_mul(u2c, p2_2, w2c, prec);
        acb_mul(v2c, u2c, w2c, prec);
        acb_mul(v3c, u3c, w3c, prec);
        acb_sub(omw2c, one, w2c, prec); acb_sub(omw3c, one, w3c, prec);
        acb_sub(w23c, w2c, w3c, prec); acb_sub(u32c, u3c, u2c, prec);

        acb_mul(du2_dp2c, p2, w2c, prec); acb_mul_2exp_si(du2_dp2c, du2_dp2c, 1);
        acb_mul(du2_dP3, p2_2, dw2_dP3, prec);
        acb_mul(du2_du3, p2_2, dw2_du3, prec);
        acb_mul(dv2_dp2c, du2_dp2c, w2c, prec);
        acb_mul(dv2_dP3, u2c, dw2_dP3, prec); acb_mul_2exp_si(dv2_dP3, dv2_dP3, 1);
        acb_mul(dv2_du3, u2c, dw2_du3, prec); acb_mul_2exp_si(dv2_du3, dv2_du3, 1);
        acb_mul(dv3_dP3, u3c, dw3_dP3, prec);
        acb_mul_2exp_si(dv3_du3, w3c, 1);
        acb_sub(dw23_dP3, dw2_dP3, dw3_dP3, prec);
        acb_sub(dw23_du3, dw2_du3, dw3_du3, prec);
        acb_neg(du32_dP3, du2_dP3);
        acb_sub(du32_du3, one, du2_du3, prec);

        acb_mul(t1, c5_2, u32c, prec); acb_mul(t1, t1, w23c, prec); acb_mul(t2, u2c, u3c, prec); acb_sub(F[0], t1, t2, prec);
        acb_sub(t3, u2c, one, prec); acb_mul(t1, c3_2, t3, prec); acb_mul(t1, t1, omw2c, prec); acb_sub(F[1], t1, u2c, prec);
        acb_sub(t4, u3c, one, prec); acb_mul(t1, c4_2, t4, prec); acb_mul(t1, t1, omw3c, prec); acb_sub(F[2], t1, u3c, prec);
        acb_mul(t5, m2, p2_3, prec); acb_mul(t1, t5, w2c, prec); acb_add_si(t1, t1, 1, prec);
        acb_mul(F[3], P3, t1, prec); acb_addmul(F[3], m3, u3c, prec);
        acb_mul(t1, P3, w23c, prec); acb_mul(F[4], t1, c5_3, prec);
        acb_mul(t1, u3c, omw2c, prec); acb_addmul(F[4], t1, c3_3, prec);
        acb_mul(t2, P3, w2c, prec); acb_mul(t2, t2, omw3c, prec); acb_mul(t2, t2, p2_3, prec); acb_submul(F[4], t2, c4_3, prec);
        acb_sub(t1, v2c, v3c, prec); acb_mul(F[5], t1, c5_3, prec);
        acb_sub(t1, one, v2c, prec); acb_mul(t1, v3c, t1, prec); acb_addmul(F[5], t1, c3_3, prec);
        acb_sub(t2, one, v3c, prec); acb_mul(t2, v2c, t2, prec); acb_submul(F[5], t2, c4_3, prec);

        acb_zero(acb_mat_entry(J, 3, 0)); acb_zero(acb_mat_entry(J, 3, 1)); acb_zero(acb_mat_entry(J, 3, 2));

        acb_mul(t1, c5_2, w23c, prec); acb_neg(t1, t1); acb_sub(t1, t1, u3c, prec); acb_mul(acb_mat_entry(J, 0, 0), t1, du2_dp2c, prec);
        acb_mul(t1, du32_dP3, w23c, prec); acb_addmul(t1, u32c, dw23_dP3, prec); acb_mul(t1, c5_2, t1, prec);
        acb_submul(t1, du2_dP3, u3c, prec); acb_set(acb_mat_entry(J, 0, 1), t1);
        acb_mul(t1, du32_du3, w23c, prec); acb_addmul(t1, u32c, dw23_du3, prec); acb_mul(t1, c5_2, t1, prec);
        acb_submul(t1, du2_du3, u3c, prec); acb_sub(acb_mat_entry(J, 0, 2), t1, u2c, prec);
        acb_mul(t1, x5, u32c, prec); acb_mul(t1, t1, w23c, prec); acb_mul_2exp_si(acb_mat_entry(J, 0, 5), t1, 1);

        acb_mul(t1, c3_2, omw2c, prec); acb_sub(t1, t1, one, prec); acb_mul(acb_mat_entry(J, 1, 0), t1, du2_dp2c, prec);
        acb_mul(t1, du2_dP3, omw2c, prec); acb_submul(t1, t3, dw2_dP3, prec); acb_mul(t1, c3_2, t1, prec); acb_sub(acb_mat_entry(J, 1, 1), t1, du2_dP3, prec);
        acb_mul(t1, du2_du3, omw2c, prec); acb_submul(t1, t3, dw2_du3, prec); acb_mul(t1, c3_2, t1, prec); acb_sub(acb_mat_entry(J, 1, 2), t1, du2_du3, prec);
        acb_mul(t1, x3, t3, prec); acb_mul(t1, t1, omw2c, prec); acb_mul_2exp_si(acb_mat_entry(J, 1, 3), t1, 1);

        acb_mul(t1, c4_2, t4, prec); acb_mul(t1, t1, dw3_dP3, prec); acb_neg(acb_mat_entry(J, 2, 1), t1);
        acb_set(t1, omw3c); acb_submul(t1, t4, dw3_du3, prec); acb_mul(t1, c4_2, t1, prec); acb_sub(acb_mat_entry(J, 2, 2), t1, one, prec);
        acb_mul(t1, x4, t4, prec); acb_mul(t1, t1, omw3c, prec); acb_mul_2exp_si(acb_mat_entry(J, 2, 4), t1, 1);

        acb_mul(t1, m2, P3, prec); acb_mul(t1, t1, u2c, prec); acb_mul_si(acb_mat_entry(J, 3, 0), t1, 3, prec);
        acb_mul(t1, t5, w2c, prec); acb_add_si(t1, t1, 1, prec); acb_mul(t2, P3, t5, prec); acb_addmul(t1, t2, dw2_dP3, prec); acb_set(acb_mat_entry(J, 3, 1), t1);
        acb_mul(t1, t2, dw2_du3, prec); acb_add(acb_mat_entry(J, 3, 2), t1, m3, prec);

        acb_mul(t1, P3, w2c, prec); acb_mul(t1, t1, omw3c, prec); acb_mul(t1, t1, p2_2, prec); acb_mul(t1, t1, c4_3, prec); acb_mul_si(acb_mat_entry(J, 4, 0), t1, -3, prec);
        acb_set(t1, w23c); acb_addmul(t1, P3, dw23_dP3, prec); acb_mul(acb_mat_entry(J, 4, 1), t1, c5_3, prec);
        acb_mul(t1, u3c, dw2_dP3, prec); acb_submul(acb_mat_entry(J, 4, 1), t1, c3_3, prec);
        acb_mul(t1, dw2_dP3, omw3c, prec); acb_submul(t1, w2c, dw3_dP3, prec); acb_mul(t1, P3, t1, prec); acb_addmul(t1, w2c, omw3c, prec);
        acb_mul(t1, t1, p2_3, prec); acb_submul(acb_mat_entry(J, 4, 1), t1, c4_3, prec);
        acb_mul(t1, P3, dw23_du3, prec); acb_mul(acb_mat_entry(J, 4, 2), t1, c5_3, prec);
        acb_set(t1, omw2c); acb_submul(t1, u3c, dw2_du3, prec); acb_addmul(acb_mat_entry(J, 4, 2), t1, c3_3, prec);
        acb_mul(t1, dw2_du3, omw3c, prec); acb_submul(t1, w2c, dw3_du3, prec); acb_mul(t1, P3, t1, prec); acb_mul(t1, t1, p2_3, prec);
        acb_submul(acb_mat_entry(J, 4, 2), t1, c4_3, prec);
        acb_mul(t1, u3c, omw2c, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 4, 3), t1, 3, prec);
        acb_mul(t1, P3, w2c, prec); acb_mul(t1, t1, omw3c, prec); acb_mul(t1, t1, p2_3, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 4, 4), t1, -3, prec);
        acb_mul(t1, P3, w23c, prec); acb_mul(t1, t1, c5_2, prec); acb_mul_si(acb_mat_entry(J, 4, 5), t1, 3, prec);

        acb_set(t1, c5_3); acb_submul(t1, v3c, c3_3, prec); acb_sub(t3, one, v3c, prec); acb_submul(t1, t3, c4_3, prec);
        acb_neg(t2, c5_3); acb_sub(t4, one, v2c, prec); acb_addmul(t2, t4, c3_3, prec); acb_addmul(t2, v2c, c4_3, prec);
        acb_mul(acb_mat_entry(J, 5, 0), t1, dv2_dp2c, prec);
        acb_mul(acb_mat_entry(J, 5, 1), t1, dv2_dP3, prec); acb_addmul(acb_mat_entry(J, 5, 1), t2, dv3_dP3, prec);
        acb_mul(acb_mat_entry(J, 5, 2), t1, dv2_du3, prec); acb_addmul(acb_mat_entry(J, 5, 2), t2, dv3_du3, prec);
        acb_mul(t1, v3c, t4, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 5, 3), t1, 3, prec);
        acb_mul(t1, v2c, t3, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 5, 4), t1, -3, prec);
        acb_sub(t1, v2c, v3c, prec); acb_mul(t1, t1, c5_2, prec); acb_mul_si(acb_mat_entry(J, 5, 5), t1, 3, prec);

        acb_clear(im2); acb_clear(m3im2); acb_clear(w3c); acb_clear(w2c); acb_clear(dw3_dP3); acb_clear(dw3_du3);
        acb_clear(dw2_dP3); acb_clear(dw2_du3); acb_clear(u2c); acb_clear(v2c); acb_clear(v3c);
        acb_clear(omw2c); acb_clear(omw3c); acb_clear(w23c); acb_clear(u32c);
        acb_clear(du2_dp2c); acb_clear(du2_dP3); acb_clear(du2_du3); acb_clear(dv2_dp2c); acb_clear(dv2_dP3); acb_clear(dv2_du3);
        acb_clear(dv3_dP3); acb_clear(dv3_du3); acb_clear(dw23_dP3); acb_clear(dw23_du3); acb_clear(du32_dP3); acb_clear(du32_du3);
        acb_clear(P3_2); acb_clear(t5);
    } else {

        acb_t r123_3, d5_2, d5_3, t5;
        acb_init(r123_3); acb_init(d5_2); acb_init(d5_3); acb_init(t5);
        acb_mul(r123_3, c3_3, c4_3, prec);

        acb_mul(t1, u32, w23, prec); acb_mul(t2, x5, u2, prec); acb_mul(t2, t2, u3, prec); acb_sub(F[0], t1, t2, prec);
        acb_sub_si(t3, u2, 1, prec); acb_mul(t1, t3, omw2, prec); acb_mul(t2, x5, c3_2, prec); acb_mul(t2, t2, u2, prec); acb_sub(F[1], t1, t2, prec);
        acb_sub_si(t4, u3, 1, prec); acb_mul(t1, t4, omw3, prec); acb_mul(t2, x5, c4_2, prec); acb_mul(t2, t2, u3, prec); acb_sub(F[2], t1, t2, prec);
        acb_mul(F[4], w23, r123_3, prec);
        acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, p3_3, prec); acb_mul(t1, t1, c4_3, prec); acb_add(F[4], F[4], t1, prec);
        acb_mul(t2, w2, omw3, prec); acb_mul(t2, t2, p2_3, prec); acb_mul(t2, t2, c3_3, prec); acb_sub(F[4], F[4], t2, prec);
        acb_sub(t1, v2, v3, prec); acb_mul(F[5], t1, r123_3, prec);
        acb_sub(t1, one, v2, prec); acb_mul(t1, v3, t1, prec); acb_mul(t1, t1, c4_3, prec); acb_add(F[5], F[5], t1, prec);
        acb_sub(t2, one, v3, prec); acb_mul(t2, v2, t2, prec); acb_mul(t2, t2, c3_3, prec); acb_sub(F[5], F[5], t2, prec);

        acb_mul(t1, x5, u3, prec); acb_add(t1, t1, w23, prec); acb_neg(t1, t1); acb_mul(acb_mat_entry(J, 0, 0), t1, du2_dp2, prec);
        acb_mul(t1, x5, u2, prec); acb_sub(t1, w23, t1, prec); acb_mul(acb_mat_entry(J, 0, 1), t1, du3_dp3, prec);
        acb_sub(t1, du3_dw2, p2_2, prec); acb_mul(t1, t1, w23, prec);
        acb_sub(t2, one, dw3, prec); acb_mul(t2, u32, t2, prec); acb_add(t1, t1, t2, prec);
        acb_mul(t2, p2_2, u3, prec); acb_mul(t5, u2, du3_dw2, prec); acb_add(t2, t2, t5, prec);
        acb_mul(t2, t2, x5, prec); acb_sub(acb_mat_entry(J, 0, 2), t1, t2, prec);
        acb_mul(t1, u2, u3, prec); acb_neg(acb_mat_entry(J, 0, 5), t1);
        acb_mul(t5, x5, c3_2, prec);
        acb_sub(t1, omw2, t5, prec); acb_mul(acb_mat_entry(J, 1, 0), t1, du2_dp2, prec);
        acb_mul(t1, p2_2, omw2, prec); acb_sub(t1, t1, t3, prec); acb_mul(t2, t5, p2_2, prec); acb_sub(acb_mat_entry(J, 1, 2), t1, t2, prec);
        acb_mul(t1, x5, x3, prec); acb_mul(t1, t1, u2, prec); acb_mul_si(acb_mat_entry(J, 1, 3), t1, -2, prec);
        acb_mul(t1, c3_2, u2, prec); acb_neg(acb_mat_entry(J, 1, 5), t1);
        acb_mul(t5, x5, c4_2, prec);
        acb_sub(t1, omw3, t5, prec); acb_mul(acb_mat_entry(J, 2, 1), t1, du3_dp3, prec);
        acb_mul(t1, p3_2, omw3, prec); acb_sub(t1, t1, t4, prec); acb_mul(t2, t5, p3_2, prec); acb_sub(t1, t1, t2, prec);
        acb_mul(acb_mat_entry(J, 2, 2), t1, dw3, prec);
        acb_mul(t1, x5, x4, prec); acb_mul(t1, t1, u3, prec); acb_mul_si(acb_mat_entry(J, 2, 4), t1, -2, prec);
        acb_mul(t1, c4_2, u3, prec); acb_neg(acb_mat_entry(J, 2, 5), t1);
        acb_mul(t1, w2, omw3, prec); acb_mul(t1, t1, p2_2, prec); acb_mul(t1, t1, c3_3, prec); acb_mul_si(acb_mat_entry(J, 4, 0), t1, -3, prec);
        acb_mul(t1, w3, omw2, prec); acb_mul(t1, t1, p3_2, prec); acb_mul(t1, t1, c4_3, prec); acb_mul_si(acb_mat_entry(J, 4, 1), t1, 3, prec);
        acb_sub(t1, one, dw3, prec); acb_mul(acb_mat_entry(J, 4, 2), t1, r123_3, prec);
        acb_mul(t1, dw3, omw2, prec); acb_sub(t1, t1, w3, prec); acb_mul(t1, t1, p3_3, prec); acb_mul(t1, t1, c4_3, prec); acb_add(acb_mat_entry(J, 4, 2), acb_mat_entry(J, 4, 2), t1, prec);
        acb_mul(t2, w2, dw3, prec); acb_sub(t2, omw3, t2, prec); acb_mul(t2, t2, p2_3, prec); acb_mul(t2, t2, c3_3, prec); acb_sub(acb_mat_entry(J, 4, 2), acb_mat_entry(J, 4, 2), t2, prec);
        acb_mul(t1, w23, c4_3, prec); acb_mul(t2, w2, omw3, prec); acb_mul(t2, t2, p2_3, prec);
        acb_sub(t1, t1, t2, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 4, 3), t1, 3, prec);
        acb_mul(t1, w23, c3_3, prec); acb_mul(t2, w3, omw2, prec); acb_mul(t2, t2, p3_3, prec);
        acb_add(t1, t1, t2, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 4, 4), t1, 3, prec);
        acb_mul(t1, v3, c4_3, prec); acb_sub(d5_2, r123_3, t1, prec);
        acb_sub(t3, one, v3, prec); acb_mul(t1, t3, c3_3, prec); acb_sub(d5_2, d5_2, t1, prec);
        acb_neg(d5_3, r123_3); acb_sub(t4, one, v2, prec); acb_mul(t1, t4, c4_3, prec); acb_add(d5_3, d5_3, t1, prec);
        acb_mul(t1, v2, c3_3, prec); acb_add(d5_3, d5_3, t1, prec);
        acb_mul(acb_mat_entry(J, 5, 0), d5_2, dv2_dp2, prec);
        acb_mul(acb_mat_entry(J, 5, 1), d5_3, dv3_dp3, prec);
        acb_mul(t1, d5_2, dv2_dw2, prec); acb_mul(t2, d5_3, dv3_dw2, prec); acb_add(acb_mat_entry(J, 5, 2), t1, t2, prec);
        acb_sub(t5, v2, v3, prec);
        acb_mul(t1, t5, c4_3, prec); acb_mul(t2, v2, t3, prec);
        acb_sub(t1, t1, t2, prec); acb_mul(t1, t1, c3_2, prec); acb_mul_si(acb_mat_entry(J, 5, 3), t1, 3, prec);
        acb_mul(t1, t5, c3_3, prec); acb_mul(t2, v3, t4, prec);
        acb_add(t1, t1, t2, prec); acb_mul(t1, t1, c4_2, prec); acb_mul_si(acb_mat_entry(J, 5, 4), t1, 3, prec);

        acb_clear(r123_3); acb_clear(d5_2); acb_clear(d5_3); acb_clear(t5);
    }
    acb_clear(im3); acb_clear(dw3); acb_clear(w3); acb_clear(p2_2); acb_clear(p2_3); acb_clear(p3_2); acb_clear(p3_3);
    acb_clear(u2); acb_clear(u3); acb_clear(v2); acb_clear(v3); acb_clear(omw2); acb_clear(omw3); acb_clear(w23); acb_clear(u32);
    acb_clear(c3_2); acb_clear(c3_3); acb_clear(c4_2); acb_clear(c4_3); acb_clear(c5_2); acb_clear(c5_3); acb_clear(w2_2); acb_clear(w3_2);
    acb_clear(du2_dp2); acb_clear(du3_dp3); acb_clear(du3_dw2); acb_clear(dv2_dp2); acb_clear(dv2_dw2); acb_clear(dv3_dp3); acb_clear(dv3_dw2);
    acb_clear(t1); acb_clear(t2); acb_clear(t3); acb_clear(t4); acb_clear(one);
}

static int eval_FJ_tm2(tm2_t F[6], tm2_t J[6][6], const tm2_t x[6], const tm2_t *m2, const tm2_t *m3, int chart, slong prec, tm2_scratch_t *sc) {
    if (chart == 7) return eval_FJ_tm2_c7(F, J, x, m2, m3, prec, sc);
    if (chart == 8) return eval_FJ_tm2_c8(F, J, x, m2, m3, prec, sc);
    if (chart == 71) return eval_FJ_tm2_c71(F, J, x, m2, m3, prec, sc);
    if (chart == 92 || chart == 97 || chart == 98) return eval_FJ_tm2_c92(F, J, x, m2, m3, prec, sc);
    if (chart == 93) return eval_FJ_tm2_c93(F, J, x, m2, m3, prec, sc);
    if (chart == 101) return eval_FJ_tm2_c101(F, J, x, m2, m3, prec, sc);
    if (chart == 102) return eval_FJ_tm2_c102(F, J, x, m2, m3, prec, sc);
    if (chart == 55) return eval_FJ_tm2_c55(F, J, x, m2, m3, prec, sc);
    tm2_t im3, dw3, w3, p2_2, p2_3, p3_2, p3_3, u2, u3, v2, v3, omw2, omw3, w23, u32;
    tm2_t c3_2, c3_3, c4_2, c4_3, c5_2, c5_3, w2_2, w3_2, du2_dp2, du3_dp3, du3_dw2, dv2_dp2, dv2_dw2, dv3_dp3, dv3_dw2, t1, t2, t3, t4, t5;
    tm2_init(&im3); if (!tm2_inv(&im3, m3, prec)) { tm2_clear(&im3); return 0; }
    tm2_init(&dw3); tm2_init(&w3); tm2_init(&p2_2); tm2_init(&p2_3); tm2_init(&p3_2); tm2_init(&p3_3);
    tm2_init(&u2); tm2_init(&u3); tm2_init(&v2); tm2_init(&v3); tm2_init(&omw2); tm2_init(&omw3); tm2_init(&w23); tm2_init(&u32);
    tm2_init(&c3_2); tm2_init(&c3_3); tm2_init(&c4_2); tm2_init(&c4_3); tm2_init(&c5_2); tm2_init(&c5_3); tm2_init(&w2_2); tm2_init(&w3_2);
    tm2_init(&du2_dp2); tm2_init(&du3_dp3); tm2_init(&du3_dw2); tm2_init(&dv2_dp2); tm2_init(&dv2_dw2); tm2_init(&dv3_dp3); tm2_init(&dv3_dw2);
    tm2_init(&t1); tm2_init(&t2); tm2_init(&t3); tm2_init(&t4); tm2_init(&t5);
    const tm2_t *p2 = &x[0], *p3 = &x[1], *w2 = &x[2], *x3 = &x[3], *x4 = &x[4], *x5 = &x[5];
    tm2_mul_s(&dw3, m2, &im3, prec, sc); tm2_neg(&dw3, &dw3);
    tm2_mul_s(&t1, m2, w2, prec, sc); tm2_add_si(&t1, &t1, 1, prec); tm2_mul_s(&w3, &t1, &im3, prec, sc); tm2_neg(&w3, &w3);
    tm2_sq_s(&p2_2, p2, prec, sc); tm2_mul_s(&p2_3, &p2_2, p2, prec, sc); tm2_sq_s(&p3_2, p3, prec, sc); tm2_mul_s(&p3_3, &p3_2, p3, prec, sc);
    tm2_mul_s(&u2, &p2_2, w2, prec, sc); tm2_mul_s(&u3, &p3_2, &w3, prec, sc); tm2_mul_s(&v2, &u2, w2, prec, sc); tm2_mul_s(&v3, &u3, &w3, prec, sc);
    tm2_sq_s(&w2_2, w2, prec, sc); tm2_sq_s(&w3_2, &w3, prec, sc);
    tm2_sq_s(&c3_2, x3, prec, sc); tm2_mul_s(&c3_3, &c3_2, x3, prec, sc); tm2_sq_s(&c4_2, x4, prec, sc); tm2_mul_s(&c4_3, &c4_2, x4, prec, sc);
    tm2_sq_s(&c5_2, x5, prec, sc); tm2_mul_s(&c5_3, &c5_2, x5, prec, sc);
    tm2_si_sub(&omw2, 1, w2, prec); tm2_si_sub(&omw3, 1, &w3, prec); tm2_sub(&w23, w2, &w3, prec); tm2_sub(&u32, &u3, &u2, prec);
    tm2_mul_s(&t1, p2, w2, prec, sc); tm2_mul_si(&du2_dp2, &t1, 2, prec); tm2_mul_s(&t1, p3, &w3, prec, sc); tm2_mul_si(&du3_dp3, &t1, 2, prec);
    tm2_mul_s(&du3_dw2, &p3_2, &dw3, prec, sc); tm2_mul_s(&dv2_dp2, &du2_dp2, w2, prec, sc); tm2_mul_si(&dv2_dw2, &u2, 2, prec);
    tm2_mul_s(&dv3_dp3, &du3_dp3, &w3, prec, sc); tm2_mul_s(&t1, &u3, &dw3, prec, sc); tm2_mul_si(&dv3_dw2, &t1, 2, prec);
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) tm2_zero(&J[i][j]);
    tm2_mul_s(&t1, m2, &p2_3, prec, sc); tm2_mul_s(&t1, &t1, w2, prec, sc); tm2_mul_s(&t2, m3, &p3_3, prec, sc); tm2_mul_s(&t2, &t2, &w3, prec, sc);
    tm2_add(&F[3], &t1, &t2, prec); tm2_add_si(&F[3], &F[3], 1, prec);
    tm2_mul_s(&t1, m2, &u2, prec, sc); tm2_mul_si(&J[3][0], &t1, 3, prec); tm2_mul_s(&t1, m3, &u3, prec, sc); tm2_mul_si(&J[3][1], &t1, 3, prec);
    tm2_sub(&t1, &p2_3, &p3_3, prec); tm2_mul_s(&J[3][2], m2, &t1, prec, sc);
    if (chart == 0) {
        tm2_mul_s(&t1, &c5_2, &u32, prec, sc); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_mul_s(&t2, &u2, &u3, prec, sc); tm2_sub(&F[0], &t1, &t2, prec);
        tm2_add_si(&t3, &u2, -1, prec); tm2_mul_s(&t1, &c3_2, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc); tm2_sub(&F[1], &t1, &u2, prec);
        tm2_add_si(&t4, &u3, -1, prec); tm2_mul_s(&t1, &c4_2, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_sub(&F[2], &t1, &u3, prec);
        tm2_mul_s(&F[4], &w23, &c5_3, prec, sc); tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &p3_3, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&F[4], &F[4], &t1, prec);
        tm2_mul_s(&t2, w2, &omw3, prec, sc); tm2_mul_s(&t2, &t2, &p2_3, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_sub(&F[4], &F[4], &t2, prec);
        tm2_sub(&t1, &v2, &v3, prec); tm2_mul_s(&F[5], &t1, &c5_3, prec, sc);
        tm2_si_sub(&t1, 1, &v2, prec); tm2_mul_s(&t1, &v3, &t1, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&F[5], &F[5], &t1, prec);
        tm2_si_sub(&t2, 1, &v3, prec); tm2_mul_s(&t2, &v2, &t2, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_sub(&F[5], &F[5], &t2, prec);
        tm2_mul_s(&t1, &c5_2, &w23, prec, sc); tm2_neg(&t2, &t1); tm2_sub(&t2, &t2, &u3, prec); tm2_mul_s(&J[0][0], &t2, &du2_dp2, prec, sc);
        tm2_sub(&t2, &t1, &u2, prec); tm2_mul_s(&J[0][1], &t2, &du3_dp3, prec, sc);
        tm2_sub(&t1, &du3_dw2, &p2_2, prec); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_si_sub(&t2, 1, &dw3, prec); tm2_mul_s(&t2, &u32, &t2, prec, sc); tm2_add(&t1, &t1, &t2, prec); tm2_mul_s(&t1, &c5_2, &t1, prec, sc);
        tm2_mul_s(&t2, &p2_2, &u3, prec, sc); tm2_mul_s(&t5, &u2, &du3_dw2, prec, sc); tm2_add(&t2, &t2, &t5, prec); tm2_sub(&J[0][2], &t1, &t2, prec);
        tm2_mul_s(&t1, x5, &u32, prec, sc); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_mul_si(&J[0][5], &t1, 2, prec);
        tm2_mul_s(&t1, &c3_2, &omw2, prec, sc); tm2_add_si(&t1, &t1, -1, prec); tm2_mul_s(&J[1][0], &t1, &du2_dp2, prec, sc);
        tm2_mul_s(&t1, &p2_2, &omw2, prec, sc); tm2_sub(&t1, &t1, &t3, prec); tm2_mul_s(&t1, &c3_2, &t1, prec, sc); tm2_sub(&J[1][2], &t1, &p2_2, prec);
        tm2_mul_s(&t1, x3, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc); tm2_mul_si(&J[1][3], &t1, 2, prec);
        tm2_mul_s(&t1, &c4_2, &omw3, prec, sc); tm2_add_si(&t1, &t1, -1, prec); tm2_mul_s(&J[2][1], &t1, &du3_dp3, prec, sc);
        tm2_mul_s(&t1, &p3_2, &omw3, prec, sc); tm2_sub(&t1, &t1, &t4, prec); tm2_mul_s(&t1, &c4_2, &t1, prec, sc); tm2_sub(&t1, &t1, &p3_2, prec); tm2_mul_s(&J[2][2], &t1, &dw3, prec, sc);
        tm2_mul_s(&t1, x4, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_mul_si(&J[2][4], &t1, 2, prec);
        tm2_mul_s(&t1, w2, &omw3, prec, sc); tm2_mul_s(&t1, &t1, &p2_2, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_mul_si(&J[4][0], &t1, -3, prec);
        tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &p3_2, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_mul_si(&J[4][1], &t1, 3, prec);
        tm2_si_sub(&t1, 1, &dw3, prec); tm2_mul_s(&J[4][2], &t1, &c5_3, prec, sc);
        tm2_mul_s(&t1, &dw3, &omw2, prec, sc); tm2_sub(&t1, &t1, &w3, prec); tm2_mul_s(&t1, &t1, &p3_3, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t2, w2, &dw3, prec, sc); tm2_sub(&t1, &omw3, &t2, prec); tm2_mul_s(&t1, &t1, &p2_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_sub(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &p3_3, prec, sc); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[4][3], &t1, 3, prec);
        tm2_mul_s(&t1, w2, &omw3, prec, sc); tm2_mul_s(&t1, &t1, &p2_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[4][4], &t1, -3, prec);
        tm2_mul_s(&t1, &w23, &c5_2, prec, sc); tm2_mul_si(&J[4][5], &t1, 3, prec);
        tm2_si_sub(&t3, 1, &v3, prec); tm2_si_sub(&t4, 1, &v2, prec);
        tm2_mul_s(&t5, &v3, &c3_3, prec, sc); tm2_sub(&t1, &c5_3, &t5, prec); tm2_mul_s(&t5, &t3, &c4_3, prec, sc); tm2_sub(&t1, &t1, &t5, prec);
        tm2_neg(&t2, &c5_3); tm2_mul_s(&t5, &t4, &c3_3, prec, sc); tm2_add(&t2, &t2, &t5, prec); tm2_mul_s(&t5, &v2, &c4_3, prec, sc); tm2_add(&t2, &t2, &t5, prec);
        tm2_mul_s(&J[5][0], &t1, &dv2_dp2, prec, sc); tm2_mul_s(&J[5][1], &t2, &dv3_dp3, prec, sc);
        tm2_mul_s(&t5, &t1, &dv2_dw2, prec, sc); tm2_mul_s(&J[5][2], &t2, &dv3_dw2, prec, sc); tm2_add(&J[5][2], &J[5][2], &t5, prec);
        tm2_mul_s(&t1, &v3, &t4, prec, sc); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[5][3], &t1, 3, prec);
        tm2_mul_s(&t1, &v2, &t3, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[5][4], &t1, -3, prec);
        tm2_sub(&t1, &v2, &v3, prec); tm2_mul_s(&t1, &t1, &c5_2, prec, sc); tm2_mul_si(&J[5][5], &t1, 3, prec);
    } else if (chart == 1) {
        tm2_mul_s(&t1, &c5_2, &u32, prec, sc); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_mul_s(&t2, &u2, &w3, prec, sc); tm2_sub(&F[0], &t1, &t2, prec);
        tm2_add_si(&t3, &u2, -1, prec); tm2_mul_s(&t1, &c3_2, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc); tm2_sub(&F[1], &t1, &u2, prec);
        tm2_add_si(&t4, &u3, -1, prec); tm2_mul_s(&t1, &c4_2, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_sub(&F[2], &t1, &w3, prec);
        tm2_mul_s(&F[4], &w23, &c5_3, prec, sc); tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&F[4], &F[4], &t1, prec);
        tm2_mul_s(&t2, w2, &omw3, prec, sc); tm2_mul_s(&t2, &t2, &p2_3, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_sub(&F[4], &F[4], &t2, prec);
        tm2_sub(&t1, &v2, &v3, prec); tm2_mul_s(&t1, &t1, p3, prec, sc); tm2_mul_s(&F[5], &t1, &c5_3, prec, sc);
        tm2_si_sub(&t1, 1, &v2, prec); tm2_mul_s(&t1, &w3_2, &t1, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&F[5], &F[5], &t1, prec);
        tm2_si_sub(&t2, 1, &v3, prec); tm2_mul_s(&t2, &v2, &t2, prec, sc); tm2_mul_s(&t2, &t2, p3, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_sub(&F[5], &F[5], &t2, prec);
        tm2_mul_s(&t1, &c5_2, &w23, prec, sc); tm2_neg(&t2, &t1); tm2_sub(&t2, &t2, &w3, prec); tm2_mul_s(&J[0][0], &t2, &du2_dp2, prec, sc);
        tm2_mul_s(&J[0][1], &t1, &du3_dp3, prec, sc);
        tm2_sub(&t1, &du3_dw2, &p2_2, prec); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_si_sub(&t2, 1, &dw3, prec); tm2_mul_s(&t2, &u32, &t2, prec, sc); tm2_add(&t1, &t1, &t2, prec); tm2_mul_s(&t1, &c5_2, &t1, prec, sc);
        tm2_mul_s(&t2, &p2_2, &w3, prec, sc); tm2_mul_s(&t5, &u2, &dw3, prec, sc); tm2_add(&t2, &t2, &t5, prec); tm2_sub(&J[0][2], &t1, &t2, prec);
        tm2_mul_s(&t1, x5, &u32, prec, sc); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_mul_si(&J[0][5], &t1, 2, prec);
        tm2_mul_s(&t1, &c3_2, &omw2, prec, sc); tm2_add_si(&t1, &t1, -1, prec); tm2_mul_s(&J[1][0], &t1, &du2_dp2, prec, sc);
        tm2_mul_s(&t1, &p2_2, &omw2, prec, sc); tm2_sub(&t1, &t1, &t3, prec); tm2_mul_s(&t1, &c3_2, &t1, prec, sc); tm2_sub(&J[1][2], &t1, &p2_2, prec);
        tm2_mul_s(&t1, x3, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc); tm2_mul_si(&J[1][3], &t1, 2, prec);
        tm2_mul_s(&t1, &c4_2, &omw3, prec, sc); tm2_mul_s(&J[2][1], &t1, &du3_dp3, prec, sc);
        tm2_mul_s(&t1, &du3_dw2, &omw3, prec, sc); tm2_mul_s(&t2, &t4, &dw3, prec, sc); tm2_sub(&t1, &t1, &t2, prec); tm2_mul_s(&t1, &c4_2, &t1, prec, sc); tm2_sub(&J[2][2], &t1, &dw3, prec);
        tm2_mul_s(&t1, x4, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_mul_si(&J[2][4], &t1, 2, prec);
        tm2_mul_s(&t1, w2, &omw3, prec, sc); tm2_mul_s(&t1, &t1, &p2_2, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_mul_si(&J[4][0], &t1, -3, prec);
        tm2_si_sub(&t1, 1, &dw3, prec); tm2_mul_s(&J[4][2], &t1, &c5_3, prec, sc);
        tm2_mul_s(&t1, &dw3, &omw2, prec, sc); tm2_sub(&t1, &t1, &w3, prec); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t2, w2, &dw3, prec, sc); tm2_sub(&t1, &omw3, &t2, prec); tm2_mul_s(&t1, &t1, &p2_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_sub(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[4][3], &t1, 3, prec);
        tm2_mul_s(&t1, w2, &omw3, prec, sc); tm2_mul_s(&t1, &t1, &p2_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[4][4], &t1, -3, prec);
        tm2_mul_s(&t1, &w23, &c5_2, prec, sc); tm2_mul_si(&J[4][5], &t1, 3, prec);
        tm2_si_sub(&t3, 1, &v3, prec); tm2_si_sub(&t4, 1, &v2, prec);
        tm2_mul_s(&t1, p3, &c5_3, prec, sc); tm2_mul_s(&t5, &w3_2, &c3_3, prec, sc); tm2_sub(&t1, &t1, &t5, prec); tm2_mul_s(&t5, &t3, p3, prec, sc); tm2_mul_s(&t5, &t5, &c4_3, prec, sc); tm2_sub(&t1, &t1, &t5, prec);
        tm2_mul_s(&J[5][0], &t1, &dv2_dp2, prec, sc);
        tm2_sub(&t2, &v2, &v3, prec); tm2_mul_s(&t5, p3, &dv3_dp3, prec, sc); tm2_sub(&t2, &t2, &t5, prec); tm2_mul_s(&J[5][1], &t2, &c5_3, prec, sc);
        tm2_sub(&t2, &t5, &t3, prec); tm2_mul_s(&t2, &v2, &t2, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_add(&J[5][1], &J[5][1], &t2, prec);
        tm2_mul_s(&J[5][2], &t1, &dv2_dw2, prec, sc); tm2_mul_s(&t2, &dv3_dw2, p3, prec, sc); tm2_mul_s(&t5, &t2, &c5_3, prec, sc); tm2_sub(&J[5][2], &J[5][2], &t5, prec);
        tm2_mul_s(&t5, &v2, &t2, prec, sc); tm2_mul_s(&t5, &t5, &c4_3, prec, sc); tm2_add(&J[5][2], &J[5][2], &t5, prec);
        tm2_mul_s(&t5, &w3, &dw3, prec, sc); tm2_mul_si(&t5, &t5, 2, prec); tm2_mul_s(&t5, &t5, &t4, prec, sc); tm2_mul_s(&t5, &t5, &c3_3, prec, sc); tm2_add(&J[5][2], &J[5][2], &t5, prec);
        tm2_mul_s(&t1, &w3_2, &t4, prec, sc); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[5][3], &t1, 3, prec);
        tm2_mul_s(&t1, &v2, &t3, prec, sc); tm2_mul_s(&t1, &t1, p3, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[5][4], &t1, -3, prec);
        tm2_sub(&t1, &v2, &v3, prec); tm2_mul_s(&t1, &t1, p3, prec, sc); tm2_mul_s(&t1, &t1, &c5_2, prec, sc); tm2_mul_si(&J[5][5], &t1, 3, prec);
    } else if (chart == 2) {
        tm2_mul_s(&t1, &c5_2, &u32, prec, sc); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_mul_s(&t2, w2, &u3, prec, sc); tm2_sub(&F[0], &t1, &t2, prec);
        tm2_add_si(&t3, &u2, -1, prec); tm2_mul_s(&t1, &c3_2, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc); tm2_sub(&F[1], &t1, w2, prec);
        tm2_add_si(&t4, &u3, -1, prec); tm2_mul_s(&t1, &c4_2, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_sub(&F[2], &t1, &u3, prec);
        tm2_mul_s(&F[4], &w23, &c5_3, prec, sc); tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &p3_3, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&F[4], &F[4], &t1, prec);
        tm2_mul_s(&t2, w2, &omw3, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_sub(&F[4], &F[4], &t2, prec);
        tm2_sub(&t1, &v2, &v3, prec); tm2_mul_s(&t1, &t1, p2, prec, sc); tm2_mul_s(&F[5], &t1, &c5_3, prec, sc);
        tm2_si_sub(&t1, 1, &v2, prec); tm2_mul_s(&t1, &v3, &t1, prec, sc); tm2_mul_s(&t1, &t1, p2, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&F[5], &F[5], &t1, prec);
        tm2_si_sub(&t2, 1, &v3, prec); tm2_mul_s(&t2, &w2_2, &t2, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_sub(&F[5], &F[5], &t2, prec);
        tm2_mul_s(&t1, &c5_2, &w23, prec, sc); tm2_neg(&t2, &t1); tm2_mul_s(&J[0][0], &t2, &du2_dp2, prec, sc);
        tm2_sub(&t2, &t1, w2, prec); tm2_mul_s(&J[0][1], &t2, &du3_dp3, prec, sc);
        tm2_sub(&t1, &du3_dw2, &p2_2, prec); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_si_sub(&t2, 1, &dw3, prec); tm2_mul_s(&t2, &u32, &t2, prec, sc); tm2_add(&t1, &t1, &t2, prec); tm2_mul_s(&t1, &c5_2, &t1, prec, sc);
        tm2_mul_s(&t2, w2, &du3_dw2, prec, sc); tm2_add(&t2, &t2, &u3, prec); tm2_sub(&J[0][2], &t1, &t2, prec);
        tm2_mul_s(&t1, x5, &u32, prec, sc); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_mul_si(&J[0][5], &t1, 2, prec);
        tm2_mul_s(&t1, &c3_2, &omw2, prec, sc); tm2_mul_s(&J[1][0], &t1, &du2_dp2, prec, sc);
        tm2_mul_s(&t1, &p2_2, &omw2, prec, sc); tm2_sub(&t1, &t1, &t3, prec); tm2_mul_s(&t1, &c3_2, &t1, prec, sc); tm2_add_si(&J[1][2], &t1, -1, prec);
        tm2_mul_s(&t1, x3, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc); tm2_mul_si(&J[1][3], &t1, 2, prec);
        tm2_mul_s(&t1, &c4_2, &omw3, prec, sc); tm2_add_si(&t1, &t1, -1, prec); tm2_mul_s(&J[2][1], &t1, &du3_dp3, prec, sc);
        tm2_mul_s(&t1, &p3_2, &omw3, prec, sc); tm2_sub(&t1, &t1, &t4, prec); tm2_mul_s(&t1, &c4_2, &t1, prec, sc); tm2_sub(&t1, &t1, &p3_2, prec); tm2_mul_s(&J[2][2], &t1, &dw3, prec, sc);
        tm2_mul_s(&t1, x4, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_mul_si(&J[2][4], &t1, 2, prec);
        tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &p3_2, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_mul_si(&J[4][1], &t1, 3, prec);
        tm2_si_sub(&t1, 1, &dw3, prec); tm2_mul_s(&J[4][2], &t1, &c5_3, prec, sc);
        tm2_mul_s(&t1, &dw3, &omw2, prec, sc); tm2_sub(&t1, &t1, &w3, prec); tm2_mul_s(&t1, &t1, &p3_3, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t2, w2, &dw3, prec, sc); tm2_sub(&t1, &omw3, &t2, prec); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_sub(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &p3_3, prec, sc); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[4][3], &t1, 3, prec);
        tm2_mul_s(&t1, w2, &omw3, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[4][4], &t1, -3, prec);
        tm2_mul_s(&t1, &w23, &c5_2, prec, sc); tm2_mul_si(&J[4][5], &t1, 3, prec);
        tm2_si_sub(&t3, 1, &v3, prec); tm2_si_sub(&t4, 1, &v2, prec);
        tm2_mul_s(&t1, p2, &c5_3, prec, sc); tm2_neg(&t1, &t1); tm2_mul_s(&t5, &t4, p2, prec, sc); tm2_mul_s(&t5, &t5, &c3_3, prec, sc); tm2_add(&t1, &t1, &t5, prec);
        tm2_mul_s(&t5, &w2_2, &c4_3, prec, sc); tm2_add(&t1, &t1, &t5, prec);
        tm2_sub(&t2, &v2, &v3, prec); tm2_mul_s(&t5, p2, &dv2_dp2, prec, sc); tm2_add(&t2, &t2, &t5, prec); tm2_mul_s(&J[5][0], &t2, &c5_3, prec, sc);
        tm2_sub(&t2, &t4, &t5, prec); tm2_mul_s(&t2, &v3, &t2, prec, sc); tm2_mul_s(&t2, &t2, &c3_3, prec, sc); tm2_add(&J[5][0], &J[5][0], &t2, prec);
        tm2_mul_s(&J[5][1], &t1, &dv3_dp3, prec, sc); tm2_mul_s(&J[5][2], &t1, &dv3_dw2, prec, sc);
        tm2_mul_s(&t2, &dv2_dw2, p2, prec, sc); tm2_mul_s(&t5, &t2, &c5_3, prec, sc); tm2_add(&J[5][2], &J[5][2], &t5, prec);
        tm2_mul_s(&t5, &v3, &t2, prec, sc); tm2_mul_s(&t5, &t5, &c3_3, prec, sc); tm2_sub(&J[5][2], &J[5][2], &t5, prec);
        tm2_mul_s(&t5, w2, &t3, prec, sc); tm2_mul_si(&t5, &t5, 2, prec); tm2_mul_s(&t5, &t5, &c4_3, prec, sc); tm2_sub(&J[5][2], &J[5][2], &t5, prec);
        tm2_mul_s(&t1, &v3, &t4, prec, sc); tm2_mul_s(&t1, &t1, p2, prec, sc); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[5][3], &t1, 3, prec);
        tm2_mul_s(&t1, &w2_2, &t3, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[5][4], &t1, -3, prec);
        tm2_sub(&t1, &v2, &v3, prec); tm2_mul_s(&t1, &t1, p2, prec, sc); tm2_mul_s(&t1, &t1, &c5_2, prec, sc); tm2_mul_si(&J[5][5], &t1, 3, prec);
    } else if (chart == 3) {

        const tm2_t *P2 = &x[0], *rho = &x[1];
        tm2_t P2_2, P2_3, rho_2, rho_3, wr, t6;
        tm2_init(&P2_2); tm2_init(&P2_3); tm2_init(&rho_2); tm2_init(&rho_3); tm2_init(&wr); tm2_init(&t6);
        tm2_sq_s(&P2_2, P2, prec, sc); tm2_mul_s(&P2_3, &P2_2, P2, prec, sc);
        tm2_sq_s(&rho_2, rho, prec, sc); tm2_mul_s(&rho_3, &rho_2, rho, prec, sc);
        tm2_mul_s(&t1, &rho_2, w2, prec, sc); tm2_sub(&wr, &w3, &t1, prec);
        tm2_mul_s(&t1, &c5_2, &wr, prec, sc); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_mul_s(&t2, w2, &w3, prec, sc); tm2_sub(&F[0], &t1, &t2, prec);
        tm2_sub(&t3, w2, &P2_2, prec); tm2_mul_s(&t1, &c3_2, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc); tm2_sub(&F[1], &t1, w2, prec);
        tm2_mul_s(&t1, &P2_2, &rho_2, prec, sc); tm2_sub(&t4, &w3, &t1, prec); tm2_mul_s(&t1, &c4_2, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_sub(&F[2], &t1, &w3, prec);
        tm2_mul_s(&F[3], &P2_3, &rho_3, prec, sc); tm2_mul_s(&t1, m2, &rho_3, prec, sc); tm2_mul_s(&t1, &t1, w2, prec, sc); tm2_add(&F[3], &F[3], &t1, prec);
        tm2_mul_s(&t1, m3, &w3, prec, sc); tm2_add(&F[3], &F[3], &t1, prec);
        tm2_mul_s(&t1, &w23, &rho_3, prec, sc); tm2_mul_s(&F[4], &t1, &c5_3, prec, sc);
        tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&F[4], &F[4], &t1, prec);
        tm2_mul_s(&t1, w2, &omw3, prec, sc); tm2_mul_s(&t1, &t1, &rho_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_sub(&F[4], &F[4], &t1, prec);
        tm2_mul_s(&t1, &w2_2, &rho_2, prec, sc); tm2_sub(&t1, &t1, &w3_2, prec); tm2_mul_s(&F[5], &t1, &c5_3, prec, sc);
        tm2_sub(&t2, &P2_2, &w2_2, prec); tm2_mul_s(&t2, P2, &t2, prec, sc); tm2_mul_s(&t2, &t2, &w3_2, prec, sc); tm2_mul_s(&t2, &t2, &c3_3, prec, sc); tm2_add(&F[5], &F[5], &t2, prec);
        tm2_mul_s(&t5, &P2_2, &rho_2, prec, sc); tm2_sub(&t5, &t5, &w3_2, prec); tm2_mul_s(&t5, P2, &t5, prec, sc); tm2_mul_s(&t5, &t5, &w2_2, prec, sc); tm2_mul_s(&t5, &t5, &c4_3, prec, sc); tm2_sub(&F[5], &F[5], &t5, prec);

        tm2_zero(&J[3][0]); tm2_zero(&J[3][1]); tm2_zero(&J[3][2]);

        tm2_mul_s(&t1, rho, w2, prec, sc); tm2_mul_s(&t1, &t1, &c5_2, prec, sc); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_mul_si(&J[0][1], &t1, -2, prec);
        tm2_sub(&t1, &dw3, &rho_2, prec); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_si_sub(&t2, 1, &dw3, prec); tm2_mul_s(&t2, &wr, &t2, prec, sc); tm2_add(&t1, &t1, &t2, prec);
        tm2_mul_s(&t1, &c5_2, &t1, prec, sc); tm2_mul_s(&t2, w2, &dw3, prec, sc); tm2_add(&t2, &w3, &t2, prec); tm2_sub(&J[0][2], &t1, &t2, prec);
        tm2_mul_s(&t1, x5, &wr, prec, sc); tm2_mul_s(&t1, &t1, &w23, prec, sc); tm2_mul_si(&J[0][5], &t1, 2, prec);

        tm2_mul_s(&t1, P2, &c3_2, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc); tm2_mul_si(&J[1][0], &t1, -2, prec);
        tm2_sub(&t1, &omw2, &t3, prec); tm2_mul_s(&t1, &c3_2, &t1, prec, sc); tm2_add_si(&J[1][2], &t1, -1, prec);
        tm2_mul_s(&t1, x3, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc); tm2_mul_si(&J[1][3], &t1, 2, prec);

        tm2_mul_s(&t1, P2, &rho_2, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_mul_si(&J[2][0], &t1, -2, prec);
        tm2_mul_s(&t1, &P2_2, rho, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_mul_si(&J[2][1], &t1, -2, prec);
        tm2_sub(&t1, &omw3, &t4, prec); tm2_mul_s(&t1, &c4_2, &t1, prec, sc); tm2_add_si(&t1, &t1, -1, prec); tm2_mul_s(&J[2][2], &t1, &dw3, prec, sc);
        tm2_mul_s(&t1, x4, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3, prec, sc); tm2_mul_si(&J[2][4], &t1, 2, prec);

        tm2_mul_s(&t1, &P2_2, &rho_3, prec, sc); tm2_mul_si(&J[3][0], &t1, 3, prec);
        tm2_mul_s(&t1, m2, w2, prec, sc); tm2_add(&t1, &P2_3, &t1, prec); tm2_mul_s(&t1, &t1, &rho_2, prec, sc); tm2_mul_si(&J[3][1], &t1, 3, prec);
        tm2_add_si(&t1, &rho_3, -1, prec); tm2_mul_s(&J[3][2], m2, &t1, prec, sc);

        tm2_mul_s(&t1, &w23, &c5_3, prec, sc); tm2_mul_s(&t2, w2, &omw3, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_sub(&t1, &t1, &t2, prec);
        tm2_mul_s(&t1, &t1, &rho_2, prec, sc); tm2_mul_si(&J[4][1], &t1, 3, prec);
        tm2_si_sub(&t1, 1, &dw3, prec); tm2_mul_s(&t1, &t1, &rho_3, prec, sc); tm2_mul_s(&J[4][2], &t1, &c5_3, prec, sc);
        tm2_mul_s(&t1, &dw3, &omw2, prec, sc); tm2_sub(&t1, &t1, &w3, prec); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t2, w2, &dw3, prec, sc); tm2_sub(&t1, &omw3, &t2, prec); tm2_mul_s(&t1, &t1, &rho_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_sub(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[4][3], &t1, 3, prec);
        tm2_mul_s(&t1, w2, &omw3, prec, sc); tm2_mul_s(&t1, &t1, &rho_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[4][4], &t1, -3, prec);
        tm2_mul_s(&t1, &w23, &rho_3, prec, sc); tm2_mul_s(&t1, &t1, &c5_2, prec, sc); tm2_mul_si(&J[4][5], &t1, 3, prec);

        tm2_mul_si(&t1, &P2_2, 3, prec); tm2_sub(&t1, &t1, &w2_2, prec); tm2_mul_s(&t1, &t1, &w3_2, prec, sc); tm2_mul_s(&J[5][0], &t1, &c3_3, prec, sc);
        tm2_mul_s(&t1, &P2_2, &rho_2, prec, sc); tm2_mul_si(&t1, &t1, 3, prec); tm2_sub(&t1, &t1, &w3_2, prec); tm2_mul_s(&t1, &t1, &w2_2, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_sub(&J[5][0], &J[5][0], &t1, prec);
        tm2_mul_s(&t1, &P2_3, &c4_3, prec, sc); tm2_sub(&t1, &c5_3, &t1, prec); tm2_mul_s(&t1, &t1, &w2_2, prec, sc); tm2_mul_s(&t1, &t1, rho, prec, sc); tm2_mul_si(&J[5][1], &t1, 2, prec);
        tm2_mul_s(&t1, w2, &rho_2, prec, sc); tm2_mul_s(&t2, &w3, &dw3, prec, sc); tm2_sub(&t1, &t1, &t2, prec); tm2_mul_si(&t1, &t1, 2, prec); tm2_mul_s(&J[5][2], &t1, &c5_3, prec, sc);
        tm2_sub(&t2, &P2_2, &w2_2, prec); tm2_mul_s(&t2, P2, &t2, prec, sc); tm2_mul_s(&t1, &w3, &dw3, prec, sc); tm2_mul_s(&t1, &t1, &t2, prec, sc);
        tm2_mul_s(&t6, P2, w2, prec, sc); tm2_mul_s(&t6, &t6, &w3_2, prec, sc); tm2_sub(&t1, &t1, &t6, prec); tm2_mul_si(&t1, &t1, 2, prec); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&J[5][2], &J[5][2], &t1, prec);
        tm2_mul_s(&t2, &P2_2, &rho_2, prec, sc); tm2_sub(&t2, &t2, &w3_2, prec); tm2_mul_s(&t2, P2, &t2, prec, sc); tm2_mul_s(&t1, w2, &t2, prec, sc);
        tm2_mul_s(&t6, P2, &w3, prec, sc); tm2_mul_s(&t6, &t6, &dw3, prec, sc); tm2_mul_s(&t6, &t6, &w2_2, prec, sc); tm2_sub(&t1, &t1, &t6, prec); tm2_mul_si(&t1, &t1, 2, prec); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_sub(&J[5][2], &J[5][2], &t1, prec);
        tm2_sub(&t1, &P2_2, &w2_2, prec); tm2_mul_s(&t1, P2, &t1, prec, sc); tm2_mul_s(&t1, &t1, &w3_2, prec, sc); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[5][3], &t1, 3, prec);
        tm2_mul_s(&t1, &P2_2, &rho_2, prec, sc); tm2_sub(&t1, &t1, &w3_2, prec); tm2_mul_s(&t1, P2, &t1, prec, sc); tm2_mul_s(&t1, &t1, &w2_2, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[5][4], &t1, -3, prec);
        tm2_mul_s(&t1, &w2_2, &rho_2, prec, sc); tm2_sub(&t1, &t1, &w3_2, prec); tm2_mul_s(&t1, &t1, &c5_2, prec, sc); tm2_mul_si(&J[5][5], &t1, 3, prec);
        tm2_clear(&P2_2); tm2_clear(&P2_3); tm2_clear(&rho_2); tm2_clear(&rho_3); tm2_clear(&wr); tm2_clear(&t6);
    } else if (chart == 4) {

        const tm2_t *P3 = &x[1], *u3c = &x[2];
        tm2_t im2, m3im2, w3c, w2c, dw3_dP3, dw3_du3, dw2_dP3, dw2_du3, u2c, v2c, v3c;
        tm2_t omw2c, omw3c, w23c, u32c, du2_dp2c, du2_dP3, du2_du3, dv2_dp2c, dv2_dP3, dv2_du3, dv3_dP3, dv3_du3;
        tm2_t dw23_dP3, dw23_du3, du32_dP3, du32_du3, P3_2, t6, t7;
        tm2_init(&im2); tm2_init(&m3im2); tm2_init(&w3c); tm2_init(&w2c); tm2_init(&dw3_dP3); tm2_init(&dw3_du3);
        tm2_init(&dw2_dP3); tm2_init(&dw2_du3); tm2_init(&u2c); tm2_init(&v2c); tm2_init(&v3c);
        tm2_init(&omw2c); tm2_init(&omw3c); tm2_init(&w23c); tm2_init(&u32c);
        tm2_init(&du2_dp2c); tm2_init(&du2_dP3); tm2_init(&du2_du3); tm2_init(&dv2_dp2c); tm2_init(&dv2_dP3); tm2_init(&dv2_du3);
        tm2_init(&dv3_dP3); tm2_init(&dv3_du3); tm2_init(&dw23_dP3); tm2_init(&dw23_du3); tm2_init(&du32_dP3); tm2_init(&du32_du3);
        tm2_init(&P3_2); tm2_init(&t6); tm2_init(&t7);

        if (!tm2_inv(&im2, m2, prec)) {
            tm2_clear(&im2); tm2_clear(&m3im2); tm2_clear(&w3c); tm2_clear(&w2c); tm2_clear(&dw3_dP3); tm2_clear(&dw3_du3);
            tm2_clear(&dw2_dP3); tm2_clear(&dw2_du3); tm2_clear(&u2c); tm2_clear(&v2c); tm2_clear(&v3c);
            tm2_clear(&omw2c); tm2_clear(&omw3c); tm2_clear(&w23c); tm2_clear(&u32c);
            tm2_clear(&du2_dp2c); tm2_clear(&du2_dP3); tm2_clear(&du2_du3); tm2_clear(&dv2_dp2c); tm2_clear(&dv2_dP3); tm2_clear(&dv2_du3);
            tm2_clear(&dv3_dP3); tm2_clear(&dv3_du3); tm2_clear(&dw23_dP3); tm2_clear(&dw23_du3); tm2_clear(&du32_dP3); tm2_clear(&du32_du3);
            tm2_clear(&P3_2); tm2_clear(&t6); tm2_clear(&t7);
            goto err_tm2_ret;
        }
        tm2_mul_s(&m3im2, m3, &im2, prec, sc);
        tm2_sq_s(&P3_2, P3, prec, sc);
        tm2_mul_s(&w3c, &P3_2, u3c, prec, sc);
        tm2_mul_s(&dw3_dP3, P3, u3c, prec, sc); tm2_mul_si(&dw3_dP3, &dw3_dP3, 2, prec);
        tm2_set(&dw3_du3, &P3_2);
        tm2_mul_s(&t1, m3, &w3c, prec, sc); tm2_add_si(&t1, &t1, 1, prec); tm2_mul_s(&w2c, &t1, &im2, prec, sc); tm2_neg(&w2c, &w2c);
        tm2_mul_s(&dw2_dP3, &m3im2, &dw3_dP3, prec, sc); tm2_neg(&dw2_dP3, &dw2_dP3);
        tm2_mul_s(&dw2_du3, &m3im2, &dw3_du3, prec, sc); tm2_neg(&dw2_du3, &dw2_du3);
        tm2_mul_s(&u2c, &p2_2, &w2c, prec, sc);
        tm2_mul_s(&v2c, &u2c, &w2c, prec, sc);
        tm2_mul_s(&v3c, u3c, &w3c, prec, sc);
        tm2_si_sub(&omw2c, 1, &w2c, prec); tm2_si_sub(&omw3c, 1, &w3c, prec);
        tm2_sub(&w23c, &w2c, &w3c, prec); tm2_sub(&u32c, u3c, &u2c, prec);

        tm2_mul_s(&du2_dp2c, p2, &w2c, prec, sc); tm2_mul_si(&du2_dp2c, &du2_dp2c, 2, prec);
        tm2_mul_s(&du2_dP3, &p2_2, &dw2_dP3, prec, sc);
        tm2_mul_s(&du2_du3, &p2_2, &dw2_du3, prec, sc);
        tm2_mul_s(&dv2_dp2c, &du2_dp2c, &w2c, prec, sc);
        tm2_mul_s(&dv2_dP3, &u2c, &dw2_dP3, prec, sc); tm2_mul_si(&dv2_dP3, &dv2_dP3, 2, prec);
        tm2_mul_s(&dv2_du3, &u2c, &dw2_du3, prec, sc); tm2_mul_si(&dv2_du3, &dv2_du3, 2, prec);
        tm2_mul_s(&dv3_dP3, u3c, &dw3_dP3, prec, sc);
        tm2_mul_si(&dv3_du3, &w3c, 2, prec);
        tm2_sub(&dw23_dP3, &dw2_dP3, &dw3_dP3, prec);
        tm2_sub(&dw23_du3, &dw2_du3, &dw3_du3, prec);
        tm2_neg(&du32_dP3, &du2_dP3);
        tm2_si_sub(&du32_du3, 1, &du2_du3, prec);

        tm2_mul_s(&t1, &c5_2, &u32c, prec, sc); tm2_mul_s(&t1, &t1, &w23c, prec, sc); tm2_mul_s(&t2, &u2c, u3c, prec, sc); tm2_sub(&F[0], &t1, &t2, prec);
        tm2_add_si(&t3, &u2c, -1, prec); tm2_mul_s(&t1, &c3_2, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2c, prec, sc); tm2_sub(&F[1], &t1, &u2c, prec);
        tm2_add_si(&t4, u3c, -1, prec); tm2_mul_s(&t1, &c4_2, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3c, prec, sc); tm2_sub(&F[2], &t1, u3c, prec);
        tm2_mul_s(&t5, m2, &p2_3, prec, sc); tm2_mul_s(&t1, &t5, &w2c, prec, sc); tm2_add_si(&t1, &t1, 1, prec);
        tm2_mul_s(&F[3], P3, &t1, prec, sc); tm2_mul_s(&t2, m3, u3c, prec, sc); tm2_add(&F[3], &F[3], &t2, prec);
        tm2_mul_s(&t1, P3, &w23c, prec, sc); tm2_mul_s(&F[4], &t1, &c5_3, prec, sc);
        tm2_mul_s(&t1, u3c, &omw2c, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&F[4], &F[4], &t1, prec);
        tm2_mul_s(&t2, P3, &w2c, prec, sc); tm2_mul_s(&t2, &t2, &omw3c, prec, sc); tm2_mul_s(&t2, &t2, &p2_3, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_sub(&F[4], &F[4], &t2, prec);
        tm2_sub(&t1, &v2c, &v3c, prec); tm2_mul_s(&F[5], &t1, &c5_3, prec, sc);
        tm2_si_sub(&t1, 1, &v2c, prec); tm2_mul_s(&t1, &v3c, &t1, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&F[5], &F[5], &t1, prec);
        tm2_si_sub(&t2, 1, &v3c, prec); tm2_mul_s(&t2, &v2c, &t2, prec, sc); tm2_mul_s(&t2, &t2, &c4_3, prec, sc); tm2_sub(&F[5], &F[5], &t2, prec);

        tm2_zero(&J[3][0]); tm2_zero(&J[3][1]); tm2_zero(&J[3][2]);

        tm2_mul_s(&t1, &c5_2, &w23c, prec, sc); tm2_neg(&t1, &t1); tm2_sub(&t1, &t1, u3c, prec); tm2_mul_s(&J[0][0], &t1, &du2_dp2c, prec, sc);
        tm2_mul_s(&t1, &du32_dP3, &w23c, prec, sc); tm2_mul_s(&t2, &u32c, &dw23_dP3, prec, sc); tm2_add(&t1, &t1, &t2, prec);
        tm2_mul_s(&t1, &c5_2, &t1, prec, sc); tm2_mul_s(&t2, &du2_dP3, u3c, prec, sc); tm2_sub(&J[0][1], &t1, &t2, prec);
        tm2_mul_s(&t1, &du32_du3, &w23c, prec, sc); tm2_mul_s(&t2, &u32c, &dw23_du3, prec, sc); tm2_add(&t1, &t1, &t2, prec);
        tm2_mul_s(&t1, &c5_2, &t1, prec, sc); tm2_mul_s(&t2, &du2_du3, u3c, prec, sc); tm2_sub(&t1, &t1, &t2, prec); tm2_sub(&J[0][2], &t1, &u2c, prec);
        tm2_mul_s(&t1, x5, &u32c, prec, sc); tm2_mul_s(&t1, &t1, &w23c, prec, sc); tm2_mul_si(&J[0][5], &t1, 2, prec);

        tm2_mul_s(&t1, &c3_2, &omw2c, prec, sc); tm2_add_si(&t1, &t1, -1, prec); tm2_mul_s(&J[1][0], &t1, &du2_dp2c, prec, sc);
        tm2_mul_s(&t1, &du2_dP3, &omw2c, prec, sc); tm2_mul_s(&t2, &t3, &dw2_dP3, prec, sc); tm2_sub(&t1, &t1, &t2, prec);
        tm2_mul_s(&t1, &c3_2, &t1, prec, sc); tm2_sub(&J[1][1], &t1, &du2_dP3, prec);
        tm2_mul_s(&t1, &du2_du3, &omw2c, prec, sc); tm2_mul_s(&t2, &t3, &dw2_du3, prec, sc); tm2_sub(&t1, &t1, &t2, prec);
        tm2_mul_s(&t1, &c3_2, &t1, prec, sc); tm2_sub(&J[1][2], &t1, &du2_du3, prec);
        tm2_mul_s(&t1, x3, &t3, prec, sc); tm2_mul_s(&t1, &t1, &omw2c, prec, sc); tm2_mul_si(&J[1][3], &t1, 2, prec);

        tm2_mul_s(&t1, &c4_2, &t4, prec, sc); tm2_mul_s(&t1, &t1, &dw3_dP3, prec, sc); tm2_neg(&J[2][1], &t1);
        tm2_mul_s(&t2, &t4, &dw3_du3, prec, sc); tm2_sub(&t1, &omw3c, &t2, prec); tm2_mul_s(&t1, &c4_2, &t1, prec, sc); tm2_add_si(&J[2][2], &t1, -1, prec);
        tm2_mul_s(&t1, x4, &t4, prec, sc); tm2_mul_s(&t1, &t1, &omw3c, prec, sc); tm2_mul_si(&J[2][4], &t1, 2, prec);

        tm2_mul_s(&t1, m2, P3, prec, sc); tm2_mul_s(&t1, &t1, &u2c, prec, sc); tm2_mul_si(&J[3][0], &t1, 3, prec);
        tm2_mul_s(&t1, &t5, &w2c, prec, sc); tm2_add_si(&t1, &t1, 1, prec); tm2_mul_s(&t6, P3, &t5, prec, sc);
        tm2_mul_s(&t2, &t6, &dw2_dP3, prec, sc); tm2_add(&J[3][1], &t1, &t2, prec);
        tm2_mul_s(&t1, &t6, &dw2_du3, prec, sc); tm2_add(&J[3][2], &t1, m3, prec);

        tm2_mul_s(&t1, P3, &w2c, prec, sc); tm2_mul_s(&t1, &t1, &omw3c, prec, sc); tm2_mul_s(&t1, &t1, &p2_2, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_mul_si(&J[4][0], &t1, -3, prec);
        tm2_mul_s(&t2, P3, &dw23_dP3, prec, sc); tm2_add(&t1, &w23c, &t2, prec); tm2_mul_s(&J[4][1], &t1, &c5_3, prec, sc);
        tm2_mul_s(&t1, u3c, &dw2_dP3, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_sub(&J[4][1], &J[4][1], &t1, prec);
        tm2_mul_s(&t1, &dw2_dP3, &omw3c, prec, sc); tm2_mul_s(&t2, &w2c, &dw3_dP3, prec, sc); tm2_sub(&t1, &t1, &t2, prec);
        tm2_mul_s(&t1, P3, &t1, prec, sc); tm2_mul_s(&t2, &w2c, &omw3c, prec, sc); tm2_add(&t1, &t1, &t2, prec);
        tm2_mul_s(&t1, &t1, &p2_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_sub(&J[4][1], &J[4][1], &t1, prec);
        tm2_mul_s(&t1, P3, &dw23_du3, prec, sc); tm2_mul_s(&J[4][2], &t1, &c5_3, prec, sc);
        tm2_mul_s(&t2, u3c, &dw2_du3, prec, sc); tm2_sub(&t1, &omw2c, &t2, prec); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_add(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t1, &dw2_du3, &omw3c, prec, sc); tm2_mul_s(&t2, &w2c, &dw3_du3, prec, sc); tm2_sub(&t1, &t1, &t2, prec);
        tm2_mul_s(&t1, P3, &t1, prec, sc); tm2_mul_s(&t1, &t1, &p2_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_sub(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t1, u3c, &omw2c, prec, sc); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[4][3], &t1, 3, prec);
        tm2_mul_s(&t1, P3, &w2c, prec, sc); tm2_mul_s(&t1, &t1, &omw3c, prec, sc); tm2_mul_s(&t1, &t1, &p2_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[4][4], &t1, -3, prec);
        tm2_mul_s(&t1, P3, &w23c, prec, sc); tm2_mul_s(&t1, &t1, &c5_2, prec, sc); tm2_mul_si(&J[4][5], &t1, 3, prec);

        tm2_mul_s(&t6, &v3c, &c3_3, prec, sc); tm2_sub(&t1, &c5_3, &t6, prec);
        tm2_si_sub(&t3, 1, &v3c, prec); tm2_mul_s(&t6, &t3, &c4_3, prec, sc); tm2_sub(&t1, &t1, &t6, prec);
        tm2_neg(&t2, &c5_3); tm2_si_sub(&t4, 1, &v2c, prec);
        tm2_mul_s(&t6, &t4, &c3_3, prec, sc); tm2_add(&t2, &t2, &t6, prec);
        tm2_mul_s(&t6, &v2c, &c4_3, prec, sc); tm2_add(&t2, &t2, &t6, prec);
        tm2_mul_s(&J[5][0], &t1, &dv2_dp2c, prec, sc);
        tm2_mul_s(&t6, &t1, &dv2_dP3, prec, sc); tm2_mul_s(&t7, &t2, &dv3_dP3, prec, sc); tm2_add(&J[5][1], &t6, &t7, prec);
        tm2_mul_s(&t6, &t1, &dv2_du3, prec, sc); tm2_mul_s(&t7, &t2, &dv3_du3, prec, sc); tm2_add(&J[5][2], &t6, &t7, prec);
        tm2_mul_s(&t6, &v3c, &t4, prec, sc); tm2_mul_s(&t6, &t6, &c3_2, prec, sc); tm2_mul_si(&J[5][3], &t6, 3, prec);
        tm2_mul_s(&t6, &v2c, &t3, prec, sc); tm2_mul_s(&t6, &t6, &c4_2, prec, sc); tm2_mul_si(&J[5][4], &t6, -3, prec);
        tm2_sub(&t6, &v2c, &v3c, prec); tm2_mul_s(&t6, &t6, &c5_2, prec, sc); tm2_mul_si(&J[5][5], &t6, 3, prec);

        tm2_clear(&im2); tm2_clear(&m3im2); tm2_clear(&w3c); tm2_clear(&w2c); tm2_clear(&dw3_dP3); tm2_clear(&dw3_du3);
        tm2_clear(&dw2_dP3); tm2_clear(&dw2_du3); tm2_clear(&u2c); tm2_clear(&v2c); tm2_clear(&v3c);
        tm2_clear(&omw2c); tm2_clear(&omw3c); tm2_clear(&w23c); tm2_clear(&u32c);
        tm2_clear(&du2_dp2c); tm2_clear(&du2_dP3); tm2_clear(&du2_du3); tm2_clear(&dv2_dp2c); tm2_clear(&dv2_dP3); tm2_clear(&dv2_du3);
        tm2_clear(&dv3_dP3); tm2_clear(&dv3_du3); tm2_clear(&dw23_dP3); tm2_clear(&dw23_du3); tm2_clear(&du32_dP3); tm2_clear(&du32_du3);
        tm2_clear(&P3_2); tm2_clear(&t6); tm2_clear(&t7);
    } else {

        tm2_t r123_3, d5_2, d5_3, t6;
        tm2_init(&r123_3); tm2_init(&d5_2); tm2_init(&d5_3); tm2_init(&t6);
        tm2_mul_s(&r123_3, &c3_3, &c4_3, prec, sc);

        tm2_mul_s(&t1, &u32, &w23, prec, sc); tm2_mul_s(&t2, x5, &u2, prec, sc); tm2_mul_s(&t2, &t2, &u3, prec, sc); tm2_sub(&F[0], &t1, &t2, prec);
        tm2_add_si(&t3, &u2, -1, prec); tm2_mul_s(&t1, &t3, &omw2, prec, sc); tm2_mul_s(&t2, x5, &c3_2, prec, sc); tm2_mul_s(&t2, &t2, &u2, prec, sc); tm2_sub(&F[1], &t1, &t2, prec);
        tm2_add_si(&t4, &u3, -1, prec); tm2_mul_s(&t1, &t4, &omw3, prec, sc); tm2_mul_s(&t2, x5, &c4_2, prec, sc); tm2_mul_s(&t2, &t2, &u3, prec, sc); tm2_sub(&F[2], &t1, &t2, prec);
        tm2_mul_s(&F[4], &w23, &r123_3, prec, sc);
        tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &p3_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_add(&F[4], &F[4], &t1, prec);
        tm2_mul_s(&t2, w2, &omw3, prec, sc); tm2_mul_s(&t2, &t2, &p2_3, prec, sc); tm2_mul_s(&t2, &t2, &c3_3, prec, sc); tm2_sub(&F[4], &F[4], &t2, prec);
        tm2_sub(&t1, &v2, &v3, prec); tm2_mul_s(&F[5], &t1, &r123_3, prec, sc);
        tm2_si_sub(&t1, 1, &v2, prec); tm2_mul_s(&t1, &v3, &t1, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_add(&F[5], &F[5], &t1, prec);
        tm2_si_sub(&t2, 1, &v3, prec); tm2_mul_s(&t2, &v2, &t2, prec, sc); tm2_mul_s(&t2, &t2, &c3_3, prec, sc); tm2_sub(&F[5], &F[5], &t2, prec);

        tm2_mul_s(&t1, x5, &u3, prec, sc); tm2_add(&t1, &t1, &w23, prec); tm2_neg(&t1, &t1); tm2_mul_s(&J[0][0], &t1, &du2_dp2, prec, sc);
        tm2_mul_s(&t1, x5, &u2, prec, sc); tm2_sub(&t1, &w23, &t1, prec); tm2_mul_s(&J[0][1], &t1, &du3_dp3, prec, sc);
        tm2_sub(&t1, &du3_dw2, &p2_2, prec); tm2_mul_s(&t1, &t1, &w23, prec, sc);
        tm2_si_sub(&t2, 1, &dw3, prec); tm2_mul_s(&t2, &u32, &t2, prec, sc); tm2_add(&t1, &t1, &t2, prec);
        tm2_mul_s(&t2, &p2_2, &u3, prec, sc); tm2_mul_s(&t5, &u2, &du3_dw2, prec, sc); tm2_add(&t2, &t2, &t5, prec);
        tm2_mul_s(&t2, &t2, x5, prec, sc); tm2_sub(&J[0][2], &t1, &t2, prec);
        tm2_mul_s(&J[0][5], &u2, &u3, prec, sc); tm2_neg(&J[0][5], &J[0][5]);

        tm2_mul_s(&t5, x5, &c3_2, prec, sc);
        tm2_sub(&t1, &omw2, &t5, prec); tm2_mul_s(&J[1][0], &t1, &du2_dp2, prec, sc);
        tm2_mul_s(&t1, &p2_2, &omw2, prec, sc); tm2_sub(&t1, &t1, &t3, prec); tm2_mul_s(&t2, &t5, &p2_2, prec, sc); tm2_sub(&J[1][2], &t1, &t2, prec);
        tm2_mul_s(&t1, x5, x3, prec, sc); tm2_mul_s(&t1, &t1, &u2, prec, sc); tm2_mul_si(&J[1][3], &t1, -2, prec);
        tm2_mul_s(&J[1][5], &c3_2, &u2, prec, sc); tm2_neg(&J[1][5], &J[1][5]);

        tm2_mul_s(&t5, x5, &c4_2, prec, sc);
        tm2_sub(&t1, &omw3, &t5, prec); tm2_mul_s(&J[2][1], &t1, &du3_dp3, prec, sc);
        tm2_mul_s(&t1, &p3_2, &omw3, prec, sc); tm2_sub(&t1, &t1, &t4, prec); tm2_mul_s(&t2, &t5, &p3_2, prec, sc); tm2_sub(&t1, &t1, &t2, prec);
        tm2_mul_s(&J[2][2], &t1, &dw3, prec, sc);
        tm2_mul_s(&t1, x5, x4, prec, sc); tm2_mul_s(&t1, &t1, &u3, prec, sc); tm2_mul_si(&J[2][4], &t1, -2, prec);
        tm2_mul_s(&J[2][5], &c4_2, &u3, prec, sc); tm2_neg(&J[2][5], &J[2][5]);

        tm2_mul_s(&t1, w2, &omw3, prec, sc); tm2_mul_s(&t1, &t1, &p2_2, prec, sc); tm2_mul_s(&t1, &t1, &c3_3, prec, sc); tm2_mul_si(&J[4][0], &t1, -3, prec);
        tm2_mul_s(&t1, &w3, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &p3_2, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_mul_si(&J[4][1], &t1, 3, prec);
        tm2_si_sub(&t1, 1, &dw3, prec); tm2_mul_s(&J[4][2], &t1, &r123_3, prec, sc);
        tm2_mul_s(&t1, &dw3, &omw2, prec, sc); tm2_sub(&t1, &t1, &w3, prec); tm2_mul_s(&t1, &t1, &p3_3, prec, sc); tm2_mul_s(&t1, &t1, &c4_3, prec, sc); tm2_add(&J[4][2], &J[4][2], &t1, prec);
        tm2_mul_s(&t2, w2, &dw3, prec, sc); tm2_sub(&t2, &omw3, &t2, prec); tm2_mul_s(&t2, &t2, &p2_3, prec, sc); tm2_mul_s(&t2, &t2, &c3_3, prec, sc); tm2_sub(&J[4][2], &J[4][2], &t2, prec);
        tm2_mul_s(&t1, &w23, &c4_3, prec, sc); tm2_mul_s(&t2, w2, &omw3, prec, sc); tm2_mul_s(&t2, &t2, &p2_3, prec, sc);
        tm2_sub(&t1, &t1, &t2, prec); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[4][3], &t1, 3, prec);
        tm2_mul_s(&t1, &w23, &c3_3, prec, sc); tm2_mul_s(&t2, &w3, &omw2, prec, sc); tm2_mul_s(&t2, &t2, &p3_3, prec, sc);
        tm2_add(&t1, &t1, &t2, prec); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[4][4], &t1, 3, prec);

        tm2_mul_s(&t1, &v3, &c4_3, prec, sc); tm2_sub(&d5_2, &r123_3, &t1, prec);
        tm2_si_sub(&t3, 1, &v3, prec); tm2_mul_s(&t1, &t3, &c3_3, prec, sc); tm2_sub(&d5_2, &d5_2, &t1, prec);
        tm2_neg(&d5_3, &r123_3); tm2_si_sub(&t4, 1, &v2, prec); tm2_mul_s(&t1, &t4, &c4_3, prec, sc); tm2_add(&d5_3, &d5_3, &t1, prec);
        tm2_mul_s(&t1, &v2, &c3_3, prec, sc); tm2_add(&d5_3, &d5_3, &t1, prec);
        tm2_mul_s(&J[5][0], &d5_2, &dv2_dp2, prec, sc);
        tm2_mul_s(&J[5][1], &d5_3, &dv3_dp3, prec, sc);
        tm2_mul_s(&t1, &d5_2, &dv2_dw2, prec, sc); tm2_mul_s(&t2, &d5_3, &dv3_dw2, prec, sc); tm2_add(&J[5][2], &t1, &t2, prec);
        tm2_sub(&t6, &v2, &v3, prec);
        tm2_mul_s(&t1, &t6, &c4_3, prec, sc); tm2_mul_s(&t2, &v2, &t3, prec, sc);
        tm2_sub(&t1, &t1, &t2, prec); tm2_mul_s(&t1, &t1, &c3_2, prec, sc); tm2_mul_si(&J[5][3], &t1, 3, prec);
        tm2_mul_s(&t1, &t6, &c3_3, prec, sc); tm2_mul_s(&t2, &v3, &t4, prec, sc);
        tm2_add(&t1, &t1, &t2, prec); tm2_mul_s(&t1, &t1, &c4_2, prec, sc); tm2_mul_si(&J[5][4], &t1, 3, prec);

        tm2_clear(&r123_3); tm2_clear(&d5_2); tm2_clear(&d5_3); tm2_clear(&t6);
    }
    tm2_clear(&im3); tm2_clear(&dw3); tm2_clear(&w3); tm2_clear(&p2_2); tm2_clear(&p2_3); tm2_clear(&p3_2); tm2_clear(&p3_3);
    tm2_clear(&u2); tm2_clear(&u3); tm2_clear(&v2); tm2_clear(&v3); tm2_clear(&omw2); tm2_clear(&omw3); tm2_clear(&w23); tm2_clear(&u32);
    tm2_clear(&c3_2); tm2_clear(&c3_3); tm2_clear(&c4_2); tm2_clear(&c4_3); tm2_clear(&c5_2); tm2_clear(&c5_3); tm2_clear(&w2_2); tm2_clear(&w3_2);
    tm2_clear(&du2_dp2); tm2_clear(&du3_dp3); tm2_clear(&du3_dw2); tm2_clear(&dv2_dp2); tm2_clear(&dv2_dw2); tm2_clear(&dv3_dp3); tm2_clear(&dv3_dw2);
    tm2_clear(&t1); tm2_clear(&t2); tm2_clear(&t3); tm2_clear(&t4); tm2_clear(&t5);
    return 1;
err_tm2_ret:
    tm2_clear(&im3); tm2_clear(&dw3); tm2_clear(&w3); tm2_clear(&p2_2); tm2_clear(&p2_3); tm2_clear(&p3_2); tm2_clear(&p3_3);
    tm2_clear(&u2); tm2_clear(&u3); tm2_clear(&v2); tm2_clear(&v3); tm2_clear(&omw2); tm2_clear(&omw3); tm2_clear(&w23); tm2_clear(&u32);
    tm2_clear(&c3_2); tm2_clear(&c3_3); tm2_clear(&c4_2); tm2_clear(&c4_3); tm2_clear(&c5_2); tm2_clear(&c5_3); tm2_clear(&w2_2); tm2_clear(&w3_2);
    tm2_clear(&du2_dp2); tm2_clear(&du3_dp3); tm2_clear(&du3_dw2); tm2_clear(&dv2_dp2); tm2_clear(&dv2_dw2); tm2_clear(&dv3_dp3); tm2_clear(&dv3_dw2);
    tm2_clear(&t1); tm2_clear(&t2); tm2_clear(&t3); tm2_clear(&t4); tm2_clear(&t5);
    return 0;
}

static int newton_chart(acb_t y[6], const acb_t m2, const acb_t m3, int chart, int is_real, int steps, slong prec) {
    acb_t F[6]; acb_mat_t J, rhs, dx;
    for (int i = 0; i < 6; i++) { acb_init(F[i]); acb_set_mid(y[i], y[i], is_real); }
    acb_mat_init(J, 6, 6); acb_mat_init(rhs, 6, 1); acb_mat_init(dx, 6, 1);
    arb_t a; arb_init(a);
    double tol = (prec <= 64) ? 1e-13 : 1e-26;
    int ok = 0;
    for (int s = 0; s < steps; s++) {
        eval_FJ_acb(F, J, y, m2, m3, chart, prec);
        double maxf = 0.0;
        for (int i = 0; i < 6; i++) { acb_abs(a, F[i], 53); double d = arb_ub_d(a); if (d > maxf) maxf = d; }
        if (maxf < tol) { ok = 1; break; }
        for (int i = 0; i < 6; i++) acb_neg(acb_mat_entry(rhs, i, 0), F[i]);
        if (!acb_mat_solve(dx, J, rhs, prec)) { ok = 0; goto done; }
        double step_rel = 0.0;
        for (int i = 0; i < 6; i++) {
            acb_abs(a, acb_mat_entry(dx, i, 0), 53); double d_dx = arb_ub_d(a);
            acb_abs(a, y[i], 53); double d_y = arb_ub_d(a);
            double r = d_dx / (1e-6 + d_y);
            if (r > step_rel) step_rel = r;
        }
        if (s < steps - 4 && step_rel > 0.5) {
            arb_t damp; arb_init(damp); arb_set_d(damp, 0.5 / step_rel);
            for (int i = 0; i < 6; i++) {
                acb_t sd; acb_init(sd);
                acb_mul_arb(sd, acb_mat_entry(dx, i, 0), damp, prec);
                acb_add(y[i], y[i], sd, prec); acb_set_mid(y[i], y[i], is_real);
                acb_clear(sd);
            }
            arb_clear(damp);
        } else {
            for (int i = 0; i < 6; i++) { acb_add(y[i], y[i], acb_mat_entry(dx, i, 0), prec); acb_set_mid(y[i], y[i], is_real); }
        }
    }
    eval_FJ_acb(F, J, y, m2, m3, chart, prec);
    double mx = 0.0, maxf = 0.0;
    for (int i = 0; i < 6; i++) {
        acb_abs(a, y[i], 53); double d = arb_ub_d(a); if (d > mx) mx = d;
        acb_abs(a, F[i], 53); double df = arb_ub_d(a); if (df > maxf) maxf = df;
    }
    if (isfinite(mx) && mx < 1e7 && isfinite(maxf)) {
        double sc = (mx > 1.0) ? pow(mx, 6.0) : 1.0;
        if (chart == 0) {
            if (sc > 1e8) sc = 1e8;
            if (maxf < ((prec <= 64) ? 1e-10 : 1e-18) * sc && maxf < 1e-8) ok = 1;
        } else {
            if (maxf < ((prec <= 64) ? 1e-10 : 1e-18) * sc) ok = 1;
        }
    }
done:
    arb_clear(a); acb_mat_clear(J); acb_mat_clear(rhs); acb_mat_clear(dx);
    for (int i = 0; i < 6; i++) acb_clear(F[i]);
    return ok;
}

typedef struct { double lo_r, hi_r, lo_i, hi_i; } box2d_t;
static inline box2d_t acb_to_box(const acb_t z) { box2d_t b = { arb_lb_d(acb_realref(z)), arb_ub_d(acb_realref(z)), arb_lb_d(acb_imagref(z)), arb_ub_d(acb_imagref(z)) }; return b; }
static inline void box_union(box2d_t *dst, box2d_t b, int first) { if (first) { *dst = b; return; } if (b.lo_r < dst->lo_r) dst->lo_r = b.lo_r; if (b.hi_r > dst->hi_r) dst->hi_r = b.hi_r; if (b.lo_i < dst->lo_i) dst->lo_i = b.lo_i; if (b.hi_i > dst->hi_i) dst->hi_i = b.hi_i; }
static inline box2d_t box_conj(box2d_t b) { box2d_t c = { b.lo_r, b.hi_r, -b.hi_i, -b.lo_i }; return c; }
static inline int box_overlap(box2d_t a, box2d_t b) { return (a.lo_r <= b.hi_r && b.lo_r <= a.hi_r && a.lo_i <= b.hi_i && b.lo_i <= a.hi_i); }

enum { CODE_FAIL = 0, CODE_REAL = 1, CODE_M5_NONPOS = 2, CODE_DETM_NZ = 3 };

typedef struct { acb_t y[6]; double c2, c3, h2, h3; int dep; } stack_item_t;

/* The system of six equations and its Jacobian in every chart, Newton steps in a chart (newton_chart). */
#include "chart7.h"
#include "chart8.h"
#include "chartmaps.h"
#include "chart71.h"
#include "chart101.h"
#include "chart102.h"
#include "chart111.h"
#include "chart112.h"
#include "chart113.h"
#include "chart114.h"
static void eval_FJ_acb(acb_t F[6], acb_mat_t J, const acb_t x[6], const acb_t m2, const acb_t m3, int chart, slong prec) {
    if (chart == 7) { eval_FJ_acb_c7(F, J, x, m2, m3, prec); return; }
    if (chart == 8) { eval_FJ_acb_c8(F, J, x, m2, m3, prec); return; }
    if (chart == 71) { eval_FJ_acb_c71(F, J, x, m2, m3, prec); return; }
    if (chart == 101) { eval_FJ_acb_c101(F, J, x, m2, m3, prec); return; }
    if (chart == 102) { eval_FJ_acb_c102(F, J, x, m2, m3, prec); return; }
    if (chart == 111) { eval_FJ_acb_c111(F, J, x, m2, m3, prec); return; }
    if (chart == 112) { eval_FJ_acb_c112(F, J, x, m2, m3, prec); return; }
    if (chart == 113) { eval_FJ_acb_c113(F, J, x, m2, m3, prec); return; }
    if (chart == 114) { eval_FJ_acb_c114(F, J, x, m2, m3, prec); return; }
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
    if (chart == 101) return eval_FJ_tm2_c101(F, J, x, m2, m3, prec, sc);
    if (chart == 102) return eval_FJ_tm2_c102(F, J, x, m2, m3, prec, sc);
    if (chart == 111) return eval_FJ_tm2_c111(F, J, x, m2, m3, prec, sc);
    if (chart == 112) return eval_FJ_tm2_c112(F, J, x, m2, m3, prec, sc);
    if (chart == 113) return eval_FJ_tm2_c113(F, J, x, m2, m3, prec, sc);
    if (chart == 114) return eval_FJ_tm2_c114(F, J, x, m2, m3, prec, sc);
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

static void std_to_chart_acb(acb_t y[6], const acb_t x[6], const acb_t m2, const acb_t m3, int chart, slong prec) {
    for (int i = 0; i < 6; i++) acb_set(y[i], x[i]);
    if (chart == 1) { acb_div(y[4], x[4], x[1], prec); acb_div(y[5], x[5], x[1], prec); }
    else if (chart == 2) { acb_div(y[3], x[3], x[0], prec); acb_div(y[5], x[5], x[0], prec); }
    else if (chart == 3) { acb_inv(y[0], x[0], prec); acb_div(y[1], x[0], x[1], prec); acb_div(y[5], x[5], x[0], prec); }
    else if (chart == 4) {

        acb_t t0, t1; acb_init(t0); acb_init(t1);
        acb_inv(y[1], x[1], prec);
        acb_mul(t0, x[0], x[0], prec); acb_mul(t0, t0, x[0], prec);
        acb_mul(t0, t0, x[2], prec); acb_mul(t0, t0, m2, prec); acb_add_si(t0, t0, 1, prec);
        acb_mul(t1, t0, y[1], prec); acb_div(y[2], t1, m3, prec); acb_neg(y[2], y[2]);
        acb_clear(t0); acb_clear(t1);
    } else if (chart == 5) {
        acb_div(y[3], x[5], x[3], prec);
        acb_div(y[4], x[5], x[4], prec);
        acb_mul(y[5], x[5], x[5], prec); acb_inv(y[5], y[5], prec);
    }
}
static void chart_to_std_acb(acb_t x[6], const acb_t y[6], const acb_t m2, const acb_t m3, int chart, slong prec) {
    for (int i = 0; i < 6; i++) acb_set(x[i], y[i]);
    if (chart == 1) { acb_mul(x[4], y[4], y[1], prec); acb_mul(x[5], y[5], y[1], prec); }
    else if (chart == 2) { acb_mul(x[3], y[3], y[0], prec); acb_mul(x[5], y[5], y[0], prec); }
    else if (chart == 3) {
        acb_inv(x[0], y[0], prec);
        acb_mul(x[1], y[0], y[1], prec); acb_inv(x[1], x[1], prec);
        acb_div(x[5], y[5], y[0], prec);
    } else if (chart == 4) {
        acb_t t; acb_init(t);
        acb_inv(x[1], y[1], prec);
        acb_mul(t, y[1], y[1], prec); acb_mul(t, t, y[2], prec); acb_mul(t, t, m3, prec);
        acb_add_si(t, t, 1, prec); acb_div(x[2], t, m2, prec); acb_neg(x[2], x[2]);
        acb_clear(t);
    } else if (chart == 5) {
        acb_t q23_i; acb_init(q23_i);
        acb_inv(q23_i, y[5], prec); acb_sqrt(q23_i, q23_i, prec);
        acb_div(x[3], q23_i, y[3], prec);
        acb_div(x[4], q23_i, y[4], prec);
        acb_set(x[5], q23_i);
        acb_clear(q23_i);
    }
}

static int transport_complex_detour_c(double complex out[512][6], const double complex base[444][6],
                                      int n_base, double m2_0, double m3_0, double m2_1, double m3_1,
                                      int nsteps, double bump) {
    double complex cur[444][6];
    memcpy(cur, base, sizeof(double complex) * 6 * n_base);

    int hp_mode[444], hp_chart[444];
    acb_t hp_y[444][6];
    acb_t xa[6], ya[6], m2a, m3a, pm2a, pm3a;
    for (int i = 0; i < 6; i++) { acb_init(xa[i]); acb_init(ya[i]); }
    acb_init(m2a); acb_init(m3a); acb_init(pm2a); acb_init(pm3a);
    acb_set_d(pm2a, m2_0); acb_set_d(pm3a, m3_0);
    for (int k = 0; k < n_base; k++) {
        double d0 = cabs(cur[k][0]), d1 = cabs(cur[k][1]), d2 = cabs(cur[k][2]);
        double aw3_0 = cabs(-(1.0 + m2_0 * cur[k][2]) / m3_0);
        int extr = (d0 < 0.05 || d1 < 0.05 || d2 > 40.0 || (d0 > 10.0 && d1 > 10.0) || (d1 > 10.0 && aw3_0 < 0.05));
        hp_mode[k] = extr;
        if (extr) {
            int ch = (d1 > 10.0 && aw3_0 < 0.05 && d0 < 8.0) ? 4
                   : ((d0 > 4.0 && d1 > 4.0) ? 3
                   : ((d1 < 0.05 && d1 <= d0) ? 1
                   : ((d0 < 0.05 && d0 < d1) ? 2 : 0)));
            hp_chart[k] = ch;
            for (int i = 0; i < 6; i++) { acb_init(hp_y[k][i]); acb_set_d_d(xa[i], creal(cur[k][i]), cimag(cur[k][i])); }
            std_to_chart_acb(hp_y[k], xa, pm2a, pm3a, ch, 256);
            newton_chart(hp_y[k], pm2a, pm3a, ch, 0, 8, 256);
        } else {
            hp_chart[k] = 0;
        }
    }

    double complex p_m2 = m2_0, p_m3 = m3_0;
    if (fabs(m2_1 - m2_0) > 1e-12 || fabs(m3_1 - m3_0) > 1e-12) {
        for (int s = 1; s <= nsteps; s++) {
            double t = (double)s / (double)nsteps;
            double complex m2 = (m2_0 + t * (m2_1 - m2_0)) + I * (bump * t * (1.0 - t));
            double complex m3 = (m3_0 + t * (m3_1 - m3_0)) + I * (bump * 0.73 * t * (1.0 - t));
            acb_set_d_d(m2a, creal(m2), cimag(m2));
            acb_set_d_d(m3a, creal(m3), cimag(m3));
            for (int k = 0; k < n_base; k++) {
                if (hp_mode[k]) {

                    int ch = hp_chart[k];
                    acb_t Fp[6], Fn[6]; acb_mat_t J, rhs, dy;
                    for (int i = 0; i < 6; i++) { acb_init(Fp[i]); acb_init(Fn[i]); }
                    acb_mat_init(J, 6, 6); acb_mat_init(rhs, 6, 1); acb_mat_init(dy, 6, 1);
                    eval_FJ_acb(Fp, J, hp_y[k], pm2a, pm3a, ch, 256);
                    acb_mat_t J2; acb_mat_init(J2, 6, 6);
                    eval_FJ_acb(Fn, J2, hp_y[k], m2a, m3a, ch, 256);
                    for (int i = 0; i < 6; i++) { acb_sub(acb_mat_entry(rhs, i, 0), Fp[i], Fn[i], 256); }
                    if (acb_mat_solve(dy, J, rhs, 256)) {
                        for (int i = 0; i < 6; i++) { acb_add(hp_y[k][i], hp_y[k][i], acb_mat_entry(dy, i, 0), 256); acb_set_mid(hp_y[k][i], hp_y[k][i], 0); }
                    }
                    newton_chart(hp_y[k], m2a, m3a, ch, 0, 8, 256);
                    acb_mat_clear(J2); acb_mat_clear(J); acb_mat_clear(rhs); acb_mat_clear(dy);
                    for (int i = 0; i < 6; i++) { acb_clear(Fp[i]); acb_clear(Fn[i]); }
                    continue;
                }
                double complex x[6], xp[6], Fp[6], Fnew[6], df[6], dx[6], J[6][6];
                memcpy(x, cur[k], sizeof(x));
                eval_F6_cd(Fp, x, p_m2, p_m3);
                eval_F6_cd(Fnew, x, m2, m3);
                for (int i = 0; i < 6; i++) df[i] = -(Fnew[i] - Fp[i]);
                jac_6x6_cd(J, x, p_m2, p_m3);
                double mx = 1.0; for (int i = 0; i < 6; i++) { double v = cabs(x[i]); if (v > mx) mx = v; }
                if (solve_6x6_cd(dx, J, df)) {
                    double dmx = 0.0; for (int i = 0; i < 6; i++) { double v = cabs(dx[i]); if (v > dmx) dmx = v; }
                    if (dmx < 1e3 * mx) { for (int i = 0; i < 6; i++) xp[i] = x[i] + dx[i]; }
                    else memcpy(xp, x, sizeof(xp));
                } else memcpy(xp, x, sizeof(xp));

                double complex xx[6]; memcpy(xx, xp, sizeof(xx));
                for (int it = 0; it < 6; it++) {
                    eval_F6_cd(Fnew, xx, m2, m3);
                    double mf = 0.0; for (int i = 0; i < 6; i++) { double v = cabs(Fnew[i]); if (v > mf) mf = v; }
                    if (!isfinite(mf) || mf < 1e-12) break;
                    jac_6x6_cd(J, xx, m2, m3);
                    for (int i = 0; i < 6; i++) Fnew[i] = -Fnew[i];
                    if (!solve_6x6_cd(dx, J, Fnew)) break;
                    double dmx = 0.0, xmx = 1.0;
                    for (int i = 0; i < 6; i++) { double v = cabs(dx[i]); if (v > dmx) dmx = v; double vx = cabs(xx[i]); if (vx > xmx) xmx = vx; }
                    if (dmx > 1e4 * xmx) break;
                    for (int i = 0; i < 6; i++) xx[i] += dx[i];
                }
                eval_F6_cd(Fnew, xx, m2, m3);
                double mf = 0.0, mn = 1e9;
                for (int i = 0; i < 6; i++) { double v = cabs(Fnew[i]); if (v > mf) mf = v; double vx = cabs(xx[i]); if (vx < mn) mn = vx; }
                if (!isfinite(mf) || mf > 1e-8 || mn < 1e-4 || cabs(xx[2]) > 40.0) {

                    double d0 = cabs(x[0]), d1 = cabs(x[1]);
                    int ch = (d0 > 15.0 && d1 > 15.0) ? 3 : ((d1 < 0.05 && d1 <= d0) ? 1 : ((d0 < 0.05 && d0 < d1) ? 2 : 0));
                    hp_mode[k] = 1; hp_chart[k] = ch;
                    for (int i = 0; i < 6; i++) { acb_init(hp_y[k][i]); acb_set_d_d(xa[i], creal(x[i]), cimag(x[i])); }
                    std_to_chart_acb(hp_y[k], xa, pm2a, pm3a, ch, 256);
                    newton_chart(hp_y[k], m2a, m3a, ch, 0, 10, 256);
                    continue;
                }
                memcpy(cur[k], xx, sizeof(xx));
            }
            p_m2 = m2; p_m3 = m3;
            acb_set(pm2a, m2a); acb_set(pm3a, m3a);
        }
    }

    acb_set_d(m2a, m2_1); acb_set_d(m3a, m3_1);
    int n_uniq = 0;
    for (int k = 0; k < n_base; k++) {
        int ok = 0, used_ch = 0;
        if (hp_mode[k]) {
            int ch = hp_chart[k];
            used_ch = ch;
            ok = newton_chart(hp_y[k], m2a, m3a, ch, 0, 12, 256);
            if (ok) chart_to_std_acb(xa, hp_y[k], m2a, m3a, ch, 256);
            for (int i = 0; i < 6; i++) acb_clear(hp_y[k][i]);
        } else {
            double d0 = cabs(cur[k][0]), d1 = cabs(cur[k][1]);
            int is_r = 1;
            for (int i = 0; i < 6; i++) if (fabs(cimag(cur[k][i])) > 1e-7) { is_r = 0; break; }
            for (int i = 0; i < 6; i++) {
                arb_set_d(acb_realref(xa[i]), creal(cur[k][i]));
                arb_set_d(acb_imagref(xa[i]), is_r ? 0.0 : cimag(cur[k][i]));
            }
            if (d1 < 0.10 && d1 <= d0) {
                used_ch = 1; std_to_chart_acb(ya, xa, m2a, m3a, 1, 128);
                ok = newton_chart(ya, m2a, m3a, 1, is_r, 10, 128);
                if (!ok && is_r) { std_to_chart_acb(ya, xa, m2a, m3a, 1, 128); ok = newton_chart(ya, m2a, m3a, 1, 0, 10, 128); }
                if (ok) chart_to_std_acb(xa, ya, m2a, m3a, 1, 128);
            } else if (d0 < 0.10 && d0 < d1) {
                used_ch = 2; std_to_chart_acb(ya, xa, m2a, m3a, 2, 128);
                ok = newton_chart(ya, m2a, m3a, 2, is_r, 10, 128);
                if (!ok && is_r) { std_to_chart_acb(ya, xa, m2a, m3a, 2, 128); ok = newton_chart(ya, m2a, m3a, 2, 0, 10, 128); }
                if (ok) chart_to_std_acb(xa, ya, m2a, m3a, 2, 128);
            } else {
                used_ch = 0;
                ok = newton_chart(xa, m2a, m3a, 0, is_r, 10, 128);
                if (!ok && is_r) {
                    for (int i = 0; i < 6; i++) acb_set_d_d(xa[i], creal(cur[k][i]), cimag(cur[k][i]));
                    ok = newton_chart(xa, m2a, m3a, 0, 0, 10, 128);
                }
                if (!ok && d0 > 4.0 && d1 > 4.0) {
                    used_ch = 3; std_to_chart_acb(ya, xa, m2a, m3a, 3, 256);
                    ok = newton_chart(ya, m2a, m3a, 3, 0, 12, 256);
                    if (ok) chart_to_std_acb(xa, ya, m2a, m3a, 3, 256);
                }
                if (!ok && d1 > 2.0) {
                    used_ch = 4; std_to_chart_acb(ya, xa, m2a, m3a, 4, 128);
                    ok = newton_chart(ya, m2a, m3a, 4, 0, 12, 128);
                    if (ok) chart_to_std_acb(xa, ya, m2a, m3a, 4, 128);
                }
            }
        }
        if (!ok) continue;
        double complex v[6];
        double mx = 0.0, mn = 1e9;
        int is_r = 1;
        for (int i = 0; i < 6; i++) {
            v[i] = arf_get_d(arb_midref(acb_realref(xa[i])), ARF_RND_NEAR) + I * arf_get_d(arb_midref(acb_imagref(xa[i])), ARF_RND_NEAR);
            if (fabs(cimag(v[i])) > 1e-8) is_r = 0;
            double a = cabs(v[i]); if (a > mx) mx = a; if (a < mn) mn = a;
        }
        if (!isfinite(mx) || mx > 1e12) continue;

        if (mn < 1e-12 || (used_ch == 0 && mn < 1e-10)) continue;
        { double complex w3v = -(1.0 + m2_1 * v[2]) / m3_1; if (cabs(v[2] - w3v) < 1e-6 || cabs(v[2] - 1.0) < 1e-7 || cabs(w3v - 1.0) < 1e-7) continue; }
        if (used_ch == 0 && cabs(v[2]) > 1e7) continue;

        double complex pqv[3] = { v[3]*v[4], v[3]*v[5], v[4]*v[5] };
        int dup = 0;
        for (int u = 0; u < n_uniq; u++) {
            double complex pqu[3] = { out[u][3]*out[u][4], out[u][3]*out[u][5], out[u][4]*out[u][5] };
            double d = cabs(v[0] - out[u][0]) / (1e-12 + cabs(v[0]) + cabs(out[u][0]))
                     + cabs(v[1] - out[u][1]) / (1e-12 + cabs(v[1]) + cabs(out[u][1]))
                     + cabs(v[2] - out[u][2]) / (1e-12 + cabs(v[2]) + cabs(out[u][2]))
                     + cabs(pqv[0] - pqu[0]) / (1e-14 + cabs(pqv[0]) + cabs(pqu[0]))
                     + cabs(pqv[1] - pqu[1]) / (1e-14 + cabs(pqv[1]) + cabs(pqu[1]))
                     + cabs(pqv[2] - pqu[2]) / (1e-14 + cabs(pqv[2]) + cabs(pqu[2]));
            if (d < 1e-7) { dup = 1; break; }
        }
        if (!dup && n_uniq < 512) { memcpy(out[n_uniq], v, sizeof(v)); n_uniq++; }
        if (!is_r) {
            double complex vc[6];
            for (int i = 0; i < 6; i++) vc[i] = conj(v[i]);
            double complex pqvc[3] = { vc[3]*vc[4], vc[3]*vc[5], vc[4]*vc[5] };
            int dupc = 0;
            for (int u = 0; u < n_uniq; u++) {
                double complex pqu[3] = { out[u][3]*out[u][4], out[u][3]*out[u][5], out[u][4]*out[u][5] };
                double d = cabs(vc[0] - out[u][0]) / (1e-12 + cabs(vc[0]) + cabs(out[u][0]))
                         + cabs(vc[1] - out[u][1]) / (1e-12 + cabs(vc[1]) + cabs(out[u][1]))
                         + cabs(vc[2] - out[u][2]) / (1e-12 + cabs(vc[2]) + cabs(out[u][2]))
                         + cabs(pqvc[0] - pqu[0]) / (1e-14 + cabs(pqvc[0]) + cabs(pqu[0]))
                         + cabs(pqvc[1] - pqu[1]) / (1e-14 + cabs(pqvc[1]) + cabs(pqu[1]))
                         + cabs(pqvc[2] - pqu[2]) / (1e-14 + cabs(pqvc[2]) + cabs(pqu[2]));
                if (d < 1e-7) { dupc = 1; break; }
            }
            if (!dupc && n_uniq < 512) { memcpy(out[n_uniq], vc, sizeof(vc)); n_uniq++; }
        }
    }
    for (int i = 0; i < 6; i++) { acb_clear(xa[i]); acb_clear(ya[i]); }
    acb_clear(m2a); acb_clear(m3a); acb_clear(pm2a); acb_clear(pm3a);
    return n_uniq;
}

typedef struct { double lo_r, hi_r, lo_i, hi_i; } box2d_t;
static inline box2d_t acb_to_box(const acb_t z) { box2d_t b = { arb_lb_d(acb_realref(z)), arb_ub_d(acb_realref(z)), arb_lb_d(acb_imagref(z)), arb_ub_d(acb_imagref(z)) }; return b; }
static inline void box_union(box2d_t *dst, box2d_t b, int first) { if (first) { *dst = b; return; } if (b.lo_r < dst->lo_r) dst->lo_r = b.lo_r; if (b.hi_r > dst->hi_r) dst->hi_r = b.hi_r; if (b.lo_i < dst->lo_i) dst->lo_i = b.lo_i; if (b.hi_i > dst->hi_i) dst->hi_i = b.hi_i; }
static inline box2d_t box_conj(box2d_t b) { box2d_t c = { b.lo_r, b.hi_r, -b.hi_i, -b.lo_i }; return c; }
static inline int box_overlap(box2d_t a, box2d_t b) { return (a.lo_r <= b.hi_r && b.lo_r <= a.hi_r && a.lo_i <= b.hi_i && b.lo_i <= a.hi_i); }

enum { CODE_FAIL = 0, CODE_REAL = 1, CODE_M5_NONPOS = 2, CODE_DETM_NZ = 3 };

static int try_cert_sheet_chart(const acb_t y_mid[6], double m2c, double m3c, double hw2, double hw3,
                                int chart, int is_real, slong prec, tm2_scratch_t *sc,
                                box2d_t out_boxes[9], acb_t quad_out[5][6]) {
    tm2_t m2_tm, m3_tm, y0[6], y_lin[6], y_quad[6], U_tm[6], F0[6], F1[6], Fq[6], J0[6][6], Jq[6][6], J_U[6][6], Y_tm[6][6];
    tm2_init(&m2_tm); tm2_init(&m3_tm);
    tm2_zero(&m2_tm); arb_set_d(acb_realref(m2_tm.a[0]), m2c); arb_set_d(acb_realref(m2_tm.a[1]), hw2);
    tm2_zero(&m3_tm); arb_set_d(acb_realref(m3_tm.a[0]), m3c); arb_set_d(acb_realref(m3_tm.a[2]), hw3);
    for (int i = 0; i < 6; i++) {
        tm2_init(&y0[i]); tm2_init(&y_lin[i]); tm2_init(&y_quad[i]); tm2_init(&U_tm[i]);
        tm2_init(&F0[i]); tm2_init(&F1[i]); tm2_init(&Fq[i]);
        acb_t tmp; acb_init(tmp); acb_set_mid(tmp, y_mid[i], is_real); tm2_set_acb(&y0[i], tmp); acb_clear(tmp);
        for (int j = 0; j < 6; j++) { tm2_init(&J0[i][j]); tm2_init(&Jq[i][j]); tm2_init(&J_U[i][j]); tm2_init(&Y_tm[i][j]); }
    }
    for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_zero(quad_out[k][i]);
    int ret = CODE_FAIL;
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
        tm2_zero(&y_lin[i]); acb_set_mid(y_lin[i].a[0], y_mid[i], is_real);
        acb_set(y_lin[i].a[1], acb_mat_entry(vA[0], i, 0)); acb_set(y_lin[i].a[2], acb_mat_entry(vA[1], i, 0));
    }
    if (!eval_FJ_tm2(F1, J0, y_lin, &m2_tm, &m3_tm, chart, prec, sc)) goto cleanup;
    for (int k = 2; k < 5; k++) {
        for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vF, i, 0), F1[i].a[k + 1], is_real);
        acb_mat_mul(vA[k], Yc, vF, prec); acb_mat_neg(vA[k], vA[k]);
        for (int i = 0; i < 6; i++) acb_set_mid(acb_mat_entry(vA[k], i, 0), acb_mat_entry(vA[k], i, 0), is_real);
    }
    for (int i = 0; i < 6; i++) {
        tm2_zero(&y_quad[i]); acb_set_mid(y_quad[i].a[0], y_mid[i], is_real);
        for (int k = 0; k < 5; k++) { acb_set(y_quad[i].a[k + 1], acb_mat_entry(vA[k], i, 0)); acb_set(quad_out[k][i], acb_mat_entry(vA[k], i, 0)); }
    }
    if (!eval_FJ_tm2(Fq, Jq, y_quad, &m2_tm, &m3_tm, chart, prec, sc)) goto cleanup;
    for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) acb_set_mid(acb_mat_entry(Jm[k], i, j), Jq[i][j].a[k + 1], is_real);
    acb_mat_mul(tmpM, Jm[0], Yc, prec); acb_mat_mul(Ym[0], Yc, tmpM, prec); acb_mat_neg(Ym[0], Ym[0]);
    acb_mat_mul(tmpM, Jm[1], Yc, prec); acb_mat_mul(Ym[1], Yc, tmpM, prec); acb_mat_neg(Ym[1], Ym[1]);
    acb_mat_mul(tmpM, Jm[2], Yc, prec); acb_mat_mul(tmpM2, Jm[0], Ym[0], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(Ym[2], Yc, tmpM, prec); acb_mat_neg(Ym[2], Ym[2]);
    acb_mat_mul(tmpM, Jm[3], Yc, prec); acb_mat_mul(tmpM2, Jm[0], Ym[1], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(tmpM2, Jm[1], Ym[0], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(Ym[3], Yc, tmpM, prec); acb_mat_neg(Ym[3], Ym[3]);
    acb_mat_mul(tmpM, Jm[4], Yc, prec); acb_mat_mul(tmpM2, Jm[1], Ym[1], prec); acb_mat_add(tmpM, tmpM, tmpM2, prec); acb_mat_mul(Ym[4], Yc, tmpM, prec); acb_mat_neg(Ym[4], Ym[4]);
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
        tm2_zero(&Y_tm[i][j]); acb_set_mid(Y_tm[i][j].a[0], acb_mat_entry(Yc, i, j), is_real);
        for (int k = 0; k < 5; k++) acb_set_mid(Y_tm[i][j].a[k + 1], acb_mat_entry(Ym[k], i, j), is_real);
    }
    double y_abs[6], r0[6], R[6], next_R[6];
    arb_t ta; arb_init(ta);
    double r_floor = (prec <= 64) ? 1e-13 : 1e-18;
    for (int i = 0; i < 6; i++) {
        acb_abs(ta, y_mid[i], 53); double d = arb_ub_d(ta);
        y_abs[i] = (d > 1e-12) ? d : 1e-12;
    }
    tm2_t s_tm, p_tm; tm2_init(&s_tm); tm2_init(&p_tm);
    int r0_ok = 1;
    for (int i = 0; i < 6; i++) {
        tm2_zero(&s_tm);
        for (int j = 0; j < 6; j++) { tm2_mul_s(&p_tm, &Y_tm[i][j], &Fq[j], prec, sc); tm2_add(&s_tm, &s_tm, &p_tm, prec); }
        r0[i] = tm2_abs_ub(&s_tm, prec);
        if (!isfinite(r0[i])) { r0_ok = 0; break; }
        R[i] = 2.5 * r0[i] + r_floor * y_abs[i];
    }
    if (!r0_ok) { tm2_clear(&s_tm); tm2_clear(&p_tm); arb_clear(ta); goto cleanup; }
    double max_rat = 1e9;

    for (int kpass = 0; kpass < 2; kpass++) {
        for (int i = 0; i < 6; i++) {
            tm2_set(&U_tm[i], &y_quad[i]); arb_set_d(ta, R[i]); arb_add(U_tm[i].e, U_tm[i].e, ta, prec);
        }
        if (!eval_FJ_tm2(Fq, J_U, U_tm, &m2_tm, &m3_tm, chart, prec, sc)) { max_rat = 1e9; break; }
        max_rat = 0.0;
        int all_fin = 1;
        for (int i = 0; i < 6; i++) {
            double mr = 0.0;
            for (int j = 0; j < 6; j++) {
                tm2_set_si(&s_tm, (i == j) ? 1 : 0);
                for (int k = 0; k < 6; k++) {
                    if (!J_NZ[chart][k][j]) continue;
                    tm2_mul_s(&p_tm, &Y_tm[i][k], &J_U[k][j], prec, sc);
                    tm2_sub(&s_tm, &s_tm, &p_tm, prec);
                }
                mr += tm2_abs_ub(&s_tm, prec) * R[j];
            }
            next_R[i] = r0[i] + mr;
            if (!isfinite(next_R[i])) { all_fin = 0; max_rat = 1e9; break; }
            double rat = next_R[i] / R[i];
            if (rat > max_rat) max_rat = rat;
        }
        if (isfinite(max_rat) && max_rat < 0.99) break;
        if (kpass == 0 && all_fin && max_rat < 1e4) {

            int sane = 1;
            for (int i = 0; i < 6; i++) {
                if (!(next_R[i] < 0.25 * (y_abs[i] + 1.0))) { sane = 0; break; }
            }
            if (!sane) break;
            for (int i = 0; i < 6; i++) R[i] = 2.0 * next_R[i] + r_floor * y_abs[i];
        } else {
            break;
        }
    }
    tm2_clear(&s_tm); tm2_clear(&p_tm); arb_clear(ta);
    if (!isfinite(max_rat) || max_rat >= 0.99) goto cleanup;

    acb_t enc_z, enc_p2, enc_p3, enc_P2, enc_P3, enc_rho;
    acb_init(enc_z); acb_init(enc_p2); acb_init(enc_p3); acb_init(enc_P2); acb_init(enc_P3); acb_init(enc_rho);
    box2d_t HUGE_BOX = { -1e30, 1e30, -1e30, 1e30 };
    if (chart < 3 || chart == 5) {
        tm2_enc(enc_p2, &U_tm[0], prec); out_boxes[0] = acb_to_box(enc_p2);
        tm2_enc(enc_p3, &U_tm[1], prec); out_boxes[1] = acb_to_box(enc_p3);
        tm2_enc(enc_z,  &U_tm[2], prec); out_boxes[2] = acb_to_box(enc_z);
        if (!acb_contains_zero(enc_p2)) { acb_inv(enc_P2, enc_p2, prec); out_boxes[6] = acb_to_box(enc_P2); }
        else out_boxes[6] = HUGE_BOX;
        if (!acb_contains_zero(enc_p3)) {
            acb_inv(enc_P3, enc_p3, prec); out_boxes[7] = acb_to_box(enc_P3);
            acb_div(enc_rho, enc_p2, enc_p3, prec); out_boxes[8] = acb_to_box(enc_rho);
        } else { out_boxes[7] = HUGE_BOX; out_boxes[8] = HUGE_BOX; }
    } else if (chart == 4) {

        tm2_enc(enc_p2, &U_tm[0], prec); out_boxes[0] = acb_to_box(enc_p2);
        tm2_enc(enc_P3, &U_tm[1], prec); out_boxes[7] = acb_to_box(enc_P3);
        if (!acb_contains_zero(enc_P3)) { acb_inv(enc_p3, enc_P3, prec); out_boxes[1] = acb_to_box(enc_p3); }
        else out_boxes[1] = HUGE_BOX;
        if (!acb_contains_zero(enc_p2)) { acb_inv(enc_P2, enc_p2, prec); out_boxes[6] = acb_to_box(enc_P2); }
        else out_boxes[6] = HUGE_BOX;
        acb_mul(enc_rho, enc_p2, enc_P3, prec); out_boxes[8] = acb_to_box(enc_rho);
        tm2_t P3_2t, w3t, w2t, im2t; tm2_init(&P3_2t); tm2_init(&w3t); tm2_init(&w2t); tm2_init(&im2t);
        tm2_inv(&im2t, &m2_tm, prec);
        tm2_sq_s(&P3_2t, &U_tm[1], prec, sc); tm2_mul_s(&w3t, &P3_2t, &U_tm[2], prec, sc);
        tm2_mul_s(&w2t, &m3_tm, &w3t, prec, sc); tm2_add_si(&w2t, &w2t, 1, prec);
        tm2_mul_s(&w2t, &w2t, &im2t, prec, sc); tm2_neg(&w2t, &w2t);
        tm2_enc(enc_z, &w2t, prec); out_boxes[2] = acb_to_box(enc_z);
        tm2_clear(&P3_2t); tm2_clear(&w3t); tm2_clear(&w2t); tm2_clear(&im2t);
    } else {

        tm2_enc(enc_P2, &U_tm[0], prec);  out_boxes[6] = acb_to_box(enc_P2);
        tm2_enc(enc_rho, &U_tm[1], prec); out_boxes[8] = acb_to_box(enc_rho);
        acb_mul(enc_P3, enc_P2, enc_rho, prec); out_boxes[7] = acb_to_box(enc_P3);
        tm2_enc(enc_z, &U_tm[2], prec);   out_boxes[2] = acb_to_box(enc_z);
        if (!acb_contains_zero(enc_P2)) { acb_inv(enc_p2, enc_P2, prec); out_boxes[0] = acb_to_box(enc_p2); }
        else out_boxes[0] = HUGE_BOX;
        if (!acb_contains_zero(enc_P3)) { acb_inv(enc_p3, enc_P3, prec); out_boxes[1] = acb_to_box(enc_p3); }
        else out_boxes[1] = HUGE_BOX;
    }
    acb_clear(enc_p2); acb_clear(enc_p3); acb_clear(enc_P2); acb_clear(enc_P3); acb_clear(enc_rho);

    {
        tm2_t q12_h, q13_h, q23_h, qp_h;
        tm2_init(&q12_h); tm2_init(&q13_h); tm2_init(&q23_h); tm2_init(&qp_h);
        int q23_unbounded = 0;
        if (chart == 0 || chart == 4) {
            tm2_set(&q12_h, &U_tm[3]); tm2_set(&q13_h, &U_tm[4]); tm2_set(&q23_h, &U_tm[5]);
        } else if (chart == 1) {
            tm2_set(&q12_h, &U_tm[3]); tm2_mul_s(&q13_h, &U_tm[1], &U_tm[4], prec, sc); tm2_mul_s(&q23_h, &U_tm[1], &U_tm[5], prec, sc);
        } else if (chart == 2) {
            tm2_mul_s(&q12_h, &U_tm[0], &U_tm[3], prec, sc); tm2_set(&q13_h, &U_tm[4]); tm2_mul_s(&q23_h, &U_tm[0], &U_tm[5], prec, sc);
        } else if (chart == 5) {
            tm2_t invS, invR12, invR13; tm2_init(&invS); tm2_init(&invR12); tm2_init(&invR13);
            if (tm2_inv(&invS, &U_tm[5], prec) && tm2_inv(&invR12, &U_tm[3], prec) && tm2_inv(&invR13, &U_tm[4], prec)) {
                tm2_mul_s(&qp_h, &invS, &invR12, prec, sc); tm2_enc(enc_z, &qp_h, prec); out_boxes[4] = acb_to_box(enc_z);
                tm2_mul_s(&qp_h, &qp_h, &invR13, prec, sc); tm2_enc(enc_z, &qp_h, prec); out_boxes[3] = acb_to_box(enc_z);
                tm2_mul_s(&qp_h, &invS, &invR13, prec, sc); tm2_enc(enc_z, &qp_h, prec); out_boxes[5] = acb_to_box(enc_z);
            } else { out_boxes[3] = HUGE_BOX; out_boxes[4] = HUGE_BOX; out_boxes[5] = HUGE_BOX; }
            tm2_clear(&invS); tm2_clear(&invR12); tm2_clear(&invR13);
            q23_unbounded = 2;
        } else {
            tm2_set(&q12_h, &U_tm[3]); tm2_set(&q13_h, &U_tm[4]);
            tm2_t invP2; tm2_init(&invP2);
            if (tm2_inv(&invP2, &U_tm[0], prec)) { tm2_mul_s(&q23_h, &U_tm[5], &invP2, prec, sc); }
            else { q23_unbounded = 1; }
            tm2_clear(&invP2);
        }
        if (q23_unbounded != 2) {
            tm2_mul_s(&qp_h, &q12_h, &q13_h, prec, sc); tm2_enc(enc_z, &qp_h, prec); out_boxes[3] = acb_to_box(enc_z);
            if (q23_unbounded) {
                out_boxes[4] = HUGE_BOX; out_boxes[5] = HUGE_BOX;
            } else {
                tm2_mul_s(&qp_h, &q12_h, &q23_h, prec, sc); tm2_enc(enc_z, &qp_h, prec); out_boxes[4] = acb_to_box(enc_z);
                tm2_mul_s(&qp_h, &q13_h, &q23_h, prec, sc); tm2_enc(enc_z, &qp_h, prec); out_boxes[5] = acb_to_box(enc_z);
            }
        }
        tm2_clear(&q12_h); tm2_clear(&q13_h); tm2_clear(&q23_h); tm2_clear(&qp_h);
    }
    if (is_real) { acb_clear(enc_z); ret = CODE_REAL; goto cleanup; }

    tm2_t q12, q13, q23, w3, im3, m5, m5_sq, q12_3, q13_3, q23_3, omw2, omw3, t1, t2;
    tm2_init(&q12); tm2_init(&q13); tm2_init(&q23); tm2_init(&w3); tm2_init(&im3);
    tm2_init(&m5); tm2_init(&m5_sq); tm2_init(&q12_3); tm2_init(&q13_3); tm2_init(&q23_3); tm2_init(&omw2); tm2_init(&omw3); tm2_init(&t1); tm2_init(&t2);
    tm2_t w2_eff; tm2_init(&w2_eff);
    if (chart == 0 || chart == 3 || chart == 4) { tm2_set(&q12, &U_tm[3]); tm2_set(&q13, &U_tm[4]); tm2_set(&q23, &U_tm[5]); }
    else if (chart == 1) { tm2_set(&q12, &U_tm[3]); tm2_mul_s(&q13, &U_tm[1], &U_tm[4], prec, sc); tm2_mul_s(&q23, &U_tm[1], &U_tm[5], prec, sc); }
    else { tm2_mul_s(&q12, &U_tm[0], &U_tm[3], prec, sc); tm2_set(&q13, &U_tm[4]); tm2_mul_s(&q23, &U_tm[0], &U_tm[5], prec, sc); }
    if (chart == 4) {
        tm2_t im2_l; tm2_init(&im2_l); tm2_inv(&im2_l, &m2_tm, prec);
        tm2_sq_s(&t1, &U_tm[1], prec, sc); tm2_mul_s(&w3, &t1, &U_tm[2], prec, sc);
        tm2_mul_s(&t1, &m3_tm, &w3, prec, sc); tm2_add_si(&t1, &t1, 1, prec);
        tm2_mul_s(&w2_eff, &t1, &im2_l, prec, sc); tm2_neg(&w2_eff, &w2_eff);
        tm2_clear(&im2_l);
    } else {
        tm2_set(&w2_eff, &U_tm[2]);
        tm2_inv(&im3, &m3_tm, prec);
        tm2_mul_s(&t1, &m2_tm, &w2_eff, prec, sc); tm2_add_si(&t1, &t1, 1, prec); tm2_mul_s(&w3, &t1, &im3, prec, sc); tm2_neg(&w3, &w3);
    }
    tm2_si_sub(&omw2, 1, &w2_eff, prec); tm2_si_sub(&omw3, 1, &w3, prec);
    if (chart == 5) {
        tm2_t r12_3, r13_3, S23_3, den5, invDen5;
        tm2_init(&r12_3); tm2_init(&r13_3); tm2_init(&S23_3); tm2_init(&den5); tm2_init(&invDen5);
        tm2_cb_s(&r12_3, &U_tm[3], prec, sc); tm2_cb_s(&r13_3, &U_tm[4], prec, sc); tm2_cb_s(&S23_3, &U_tm[5], prec, sc);
        tm2_mul_s(&t1, &m2_tm, &omw2, prec, sc); tm2_mul_s(&t1, &t1, &r13_3, prec, sc);
        tm2_mul_s(&t2, &m3_tm, &omw3, prec, sc); tm2_mul_s(&t2, &t2, &r12_3, prec, sc);
        tm2_add(&m5, &t1, &t2, prec); tm2_sq_s(&m5_sq, &m5, prec, sc);
        tm2_mul_s(&den5, &r12_3, &r13_3, prec, sc); tm2_sq_s(&den5, &den5, prec, sc); tm2_mul_s(&den5, &den5, &S23_3, prec, sc);
        if (tm2_inv(&invDen5, &den5, prec)) {
            tm2_mul_s(&m5_sq, &m5_sq, &invDen5, prec, sc); tm2_enc(enc_z, &m5_sq, prec);
        } else { acb_zero(enc_z); }
        tm2_clear(&r12_3); tm2_clear(&r13_3); tm2_clear(&S23_3); tm2_clear(&den5); tm2_clear(&invDen5);
    } else {
        tm2_cb_s(&q12_3, &q12, prec, sc); tm2_cb_s(&q13_3, &q13, prec, sc); tm2_cb_s(&q23_3, &q23, prec, sc);
        tm2_mul_s(&t1, &m2_tm, &q12_3, prec, sc); tm2_mul_s(&t1, &t1, &omw2, prec, sc);
        tm2_mul_s(&t2, &m3_tm, &q13_3, prec, sc); tm2_mul_s(&t2, &t2, &omw3, prec, sc);
        tm2_add(&m5, &t1, &t2, prec); tm2_neg(&m5, &m5); tm2_sq_s(&m5_sq, &m5, prec, sc); tm2_enc(enc_z, &m5_sq, prec);
    }
    if (!arb_contains_zero(acb_imagref(enc_z)) || arb_ub_d(acb_realref(enc_z)) <= 0.0) {
        ret = CODE_M5_NONPOS;
    } else if (chart < 3) {
        tm2_t p2_2, p2_3, p2_5, p3_2, p3_3, p3_5, u2, u3, u2_2, u3_2, u23_2, q12_5, q13_5, q23_5;
        tm2_t w23_2, u32_2, m23, A22, A23, A33, Bs22, Bs23, Bs33, L22, L23, L33, detA, ewBs, lew2, lew3, QL, detMs;
        tm2_init(&p2_2); tm2_init(&p2_3); tm2_init(&p2_5); tm2_init(&p3_2); tm2_init(&p3_3); tm2_init(&p3_5);
        tm2_init(&u2); tm2_init(&u3); tm2_init(&u2_2); tm2_init(&u3_2); tm2_init(&u23_2);
        tm2_init(&q12_5); tm2_init(&q13_5); tm2_init(&q23_5); tm2_init(&w23_2); tm2_init(&u32_2); tm2_init(&m23);
        tm2_init(&A22); tm2_init(&A23); tm2_init(&A33); tm2_init(&Bs22); tm2_init(&Bs23); tm2_init(&Bs33);
        tm2_init(&L22); tm2_init(&L23); tm2_init(&L33); tm2_init(&detA); tm2_init(&ewBs); tm2_init(&lew2); tm2_init(&lew3); tm2_init(&QL); tm2_init(&detMs);
        const tm2_t *p2 = &U_tm[0], *p3 = &U_tm[1], *w2 = &U_tm[2];
        tm2_sq_s(&p2_2, p2, prec, sc); tm2_mul_s(&p2_3, &p2_2, p2, prec, sc); tm2_mul_s(&p2_5, &p2_2, &p2_3, prec, sc);
        tm2_sq_s(&p3_2, p3, prec, sc); tm2_mul_s(&p3_3, &p3_2, p3, prec, sc); tm2_mul_s(&p3_5, &p3_2, &p3_3, prec, sc);
        tm2_mul_s(&u2, &p2_2, w2, prec, sc); tm2_mul_s(&u3, &p3_2, &w3, prec, sc);
        tm2_sq_s(&u2_2, &u2, prec, sc); tm2_sq_s(&u3_2, &u3, prec, sc); tm2_mul_s(&u23_2, &u2_2, &u3_2, prec, sc);
        tm2_sq_s(&t1, &q12, prec, sc); tm2_mul_s(&q12_5, &t1, &q12_3, prec, sc);
        tm2_sq_s(&t1, &q13, prec, sc); tm2_mul_s(&q13_5, &t1, &q13_3, prec, sc);
        tm2_sq_s(&t1, &q23, prec, sc); tm2_mul_s(&q23_5, &t1, &q23_3, prec, sc);
        tm2_sub(&t1, w2, &w3, prec); tm2_sq_s(&w23_2, &t1, prec, sc); tm2_sub(&t1, &u3, &u2, prec); tm2_sq_s(&u32_2, &t1, prec, sc);
        tm2_mul_s(&m23, &m2_tm, &m3_tm, prec, sc);
        tm2_mul_s(&A23, &m23, &q23_5, prec, sc); tm2_mul_s(&A23, &A23, &w23_2, prec, sc); tm2_neg(&A23, &A23);
        tm2_sq_s(&t1, &omw2, prec, sc); tm2_mul_s(&A22, &m2_tm, &q12_5, prec, sc); tm2_mul_s(&A22, &A22, &t1, prec, sc); tm2_sub(&A22, &A22, &A23, prec);
        tm2_sq_s(&t1, w2, prec, sc); tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &p2_5, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc); tm2_add(&A22, &A22, &t2, prec);
        tm2_sq_s(&t1, &omw3, prec, sc); tm2_mul_s(&A33, &m3_tm, &q13_5, prec, sc); tm2_mul_s(&A33, &A33, &t1, prec, sc); tm2_sub(&A33, &A33, &A23, prec);
        tm2_sq_s(&t1, &w3, prec, sc); tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &p3_5, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc); tm2_add(&A33, &A33, &t2, prec);
        tm2_mul_s(&Bs23, &m23, &q23_5, prec, sc); tm2_mul_s(&Bs23, &Bs23, &u32_2, prec, sc); tm2_neg(&Bs23, &Bs23);
        tm2_si_sub(&t1, 1, &u2, prec); tm2_sq_s(&t1, &t1, prec, sc); tm2_mul_s(&Bs22, &m2_tm, &q12_5, prec, sc); tm2_mul_s(&Bs22, &Bs22, &u3_2, prec, sc); tm2_mul_s(&Bs22, &Bs22, &t1, prec, sc); tm2_sub(&Bs22, &Bs22, &Bs23, prec);
        tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &p2_5, prec, sc); tm2_mul_s(&t2, &t2, &u3_2, prec, sc); tm2_add(&Bs22, &Bs22, &t2, prec);
        tm2_si_sub(&t1, 1, &u3, prec); tm2_sq_s(&t1, &t1, prec, sc); tm2_mul_s(&Bs33, &m3_tm, &q13_5, prec, sc); tm2_mul_s(&Bs33, &Bs33, &u2_2, prec, sc); tm2_mul_s(&Bs33, &Bs33, &t1, prec, sc); tm2_sub(&Bs33, &Bs33, &Bs23, prec);
        tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &p3_5, prec, sc); tm2_mul_s(&t2, &t2, &u2_2, prec, sc); tm2_add(&Bs33, &Bs33, &t2, prec);
        tm2_mul_s(&L23, &m23, &q23_3, prec, sc); tm2_neg(&L23, &L23);
        tm2_mul_s(&L22, &m2_tm, &q12_3, prec, sc); tm2_sub(&L22, &L22, &L23, prec); tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &p2_3, prec, sc); tm2_add(&L22, &L22, &t2, prec);
        tm2_mul_s(&L33, &m3_tm, &q13_3, prec, sc); tm2_sub(&L33, &L33, &L23, prec); tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &p3_3, prec, sc); tm2_add(&L33, &L33, &t2, prec);
        tm2_mul_s(&detA, &A22, &A33, prec, sc); tm2_sq_s(&t1, &A23, prec, sc); tm2_sub(&detA, &detA, &t1, prec);
        tm2_sq_s(&t1, &m3_tm, prec, sc); tm2_mul_s(&ewBs, &Bs22, &t1, prec, sc); tm2_mul_s(&t2, &Bs23, &m23, prec, sc); tm2_mul_si(&t2, &t2, 2, prec); tm2_sub(&ewBs, &ewBs, &t2, prec);
        tm2_sq_s(&t1, &m2_tm, prec, sc); tm2_mul_s(&t2, &Bs33, &t1, prec, sc); tm2_add(&ewBs, &ewBs, &t2, prec);
        tm2_mul_s(&t1, &L22, &m3_tm, prec, sc); tm2_mul_s(&t2, &L23, &m2_tm, prec, sc); tm2_sub(&lew2, &t1, &t2, prec);
        tm2_mul_s(&t1, &L23, &m3_tm, prec, sc); tm2_mul_s(&t2, &L33, &m2_tm, prec, sc); tm2_sub(&lew3, &t1, &t2, prec);
        tm2_sq_s(&t1, &lew3, prec, sc); tm2_mul_s(&QL, &A22, &t1, prec, sc);
        tm2_mul_s(&t2, &A23, &lew2, prec, sc); tm2_mul_s(&t2, &t2, &lew3, prec, sc); tm2_mul_si(&t2, &t2, 2, prec); tm2_sub(&QL, &QL, &t2, prec);
        tm2_sq_s(&t1, &lew2, prec, sc); tm2_mul_s(&t2, &A33, &t1, prec, sc); tm2_add(&QL, &QL, &t2, prec);
        tm2_mul_s(&t1, &ewBs, &detA, prec, sc); tm2_mul_si(&t1, &t1, 27, prec); tm2_mul_s(&t2, &u23_2, &QL, prec, sc); tm2_mul_si(&t2, &t2, 3, prec);
        tm2_sub(&detMs, &t1, &t2, prec); tm2_enc(enc_z, &detMs, prec);
        if (!arb_contains_zero(acb_realref(enc_z)) || !arb_contains_zero(acb_imagref(enc_z))) {
            ret = CODE_DETM_NZ;
        } else {

            tm2_t S_v, u2m1, u3m1, u32_t, p23w2, p33w3, NA_v, NQ_v, P_red, c_v;
            tm2_init(&S_v); tm2_init(&u2m1); tm2_init(&u3m1); tm2_init(&u32_t);
            tm2_init(&p23w2); tm2_init(&p33w3); tm2_init(&NA_v); tm2_init(&NQ_v); tm2_init(&P_red); tm2_init(&c_v);
            tm2_sub(&t1, w2, &w3, prec); tm2_mul_s(&S_v, &m23, &q23_3, prec, sc); tm2_mul_s(&S_v, &S_v, &t1, prec, sc);
            tm2_add_si(&u2m1, &u2, -1, prec); tm2_add_si(&u3m1, &u3, -1, prec); tm2_sub(&u32_t, &u3, &u2, prec);
            tm2_mul_s(&p23w2, &p2_3, w2, prec, sc); tm2_mul_s(&p33w3, &p3_3, &w3, prec, sc);
            tm2_mul_s(&t1, &m3_tm, &p33w3, prec, sc); tm2_mul_s(&t1, &t1, &u3m1, prec, sc);
            tm2_mul_s(&t2, &m2_tm, &p23w2, prec, sc); tm2_mul_s(&t2, &t2, &u2m1, prec, sc);
            tm2_add(&t1, &t1, &t2, prec); tm2_mul_s(&NA_v, &S_v, &t1, prec, sc);
            tm2_mul_s(&t2, &m5, &m23, prec, sc); tm2_mul_s(&t2, &t2, &p23w2, prec, sc);
            tm2_mul_s(&t2, &t2, &p33w3, prec, sc); tm2_mul_s(&t2, &t2, &u32_t, prec, sc);
            tm2_add(&NA_v, &NA_v, &t2, prec);
            tm2_sq_s(&t1, &lew3, prec, sc); tm2_mul_s(&NQ_v, &m2_tm, &p23w2, prec, sc); tm2_mul_s(&NQ_v, &NQ_v, &u2_2, prec, sc);
            tm2_mul_s(&NQ_v, &NQ_v, &u3m1, prec, sc); tm2_mul_s(&NQ_v, &NQ_v, &u32_t, prec, sc); tm2_mul_s(&NQ_v, &NQ_v, &t1, prec, sc);
            tm2_sq_s(&t1, &lew2, prec, sc); tm2_mul_s(&t2, &m3_tm, &p33w3, prec, sc); tm2_mul_s(&t2, &t2, &u3_2, prec, sc);
            tm2_mul_s(&t2, &t2, &u2m1, prec, sc); tm2_mul_s(&t2, &t2, &u32_t, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc);
            tm2_add(&NQ_v, &NQ_v, &t2, prec);
            tm2_sub(&c_v, &p2_3, &p3_3, prec); tm2_mul_s(&c_v, &c_v, &m23, prec, sc);
            tm2_mul_s(&c_v, &c_v, &u2, prec, sc); tm2_mul_s(&c_v, &c_v, &u3, prec, sc);
            tm2_sq_s(&c_v, &c_v, prec, sc); tm2_mul_s(&c_v, &c_v, &S_v, prec, sc); tm2_mul_s(&c_v, &c_v, &m5, prec, sc);
            tm2_add(&NQ_v, &NQ_v, &c_v, prec);
            tm2_mul_s(&P_red, &ewBs, &NA_v, prec, sc); tm2_mul_si(&P_red, &P_red, 9, prec); tm2_sub(&P_red, &P_red, &NQ_v, prec);
            tm2_enc(enc_z, &P_red, prec);
            if (!arb_contains_zero(acb_realref(enc_z)) || !arb_contains_zero(acb_imagref(enc_z))) ret = CODE_DETM_NZ;
            tm2_clear(&S_v); tm2_clear(&u2m1); tm2_clear(&u3m1); tm2_clear(&u32_t);
            tm2_clear(&p23w2); tm2_clear(&p33w3); tm2_clear(&NA_v); tm2_clear(&NQ_v); tm2_clear(&P_red); tm2_clear(&c_v);
        }
        tm2_clear(&p2_2); tm2_clear(&p2_3); tm2_clear(&p2_5); tm2_clear(&p3_2); tm2_clear(&p3_3); tm2_clear(&p3_5);
        tm2_clear(&u2); tm2_clear(&u3); tm2_clear(&u2_2); tm2_clear(&u3_2); tm2_clear(&u23_2);
        tm2_clear(&q12_5); tm2_clear(&q13_5); tm2_clear(&q23_5); tm2_clear(&w23_2); tm2_clear(&u32_2); tm2_clear(&m23);
        tm2_clear(&A22); tm2_clear(&A23); tm2_clear(&A33); tm2_clear(&Bs22); tm2_clear(&Bs23); tm2_clear(&Bs33);
        tm2_clear(&L22); tm2_clear(&L23); tm2_clear(&L33); tm2_clear(&detA); tm2_clear(&ewBs); tm2_clear(&lew2); tm2_clear(&lew3); tm2_clear(&QL); tm2_clear(&detMs);
    } else if (chart == 3) {

        const tm2_t *P2 = &U_tm[0], *rho = &U_tm[1], *w2 = &U_tm[2];
        tm2_t P2_2, P2_3, P2_5, rho_2, rho_3, rho_4, rho_5, S, U2h, U2h_2, U3h_2, u32h_2, u23_2h;
        tm2_t q12_5, q13_5, Q23_5, w23_2, m23, A22, A23, A33, Bs22, Bs23, Bs33, L22, L23, L33, detA, ewBs, lew2, lew3, QL, detMs, P2rho, P2_3rho_3, P2_5rho_5;
        tm2_init(&P2_2); tm2_init(&P2_3); tm2_init(&P2_5); tm2_init(&rho_2); tm2_init(&rho_3); tm2_init(&rho_4); tm2_init(&rho_5);
        tm2_init(&S); tm2_init(&U2h); tm2_init(&U2h_2); tm2_init(&U3h_2); tm2_init(&u32h_2); tm2_init(&u23_2h);
        tm2_init(&q12_5); tm2_init(&q13_5); tm2_init(&Q23_5); tm2_init(&w23_2); tm2_init(&m23);
        tm2_init(&A22); tm2_init(&A23); tm2_init(&A33); tm2_init(&Bs22); tm2_init(&Bs23); tm2_init(&Bs33);
        tm2_init(&L22); tm2_init(&L23); tm2_init(&L33); tm2_init(&detA); tm2_init(&ewBs); tm2_init(&lew2); tm2_init(&lew3); tm2_init(&QL); tm2_init(&detMs);
        tm2_init(&P2rho); tm2_init(&P2_3rho_3); tm2_init(&P2_5rho_5);
        tm2_sq_s(&P2_2, P2, prec, sc); tm2_mul_s(&P2_3, &P2_2, P2, prec, sc); tm2_mul_s(&P2_5, &P2_2, &P2_3, prec, sc);
        tm2_sq_s(&rho_2, rho, prec, sc); tm2_mul_s(&rho_3, &rho_2, rho, prec, sc); tm2_sq_s(&rho_4, &rho_2, prec, sc); tm2_mul_s(&rho_5, &rho_2, &rho_3, prec, sc);
        tm2_mul_s(&P2rho, P2, rho, prec, sc); tm2_mul_s(&P2_3rho_3, &P2_3, &rho_3, prec, sc); tm2_mul_s(&P2_5rho_5, &P2_5, &rho_5, prec, sc);
        tm2_mul_s(&S, &P2_2, &rho_2, prec, sc);
        tm2_mul_s(&U2h, &rho_2, w2, prec, sc); tm2_sq_s(&U2h_2, &U2h, prec, sc); tm2_sq_s(&U3h_2, &w3, prec, sc);
        tm2_sub(&t1, &w3, &U2h, prec); tm2_sq_s(&u32h_2, &t1, prec, sc);
        tm2_mul_s(&u23_2h, &U2h_2, &U3h_2, prec, sc);
        tm2_sq_s(&t1, &q12, prec, sc); tm2_mul_s(&q12_5, &t1, &q12_3, prec, sc);
        tm2_sq_s(&t1, &q13, prec, sc); tm2_mul_s(&q13_5, &t1, &q13_3, prec, sc);
        tm2_sq_s(&t1, &q23, prec, sc); tm2_mul_s(&Q23_5, &t1, &q23_3, prec, sc);
        tm2_sub(&t1, w2, &w3, prec); tm2_sq_s(&w23_2, &t1, prec, sc);
        tm2_mul_s(&m23, &m2_tm, &m3_tm, prec, sc);
        tm2_mul_s(&A23, &m23, &rho_5, prec, sc); tm2_mul_s(&A23, &A23, &Q23_5, prec, sc); tm2_mul_s(&A23, &A23, &w23_2, prec, sc); tm2_neg(&A23, &A23);
        tm2_sq_s(&t1, &omw2, prec, sc); tm2_mul_s(&A22, &m2_tm, &P2_5rho_5, prec, sc); tm2_mul_s(&A22, &A22, &q12_5, prec, sc); tm2_mul_s(&A22, &A22, &t1, prec, sc); tm2_sub(&A22, &A22, &A23, prec);
        tm2_sq_s(&t1, w2, prec, sc); tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &rho_5, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc); tm2_add(&A22, &A22, &t2, prec);
        tm2_sq_s(&t1, &omw3, prec, sc); tm2_mul_s(&A33, &m3_tm, &P2_5rho_5, prec, sc); tm2_mul_s(&A33, &A33, &q13_5, prec, sc); tm2_mul_s(&A33, &A33, &t1, prec, sc); tm2_sub(&A33, &A33, &A23, prec);
        tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &U3h_2, prec, sc); tm2_add(&A33, &A33, &t2, prec);
        tm2_mul_s(&Bs23, &m23, &rho_5, prec, sc); tm2_mul_s(&Bs23, &Bs23, &Q23_5, prec, sc); tm2_mul_s(&Bs23, &Bs23, &u32h_2, prec, sc); tm2_neg(&Bs23, &Bs23);
        tm2_sub(&t1, &S, &U2h, prec); tm2_sq_s(&t1, &t1, prec, sc); tm2_mul_s(&Bs22, &m2_tm, &P2rho, prec, sc); tm2_mul_s(&Bs22, &Bs22, &q12_5, prec, sc); tm2_mul_s(&Bs22, &Bs22, &U3h_2, prec, sc); tm2_mul_s(&Bs22, &Bs22, &t1, prec, sc); tm2_sub(&Bs22, &Bs22, &Bs23, prec);
        tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &rho_5, prec, sc); tm2_mul_s(&t2, &t2, &U3h_2, prec, sc); tm2_add(&Bs22, &Bs22, &t2, prec);
        tm2_sub(&t1, &S, &w3, prec); tm2_sq_s(&t1, &t1, prec, sc); tm2_mul_s(&Bs33, &m3_tm, &P2rho, prec, sc); tm2_mul_s(&Bs33, &Bs33, &q13_5, prec, sc); tm2_mul_s(&Bs33, &Bs33, &U2h_2, prec, sc); tm2_mul_s(&Bs33, &Bs33, &t1, prec, sc); tm2_sub(&Bs33, &Bs33, &Bs23, prec);
        tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &U2h_2, prec, sc); tm2_add(&Bs33, &Bs33, &t2, prec);
        tm2_mul_s(&L23, &m23, &rho_3, prec, sc); tm2_mul_s(&L23, &L23, &q23_3, prec, sc); tm2_neg(&L23, &L23);
        tm2_mul_s(&L22, &m2_tm, &P2_3rho_3, prec, sc); tm2_mul_s(&L22, &L22, &q12_3, prec, sc); tm2_sub(&L22, &L22, &L23, prec); tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &rho_3, prec, sc); tm2_add(&L22, &L22, &t2, prec);
        tm2_mul_s(&L33, &m3_tm, &P2_3rho_3, prec, sc); tm2_mul_s(&L33, &L33, &q13_3, prec, sc); tm2_sub(&L33, &L33, &L23, prec); tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_add(&L33, &L33, &t2, prec);
        tm2_mul_s(&detA, &A22, &A33, prec, sc); tm2_sq_s(&t1, &A23, prec, sc); tm2_sub(&detA, &detA, &t1, prec);
        tm2_sq_s(&t1, &m3_tm, prec, sc); tm2_mul_s(&ewBs, &Bs22, &t1, prec, sc); tm2_mul_s(&t2, &Bs23, &m23, prec, sc); tm2_mul_si(&t2, &t2, 2, prec); tm2_sub(&ewBs, &ewBs, &t2, prec);
        tm2_sq_s(&t1, &m2_tm, prec, sc); tm2_mul_s(&t2, &Bs33, &t1, prec, sc); tm2_add(&ewBs, &ewBs, &t2, prec);
        tm2_mul_s(&t1, &L22, &m3_tm, prec, sc); tm2_mul_s(&t2, &L23, &m2_tm, prec, sc); tm2_sub(&lew2, &t1, &t2, prec);
        tm2_mul_s(&t1, &L23, &m3_tm, prec, sc); tm2_mul_s(&t2, &L33, &m2_tm, prec, sc); tm2_sub(&lew3, &t1, &t2, prec);
        tm2_sq_s(&t1, &lew3, prec, sc); tm2_mul_s(&QL, &A22, &t1, prec, sc);
        tm2_mul_s(&t2, &A23, &lew2, prec, sc); tm2_mul_s(&t2, &t2, &lew3, prec, sc); tm2_mul_si(&t2, &t2, 2, prec); tm2_sub(&QL, &QL, &t2, prec);
        tm2_sq_s(&t1, &lew2, prec, sc); tm2_mul_s(&t2, &A33, &t1, prec, sc); tm2_add(&QL, &QL, &t2, prec);
        tm2_mul_s(&t1, &ewBs, &detA, prec, sc); tm2_mul_si(&t1, &t1, 27, prec); tm2_mul_s(&t2, &u23_2h, &QL, prec, sc); tm2_mul_si(&t2, &t2, 3, prec);
        tm2_sub(&detMs, &t1, &t2, prec); tm2_enc(enc_z, &detMs, prec);
        if (!arb_contains_zero(acb_realref(enc_z)) || !arb_contains_zero(acb_imagref(enc_z))) {
            ret = CODE_DETM_NZ;
        } else {

            tm2_t P2r2, U2h_t, U3h_t, U3m2, U2mP, U3mP, Sh, Bs23h3, Bs22h3, Bs33h3, ewBsh3, NAh3, L23h3, L22h3, L33h3, lew2h3, lew3h3, NQh3, Pred3, cv3;
            tm2_init(&P2r2); tm2_init(&U2h_t); tm2_init(&U3h_t); tm2_init(&U3m2); tm2_init(&U2mP); tm2_init(&U3mP);
            tm2_init(&Sh); tm2_init(&Bs23h3); tm2_init(&Bs22h3); tm2_init(&Bs33h3); tm2_init(&ewBsh3); tm2_init(&NAh3);
            tm2_init(&L23h3); tm2_init(&L22h3); tm2_init(&L33h3); tm2_init(&lew2h3); tm2_init(&lew3h3); tm2_init(&NQh3); tm2_init(&Pred3); tm2_init(&cv3);
            tm2_mul_s(&P2r2, &P2_2, &rho_2, prec, sc);
            tm2_mul_s(&U2h_t, &rho_2, w2, prec, sc); tm2_set(&U3h_t, &w3);
            tm2_sub(&U3m2, &U3h_t, &U2h_t, prec); tm2_sub(&U2mP, &U2h_t, &P2r2, prec); tm2_sub(&U3mP, &U3h_t, &P2r2, prec);
            tm2_sub(&t1, w2, &w3, prec); tm2_mul_s(&Sh, &m23, &q23_3, prec, sc); tm2_mul_s(&Sh, &Sh, &t1, prec, sc);
            tm2_sq_s(&t1, &U3m2, prec, sc); tm2_mul_s(&Bs23h3, &m23, &Q23_5, prec, sc); tm2_mul_s(&Bs23h3, &Bs23h3, &rho_5, prec, sc);
            tm2_mul_s(&Bs23h3, &Bs23h3, &t1, prec, sc); tm2_neg(&Bs23h3, &Bs23h3);
            tm2_sq_s(&t1, &U2mP, prec, sc); tm2_mul_s(&Bs22h3, &m2_tm, &q12_5, prec, sc); tm2_mul_s(&Bs22h3, &Bs22h3, &P2rho, prec, sc);
            tm2_mul_s(&Bs22h3, &Bs22h3, &U3h_2, prec, sc); tm2_mul_s(&Bs22h3, &Bs22h3, &t1, prec, sc); tm2_sub(&Bs22h3, &Bs22h3, &Bs23h3, prec);
            tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &rho_5, prec, sc); tm2_mul_s(&t2, &t2, &U3h_2, prec, sc); tm2_add(&Bs22h3, &Bs22h3, &t2, prec);
            tm2_sq_s(&t1, &U3mP, prec, sc); tm2_mul_s(&Bs33h3, &m3_tm, &q13_5, prec, sc); tm2_mul_s(&Bs33h3, &Bs33h3, &P2rho, prec, sc);
            tm2_mul_s(&Bs33h3, &Bs33h3, &U2h_2, prec, sc); tm2_mul_s(&Bs33h3, &Bs33h3, &t1, prec, sc); tm2_sub(&Bs33h3, &Bs33h3, &Bs23h3, prec);
            tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &U2h_2, prec, sc); tm2_add(&Bs33h3, &Bs33h3, &t2, prec);
            tm2_sq_s(&t1, &m3_tm, prec, sc); tm2_mul_s(&ewBsh3, &Bs22h3, &t1, prec, sc);
            tm2_mul_s(&t2, &Bs23h3, &m23, prec, sc); tm2_mul_si(&t2, &t2, 2, prec); tm2_sub(&ewBsh3, &ewBsh3, &t2, prec);
            tm2_sq_s(&t1, &m2_tm, prec, sc); tm2_mul_s(&t2, &Bs33h3, &t1, prec, sc); tm2_add(&ewBsh3, &ewBsh3, &t2, prec);
            tm2_mul_s(&t1, &m3_tm, &w3, prec, sc); tm2_mul_s(&t1, &t1, &U3mP, prec, sc);
            tm2_mul_s(&t2, &m2_tm, &rho_3, prec, sc); tm2_mul_s(&t2, &t2, w2, prec, sc); tm2_mul_s(&t2, &t2, &U2mP, prec, sc);
            tm2_add(&t1, &t1, &t2, prec); tm2_mul_s(&NAh3, &Sh, &t1, prec, sc);
            tm2_mul_s(&t2, &m5, &m23, prec, sc); tm2_mul_s(&t2, &t2, w2, prec, sc); tm2_mul_s(&t2, &t2, &w3, prec, sc); tm2_mul_s(&t2, &t2, &U3m2, prec, sc);
            tm2_add(&NAh3, &NAh3, &t2, prec);
            tm2_mul_s(&L23h3, &m23, &q23_3, prec, sc); tm2_neg(&L23h3, &L23h3);
            tm2_mul_s(&L22h3, &P2_3, &m2_tm, prec, sc); tm2_mul_s(&L22h3, &L22h3, &q12_3, prec, sc); tm2_sub(&L22h3, &L22h3, &L23h3, prec);
            tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_add(&L22h3, &L22h3, &t2, prec);
            tm2_mul_s(&L33h3, &P2_3rho_3, &m3_tm, prec, sc); tm2_mul_s(&L33h3, &L33h3, &q13_3, prec, sc);
            tm2_mul_s(&t2, &rho_3, &L23h3, prec, sc); tm2_sub(&L33h3, &L33h3, &t2, prec);
            tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_add(&L33h3, &L33h3, &t2, prec);
            tm2_mul_s(&t1, &m3_tm, &L22h3, prec, sc); tm2_mul_s(&t2, &m2_tm, &L23h3, prec, sc); tm2_sub(&lew2h3, &t1, &t2, prec);
            tm2_mul_s(&t1, &m3_tm, &rho_3, prec, sc); tm2_mul_s(&t1, &t1, &L23h3, prec, sc); tm2_mul_s(&t2, &m2_tm, &L33h3, prec, sc); tm2_sub(&lew3h3, &t1, &t2, prec);
            tm2_sq_s(&t1, &lew3h3, prec, sc); tm2_mul_s(&NQh3, &m2_tm, w2, prec, sc); tm2_mul_s(&NQh3, &NQh3, &U2h_2, prec, sc);
            tm2_mul_s(&NQh3, &NQh3, &U3mP, prec, sc); tm2_mul_s(&NQh3, &NQh3, &U3m2, prec, sc); tm2_mul_s(&NQh3, &NQh3, &t1, prec, sc);
            tm2_sq_s(&t1, &lew2h3, prec, sc); tm2_mul_s(&t2, &m3_tm, &rho_3, prec, sc); tm2_mul_s(&t2, &t2, &w3, prec, sc);
            tm2_mul_s(&t2, &t2, &U3h_2, prec, sc); tm2_mul_s(&t2, &t2, &U2mP, prec, sc); tm2_mul_s(&t2, &t2, &U3m2, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc);
            tm2_add(&NQh3, &NQh3, &t2, prec);
            tm2_add_si(&cv3, &rho_3, -1, prec); tm2_mul_s(&cv3, &cv3, &m23, prec, sc); tm2_mul_s(&cv3, &cv3, &U2h_t, prec, sc); tm2_mul_s(&cv3, &cv3, &U3h_t, prec, sc);
            tm2_sq_s(&cv3, &cv3, prec, sc); tm2_mul_s(&cv3, &cv3, &Sh, prec, sc); tm2_mul_s(&cv3, &cv3, &m5, prec, sc);
            tm2_add(&NQh3, &NQh3, &cv3, prec);
            tm2_mul_s(&Pred3, &ewBsh3, &NAh3, prec, sc); tm2_mul_si(&Pred3, &Pred3, 9, prec); tm2_sub(&Pred3, &Pred3, &NQh3, prec);
            tm2_enc(enc_z, &Pred3, prec);
            if (!arb_contains_zero(acb_realref(enc_z)) || !arb_contains_zero(acb_imagref(enc_z))) ret = CODE_DETM_NZ;
            tm2_clear(&P2r2); tm2_clear(&U2h_t); tm2_clear(&U3h_t); tm2_clear(&U3m2); tm2_clear(&U2mP); tm2_clear(&U3mP);
            tm2_clear(&Sh); tm2_clear(&Bs23h3); tm2_clear(&Bs22h3); tm2_clear(&Bs33h3); tm2_clear(&ewBsh3); tm2_clear(&NAh3);
            tm2_clear(&L23h3); tm2_clear(&L22h3); tm2_clear(&L33h3); tm2_clear(&lew2h3); tm2_clear(&lew3h3); tm2_clear(&NQh3); tm2_clear(&Pred3); tm2_clear(&cv3);
        }
        tm2_clear(&P2_2); tm2_clear(&P2_3); tm2_clear(&P2_5); tm2_clear(&rho_2); tm2_clear(&rho_3); tm2_clear(&rho_4); tm2_clear(&rho_5);
        tm2_clear(&S); tm2_clear(&U2h); tm2_clear(&U2h_2); tm2_clear(&U3h_2); tm2_clear(&u32h_2); tm2_clear(&u23_2h);
        tm2_clear(&q12_5); tm2_clear(&q13_5); tm2_clear(&Q23_5); tm2_clear(&w23_2); tm2_clear(&m23);
        tm2_clear(&A22); tm2_clear(&A23); tm2_clear(&A33); tm2_clear(&Bs22); tm2_clear(&Bs23); tm2_clear(&Bs33);
        tm2_clear(&L22); tm2_clear(&L23); tm2_clear(&L33); tm2_clear(&detA); tm2_clear(&ewBs); tm2_clear(&lew2); tm2_clear(&lew3); tm2_clear(&QL); tm2_clear(&detMs);
        tm2_clear(&P2rho); tm2_clear(&P2_3rho_3); tm2_clear(&P2_5rho_5);
    } else {

        const tm2_t *p2 = &U_tm[0], *P3 = &U_tm[1], *u3 = &U_tm[2];
        tm2_t p2_2, p2_3, p2_5, P3_2, P3_3, P3_5, u2, u2_2, u3_2, u23_2;
        tm2_t q12_5, q13_5, q23_5, w23_2, u32_2, m23, A22, A23, A33h, detAh, Bs22, Bs23, Bs33h, ewBsh, L22, L23, L33h, lew2, lew3h, QLh, detMsh;
        tm2_init(&p2_2); tm2_init(&p2_3); tm2_init(&p2_5); tm2_init(&P3_2); tm2_init(&P3_3); tm2_init(&P3_5);
        tm2_init(&u2); tm2_init(&u2_2); tm2_init(&u3_2); tm2_init(&u23_2);
        tm2_init(&q12_5); tm2_init(&q13_5); tm2_init(&q23_5); tm2_init(&w23_2); tm2_init(&u32_2); tm2_init(&m23);
        tm2_init(&A22); tm2_init(&A23); tm2_init(&A33h); tm2_init(&detAh);
        tm2_init(&Bs22); tm2_init(&Bs23); tm2_init(&Bs33h); tm2_init(&ewBsh);
        tm2_init(&L22); tm2_init(&L23); tm2_init(&L33h); tm2_init(&lew2); tm2_init(&lew3h); tm2_init(&QLh); tm2_init(&detMsh);

        tm2_sq_s(&p2_2, p2, prec, sc); tm2_mul_s(&p2_3, &p2_2, p2, prec, sc); tm2_mul_s(&p2_5, &p2_2, &p2_3, prec, sc);
        tm2_sq_s(&P3_2, P3, prec, sc); tm2_mul_s(&P3_3, &P3_2, P3, prec, sc); tm2_mul_s(&P3_5, &P3_2, &P3_3, prec, sc);
        tm2_mul_s(&u2, &p2_2, &w2_eff, prec, sc); tm2_sq_s(&u2_2, &u2, prec, sc); tm2_sq_s(&u3_2, u3, prec, sc); tm2_mul_s(&u23_2, &u2_2, &u3_2, prec, sc);
        tm2_sq_s(&t1, &q12, prec, sc); tm2_mul_s(&q12_5, &t1, &q12_3, prec, sc);
        tm2_sq_s(&t1, &q13, prec, sc); tm2_mul_s(&q13_5, &t1, &q13_3, prec, sc);
        tm2_sq_s(&t1, &q23, prec, sc); tm2_mul_s(&q23_5, &t1, &q23_3, prec, sc);
        tm2_sub(&t1, &w2_eff, &w3, prec); tm2_sq_s(&w23_2, &t1, prec, sc);
        tm2_sub(&t1, u3, &u2, prec); tm2_sq_s(&u32_2, &t1, prec, sc);
        tm2_mul_s(&m23, &m2_tm, &m3_tm, prec, sc);

        tm2_mul_s(&A23, &m23, &q23_5, prec, sc); tm2_mul_s(&A23, &A23, &w23_2, prec, sc); tm2_neg(&A23, &A23);
        tm2_sq_s(&t1, &omw2, prec, sc); tm2_mul_s(&A22, &m2_tm, &q12_5, prec, sc); tm2_mul_s(&A22, &A22, &t1, prec, sc); tm2_sub(&A22, &A22, &A23, prec);
        tm2_sq_s(&t1, &w2_eff, prec, sc); tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &p2_5, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc); tm2_add(&A22, &A22, &t2, prec);
        tm2_sq_s(&t1, &omw3, prec, sc); tm2_mul_s(&t2, &m3_tm, &q13_5, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc); tm2_sub(&t2, &t2, &A23, prec);
        tm2_mul_s(&A33h, P3, &t2, prec, sc); tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &u3_2, prec, sc); tm2_add(&A33h, &A33h, &t2, prec);
        tm2_mul_s(&detAh, &A22, &A33h, prec, sc); tm2_sq_s(&t1, &A23, prec, sc); tm2_mul_s(&t1, P3, &t1, prec, sc); tm2_sub(&detAh, &detAh, &t1, prec);

        tm2_mul_s(&Bs23, &m23, &q23_5, prec, sc); tm2_mul_s(&Bs23, &Bs23, &u32_2, prec, sc); tm2_neg(&Bs23, &Bs23);
        tm2_si_sub(&t1, 1, &u2, prec); tm2_sq_s(&t1, &t1, prec, sc); tm2_mul_s(&Bs22, &m2_tm, &q12_5, prec, sc); tm2_mul_s(&Bs22, &Bs22, &u3_2, prec, sc); tm2_mul_s(&Bs22, &Bs22, &t1, prec, sc); tm2_sub(&Bs22, &Bs22, &Bs23, prec);
        tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &p2_5, prec, sc); tm2_mul_s(&t2, &t2, &u3_2, prec, sc); tm2_add(&Bs22, &Bs22, &t2, prec);
        tm2_si_sub(&t1, 1, u3, prec); tm2_sq_s(&t1, &t1, prec, sc); tm2_mul_s(&t2, &m3_tm, &q13_5, prec, sc); tm2_mul_s(&t2, &t2, &u2_2, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc); tm2_sub(&t2, &t2, &Bs23, prec);
        tm2_mul_s(&Bs33h, &P3_5, &t2, prec, sc); tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &u2_2, prec, sc); tm2_add(&Bs33h, &Bs33h, &t2, prec);
        tm2_sq_s(&t1, &m3_tm, prec, sc); tm2_mul_s(&ewBsh, &Bs22, &t1, prec, sc); tm2_mul_s(&t2, &Bs23, &m23, prec, sc); tm2_mul_si(&t2, &t2, 2, prec); tm2_sub(&ewBsh, &ewBsh, &t2, prec);
        tm2_mul_s(&ewBsh, &P3_5, &ewBsh, prec, sc); tm2_sq_s(&t1, &m2_tm, prec, sc); tm2_mul_s(&t2, &Bs33h, &t1, prec, sc); tm2_add(&ewBsh, &ewBsh, &t2, prec);

        tm2_mul_s(&L23, &m23, &q23_3, prec, sc); tm2_neg(&L23, &L23);
        tm2_mul_s(&L22, &m2_tm, &q12_3, prec, sc); tm2_sub(&L22, &L22, &L23, prec); tm2_mul_s(&t2, &m2_tm, &m5, prec, sc); tm2_mul_s(&t2, &t2, &p2_3, prec, sc); tm2_add(&L22, &L22, &t2, prec);
        tm2_mul_s(&t1, &m3_tm, &q13_3, prec, sc); tm2_sub(&t1, &t1, &L23, prec); tm2_mul_s(&L33h, &P3_3, &t1, prec, sc); tm2_mul_s(&t2, &m3_tm, &m5, prec, sc); tm2_add(&L33h, &L33h, &t2, prec);
        tm2_mul_s(&t1, &L22, &m3_tm, prec, sc); tm2_mul_s(&t2, &L23, &m2_tm, prec, sc); tm2_sub(&lew2, &t1, &t2, prec);
        tm2_mul_s(&t1, &P3_3, &L23, prec, sc); tm2_mul_s(&t1, &t1, &m3_tm, prec, sc); tm2_mul_s(&t2, &L33h, &m2_tm, prec, sc); tm2_sub(&lew3h, &t1, &t2, prec);

        tm2_sq_s(&t1, &lew3h, prec, sc); tm2_mul_s(&QLh, &A22, &t1, prec, sc);
        tm2_mul_s(&t2, &P3_3, &A23, prec, sc); tm2_mul_s(&t2, &t2, &lew2, prec, sc); tm2_mul_s(&t2, &t2, &lew3h, prec, sc); tm2_mul_si(&t2, &t2, 2, prec); tm2_sub(&QLh, &QLh, &t2, prec);
        tm2_sq_s(&t1, &lew2, prec, sc); tm2_mul_s(&t2, &P3_5, &A33h, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc); tm2_add(&QLh, &QLh, &t2, prec);

        tm2_mul_s(&t1, &ewBsh, &detAh, prec, sc); tm2_mul_si(&t1, &t1, 27, prec);
        tm2_mul_s(&t2, &u23_2, &QLh, prec, sc); tm2_mul_si(&t2, &t2, 3, prec);
        tm2_sub(&detMsh, &t1, &t2, prec); tm2_enc(enc_z, &detMsh, prec);
        if (!arb_contains_zero(acb_realref(enc_z)) || !arb_contains_zero(acb_imagref(enc_z))) {
            ret = CODE_DETM_NZ;
        } else {

            tm2_t S4, u2m1, u3m1, u32_t, p23w2, NAh4, NQh4, Pred4, cv4, u3_3;
            tm2_init(&S4); tm2_init(&u2m1); tm2_init(&u3m1); tm2_init(&u32_t); tm2_init(&p23w2);
            tm2_init(&NAh4); tm2_init(&NQh4); tm2_init(&Pred4); tm2_init(&cv4); tm2_init(&u3_3);
            tm2_sub(&t1, &w2_eff, &w3, prec); tm2_mul_s(&S4, &m23, &q23_3, prec, sc); tm2_mul_s(&S4, &S4, &t1, prec, sc);
            tm2_add_si(&u2m1, &u2, -1, prec); tm2_add_si(&u3m1, u3, -1, prec); tm2_sub(&u32_t, u3, &u2, prec);
            tm2_mul_s(&p23w2, &p2_3, &w2_eff, prec, sc);
            tm2_mul_s(&t1, &m3_tm, u3, prec, sc); tm2_mul_s(&t1, &t1, &u3m1, prec, sc);
            tm2_mul_s(&t2, P3, &m2_tm, prec, sc); tm2_mul_s(&t2, &t2, &p23w2, prec, sc); tm2_mul_s(&t2, &t2, &u2m1, prec, sc);
            tm2_add(&t1, &t1, &t2, prec); tm2_mul_s(&NAh4, &S4, &t1, prec, sc);
            tm2_mul_s(&t2, &m5, &m23, prec, sc); tm2_mul_s(&t2, &t2, &p23w2, prec, sc);
            tm2_mul_s(&t2, &t2, u3, prec, sc); tm2_mul_s(&t2, &t2, &u32_t, prec, sc);
            tm2_add(&NAh4, &NAh4, &t2, prec);
            tm2_sq_s(&t1, &lew3h, prec, sc); tm2_mul_s(&NQh4, &m2_tm, &p23w2, prec, sc); tm2_mul_s(&NQh4, &NQh4, &u2_2, prec, sc);
            tm2_mul_s(&NQh4, &NQh4, &u3m1, prec, sc); tm2_mul_s(&NQh4, &NQh4, &u32_t, prec, sc); tm2_mul_s(&NQh4, &NQh4, &t1, prec, sc);
            tm2_mul_s(&u3_3, &u3_2, u3, prec, sc); tm2_sq_s(&t1, &lew2, prec, sc);
            tm2_mul_s(&t2, &P3_5, &m3_tm, prec, sc); tm2_mul_s(&t2, &t2, &u3_3, prec, sc); tm2_mul_s(&t2, &t2, &u2m1, prec, sc);
            tm2_mul_s(&t2, &t2, &u32_t, prec, sc); tm2_mul_s(&t2, &t2, &t1, prec, sc);
            tm2_add(&NQh4, &NQh4, &t2, prec);
            tm2_mul_s(&cv4, &P3_3, &p2_3, prec, sc); tm2_add_si(&cv4, &cv4, -1, prec);
            tm2_mul_s(&cv4, &cv4, &m23, prec, sc); tm2_mul_s(&cv4, &cv4, &u2, prec, sc); tm2_mul_s(&cv4, &cv4, u3, prec, sc);
            tm2_sq_s(&cv4, &cv4, prec, sc); tm2_mul_s(&cv4, &cv4, &S4, prec, sc); tm2_mul_s(&cv4, &cv4, &m5, prec, sc);
            tm2_add(&NQh4, &NQh4, &cv4, prec);
            tm2_mul_s(&Pred4, &ewBsh, &NAh4, prec, sc); tm2_mul_si(&Pred4, &Pred4, 9, prec); tm2_sub(&Pred4, &Pred4, &NQh4, prec);
            tm2_enc(enc_z, &Pred4, prec);
            if (!arb_contains_zero(acb_realref(enc_z)) || !arb_contains_zero(acb_imagref(enc_z))) ret = CODE_DETM_NZ;
            tm2_clear(&S4); tm2_clear(&u2m1); tm2_clear(&u3m1); tm2_clear(&u32_t); tm2_clear(&p23w2);
            tm2_clear(&NAh4); tm2_clear(&NQh4); tm2_clear(&Pred4); tm2_clear(&cv4); tm2_clear(&u3_3);
        }

        tm2_clear(&p2_2); tm2_clear(&p2_3); tm2_clear(&p2_5); tm2_clear(&P3_2); tm2_clear(&P3_3); tm2_clear(&P3_5);
        tm2_clear(&u2); tm2_clear(&u2_2); tm2_clear(&u3_2); tm2_clear(&u23_2);
        tm2_clear(&q12_5); tm2_clear(&q13_5); tm2_clear(&q23_5); tm2_clear(&w23_2); tm2_clear(&u32_2); tm2_clear(&m23);
        tm2_clear(&A22); tm2_clear(&A23); tm2_clear(&A33h); tm2_clear(&detAh);
        tm2_clear(&Bs22); tm2_clear(&Bs23); tm2_clear(&Bs33h); tm2_clear(&ewBsh);
        tm2_clear(&L22); tm2_clear(&L23); tm2_clear(&L33h); tm2_clear(&lew2); tm2_clear(&lew3h); tm2_clear(&QLh); tm2_clear(&detMsh);
    }
    tm2_clear(&w2_eff); tm2_clear(&q12); tm2_clear(&q13); tm2_clear(&q23); tm2_clear(&w3); tm2_clear(&im3);
    tm2_clear(&m5); tm2_clear(&m5_sq); tm2_clear(&q12_3); tm2_clear(&q13_3); tm2_clear(&q23_3); tm2_clear(&omw2); tm2_clear(&omw3); tm2_clear(&t1); tm2_clear(&t2);
    acb_clear(enc_z);
cleanup:
    acb_mat_clear(Jc); acb_mat_clear(Yc); acb_mat_clear(tmpM); acb_mat_clear(tmpM2); acb_mat_clear(vF);
    for (int k = 0; k < 5; k++) { acb_mat_clear(Jm[k]); acb_mat_clear(Ym[k]); acb_mat_clear(vA[k]); }
    for (int i = 0; i < 6; i++) {
        tm2_clear(&y0[i]); tm2_clear(&y_lin[i]); tm2_clear(&y_quad[i]); tm2_clear(&U_tm[i]); tm2_clear(&F0[i]); tm2_clear(&F1[i]); tm2_clear(&Fq[i]);
        for (int j = 0; j < 6; j++) { tm2_clear(&J0[i][j]); tm2_clear(&Jq[i][j]); tm2_clear(&J_U[i][j]); tm2_clear(&Y_tm[i][j]); }
    }
    tm2_clear(&m2_tm); tm2_clear(&m3_tm);
    return ret;
}

typedef struct { acb_t y[6]; double c2, c3, h2, h3; int dep; } stack_item_t;
static int cert_one_sheet_local(const double complex x_std_cd[6], int is_real, int chart, double m2c, double m3c,
                                double hw, int max_dep, tm2_scratch_t *sc, int *n_checks_out, int codes_out[4], box2d_t hulls_out[9]) {
    double mx = 0.0;
    for (int i = 0; i < 6; i++) { double a = cabs(x_std_cd[i]); if (a > mx) mx = a; }
    slong prec = (mx > 50.0) ? 256 : ((mx > 12.0) ? 128 : 64);
    int cap = 512, top = 1;
    stack_item_t *st = (stack_item_t *)malloc(sizeof(stack_item_t) * cap);
    acb_t xs[6];
    for (int i = 0; i < 6; i++) {
        acb_init(xs[i]); acb_init(st[0].y[i]);
        arb_set_d(acb_realref(xs[i]), creal(x_std_cd[i]));
        arb_set_d(acb_imagref(xs[i]), is_real ? 0.0 : cimag(x_std_cd[i]));
        acb_set(st[0].y[i], xs[i]);
    }
    if (chart == 1) { acb_div(st[0].y[4], xs[4], xs[1], 128); acb_div(st[0].y[5], xs[5], xs[1], 128); }
    else if (chart == 2) { acb_div(st[0].y[3], xs[3], xs[0], 128); acb_div(st[0].y[5], xs[5], xs[0], 128); }
    else if (chart == 3) {
        slong cp = (cabs(x_std_cd[2]) > 50.0) ? 256 : 128;
        acb_inv(st[0].y[0], xs[0], cp);
        acb_div(st[0].y[1], xs[0], xs[1], cp);
        acb_div(st[0].y[5], xs[5], xs[0], cp);
        prec = cp;
    } else if (chart == 4) {

        slong cp4 = (mx > 100.0) ? 256 : 128;
        acb_t m2_i, m3_i, t0, t1; acb_init(m2_i); acb_init(m3_i); acb_init(t0); acb_init(t1);
        acb_set_d(m2_i, m2c); acb_set_d(m3_i, m3c);
        acb_inv(st[0].y[1], xs[1], cp4);
        acb_mul(t0, xs[0], xs[0], cp4); acb_mul(t0, t0, xs[0], cp4);
        acb_mul(t0, t0, xs[2], cp4); acb_mul(t0, t0, m2_i, cp4); acb_add_si(t0, t0, 1, cp4);
        acb_mul(t1, t0, st[0].y[1], cp4); acb_div(st[0].y[2], t1, m3_i, cp4); acb_neg(st[0].y[2], st[0].y[2]);
        acb_clear(m2_i); acb_clear(m3_i); acb_clear(t0); acb_clear(t1);
        prec = cp4;
    } else if (chart == 5) {
        acb_div(st[0].y[3], xs[5], xs[3], 128);
        acb_div(st[0].y[4], xs[5], xs[4], 128);
        acb_mul(st[0].y[5], xs[5], xs[5], 128); acb_inv(st[0].y[5], st[0].y[5], 128);
        prec = 128;
    }
    for (int i = 0; i < 6; i++) acb_clear(xs[i]);
    st[0].c2 = m2c; st[0].c3 = m3c; st[0].h2 = hw; st[0].h3 = hw; st[0].dep = 0;

    int ok = 1, first_box = 1, n_checks = 0;
    for (int c = 0; c < 4; c++) codes_out[c] = 0;
    acb_t m2a, m3a, quad[5][6], t1;
    acb_init(m2a); acb_init(m3a); acb_init(t1);
    for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_init(quad[k][i]);

    while (top > 0) {
        top--;
        stack_item_t cur = st[top];
        acb_set_d(m2a, cur.c2); acb_set_d(m3a, cur.c3);
        if (!newton_chart(cur.y, m2a, m3a, chart, is_real, 8, prec)) {
            if (prec < 128) { prec = 128; }
            if (!newton_chart(cur.y, m2a, m3a, chart, is_real, 10, prec)) {
                if (prec < 256) { prec = 256; if (!newton_chart(cur.y, m2a, m3a, chart, is_real, 14, 256)) { ok = 0; for (int i = 0; i < 6; i++) acb_clear(cur.y[i]); break; } }
                else { ok = 0; for (int i = 0; i < 6; i++) acb_clear(cur.y[i]); break; }
            }
        }
        n_checks++;
        box2d_t b3[9];
        int code = try_cert_sheet_chart(cur.y, cur.c2, cur.c3, cur.h2, cur.h3, chart, is_real, prec, sc, b3, quad);
        if (code == CODE_FAIL && prec < 128) {
            prec = 128; newton_chart(cur.y, m2a, m3a, chart, is_real, 4, 128);
            code = try_cert_sheet_chart(cur.y, cur.c2, cur.c3, cur.h2, cur.h3, chart, is_real, 128, sc, b3, quad);
        }
        if (code == CODE_FAIL && cur.dep == 0 && prec < 256 && (chart == 3 || chart == 4)) {
            prec = 256; newton_chart(cur.y, m2a, m3a, chart, is_real, 6, 256);
            code = try_cert_sheet_chart(cur.y, cur.c2, cur.c3, cur.h2, cur.h3, chart, is_real, 256, sc, b3, quad);
        }
        if (code != CODE_FAIL) {
            codes_out[code]++;
            for (int k = 0; k < 9; k++) box_union(&hulls_out[k], b3[k], first_box);
            first_box = 0;
            for (int i = 0; i < 6; i++) acb_clear(cur.y[i]);
        } else if (cur.dep >= max_dep || n_checks >= 5000) {
            ok = 0; for (int i = 0; i < 6; i++) acb_clear(cur.y[i]); break;
        } else {
            if (top + 4 > cap) { cap *= 2; st = (stack_item_t *)realloc(st, sizeof(stack_item_t) * cap); }
            double hh2 = cur.h2 * 0.5, hh3 = cur.h3 * 0.5, ss[2] = { -0.5, 0.5 };
            for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
                double s2 = ss[a], s3 = ss[b];
                stack_item_t *ch = &st[top++];
                ch->c2 = cur.c2 + s2 * cur.h2; ch->c3 = cur.c3 + s3 * cur.h3; ch->h2 = hh2; ch->h3 = hh3; ch->dep = cur.dep + 1;
                acb_t dl[6], dq[6];
                double rel_l = 0.0, rel_q = 0.0;
                arb_t ta_s; arb_init(ta_s);
                for (int i = 0; i < 6; i++) {
                    acb_init(dl[i]); acb_init(dq[i]); acb_zero(dl[i]);
                    acb_set_d(t1, s2); acb_addmul(dl[i], quad[0][i], t1, prec);
                    acb_set_d(t1, s3); acb_addmul(dl[i], quad[1][i], t1, prec);
                    acb_set(dq[i], dl[i]);
                    acb_set_d(t1, s2 * s2); acb_addmul(dq[i], quad[2][i], t1, prec);
                    acb_set_d(t1, s2 * s3); acb_addmul(dq[i], quad[3][i], t1, prec);
                    acb_set_d(t1, s3 * s3); acb_addmul(dq[i], quad[4][i], t1, prec);
                    acb_abs(ta_s, cur.y[i], 53); double dy = 1e-6 + arb_ub_d(ta_s);
                    acb_abs(ta_s, dl[i], 53); double rl = arb_ub_d(ta_s) / dy;
                    acb_abs(ta_s, dq[i], 53); double rq = arb_ub_d(ta_s) / dy;
                    if (!isfinite(rl) || rl > rel_l) rel_l = rl;
                    if (!isfinite(rq) || rq > rel_q) rel_q = rq;
                }
                arb_clear(ta_s);
                for (int i = 0; i < 6; i++) {
                    acb_init(ch->y[i]); acb_set(ch->y[i], cur.y[i]);
                    if (isfinite(rel_q) && rel_q < 0.20) acb_add(ch->y[i], ch->y[i], dq[i], prec);
                    else if (isfinite(rel_l) && rel_l < 0.20) acb_add(ch->y[i], ch->y[i], dl[i], prec);
                    acb_set_mid(ch->y[i], ch->y[i], is_real);
                    acb_clear(dl[i]); acb_clear(dq[i]);
                }
            }
            for (int i = 0; i < 6; i++) acb_clear(cur.y[i]);
        }
    }
    while (top > 0) { top--; for (int i = 0; i < 6; i++) acb_clear(st[top].y[i]); }
    free(st);
    acb_clear(m2a); acb_clear(m3a); acb_clear(t1);
    for (int k = 0; k < 5; k++) for (int i = 0; i < 6; i++) acb_clear(quad[k][i]);
    *n_checks_out = n_checks;
    return ok;
}

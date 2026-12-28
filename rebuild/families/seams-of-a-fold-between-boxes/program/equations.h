/* the six equations and their derivatives by the six unknowns, in chart 0 or 3 */
static void equations(acb_t F[6], acb_mat_t J, const acb_t x[6], const acb_t m2, const acb_t m3, int chart, slong prec) {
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
    } else {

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
    }
    /* without denominators: the equations times m3^2, 1, m3^2, 1, m3, m3^2 */
    static const int DEG[6] = {2, 0, 2, 0, 1, 2}; for (int l = 0; l < 6; l++) if (DEG[l]) { acb_pow_ui(t1, m3, DEG[l], prec); acb_mul(F[l], F[l], t1, prec); for (int j = 0; j < 6; j++) acb_mul(acb_mat_entry(J, l, j), acb_mat_entry(J, l, j), t1, prec); }
    acb_clear(im3); acb_clear(dw3); acb_clear(w3); acb_clear(p2_2); acb_clear(p2_3); acb_clear(p3_2); acb_clear(p3_3);
    acb_clear(u2); acb_clear(u3); acb_clear(v2); acb_clear(v3); acb_clear(omw2); acb_clear(omw3); acb_clear(w23); acb_clear(u32);
    acb_clear(c3_2); acb_clear(c3_3); acb_clear(c4_2); acb_clear(c4_3); acb_clear(c5_2); acb_clear(c5_3); acb_clear(w2_2); acb_clear(w3_2);
    acb_clear(du2_dp2); acb_clear(du3_dp3); acb_clear(du3_dw2); acb_clear(dv2_dp2); acb_clear(dv2_dw2); acb_clear(dv3_dp3); acb_clear(dv3_dw2);
    acb_clear(t1); acb_clear(t2); acb_clear(t3); acb_clear(t4); acb_clear(one);
}

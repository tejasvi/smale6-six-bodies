/* Taylor models of degree 2 in two variables u, v in [-1, 1]: a[0] + a[1] u + a[2] v + a[3] u^2 + a[4] u v + a[5] v^2 with complex coefficients, and an error bound e */
#pragma once
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <gmp.h>
#include <flint/flint.h>
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/acb_mat.h>
typedef struct { acb_t a[6]; arb_t e; } tm2_t;
extern _Thread_local int tm2_level;
static inline void tm2_init(tm2_t *x) { for (int i = 0; i < 6; i++) acb_init(x->a[i]); arb_init(x->e); }
static inline void tm2_clear(tm2_t *x) { for (int i = 0; i < 6; i++) acb_clear(x->a[i]); arb_clear(x->e); }
static inline void tm2_zero(tm2_t *x) { for (int i = 0; i < 6; i++) acb_zero(x->a[i]); arb_zero(x->e); }
static inline void tm2_set(tm2_t *r, const tm2_t *x) { if (tm2_level == 2) { acb_set(r->a[0], x->a[0]); return; } if (r == x) return; for (int i = 0; i < 6; i++) acb_set(r->a[i], x->a[i]); arb_set(r->e, x->e); }
static inline void tm2_set_acb(tm2_t *r, const acb_t c) { acb_set(r->a[0], c); for (int i = 1; i < 6; i++) acb_zero(r->a[i]); arb_zero(r->e); }
static inline void tm2_set_si(tm2_t *r, slong c) { acb_set_si(r->a[0], c); for (int i = 1; i < 6; i++) acb_zero(r->a[i]); arb_zero(r->e); }
static inline double arb_ub_d(const arb_t x) { arf_t u; arf_init(u); arb_get_ubound_arf(u, x, 53); double d = arf_get_d(u, ARF_RND_UP); arf_clear(u); return d; }
static inline double arb_lb_d(const arb_t x) { arf_t l; arf_init(l); arb_get_lbound_arf(l, x, 53); double d = arf_get_d(l, ARF_RND_DOWN); arf_clear(l); return d; }
static inline void tm2_rad1(arb_t r, const tm2_t *x, slong prec) { arb_t t; arb_init(t); acb_abs(r, x->a[1], prec); acb_abs(t, x->a[2], prec); arb_add(r, r, t, prec); arb_clear(t); }
static inline void tm2_rad2(arb_t r, const tm2_t *x, slong prec) { arb_t t; arb_init(t); acb_abs(r, x->a[3], prec); acb_abs(t, x->a[4], prec); arb_add(r, r, t, prec); acb_abs(t, x->a[5], prec); arb_add(r, r, t, prec); arb_clear(t); }
static inline void tm2_rad(arb_t r, const tm2_t *x, slong prec) { arb_t t; arb_init(t); tm2_rad1(r, x, prec); tm2_rad2(t, x, prec); arb_add(r, r, t, prec); arb_add(r, r, x->e, prec); arb_clear(t); }
static double tm2_abs_ub(const tm2_t *x, slong prec) { arb_t a0, r; arb_init(a0); arb_init(r); acb_abs(a0, x->a[0], prec); tm2_rad(r, x, prec); arb_add(a0, a0, r, prec); double d = arb_ub_d(a0); arb_clear(a0); arb_clear(r); return d; }
static void tm2_enc(acb_t out, const tm2_t *x, slong prec) {
    arb_t r, ball; arb_init(r); arb_init(ball); tm2_rad(r, x, prec);
    arf_t ub; arf_init(ub); arb_get_ubound_arf(ub, r, 53);
    arb_zero(ball); mag_t m; mag_init(m); arf_get_mag(m, ub); arb_add_error_mag(ball, m);
    acb_set(out, x->a[0]);
    arb_add(acb_realref(out), acb_realref(out), ball, prec);
    arb_add(acb_imagref(out), acb_imagref(out), ball, prec);
    mag_clear(m); arf_clear(ub); arb_clear(r); arb_clear(ball);
}
static inline void tm2_add(tm2_t *r, const tm2_t *x, const tm2_t *y, slong prec) { if (tm2_level == 2) { acb_add(r->a[0], x->a[0], y->a[0], prec); return; } for (int i = 0; i < 6; i++) acb_add(r->a[i], x->a[i], y->a[i], prec); arb_add(r->e, x->e, y->e, prec); }
static inline void tm2_sub(tm2_t *r, const tm2_t *x, const tm2_t *y, slong prec) { if (tm2_level == 2) { acb_sub(r->a[0], x->a[0], y->a[0], prec); return; } for (int i = 0; i < 6; i++) acb_sub(r->a[i], x->a[i], y->a[i], prec); arb_add(r->e, x->e, y->e, prec); }
static inline void tm2_neg(tm2_t *r, const tm2_t *x) { if (tm2_level == 2) { acb_neg(r->a[0], x->a[0]); return; } for (int i = 0; i < 6; i++) acb_neg(r->a[i], x->a[i]); arb_set(r->e, x->e); }
static inline void tm2_add_si(tm2_t *r, const tm2_t *x, slong c, slong prec) { tm2_set(r, x); acb_add_si(r->a[0], r->a[0], c, prec); }
static inline void tm2_si_sub(tm2_t *r, slong c, const tm2_t *x, slong prec) { tm2_neg(r, x); acb_add_si(r->a[0], r->a[0], c, prec); }
static inline void tm2_mul_si(tm2_t *r, const tm2_t *x, slong c, slong prec) { if (tm2_level == 2) { acb_mul_si(r->a[0], x->a[0], c, prec); return; } for (int i = 0; i < 6; i++) acb_mul_si(r->a[i], x->a[i], c, prec); arb_mul_ui(r->e, x->e, (ulong)(c >= 0 ? c : -c), prec); }

typedef struct { tm2_t r; arb_t r1a, r2a, r1b, r2b, a0, b0, t1, t2; } tm2_scratch_t;
static void tm2_scratch_init(tm2_scratch_t *s) { tm2_init(&s->r); arb_init(s->r1a); arb_init(s->r2a); arb_init(s->r1b); arb_init(s->r2b); arb_init(s->a0); arb_init(s->b0); arb_init(s->t1); arb_init(s->t2); }
static void tm2_scratch_clear(tm2_scratch_t *s) { tm2_clear(&s->r); arb_clear(s->r1a); arb_clear(s->r2a); arb_clear(s->r1b); arb_clear(s->r2b); arb_clear(s->a0); arb_clear(s->b0); arb_clear(s->t1); arb_clear(s->t2); }

/* tm2_level: 0 = coefficients and error bound, 1 = coefficients only, 2 = only the constant coefficient; lower levels do the same operations and leave out what nobody reads */
#define tm2_no_error (tm2_level == 1)
/* the evaluators of the charts: every line is marked A (needed by the equations F only), B (by the Jacobian J only) or C (by both).
   what: 0 = F and J, 1 = F alone, 2 = F and the constant part of J, 3 = F and the coefficients of J, 4 = J alone */
#define EVAL_BEGIN int f = what != 4, j = what != 1, lf = tm2_level, lj = what == 2 ? 2 : what == 3 ? 1 : lf;
#define A(x) if (f) { x; }
#define B(x) if (j) { tm2_level = lj; x; tm2_level = lf; }
#define C(x) { x; }
#define EVAL_END return 1;

static void tm2_mul_s(tm2_t *out, const tm2_t *x, const tm2_t *y, slong prec, tm2_scratch_t *sc) {
    tm2_t *r = &sc->r; if (tm2_level == 2) { acb_mul(r->a[0], x->a[0], y->a[0], prec); acb_set(out->a[0], r->a[0]); return; }
    acb_mul(r->a[0], x->a[0], y->a[0], prec);
    acb_mul(r->a[1], x->a[0], y->a[1], prec); acb_addmul(r->a[1], x->a[1], y->a[0], prec);
    acb_mul(r->a[2], x->a[0], y->a[2], prec); acb_addmul(r->a[2], x->a[2], y->a[0], prec);
    acb_mul(r->a[3], x->a[0], y->a[3], prec); acb_addmul(r->a[3], x->a[3], y->a[0], prec); acb_addmul(r->a[3], x->a[1], y->a[1], prec);
    acb_mul(r->a[4], x->a[0], y->a[4], prec); acb_addmul(r->a[4], x->a[4], y->a[0], prec); acb_addmul(r->a[4], x->a[1], y->a[2], prec); acb_addmul(r->a[4], x->a[2], y->a[1], prec);
    acb_mul(r->a[5], x->a[0], y->a[5], prec); acb_addmul(r->a[5], x->a[5], y->a[0], prec); acb_addmul(r->a[5], x->a[2], y->a[2], prec);
    if (tm2_no_error) { arb_zero(r->e); tm2_set(out, r); return; }
    acb_abs(sc->r1a, x->a[1], prec); acb_abs(sc->t1, x->a[2], prec); arb_add(sc->r1a, sc->r1a, sc->t1, prec);
    acb_abs(sc->r2a, x->a[3], prec); acb_abs(sc->t1, x->a[4], prec); arb_add(sc->r2a, sc->r2a, sc->t1, prec); acb_abs(sc->t1, x->a[5], prec); arb_add(sc->r2a, sc->r2a, sc->t1, prec);
    acb_abs(sc->r1b, y->a[1], prec); acb_abs(sc->t1, y->a[2], prec); arb_add(sc->r1b, sc->r1b, sc->t1, prec);
    acb_abs(sc->r2b, y->a[3], prec); acb_abs(sc->t1, y->a[4], prec); arb_add(sc->r2b, sc->r2b, sc->t1, prec); acb_abs(sc->t1, y->a[5], prec); arb_add(sc->r2b, sc->r2b, sc->t1, prec);
    acb_abs(sc->a0, x->a[0], prec); acb_abs(sc->b0, y->a[0], prec);
    arb_mul(r->e, sc->a0, y->e, prec); arb_addmul(r->e, sc->b0, x->e, prec);
    arb_add(sc->t1, sc->r2a, x->e, prec); arb_add(sc->t2, sc->r2b, y->e, prec);
    arb_addmul(r->e, sc->r1a, sc->t2, prec); arb_addmul(r->e, sc->t1, sc->r1b, prec); arb_addmul(r->e, sc->t1, sc->t2, prec);
    tm2_set(out, r);
}
static inline void tm2_sq_s(tm2_t *r, const tm2_t *x, slong prec, tm2_scratch_t *sc) { tm2_mul_s(r, x, x, prec, sc); }
static inline void tm2_cb_s(tm2_t *r, const tm2_t *x, slong prec, tm2_scratch_t *sc) { tm2_t t; tm2_init(&t); tm2_mul_s(&t, x, x, prec, sc); tm2_mul_s(r, &t, x, prec, sc); tm2_clear(&t); }

static int tm2_inv(tm2_t *out, const tm2_t *x, slong prec) {
    arb_t r, ac, diff, rho, aic, ue, r1, r2, t1, t2, one;
    arb_init(r); arb_init(ac); arb_init(diff); arb_init(rho); arb_init(aic); arb_init(ue); arb_init(r1); arb_init(r2); arb_init(t1); arb_init(t2); arb_init(one);
    tm2_rad(r, x, prec); acb_abs(ac, x->a[0], prec); arb_sub(diff, ac, r, prec);
    int ok = 0;
    if (arb_lb_d(diff) > 0.0) {
        arb_div(rho, r, ac, prec);
        if (arb_ub_d(rho) < 0.85) {
            ok = 1;
            acb_t c0, c1, c2, c3, c4, c5, ic, u1, u2, u3, u4, u5, tc;
            acb_init(c0); acb_init(c1); acb_init(c2); acb_init(c3); acb_init(c4); acb_init(c5);
            acb_init(ic); acb_init(u1); acb_init(u2); acb_init(u3); acb_init(u4); acb_init(u5); acb_init(tc);
            acb_set(c0, x->a[0]); acb_set(c1, x->a[1]); acb_set(c2, x->a[2]); acb_set(c3, x->a[3]); acb_set(c4, x->a[4]); acb_set(c5, x->a[5]);
            acb_inv(ic, c0, prec);
            acb_mul(u1, c1, ic, prec); acb_mul(u2, c2, ic, prec); acb_mul(u3, c3, ic, prec); acb_mul(u4, c4, ic, prec); acb_mul(u5, c5, ic, prec);
            acb_abs(aic, ic, prec); arb_mul(ue, x->e, aic, prec);
            acb_abs(r1, u1, prec); acb_abs(t1, u2, prec); arb_add(r1, r1, t1, prec);
            acb_abs(r2, u3, prec); acb_abs(t1, u4, prec); arb_add(r2, r2, t1, prec); acb_abs(t1, u5, prec); arb_add(r2, r2, t1, prec);
            arb_add(t1, r2, ue, prec); arb_mul_2exp_si(t2, r1, 1); arb_add(t2, t2, t1, prec); arb_mul(t2, t2, t1, prec); arb_add(t2, t2, ue, prec);
            arb_pow_ui(t1, rho, 3, prec); arb_one(one); arb_sub(diff, one, rho, prec); arb_div(t1, t1, diff, prec); arb_add(t2, t2, t1, prec);
            arb_mul(out->e, aic, t2, prec);
            acb_set(out->a[0], ic);
            acb_mul(out->a[1], ic, u1, prec); acb_neg(out->a[1], out->a[1]);
            acb_mul(out->a[2], ic, u2, prec); acb_neg(out->a[2], out->a[2]);
            acb_mul(tc, u1, u1, prec); acb_sub(tc, tc, u3, prec); acb_mul(out->a[3], ic, tc, prec);
            acb_mul(tc, u1, u2, prec); acb_mul_2exp_si(tc, tc, 1); acb_sub(tc, tc, u4, prec); acb_mul(out->a[4], ic, tc, prec);
            acb_mul(tc, u2, u2, prec); acb_sub(tc, tc, u5, prec); acb_mul(out->a[5], ic, tc, prec);
            acb_clear(c0); acb_clear(c1); acb_clear(c2); acb_clear(c3); acb_clear(c4); acb_clear(c5);
            acb_clear(ic); acb_clear(u1); acb_clear(u2); acb_clear(u3); acb_clear(u4); acb_clear(u5); acb_clear(tc);
        }
    }
    arb_clear(r); arb_clear(ac); arb_clear(diff); arb_clear(rho); arb_clear(aic); arb_clear(ue); arb_clear(r1); arb_clear(r2); arb_clear(t1); arb_clear(t2); arb_clear(one);
    return ok;
}
static inline void acb_set_mid(acb_t dst, const acb_t src, int is_real) {
    arb_set_arf(acb_realref(dst), arb_midref(acb_realref(src)));
    if (is_real) arb_zero(acb_imagref(dst));
    else arb_set_arf(acb_imagref(dst), arb_midref(acb_imagref(src)));
}

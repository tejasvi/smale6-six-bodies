/* The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it. */
/* cells.c: the texts P77Pack.E5C2.*, written from their outer boxes alone

   cells FOLDER < LINES      for every text a line   T <name> <form 0 or 1> <part_tests> <part_weight> <digits of a weight> <number of boxes>
                             and for every box       <chart> <d0N> <d0D> <rB1> <rB4> <rA4>  <8 bounds: x0 x1 y0 y1 vr0 vr1 yp0 yp1>  <mask, upper and lower half>

   All bounds are whole numbers in units of 2^-32. For a box the program does what the search did when the files were made: it tries the tests at this box, from
   the cheap ones to the dear ones; if one of them settles all cases of the mask, the box is done, and the eight or ten numbers that this test wants (inverse square
   roots at the centre of the box) are written down, packed into one number of 48 bits each; if not, the cases that are settled may be taken out of the mask, and the
   box is halved in the direction in which the four distances vary most. The arithmetic is that of the test in Lean's kernel: affine forms with four slopes and an
   error bound, whole numbers, rounded outwards.
   Doubles are used only for the choice of the direction, for a quick look whether an exact test is worth while, and for the stored inverse square roots; the last ones
   are written step by step (root_of, length_of), so that they do not depend on the C library.

   cc -O2 -ffp-contract=off -o cells cells.c -lm          a processor with 64 bits and a compiler that knows __int128 (gcc or clang) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include "wide.h"

/* ---- exact tests in whole numbers of any length: may a box be left out? ------------------------------------------------------------------------------------ */
static inline void big_edivPos(mpz_t out, const mpz_t a, const mpz_t b) {
    if (mpz_sgn(b) > 0) {
        mpz_fdiv_q(out, a, b);
    } else {
        mpz_set_si(out, (mpz_sgn(a) < 0) ? -1 : 0);
    }
}

static inline void big_e5Fmul(mpz_t out, const mpz_t a, const mpz_t b) {
    mpz_mul(out, a, b);
    mpz_fdiv_q_2exp(out, out, 32);
}

static inline void big_e5Cmul(mpz_t out, const mpz_t a, const mpz_t b) {
    mpz_mul(out, a, b);
    mpz_add_ui(out, out, 4294967295UL);
    mpz_fdiv_q_2exp(out, out, 32);
}

static inline void big_e5Cdiv(mpz_t out, const mpz_t a, const mpz_t b) {
    mpz_t t;
    mpz_init(t);
    mpz_add(t, a, b);
    mpz_sub_ui(t, t, 1);
    big_edivPos(out, t, b);
    mpz_clear(t);
}

static inline void big_e5AbsLo(mpz_t out, const mpz_t a, const mpz_t b) {
    if (mpz_sgn(a) >= 0) mpz_set(out, a);
    else if (mpz_sgn(b) <= 0) mpz_neg(out, b);
    else mpz_set_ui(out, 0);
}

static inline void big_e5AbsHi(mpz_t out, const mpz_t a, const mpz_t b) {
    mpz_t aa, ab;
    mpz_inits(aa, ab, NULL);
    mpz_abs(aa, a);
    mpz_abs(ab, b);
    mpz_set(out, (mpz_cmp(aa, ab) < 0) ? ab : aa);
    mpz_clears(aa, ab, NULL);
}

static inline void big_set_pow2(mpz_t out, mp_bitcnt_t k) {
    mpz_set_ui(out, 1);
    mpz_mul_2exp(out, out, k);
}

static void big_fastSqrtFloor(mpz_t out, const mpz_t n) {
    if (mpz_sgn(n) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_t m, b, g, q, t, r, r1, p;
    mpz_inits(m, b, g, q, t, r, r1, p, NULL);
    mpz_set(m, n);
    mpz_set_ui(b, 1);

    const mp_bitcnt_t shifts[7] = {192, 128, 64, 32, 16, 8, 4};
    for (int i = 0; i < 7; i++) {
        big_set_pow2(p, shifts[i]);
        if (mpz_cmp(m, p) >= 0) {
            mpz_tdiv_q_2exp(m, m, shifts[i]);
            mpz_mul_2exp(b, b, shifts[i] / 2);
        }
    }
    if (mpz_cmp_ui(m, 4) >= 0) mpz_mul_2exp(b, b, 1);
    mpz_mul_2exp(g, b, 1);
    for (int i = 0; i < 7; i++) {
        mpz_tdiv_q(q, n, g);
        mpz_add(g, g, q);
        mpz_tdiv_q_2exp(g, g, 1);
    }

    mpz_mul(t, g, g);
    if (mpz_cmp(t, n) <= 0) mpz_set(r, g);
    else mpz_tdiv_q(r, n, g);
    mpz_add_ui(r1, r, 1);
    mpz_mul(t, r1, r1);
    if (mpz_cmp(t, n) <= 0) mpz_set(out, r1);
    else mpz_set(out, r);

    mpz_clears(m, b, g, q, t, r, r1, p, NULL);
}

static void big_fastCbrtFloor(mpz_t out, const mpz_t n) {
    if (mpz_sgn(n) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_t m, b, g, g2, q, t, r, r1, p;
    mpz_inits(m, b, g, g2, q, t, r, r1, p, NULL);
    mpz_set(m, n);
    mpz_set_ui(b, 1);

    const mp_bitcnt_t shifts[6] = {144, 96, 48, 24, 12, 6};
    for (int i = 0; i < 6; i++) {
        big_set_pow2(p, shifts[i]);
        if (mpz_cmp(m, p) >= 0) {
            mpz_tdiv_q_2exp(m, m, shifts[i]);
            mpz_mul_2exp(b, b, shifts[i] / 3);
        }
    }
    if (mpz_cmp_ui(m, 8) >= 0) mpz_mul_2exp(b, b, 1);
    mpz_mul_2exp(g, b, 1);
    for (int i = 0; i < 7; i++) {
        mpz_mul(g2, g, g);
        mpz_tdiv_q(q, n, g2);
        mpz_mul_ui(t, g, 2);
        mpz_add(t, t, q);
        mpz_tdiv_q_ui(g, t, 3);
    }

    mpz_mul(g2, g, g);
    mpz_mul(t, g2, g);
    if (mpz_cmp(t, n) <= 0) mpz_set(r, g);
    else mpz_tdiv_q(r, n, g2);
    mpz_add_ui(r1, r, 1);
    mpz_mul(t, r1, r1);
    mpz_mul(t, t, r1);
    if (mpz_cmp(t, n) <= 0) mpz_set(out, r1);
    else mpz_set(out, r);

    mpz_clears(m, b, g, g2, q, t, r, r1, p, NULL);
}

static void big_e5SqrtFloorN(mpz_t out, const mpz_t n) {
    if (mpz_sgn(n) <= 0) { mpz_set_ui(out, 0); return; }
    big_fastSqrtFloor(out, n);
}

static void big_e5SqrtCeilN(mpz_t out, const mpz_t n) {
    if (mpz_sgn(n) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_t r, r1, t;
    mpz_inits(r, r1, t, NULL);
    big_fastSqrtFloor(r, n);
    mpz_mul(t, r, r);
    if (mpz_cmp(n, t) <= 0) { mpz_set(out, r); }
    else {
        mpz_add_ui(r1, r, 1);
        mpz_mul(t, r1, r1);
        if (mpz_cmp(n, t) <= 0) mpz_set(out, r1);
        else mpz_set(out, n);
    }
    mpz_clears(r, r1, t, NULL);
}

static void big_e5CbrtFloorN(mpz_t out, const mpz_t n) {
    if (mpz_sgn(n) <= 0) { mpz_set_ui(out, 0); return; }
    big_fastCbrtFloor(out, n);
}

static void big_e5CbrtCeilN(mpz_t out, const mpz_t n) {
    if (mpz_sgn(n) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_t r, r1, t;
    mpz_inits(r, r1, t, NULL);
    big_fastCbrtFloor(r, n);
    mpz_mul(t, r, r); mpz_mul(t, t, r);
    if (mpz_cmp(n, t) <= 0) { mpz_set(out, r); }
    else {
        mpz_add_ui(r1, r, 1);
        mpz_mul(t, r1, r1); mpz_mul(t, t, r1);
        if (mpz_cmp(n, t) <= 0) mpz_set(out, r1);
        else mpz_set(out, n);
    }
    mpz_clears(r, r1, t, NULL);
}

typedef struct {
    mpz_t x0, x1, y0, y1, vr0, vr1, yp0, yp1;
} GE5Box;

static inline void gbox_init(GE5Box *B) {
    mpz_inits(B->x0, B->x1, B->y0, B->y1, B->vr0, B->vr1, B->yp0, B->yp1, NULL);
}
static inline void gbox_clear(GE5Box *B) {
    (void)B;
    mpz_clears(B->x0, B->x1, B->y0, B->y1, B->vr0, B->vr1, B->yp0, B->yp1, NULL);
}
typedef struct {
    mpz_t c0, c1, c2, c3, c4, err;
} GDA;

typedef struct {
    GDA re, im;
} GDCA;

typedef struct {
    GDCA a;
    mpz_t wr, wi, w2r, w2i, w3r, w3i, w5r, w5i;
    mpz_t qHi, omqLo, sOmq, RHi, eA;
} GInvSqrtBase;

typedef struct {
    int valid;
    mpz_t p0, p3, p4, e1, q0, q3, q4, e2;
} GL4Slice;

static void big_rectDist2(mpz_t lo2, mpz_t hi2, const mpz_t x0, const mpz_t x1, const mpz_t y0, const mpz_t y1) {
    mpz_t dxl, dyl, dxh, dyh, t1, t2;
    mpz_inits(dxl, dyl, dxh, dyh, t1, t2, NULL);
    big_e5AbsLo(dxl, x0, x1); big_e5AbsLo(dyl, y0, y1);
    big_e5AbsHi(dxh, x0, x1); big_e5AbsHi(dyh, y0, y1);
    mpz_mul(t1, dxl, dxl); mpz_mul(t2, dyl, dyl); mpz_add(lo2, t1, t2);
    mpz_mul(t1, dxh, dxh); mpz_mul(t2, dyh, dyh); mpz_add(hi2, t1, t2);
    mpz_clears(dxl, dyl, dxh, dyh, t1, t2, NULL);
}

static void big_powM32Hi(mpz_t out, const mpz_t dSqLo) {
    if (mpz_sgn(dSqLo) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_t z2Lo, rLo, S4, den, t; mpz_inits(z2Lo, rLo, S4, den, t, NULL);
    big_e5SqrtFloorN(z2Lo, dSqLo);
    mpz_mul_2exp(t, z2Lo, 32); big_e5SqrtFloorN(rLo, t);
    if (mpz_sgn(rLo) <= 0) { mpz_set_ui(out, 0); }
    else {
        big_set_pow2(S4, 128);
        mpz_mul(den, rLo, rLo); mpz_mul(den, den, rLo);
        big_e5Cdiv(out, S4, den);
    }
    mpz_clears(z2Lo, rLo, S4, den, t, NULL);
}
static void big_powM32Lo(mpz_t out, const mpz_t dSqHi) {
    if (mpz_sgn(dSqHi) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_t z2Hi, rHi, S4, den, t; mpz_inits(z2Hi, rHi, S4, den, t, NULL);
    big_e5SqrtCeilN(z2Hi, dSqHi);
    mpz_mul_2exp(t, z2Hi, 32); big_e5SqrtCeilN(rHi, t);
    if (mpz_sgn(rHi) <= 0) { mpz_set_ui(out, 0); }
    else {
        big_set_pow2(S4, 128);
        mpz_mul(den, rHi, rHi); mpz_mul(den, den, rHi);
        big_edivPos(out, S4, den);
    }
    mpz_clears(z2Hi, rHi, S4, den, t, NULL);
}
static void big_powM52Hi(mpz_t out, const mpz_t dSqLo) {
    if (mpz_sgn(dSqLo) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_t z2Lo, rLo, r2, S6, den, t; mpz_inits(z2Lo, rLo, r2, S6, den, t, NULL);
    big_e5SqrtFloorN(z2Lo, dSqLo);
    mpz_mul_2exp(t, z2Lo, 32); big_e5SqrtFloorN(rLo, t);
    if (mpz_sgn(rLo) <= 0) { mpz_set_ui(out, 0); }
    else {
        big_set_pow2(S6, 192);
        mpz_mul(r2, rLo, rLo); mpz_mul(den, r2, r2); mpz_mul(den, den, rLo);
        big_e5Cdiv(out, S6, den);
    }
    mpz_clears(z2Lo, rLo, r2, S6, den, t, NULL);
}
static void big_powM52Lo(mpz_t out, const mpz_t dSqHi) {
    if (mpz_sgn(dSqHi) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_t z2Hi, rHi, r2, S6, den, t; mpz_inits(z2Hi, rHi, r2, S6, den, t, NULL);
    big_e5SqrtCeilN(z2Hi, dSqHi);
    mpz_mul_2exp(t, z2Hi, 32); big_e5SqrtCeilN(rHi, t);
    if (mpz_sgn(rHi) <= 0) { mpz_set_ui(out, 0); }
    else {
        big_set_pow2(S6, 192);
        mpz_mul(r2, rHi, rHi); mpz_mul(den, r2, r2); mpz_mul(den, den, rHi);
        big_edivPos(out, S6, den);
    }
    mpz_clears(z2Hi, rHi, r2, S6, den, t, NULL);
}
static void big_powP32Hi(mpz_t out, const mpz_t dSqHi) {
    mpz_t z2Hi, rHi, S2, num, t; mpz_inits(z2Hi, rHi, S2, num, t, NULL);
    big_e5SqrtCeilN(z2Hi, dSqHi);
    mpz_mul_2exp(t, z2Hi, 32); big_e5SqrtCeilN(rHi, t);
    big_set_pow2(S2, 64);
    mpz_mul(num, rHi, rHi); mpz_mul(num, num, rHi);
    big_e5Cdiv(out, num, S2);
    mpz_clears(z2Hi, rHi, S2, num, t, NULL);
}

static int big_e5CheckPoleL4(const GE5Box *B,
                             const mpz_t r0, const mpz_t r1, const mpz_t x0, const mpz_t x1, const mpz_t rx0,
                             const mpz_t uHi2,
                             const mpz_t a1Lo2, const mpz_t a1Hi2,
                             const mpz_t b1Lo2, const mpz_t b1Hi2,
                             const mpz_t at4Lo2, const mpz_t at4Hi2,
                             const mpz_t bt4Lo2, const mpz_t bt4Hi2) {
    mpz_t S, vr0_3, vr1_3, y0_3, y1_3, y0_5, y1_5, y0_6;
    mpz_inits(S, vr0_3, vr1_3, y0_3, y1_3, y0_5, y1_5, y0_6, NULL);
    big_set_pow2(S, 32);
    big_e5Fmul(vr0_3, r0, B->vr0);
    big_e5Cmul(vr1_3, r1, B->vr1);
    big_e5Fmul(y0_3, x0, B->yp0);
    big_e5Cmul(y1_3, x1, B->yp1);
    big_e5Fmul(y0_5, y0_3, x0);
    big_e5Cmul(y1_5, y1_3, x1);
    big_e5Fmul(y0_6, y0_3, y0_3);
    if (mpz_sgn(vr0_3) <= 0 || mpz_sgn(y0_5) <= 0 || mpz_sgn(y0_6) <= 0 || mpz_sgn(rx0) <= 0) {
        mpz_clears(S, vr0_3, vr1_3, y0_3, y1_3, y0_5, y1_5, y0_6, NULL);
        return 0;
    }

    mpz_t opx0, opx0Sq, m5Max, m5Ovr3, uHi, u32Max, a1Hi, b1Hi, at4Hi, bt4Hi;
    mpz_t c1Hi, c2Hi, c3Hi, c4Hi, wReLo, wImLo;
    mpz_t p3, sG, epsG, sQ, epsQ, qP, lhs, t1, t2, t3, two;
    mpz_inits(opx0, opx0Sq, m5Max, m5Ovr3, uHi, u32Max, a1Hi, b1Hi, at4Hi, bt4Hi,
              c1Hi, c2Hi, c3Hi, c4Hi, wReLo, wImLo,
              p3, sG, epsG, sQ, epsQ, qP, lhs, t1, t2, t3, two, NULL);
    mpz_set_ui(two, 2);

    mpz_add(opx0, S, x0);
    big_e5Fmul(opx0Sq, opx0, opx0);
    mpz_mul_2exp(t1, y1_3, 32); big_e5Cdiv(m5Max, t1, opx0Sq);
    mpz_mul_2exp(t1, m5Max, 32); big_e5Cdiv(m5Ovr3, t1, vr0_3);
    big_e5SqrtCeilN(uHi, uHi2);
    mpz_mul_2exp(t1, uHi, 32); big_e5SqrtCeilN(t2, t1); big_e5Cmul(u32Max, uHi, t2);
    big_e5SqrtCeilN(a1Hi, a1Hi2);
    big_e5SqrtCeilN(b1Hi, b1Hi2);
    big_e5SqrtCeilN(at4Hi, at4Hi2);
    big_e5SqrtCeilN(bt4Hi, bt4Hi2);
    big_powM32Hi(c1Hi, a1Lo2);
    big_powM32Hi(c2Hi, b1Lo2);
    big_powM32Hi(c3Hi, at4Lo2);
    big_powM32Hi(c4Hi, bt4Lo2);
    big_e5Cmul(t1, y1_3, vr1_3); mpz_sub(wReLo, S, t1);
    if (mpz_cmp(B->vr1, B->yp0) < 0) mpz_sub(wImLo, y0_3, vr1_3);
    else if (mpz_cmp(B->yp1, B->vr0) < 0) mpz_sub(wImLo, vr0_3, y1_3);
    else mpz_set_ui(wImLo, 0);

    int ret = 0;

    mpz_mul_ui(t1, a1Hi, 2);
    if (mpz_cmp(t1, S) <= 0 && mpz_sgn(b1Lo2) > 0 && mpz_sgn(at4Lo2) > 0 && mpz_sgn(bt4Lo2) > 0 && mpz_sgn(wReLo) > 0) {
        big_powP32Hi(p3, a1Hi2);
        big_e5Cmul(t1, y1_5, c2Hi); mpz_add(t1, t1, m5Max); mpz_add(t1, t1, c3Hi);
        big_e5Cmul(t2, y1_5, c4Hi); mpz_add(t1, t1, t2); mpz_add(t1, t1, m5Ovr3);
        big_e5Cmul(epsG, p3, t1);
        big_e5Cmul(t1, y1_3, c4Hi); mpz_add(t1, t1, c3Hi); mpz_mul_2exp(t1, t1, 32); big_e5Cdiv(t2, t1, r0);
        big_e5Cmul(t1, y1_3, c2Hi); mpz_add(sQ, t1, t2);
        big_e5Cmul(t1, p3, u32Max); big_e5Cmul(epsQ, t1, sQ);
        mpz_mul_ui(t1, a1Hi, 5); big_e5Cdiv(t2, t1, two); mpz_add(qP, epsQ, t2);
        big_e5Cmul(t1, epsG, qP); mpz_add(lhs, qP, epsG); mpz_add(lhs, lhs, t1); mpz_mul_ui(lhs, lhs, 2);
        if (mpz_cmp(lhs, wReLo) < 0) { ret = 1; goto done_pl4; }
    }

    mpz_mul_ui(t1, bt4Hi, 2);
    if (mpz_cmp(t1, rx0) <= 0 && mpz_sgn(a1Lo2) > 0 && mpz_sgn(b1Lo2) > 0 && mpz_sgn(at4Lo2) > 0 && mpz_sgn(wReLo) > 0) {
        big_powP32Hi(p3, bt4Hi2);
        big_e5Cmul(t1, y1_5, c2Hi); mpz_add(sG, c1Hi, t1); mpz_add(sG, sG, m5Max); mpz_add(sG, sG, c3Hi); mpz_add(sG, sG, m5Ovr3);
        big_e5Cmul(t1, p3, sG); mpz_mul_2exp(t1, t1, 32); big_e5Cdiv(epsG, t1, y0_5);
        big_e5Cmul(t1, y1_3, c2Hi); mpz_add(t1, t1, c1Hi); mpz_mul_2exp(t1, t1, 32); big_e5Cdiv(t2, t1, B->vr0);
        mpz_mul_2exp(t1, c3Hi, 32); big_e5Cdiv(t3, t1, vr0_3); mpz_add(sQ, t2, t3);
        big_e5Cmul(t1, p3, u32Max); big_e5Cmul(t2, t1, sQ); mpz_mul_2exp(t2, t2, 32); big_e5Cdiv(epsQ, t2, y0_6);
        mpz_mul_ui(t1, bt4Hi, 5); mpz_mul_2exp(t1, t1, 32); mpz_mul_ui(t2, rx0, 2); big_e5Cdiv(t3, t1, t2); mpz_add(qP, epsQ, t3);
        big_e5Cmul(t1, epsG, qP); mpz_add(lhs, qP, epsG); mpz_add(lhs, lhs, t1); mpz_mul_ui(lhs, lhs, 2);
        if (mpz_cmp(lhs, wReLo) < 0) { ret = 1; goto done_pl4; }
    }

    mpz_mul_ui(t1, at4Hi, 2);
    if (mpz_cmp(t1, r0) <= 0 && mpz_sgn(a1Lo2) > 0 && mpz_sgn(b1Lo2) > 0 && mpz_sgn(bt4Lo2) > 0 && mpz_sgn(wImLo) > 0) {
        big_powP32Hi(p3, at4Hi2);
        big_e5Cmul(t1, y1_5, c2Hi); mpz_add(t1, c1Hi, t1); mpz_add(t1, t1, m5Max);
        big_e5Cmul(t2, y1_5, c4Hi); mpz_add(t1, t1, t2); mpz_add(t1, t1, m5Ovr3);
        big_e5Cmul(epsG, p3, t1);
        big_e5Cmul(t1, y1_3, c2Hi); mpz_add(t1, t1, c1Hi); mpz_mul_2exp(t1, t1, 32); big_e5Cdiv(t2, t1, B->vr0);
        big_e5Cmul(t1, y1_3, c4Hi); mpz_mul_2exp(t1, t1, 32); big_e5Cdiv(t3, t1, vr0_3); mpz_add(sQ, t2, t3);
        big_e5Cmul(t1, p3, u32Max); big_e5Cmul(epsQ, t1, sQ);
        mpz_mul_ui(t1, at4Hi, 5); mpz_mul_2exp(t1, t1, 32); mpz_mul_ui(t2, r0, 2); big_e5Cdiv(t3, t1, t2); mpz_add(qP, epsQ, t3);
        big_e5Cmul(t1, epsG, qP); mpz_add(lhs, qP, epsG); mpz_add(lhs, lhs, t1); mpz_mul_ui(lhs, lhs, 2);
        if (mpz_cmp(lhs, wImLo) < 0) { ret = 1; goto done_pl4; }
    }

    mpz_mul_ui(t1, b1Hi, 2);
    if (mpz_cmp(t1, x0) <= 0 && mpz_sgn(a1Lo2) > 0 && mpz_sgn(at4Lo2) > 0 && mpz_sgn(bt4Lo2) > 0 && mpz_sgn(wImLo) > 0) {
        big_powP32Hi(p3, b1Hi2);
        mpz_add(sG, c1Hi, m5Max); mpz_add(sG, sG, c3Hi);
        big_e5Cmul(t1, y1_5, c4Hi); mpz_add(sG, sG, t1); mpz_add(sG, sG, m5Ovr3);
        big_e5Cmul(t1, p3, sG); mpz_mul_2exp(t1, t1, 32); big_e5Cdiv(epsG, t1, y0_5);
        big_e5Cmul(t1, y1_3, c4Hi); mpz_add(t1, t1, c3Hi); mpz_mul_2exp(t1, t1, 32); big_e5Cdiv(t2, t1, r0);
        mpz_add(sQ, c1Hi, t2);
        big_e5Cmul(t1, p3, u32Max); big_e5Cmul(t2, t1, sQ); mpz_mul_2exp(t2, t2, 32); big_e5Cdiv(epsQ, t2, y0_6);
        mpz_mul_ui(t1, b1Hi, 5); mpz_mul_2exp(t1, t1, 32); mpz_mul_ui(t2, x0, 2); big_e5Cdiv(t3, t1, t2); mpz_add(qP, epsQ, t3);
        big_e5Cmul(t1, epsG, qP); mpz_add(lhs, qP, epsG); mpz_add(lhs, lhs, t1); mpz_mul_ui(lhs, lhs, 2);
        if (mpz_cmp(lhs, wImLo) < 0) { ret = 1; goto done_pl4; }
    }

done_pl4:
    mpz_clears(opx0, opx0Sq, m5Max, m5Ovr3, uHi, u32Max, a1Hi, b1Hi, at4Hi, bt4Hi,
               c1Hi, c2Hi, c3Hi, c4Hi, wReLo, wImLo,
               p3, sG, epsG, sQ, epsQ, qP, lhs, t1, t2, t3, two,
               S, vr0_3, vr1_3, y0_3, y1_3, y0_5, y1_5, y0_6, NULL);
    return ret;
}

static int big_e5CartCheckPrune(unsigned cm, const mpz_t d0N, const mpz_t d0D,
                                const mpz_t rB1, const mpz_t rB4, const mpz_t rA4,
                                const GE5Box *B, uint64_t m0, uint64_t m1) {
    if ((m0 | m1) == 0) return 1;
    mpz_t S, S2; mpz_inits(S, S2, NULL);
    big_set_pow2(S, 32); big_set_pow2(S2, 64);
    if (!(mpz_sgn(B->y0) >= 0 && mpz_sgn(B->vr0) > 0 && mpz_sgn(B->yp0) > 0 &&
          mpz_cmp(B->vr1, S) <= 0 && mpz_cmp(B->yp1, S) <= 0)) {
        mpz_clears(S, S2, NULL); return 0;
    }
    mpz_t r0, r1, x0, x1, rx0, rx1, t1, t2, t3, t4;
    mpz_inits(r0, r1, x0, x1, rx0, rx1, t1, t2, t3, t4, NULL);
    big_e5Fmul(r0, B->vr0, B->vr0); big_e5Cmul(r1, B->vr1, B->vr1);
    big_e5Fmul(x0, B->yp0, B->yp0); big_e5Cmul(x1, B->yp1, B->yp1);
    big_e5Fmul(rx0, r0, x0); big_e5Cmul(rx1, r1, x1);
    mpz_mul_ui(t1, S, 15); mpz_mul_ui(t2, rx0, 16);
    if (mpz_cmp(t1, t2) <= 0) {
        mpz_clears(S, S2, r0, r1, x0, x1, rx0, rx1, t1, t2, t3, t4, NULL); return 1;
    }

    mpz_t ux0, ux1, a1x0, a1x1, b1x0, b1x1, at4x0, at4x1, bt4x0, bt4x1;
    mpz_inits(ux0, ux1, a1x0, a1x1, b1x0, b1x1, at4x0, at4x1, bt4x0, bt4x1, NULL);
    if (cm == 0) {
        mpz_set(ux0, B->x0); mpz_set(ux1, B->x1);
        mpz_add(a1x0, S, B->x0); mpz_add(a1x1, S, B->x1);
        mpz_sub(b1x0, x0, B->x1); mpz_sub(b1x1, x1, B->x0);
        mpz_sub(at4x0, r0, B->x1); mpz_sub(at4x1, r1, B->x0);
        mpz_add(bt4x0, rx0, B->x0); mpz_add(bt4x1, rx1, B->x1);
    } else if (cm == 1) {
        mpz_add(ux0, x0, B->x0); mpz_add(ux1, x1, B->x1);
        mpz_add(a1x0, S, x0); mpz_add(a1x0, a1x0, B->x0);
        mpz_add(a1x1, S, x1); mpz_add(a1x1, a1x1, B->x1);
        mpz_neg(b1x0, B->x1); mpz_neg(b1x1, B->x0);
        mpz_sub(at4x0, r0, x1); mpz_sub(at4x0, at4x0, B->x1);
        mpz_sub(at4x1, r1, x0); mpz_sub(at4x1, at4x1, B->x0);
        mpz_add(bt4x0, x0, rx0); mpz_add(bt4x0, bt4x0, B->x0);
        mpz_add(bt4x1, x1, rx1); mpz_add(bt4x1, bt4x1, B->x1);
    } else if (cm == 2) {
        mpz_sub(ux0, B->x0, rx1); mpz_sub(ux1, B->x1, rx0);
        mpz_sub(a1x0, S, rx1); mpz_add(a1x0, a1x0, B->x0);
        mpz_sub(a1x1, S, rx0); mpz_add(a1x1, a1x1, B->x1);
        mpz_add(b1x0, x0, rx0); mpz_sub(b1x0, b1x0, B->x1);
        mpz_add(b1x1, x1, rx1); mpz_sub(b1x1, b1x1, B->x0);
        mpz_add(at4x0, r0, rx0); mpz_sub(at4x0, at4x0, B->x1);
        mpz_add(at4x1, r1, rx1); mpz_sub(at4x1, at4x1, B->x0);
        mpz_set(bt4x0, B->x0); mpz_set(bt4x1, B->x1);
    } else {
        mpz_add(ux0, r0, B->x0); mpz_add(ux1, r1, B->x1);
        mpz_add(a1x0, S, r0); mpz_add(a1x0, a1x0, B->x0);
        mpz_add(a1x1, S, r1); mpz_add(a1x1, a1x1, B->x1);
        mpz_sub(b1x0, x0, r1); mpz_sub(b1x0, b1x0, B->x1);
        mpz_sub(b1x1, x1, r0); mpz_sub(b1x1, b1x1, B->x0);
        mpz_neg(at4x0, B->x1); mpz_neg(at4x1, B->x0);
        mpz_add(bt4x0, r0, rx0); mpz_add(bt4x0, bt4x0, B->x0);
        mpz_add(bt4x1, r1, rx1); mpz_add(bt4x1, bt4x1, B->x1);
    }

    mpz_t uLo2, uHi2, a1Lo2, a1Hi2, b1Lo2, b1Hi2, at4Lo2, at4Hi2, bt4Lo2, bt4Hi2, ny1, ny0, dMax;
    mpz_inits(uLo2, uHi2, a1Lo2, a1Hi2, b1Lo2, b1Hi2, at4Lo2, at4Hi2, bt4Lo2, bt4Hi2, ny1, ny0, dMax, NULL);
    big_rectDist2(uLo2, uHi2, ux0, ux1, B->y0, B->y1);
    int ret = 0;
    mpz_mul_ui(t1, S2, 4);
    if (mpz_cmp(t1, uLo2) < 0) { ret = 1; goto done_pr; }

    mpz_neg(ny1, B->y1); mpz_neg(ny0, B->y0);
    big_rectDist2(a1Lo2, a1Hi2, a1x0, a1x1, B->y0, B->y1);
    big_rectDist2(b1Lo2, b1Hi2, b1x0, b1x1, ny1, ny0);
    big_rectDist2(at4Lo2, at4Hi2, at4x0, at4x1, ny1, ny0);
    big_rectDist2(bt4Lo2, bt4Hi2, bt4x0, bt4x1, B->y0, B->y1);

    mpz_sub(t1, r1, x0); mpz_abs(t1, t1);
    mpz_sub(t2, r0, x1); mpz_abs(t2, t2);
    mpz_set(dMax, (mpz_cmp(t1, t2) < 0) ? t2 : t1);

    if (mpz_sgn(d0N) > 0 && mpz_sgn(d0D) > 0) {
        mpz_mul(t1, dMax, d0D); mpz_mul(t2, d0N, S);
        if (mpz_cmp(t1, t2) <= 0) {
            mpz_mul(t1, b1Hi2, d0D); mpz_mul(t1, t1, d0D);
            mpz_mul(t2, d0N, d0N); mpz_mul_ui(t2, t2, 100); mpz_mul(t2, t2, S2);
            if (mpz_cmp(t1, t2) <= 0) { ret = 1; goto done_pr; }
        }
    }

    {
        mpz_t rB1_2, rB4_2, rA4_2;
        mpz_inits(rB1_2, rB4_2, rA4_2, NULL);
        mpz_mul(rB1_2, rB1, rB1);
        mpz_mul(rB4_2, rB4, rB4);
        mpz_mul(rA4_2, rA4, rA4);
        int vor = 0;
        if (cm == 0) {
            if ((mpz_sgn(rB1) > 0 && mpz_cmp(b1Hi2, rB1_2) <= 0) ||
                (mpz_sgn(rB4) > 0 && mpz_cmp(bt4Hi2, rB4_2) <= 0) ||
                (mpz_sgn(rA4) > 0 && mpz_cmp(at4Hi2, rA4_2) <= 0)) vor = 1;
        } else if (cm == 1) {
            if (mpz_sgn(rB1) <= 0 || mpz_cmp(rB1_2, b1Lo2) < 0 ||
                (mpz_sgn(rA4) > 0 && mpz_cmp(at4Hi2, rA4_2) <= 0 && mpz_cmp(at4Hi2, b1Lo2) < 0)) vor = 1;
        } else if (cm == 2) {
            if (mpz_sgn(rB4) <= 0 || mpz_cmp(rB4_2, bt4Lo2) < 0) vor = 1;
        } else {
            if (mpz_sgn(rA4) <= 0 || mpz_cmp(rA4_2, at4Lo2) < 0 ||
                (mpz_sgn(rB1) > 0 && mpz_cmp(b1Hi2, rB1_2) <= 0 && mpz_cmp(b1Hi2, at4Lo2) < 0)) vor = 1;
        }
        mpz_clears(rB1_2, rB4_2, rA4_2, NULL);
        if (vor) { ret = 1; goto done_pr; }
    }

    if (mpz_sgn(r0) <= 0 || mpz_sgn(x0) <= 0) goto done_pr;
    if (big_e5CheckPoleL4(B, r0, r1, x0, x1, rx0, uHi2, a1Lo2, a1Hi2, b1Lo2, b1Hi2, at4Lo2, at4Hi2, bt4Lo2, bt4Hi2)) {
        ret = 1; goto done_pr;
    }
    if (mpz_sgn(uLo2) <= 0) goto done_pr;

    {
        mpz_t y0_3, y1_3, y0_5, y1_5, h1Lo, h1Hi, h2Lo, h2Hi, h3Lo, h3Hi, h4Lo, h4Hi;
        mpz_inits(y0_3, y1_3, y0_5, y1_5, h1Lo, h1Hi, h2Lo, h2Hi, h3Lo, h3Hi, h4Lo, h4Hi, NULL);
        big_e5Fmul(y0_3, x0, B->yp0); big_e5Cmul(y1_3, x1, B->yp1);
        big_e5Fmul(y0_5, y0_3, x0); big_e5Cmul(y1_5, y1_3, x1);
        big_powM52Lo(h1Lo, a1Hi2); big_powM52Hi(h1Hi, a1Lo2);
        big_powM52Lo(t1, b1Hi2); big_e5Fmul(h2Lo, y0_5, t1);
        big_powM52Hi(t1, b1Lo2); big_e5Cmul(h2Hi, y1_5, t1);
        big_powM52Lo(h3Lo, at4Hi2); big_powM52Hi(h3Hi, at4Lo2);
        big_powM52Lo(t1, bt4Hi2); big_e5Fmul(h4Lo, y0_5, t1);
        big_powM52Hi(t1, bt4Lo2); big_e5Cmul(h4Hi, y1_5, t1);

        int dom = 0;
        mpz_add(t1, h2Hi, h3Hi); mpz_add(t1, t1, h4Hi);
        if (mpz_sgn(b1Lo2) > 0 && mpz_sgn(at4Lo2) > 0 && mpz_sgn(bt4Lo2) > 0 && mpz_cmp(t1, h1Lo) < 0) dom = 1;
        else {
            mpz_add(t1, h1Hi, h3Hi); mpz_add(t1, t1, h4Hi);
            if (mpz_sgn(a1Lo2) > 0 && mpz_sgn(at4Lo2) > 0 && mpz_sgn(bt4Lo2) > 0 && mpz_cmp(t1, h2Lo) < 0) dom = 2;
            else {
                mpz_add(t1, h1Hi, h2Hi); mpz_add(t1, t1, h4Hi);
                if (mpz_sgn(a1Lo2) > 0 && mpz_sgn(b1Lo2) > 0 && mpz_sgn(bt4Lo2) > 0 && mpz_cmp(t1, h3Lo) < 0) dom = 3;
                else {
                    mpz_add(t1, h1Hi, h2Hi); mpz_add(t1, t1, h3Hi);
                    if (mpz_sgn(a1Lo2) > 0 && mpz_sgn(b1Lo2) > 0 && mpz_sgn(at4Lo2) > 0 && mpz_cmp(t1, h4Lo) < 0) dom = 4;
                }
            }
        }
        mpz_clears(h1Lo, h1Hi, h2Lo, h2Hi, h3Lo, h3Hi, h4Lo, h4Hi, NULL);
        if (dom == 0) { mpz_clears(y0_3, y1_3, y0_5, y1_5, NULL); goto done_pr; }

        mpz_t opx0, opx0Sq, m5Max, SpMin, SpMax, c1Lo, c1Hi, c2Lo, c2Hi, c3vLo, c3vHi, c4vLo, c4vHi;
        mpz_t m5Ovr, c0SqHi, C0Max, GqLo, diffLo, ratioLo, p3, rQ, nr, dr, rg1, rg4v, rg4;
        mpz_inits(opx0, opx0Sq, m5Max, SpMin, SpMax, c1Lo, c1Hi, c2Lo, c2Hi, c3vLo, c3vHi, c4vLo, c4vHi,
                  m5Ovr, c0SqHi, C0Max, GqLo, diffLo, ratioLo, p3, rQ, nr, dr, rg1, rg4v, rg4, NULL);
        mpz_add(opx0, S, x0); big_e5Fmul(opx0Sq, opx0, opx0);
        mpz_mul_2exp(t1, y1_3, 32); big_e5Cdiv(m5Max, t1, opx0Sq);
        mpz_add(SpMin, S, x0);
        mpz_add(SpMax, S, x1); mpz_add(SpMax, SpMax, m5Max);

        big_powM32Lo(c1Lo, a1Hi2); big_powM32Hi(c1Hi, a1Lo2);
        big_powM32Lo(t1, b1Hi2); big_e5Fmul(c2Lo, y0_5, t1);
        big_powM32Hi(t1, b1Lo2); big_e5Cmul(c2Hi, y1_5, t1);
        big_powM32Lo(t1, at4Hi2); big_e5Fmul(c3vLo, r0, t1);
        big_powM32Hi(t1, at4Lo2); big_e5Cmul(c3vHi, r1, t1);
        big_e5Fmul(t2, r0, y0_5); big_powM32Lo(t1, bt4Hi2); big_e5Fmul(c4vLo, t2, t1);
        big_e5Cmul(t2, r1, y1_5); big_powM32Hi(t1, bt4Lo2); big_e5Cmul(c4vHi, t2, t1);
        mpz_mul_2exp(t1, m5Max, 32); big_e5Cdiv(m5Ovr, t1, B->vr0);
        big_e5Cmul(t1, r1, r1); big_e5Cdiv(t2, S2, r0); mpz_add(c0SqHi, t1, t2);
        mpz_mul_2exp(t1, c0SqHi, 32); big_e5SqrtCeilN(C0Max, t1);

        mpz_t pmA1, pmB1, pmAt4, pmBt4;
        mpz_inits(pmA1, pmB1, pmAt4, pmBt4, NULL);
        big_powM32Hi(pmA1, a1Lo2); big_powM32Hi(pmB1, b1Lo2);
        big_powM32Hi(pmAt4, at4Lo2); big_powM32Hi(pmBt4, bt4Lo2);

        if (dom == 1) {
            mpz_add(rg1, c2Hi, m5Max);
            mpz_add(rg4v, c3vHi, c4vHi); mpz_add(rg4v, rg4v, m5Ovr);
            big_e5Cmul(rg4, B->vr1, rg4v);
            big_e5Fmul(t1, r0, c1Lo); big_e5Cmul(t2, r1, rg1); mpz_sub(GqLo, t1, t2); mpz_sub(GqLo, GqLo, rg4v);
            mpz_sub(diffLo, c1Lo, rg1); mpz_sub(diffLo, diffLo, rg4);
            big_powP32Hi(p3, a1Hi2);
            big_e5Cmul(t1, r1, y1_3); big_e5Cmul(rQ, t1, pmB1);
            mpz_add(rQ, rQ, pmAt4);
            big_e5Cmul(t1, y1_3, pmBt4); mpz_add(rQ, rQ, t1);
            big_e5Cmul(t1, r1, rg1); mpz_add(t1, t1, rg4v); big_e5Cmul(t2, p3, t1); mpz_sub(nr, r0, t2);
            big_e5Cmul(t1, p3, rQ); mpz_add(dr, r1, t1);
        } else if (dom == 2) {
            mpz_add(rg1, c1Hi, m5Max);
            mpz_add(rg4v, c3vHi, c4vHi); mpz_add(rg4v, rg4v, m5Ovr);
            big_e5Cmul(rg4, B->vr1, rg4v);
            big_e5Fmul(t1, r0, c2Lo); big_e5Cmul(t2, r1, rg1); mpz_sub(GqLo, t1, t2); mpz_sub(GqLo, GqLo, rg4v);
            mpz_sub(diffLo, c2Lo, rg1); mpz_sub(diffLo, diffLo, rg4);
            big_powP32Hi(p3, b1Hi2);
            big_e5Cmul(rQ, r1, pmA1); mpz_add(rQ, rQ, pmAt4);
            big_e5Cmul(t1, y1_3, pmBt4); mpz_add(rQ, rQ, t1);
            big_e5Fmul(t3, r0, y0_5);
            big_e5Cmul(t1, r1, rg1); mpz_add(t1, t1, rg4v); big_e5Cmul(t2, p3, t1); mpz_sub(nr, t3, t2);
            big_e5Cmul(t3, r1, y1_3); big_e5Cmul(t1, p3, rQ); mpz_add(dr, t3, t1);
        } else if (dom == 3) {
            mpz_add(rg1, c1Hi, c2Hi); mpz_add(rg1, rg1, m5Max);
            mpz_add(rg4v, c4vHi, m5Ovr);
            big_e5Cmul(t1, r1, rg1); mpz_sub(GqLo, c3vLo, t1); mpz_sub(GqLo, GqLo, rg4v);
            big_e5Fmul(t1, B->vr0, c3vLo); mpz_sub(diffLo, t1, rg1); big_e5Cmul(t2, B->vr1, rg4v); mpz_sub(diffLo, diffLo, t2);
            big_powP32Hi(p3, at4Hi2);
            big_e5Cmul(t1, y1_3, pmB1); mpz_add(t1, t1, pmA1); big_e5Cmul(rQ, r1, t1);
            big_e5Cmul(t1, y1_3, pmBt4); mpz_add(rQ, rQ, t1);
            big_e5Cmul(t1, r1, rg1); mpz_add(t1, t1, rg4v); big_e5Cmul(t2, p3, t1); mpz_sub(nr, r0, t2);
            big_e5Cmul(t1, p3, rQ); mpz_add(dr, S, t1);
        } else {
            mpz_add(rg1, c1Hi, c2Hi); mpz_add(rg1, rg1, m5Max);
            mpz_add(rg4v, c3vHi, m5Ovr);
            big_e5Cmul(t1, r1, rg1); mpz_sub(GqLo, c4vLo, t1); mpz_sub(GqLo, GqLo, rg4v);
            big_e5Fmul(t1, B->vr0, c4vLo); mpz_sub(diffLo, t1, rg1); big_e5Cmul(t2, B->vr1, rg4v); mpz_sub(diffLo, diffLo, t2);
            big_powP32Hi(p3, bt4Hi2);
            big_e5Cmul(t1, y1_3, pmB1); mpz_add(t1, t1, pmA1); big_e5Cmul(rQ, r1, t1);
            mpz_add(rQ, rQ, pmAt4);
            big_e5Fmul(t3, r0, y0_5);
            big_e5Cmul(t1, r1, rg1); mpz_add(t1, t1, rg4v); big_e5Cmul(t2, p3, t1); mpz_sub(nr, t3, t2);
            big_e5Cmul(t1, p3, rQ); mpz_add(dr, y1_3, t1);
        }
        mpz_clears(pmA1, pmB1, pmAt4, pmBt4, NULL);

        if (mpz_sgn(nr) > 0 && mpz_sgn(dr) > 0) {
            mpz_mul_2exp(t1, nr, 32); big_edivPos(ratioLo, t1, dr);
        } else mpz_set_ui(ratioLo, 0);

        if (mpz_sgn(GqLo) > 0 && mpz_sgn(diffLo) > 0 && mpz_sgn(ratioLo) > 0) {
            mpz_t tau3Lo, t2Lo, E2Lo, ELo, uMax, f0wBr, F0wLo, MtotLo, uLo, uLo32, vr1_6, denF1, F1zLo, omx0, OmMax;
            mpz_inits(tau3Lo, t2Lo, E2Lo, ELo, uMax, f0wBr, F0wLo, MtotLo, uLo, uLo32, vr1_6, denF1, F1zLo, omx0, OmMax, NULL);
            big_e5Cmul(t2, SpMax, C0Max); mpz_mul_2exp(t1, GqLo, 32); big_edivPos(tau3Lo, t1, t2);
            if (mpz_sgn(tau3Lo) > 0) {
                mpz_mul(t1, tau3Lo, tau3Lo); mpz_mul_2exp(t1, t1, 32); big_e5CbrtFloorN(t2Lo, t1);
                mpz_add(E2Lo, S, t2Lo);
                mpz_mul_2exp(t1, E2Lo, 32); big_e5SqrtCeilN(ELo, t1);
                big_e5SqrtCeilN(uMax, uHi2);
                if (mpz_sgn(uMax) > 0 && mpz_sgn(ELo) > 0) {
                    mpz_mul_2exp(t1, ratioLo, 32); big_edivPos(t2, t1, uMax);
                    big_e5Cdiv(t3, S2, E2Lo); mpz_sub(f0wBr, t2, t3);
                    if (mpz_sgn(f0wBr) > 0) {
                        mpz_mul_2exp(t1, tau3Lo, 32); big_edivPos(t2, t1, ELo);
                        big_e5Fmul(F0wLo, t2, f0wBr);
                        big_e5Fmul(MtotLo, SpMin, E2Lo);
                        big_e5SqrtFloorN(uLo, uLo2);
                        mpz_mul_2exp(t1, uLo, 32); big_e5SqrtFloorN(t2, t1); big_e5Fmul(uLo32, uLo, t2);
                        big_e5Cmul(t1, r1, r1); big_e5Cmul(vr1_6, t1, r1);
                        mpz_add(t1, S, vr1_6); mpz_mul_2exp(t1, t1, 32); big_e5SqrtCeilN(denF1, t1);
                        big_e5Fmul(t1, uLo32, diffLo); mpz_mul_2exp(t1, t1, 32); big_edivPos(F1zLo, t1, denF1);
                        mpz_sub(omx0, S, x0);
                        big_e5Cmul(t1, m5Max, m5Max); mpz_add(t2, S, x1); big_e5Cmul(t3, t1, t2);
                        big_e5Cmul(t4, omx0, omx0); big_e5Cmul(OmMax, t3, t4);
                        big_e5Fmul(t1, MtotLo, F0wLo); big_e5Fmul(t2, t1, F1zLo);
                        ret = (mpz_cmp(OmMax, t2) < 0);
                    }
                }
            }
            mpz_clears(tau3Lo, t2Lo, E2Lo, ELo, uMax, f0wBr, F0wLo, MtotLo, uLo, uLo32, vr1_6, denF1, F1zLo, omx0, OmMax, NULL);
        }
        mpz_clears(opx0, opx0Sq, m5Max, SpMin, SpMax, c1Lo, c1Hi, c2Lo, c2Hi, c3vLo, c3vHi, c4vLo, c4vHi,
                   m5Ovr, c0SqHi, C0Max, GqLo, diffLo, ratioLo, p3, rQ, nr, dr, rg1, rg4v, rg4,
                   y0_3, y1_3, y0_5, y1_5, NULL);
    }

done_pr:
    mpz_clears(uLo2, uHi2, a1Lo2, a1Hi2, b1Lo2, b1Hi2, at4Lo2, at4Hi2, bt4Lo2, bt4Hi2, ny1, ny0, dMax,
               ux0, ux1, a1x0, a1x1, b1x0, b1x1, at4x0, at4x1, bt4x0, bt4x1,
               r0, r1, x0, x1, rx0, rx1, S, S2, t1, t2, t3, t4, NULL);
    return ret;
}

typedef struct {
    GDCA uC;
    GDA vrD, yD, rhoD, xD, opxD, y3D, y5D, vr3D, opVr2D, opVr6D, opY6D, m5D, SpD;
    int hasInvSpOp6; GDA invSpOp6;
    GDCA iA1_3, iB1_3, iAt4_3, iBt4_3;
    GDCA y5B1_3, y5Bt4_3, y3B1_3, y3Bt4_3;
    mpz_t SpLo, SpHi, opVr6Lo, opVr6Hi;
    int smallU, yStar;
    GDCA kap3Disk;
    int haveKap;
    GDCA kap, kap3;
    unsigned p0, p1;
    int hasG2;
    GDCA iA1, y3B1_1, iAt4, y3Bt4_1;
    GDA vr5, rho2, rho6, m5SqOp4, Sp5Op5;
    int hasFacBc; GDA facBc;
    int hasG3;
    GDCA iA1_5, y5B1_5, iAt4_5, y5Bt4_5;
    GDA spOp6Om;
} GSetup;

/* ---- the same in 128 bits, with doubles beside it ------------------------------------------------------------------------------------------------------ */
#define FUSED __builtin_fma                                  /* x y + z, rounded once */
static double length_of(double x, double y) {                /* the root of x^2 + y^2; the rounding of the C library 2.43, whatever library is there */
    double a = fabs(x), b = fabs(y), d;
    if (a < b) { d = a; a = b; b = d; }
    if (b * 0x1p54 <= a) return a + b;
    d = a - b;
    return sqrt(2 * b >= a ? FUSED(2 * b, a, d * d) : FUSED(a, a, b * b));
}
static void root_of(double x, double y, double *re, double *im) {      /* the root of x + iy with positive real part */
    double u = fabs(x), v = fabs(y), t, w;
    if (v == 0) { t = sqrt(u); w = 0; }
    else if (x == 0) t = w = sqrt(v / 2);
    else { t = sqrt((length_of(u, v) + u) / 2); w = v / t / 2; }
    *re = x > 0 || (x == 0 && v == 0) ? t : w; *im = copysign(x > 0 || (x == 0 && v == 0) ? w : t, y);
}
typedef __int128 i128;
typedef unsigned __int128 u128;

#define S_N_U64 4294967296ULL
#define S_I128  ((i128)4294967296LL)
#define POW48_U64 (1ULL << 48)

static inline i128 i128_abs(i128 x) { return (x < 0) ? -x : x; }
static inline i128 i128_max(i128 a, i128 b) { return (a > b) ? a : b; }
static inline i128 i128_min(i128 a, i128 b) { return (a < b) ? a : b; }

static inline i128 ediv_pos(i128 a, i128 b) {
    if (b <= 0) return (a < 0) ? -1 : 0;
    if (a >= 0) return a / b;
    return -(((-a) - 1) / b + 1);
}
static inline i128 ediv2(i128 z) { return ediv_pos(z, 2); }
static inline i128 edivS(i128 z) { return ediv_pos(z, S_I128); }
static inline void mpz_set_i128(mpz_t z, i128 v) {
    int neg = (v < 0);
    u128 u = neg ? (u128)(-v) : (u128)v;
    uint64_t hi = (uint64_t)(u >> 64);
    uint64_t lo = (uint64_t)u;
    mpz_set_ui(z, hi);
    mpz_mul_2exp(z, z, 64);
    mpz_add_ui(z, z, lo);
    if (neg) mpz_neg(z, z);
}
static inline int mpz_fits_i128(const mpz_t z) {
    return mpz_sizeinbase(z, 2) <= 125;
}
static inline i128 mpz_get_i128(const mpz_t z) {
    int neg = (mpz_sgn(z) < 0);
    mpz_t a; mpz_init(a); mpz_abs(a, z);
    uint64_t lo = (uint64_t)mpz_get_ui(a);
    mpz_tdiv_q_2exp(a, a, 64);
    uint64_t hi = (uint64_t)mpz_get_ui(a);
    mpz_clear(a);
    u128 u = (((u128)hi) << 64) | (u128)lo;
    return neg ? -(i128)u : (i128)u;
}

static int g_ov_flag = 0;

static inline i128 safe_mul_edivS(i128 a, i128 b) {
    i128 aa = i128_abs(a), bb = i128_abs(b);
    if (aa <= (i128)1000000000000000000LL && bb <= (i128)1000000000000000000LL) {
        return edivS(a * b);
    }
    mpz_t ma, mb, mp; mpz_inits(ma, mb, mp, NULL);
    mpz_set_i128(ma, a); mpz_set_i128(mb, b);
    mpz_mul(mp, ma, mb);
    mpz_fdiv_q_2exp(mp, mp, 32);
    i128 res = 0;
    if (!mpz_fits_i128(mp)) g_ov_flag = 1;
    else res = mpz_get_i128(mp);
    mpz_clears(ma, mb, mp, NULL);
    return res;
}

static inline i128 safe_mul2_edivS(i128 a1, i128 b1, i128 a2, i128 b2) {
    i128 lim = (i128)500000000000000000LL;
    if (i128_abs(a1) <= lim && i128_abs(b1) <= lim && i128_abs(a2) <= lim && i128_abs(b2) <= lim) {
        return edivS(a1 * b1 + a2 * b2);
    }
    mpz_t m1, m2, t; mpz_inits(m1, m2, t, NULL);
    mpz_set_i128(m1, a1); mpz_set_i128(t, b1); mpz_mul(m1, m1, t);
    mpz_set_i128(m2, a2); mpz_set_i128(t, b2); mpz_mul(m2, m2, t);
    mpz_add(m1, m1, m2);
    mpz_fdiv_q_2exp(m1, m1, 32);
    i128 res = 0;
    if (!mpz_fits_i128(m1)) g_ov_flag = 1;
    else res = mpz_get_i128(m1);
    mpz_clears(m1, m2, t, NULL);
    return res;
}

static inline i128 safe_mul3_edivS(i128 a1, i128 b1, i128 a2, i128 b2, i128 a3, i128 b3) {
    i128 lim = (i128)300000000000000000LL;
    if (i128_abs(a1) <= lim && i128_abs(b1) <= lim &&
        i128_abs(a2) <= lim && i128_abs(b2) <= lim &&
        i128_abs(a3) <= lim && i128_abs(b3) <= lim) {
        return edivS(a1 * b1 + a2 * b2 + a3 * b3);
    }
    mpz_t m1, m2, t; mpz_inits(m1, m2, t, NULL);
    mpz_set_i128(m1, a1); mpz_set_i128(t, b1); mpz_mul(m1, m1, t);
    mpz_set_i128(m2, a2); mpz_set_i128(t, b2); mpz_mul(m2, m2, t); mpz_add(m1, m1, m2);
    mpz_set_i128(m2, a3); mpz_set_i128(t, b3); mpz_mul(m2, m2, t); mpz_add(m1, m1, m2);
    mpz_fdiv_q_2exp(m1, m1, 32);
    i128 res = 0;
    if (!mpz_fits_i128(m1)) g_ov_flag = 1;
    else res = mpz_get_i128(m1);
    mpz_clears(m1, m2, t, NULL);
    return res;
}

static inline i128 e5Fmul(i128 a, i128 b) { return safe_mul_edivS(a, b); }
static inline i128 e5Cmul(i128 a, i128 b) {
    i128 aa = i128_abs(a), bb = i128_abs(b);
    if (aa <= (i128)1000000000000000000LL && bb <= (i128)1000000000000000000LL) {
        return edivS(a * b + S_I128 - 1);
    }
    mpz_t ma, mb, mp; mpz_inits(ma, mb, mp, NULL);
    mpz_set_i128(ma, a); mpz_set_i128(mb, b);
    mpz_mul(mp, ma, mb); mpz_add_ui(mp, mp, S_N_U64 - 1);
    mpz_fdiv_q_2exp(mp, mp, 32);
    i128 res = 0;
    if (!mpz_fits_i128(mp)) g_ov_flag = 1;
    else res = mpz_get_i128(mp);
    mpz_clears(ma, mb, mp, NULL);
    return res;
}

static inline i128 e5Mid(i128 a, i128 b) { return ediv2(a + b); }
static inline i128 e5Rad(i128 a, i128 b) { return ediv2(b - a + 1); }
static inline i128 e5AbsLo(i128 lo, i128 hi) { return (lo <= 0 && 0 <= hi) ? 0 : i128_min(i128_abs(lo), i128_abs(hi)); }
static inline i128 e5AbsHi(i128 lo, i128 hi) { return i128_max(i128_abs(lo), i128_abs(hi)); }

static inline i128 e5SqrtFloorN(i128 n) {
    if (n <= 0) return 0;
    mpz_t mn, mr; mpz_inits(mn, mr, NULL);
    mpz_set_i128(mn, n); mpz_sqrt(mr, mn);
    i128 r = mpz_get_i128(mr);
    mpz_clears(mn, mr, NULL);
    return r;
}
static inline i128 e5SqrtCeilN(i128 n) {
    if (n <= 0) return 0;
    mpz_t mn, mr, mrem; mpz_inits(mn, mr, mrem, NULL);
    mpz_set_i128(mn, n); mpz_sqrtrem(mr, mrem, mn);
    i128 r = mpz_get_i128(mr) + (mpz_sgn(mrem) > 0 ? 1 : 0);
    mpz_clears(mn, mr, mrem, NULL);
    return r;
}

typedef struct { i128 c0, c1, c2, c3, c4, err; } KDA;
typedef struct { KDA re, im; } KDCA;
typedef struct { i128 x0, x1, y0, y1, vr0, vr1, yp0, yp1; } KE5Box;

static inline void ke5box_to_ge5box(const KE5Box *B, GE5Box *G) {
    mpz_set_i128(G->x0, B->x0); mpz_set_i128(G->x1, B->x1);
    mpz_set_i128(G->y0, B->y0); mpz_set_i128(G->y1, B->y1);
    mpz_set_i128(G->vr0, B->vr0); mpz_set_i128(G->vr1, B->vr1);
    mpz_set_i128(G->yp0, B->yp0); mpz_set_i128(G->yp1, B->yp1);
}

static inline KE5Box kbox_split(KE5Box B, int k, KE5Box *outR) {
    KE5Box L = B, R = B;
    if (k == 0) { i128 m = e5Mid(B.x0, B.x1); L.x1 = m; R.x0 = m; }
    else if (k == 1) { i128 m = e5Mid(B.y0, B.y1); L.y1 = m; R.y0 = m; }
    else if (k == 2) { i128 m = e5Mid(B.vr0, B.vr1); L.vr1 = m; R.vr0 = m; }
    else { i128 m = e5Mid(B.yp0, B.yp1); L.yp1 = m; R.yp0 = m; }
    *outR = R; return L;
}

static inline i128 kda_lin(KDA a) { return i128_abs(a.c1)+i128_abs(a.c2)+i128_abs(a.c3)+i128_abs(a.c4); }
static inline i128 kda_rad(KDA a) { return kda_lin(a) + a.err; }
static inline i128 kda_maxabs(KDA a) { return i128_abs(a.c0) + kda_rad(a); }
static inline KDA kda_const(i128 c) { KDA r = {c,0,0,0,0,0}; return r; }
static inline KDA kda_add(KDA a, KDA b) { KDA r = {a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3,a.c4+b.c4,a.err+b.err}; return r; }
static inline KDA kda_neg(KDA a) { KDA r = {-a.c0,-a.c1,-a.c2,-a.c3,-a.c4,a.err}; return r; }
static inline KDA kda_sub(KDA a, KDA b) { return kda_add(a, kda_neg(b)); }
static inline KDA kda_sign(int neg, KDA a) { return neg ? kda_neg(a) : a; }
static inline int kda_nonzero(KDA a) { return kda_rad(a) < i128_abs(a.c0); }
static inline i128 kda_lo(KDA a) { i128 v = a.c0 - kda_rad(a); return (v > 0) ? v : 0; }
static inline i128 kda_hi(KDA a) { return a.c0 + kda_rad(a); }
static inline i128 kda_loS(KDA a) { return a.c0 - kda_rad(a); }
static inline i128 kda_hiS(KDA a) { return a.c0 + kda_rad(a); }

static inline KDA kda_mul(KDA a, KDA b) {
    KDA r;
    r.c0 = safe_mul_edivS(a.c0, b.c0);
    r.c1 = safe_mul2_edivS(a.c0, b.c1, b.c0, a.c1);
    r.c2 = safe_mul2_edivS(a.c0, b.c2, b.c0, a.c2);
    r.c3 = safe_mul2_edivS(a.c0, b.c3, b.c0, a.c3);
    r.c4 = safe_mul2_edivS(a.c0, b.c4, b.c0, a.c4);
    r.err = safe_mul3_edivS(kda_rad(a), kda_rad(b), i128_abs(a.c0), b.err, i128_abs(b.c0), a.err) + 6;
    return r;
}

static inline KDCA kdca_of_real(KDA a) { KDCA z = {a, kda_const(0)}; return z; }
static inline KDCA kdca_const1(void) { return kdca_of_real(kda_const(S_I128)); }
static inline KDCA kdca_disk(i128 r) { KDCA z = {{0,0,0,0,0,r},{0,0,0,0,0,r}}; return z; }
static inline KDCA kdca_add(KDCA a, KDCA b) { KDCA z = {kda_add(a.re,b.re), kda_add(a.im,b.im)}; return z; }
static inline KDCA kdca_neg(KDCA a) { KDCA z = {kda_neg(a.re), kda_neg(a.im)}; return z; }
static inline KDCA kdca_sub(KDCA a, KDCA b) { KDCA z = {kda_sub(a.re,b.re), kda_sub(a.im,b.im)}; return z; }
static inline KDCA kdca_mulI(KDCA a) { KDCA z = {kda_neg(a.im), a.re}; return z; }
static inline KDCA kdca_sign(int neg, KDCA a) { return neg ? kdca_neg(a) : a; }
static inline KDCA kdca_mul(KDCA a, KDCA b) {
    KDCA z = {kda_sub(kda_mul(a.re,b.re), kda_mul(a.im,b.im)), kda_add(kda_mul(a.re,b.im), kda_mul(a.im,b.re))};
    return z;
}
static inline KDCA kdca_sqr3(KDCA z) {
    KDA ab = kda_mul(z.re, z.im);
    KDCA o = {kda_sub(kda_mul(z.re,z.re), kda_mul(z.im,z.im)), kda_add(ab, ab)};
    return o;
}
static inline KDCA kdca_rscale(KDA r, KDCA z) { KDCA o = {kda_mul(r,z.re), kda_mul(r,z.im)}; return o; }
static inline KDCA kdca_mul1I(KDCA z, KDA c) { KDCA o = {kda_sub(z.re, kda_mul(z.im,c)), kda_add(z.im, kda_mul(z.re,c))}; return o; }
static inline i128 kdca_lo(KDCA c) {
    i128 a = i128_abs(c.re.c0) - kda_rad(c.re);
    i128 b = i128_abs(c.im.c0) - kda_rad(c.im);
    return i128_max(0, i128_max(a, b));
}
static inline i128 kdca_hi(KDCA c) { return kda_maxabs(c.re) + kda_maxabs(c.im); }

static inline int kdca_nonzero(KDCA z) {
    if (kda_nonzero(z.re) || kda_nonzero(z.im)) return 1;
    mpz_t ar, ai, c0, c1, c2, c3, c4, rad, t1, t2;
    mpz_inits(ar, ai, c0, c1, c2, c3, c4, rad, t1, t2, NULL);
    mpz_set_i128(ar, z.re.c0); mpz_set_i128(ai, z.im.c0);
    mpz_mul(c0, ar, ar); mpz_mul(t1, ai, ai); mpz_add(c0, c0, t1);
    #define DO_DIR(C, R, I) mpz_set_i128(t1, R); mpz_mul(C, ar, t1); mpz_set_i128(t2, I); mpz_mul(t2, ai, t2); mpz_add(C, C, t2); mpz_abs(C, C)
    DO_DIR(c1, z.re.c1, z.im.c1);
    DO_DIR(c2, z.re.c2, z.im.c2);
    DO_DIR(c3, z.re.c3, z.im.c3);
    DO_DIR(c4, z.re.c4, z.im.c4);
    #undef DO_DIR
    mpz_add(rad, c1, c2); mpz_add(rad, rad, c3); mpz_add(rad, rad, c4);
    mpz_abs(t1, ar); mpz_set_i128(t2, z.re.err); mpz_mul(t1, t1, t2); mpz_add(rad, rad, t1);
    mpz_abs(t1, ai); mpz_set_i128(t2, z.im.err); mpz_mul(t1, t1, t2); mpz_add(rad, rad, t1);
    int ok = (mpz_cmp(rad, c0) < 0);
    mpz_clears(ar, ai, c0, c1, c2, c3, c4, rad, t1, t2, NULL);
    return ok;
}

static int k_check_L4_pair(KDA f, KDA g, i128 a11, i128 a12, i128 a21, i128 a22, i128 r1, i128 r2) {
    mpz_t ma11, ma12, ma21, ma22, mf0, mg0, mr1, mr2, det, ad, n1, e1, n2, e2, t1, t2;
    mpz_inits(ma11, ma12, ma21, ma22, mf0, mg0, mr1, mr2, det, ad, n1, e1, n2, e2, t1, t2, NULL);
    mpz_set_i128(ma11, a11); mpz_set_i128(ma12, a12);
    mpz_set_i128(ma21, a21); mpz_set_i128(ma22, a22);
    mpz_mul(det, ma11, ma22); mpz_mul(t1, ma12, ma21); mpz_sub(det, det, t1);
    mpz_abs(ad, det);
    int ok = 0;
    if (mpz_sgn(ad) > 0) {
        mpz_set_i128(mf0, -f.c0); mpz_set_i128(mg0, -g.c0);
        mpz_set_i128(mr1, r1); mpz_set_i128(mr2, r2);
        mpz_mul(n1, ma22, mf0); mpz_mul(t1, ma12, mg0); mpz_sub(n1, n1, t1); mpz_abs(n1, n1);
        mpz_abs(t1, ma22); mpz_mul(e1, t1, mr1); mpz_abs(t2, ma12); mpz_mul(t2, t2, mr2); mpz_add(e1, e1, t2); mpz_add(e1, e1, ad);
        if (mpz_cmp(e1, n1) < 0) ok = 1;
        else {
            mpz_mul(n2, ma11, mg0); mpz_mul(t1, ma21, mf0); mpz_sub(n2, n2, t1); mpz_abs(n2, n2);
            mpz_abs(t1, ma21); mpz_mul(e2, t1, mr1); mpz_abs(t2, ma11); mpz_mul(t2, t2, mr2); mpz_add(e2, e2, t2); mpz_add(e2, e2, ad);
            ok = (mpz_cmp(e2, n2) < 0);
        }
    }
    mpz_clears(ma11, ma12, ma21, ma22, mf0, mg0, mr1, mr2, det, ad, n1, e1, n2, e2, t1, t2, NULL);
    return ok;
}

static int k_check_L4_empty6(KDA f, KDA g) {
    return
        k_check_L4_pair(f, g, f.c1, f.c2, g.c1, g.c2, i128_abs(f.c3)+i128_abs(f.c4)+f.err, i128_abs(g.c3)+i128_abs(g.c4)+g.err) ||
        k_check_L4_pair(f, g, f.c1, f.c3, g.c1, g.c3, i128_abs(f.c2)+i128_abs(f.c4)+f.err, i128_abs(g.c2)+i128_abs(g.c4)+g.err) ||
        k_check_L4_pair(f, g, f.c1, f.c4, g.c1, g.c4, i128_abs(f.c2)+i128_abs(f.c3)+f.err, i128_abs(g.c2)+i128_abs(g.c3)+g.err) ||
        k_check_L4_pair(f, g, f.c2, f.c3, g.c2, g.c3, i128_abs(f.c1)+i128_abs(f.c4)+f.err, i128_abs(g.c1)+i128_abs(g.c4)+g.err) ||
        k_check_L4_pair(f, g, f.c2, f.c4, g.c2, g.c4, i128_abs(f.c1)+i128_abs(f.c3)+f.err, i128_abs(g.c1)+i128_abs(g.c3)+g.err) ||
        k_check_L4_pair(f, g, f.c3, f.c4, g.c3, g.c4, i128_abs(f.c1)+i128_abs(f.c2)+f.err, i128_abs(g.c1)+i128_abs(g.c2)+g.err);
}

typedef struct { int valid; i128 p0, p3, p4, e1, q0, q3, q4, e2; } KL4Slice;

static KL4Slice k_make_L4_slice4(KDA f, KDA g) {
    KL4Slice sl = {0,0,0,0,0,0,0,0,0};
    mpz_t f1,f2,g1,g2,det,ad,a00,a01,a10,a11,t1,t2,num,q;
    mpz_inits(f1,f2,g1,g2,det,ad,a00,a01,a10,a11,t1,t2,num,q,NULL);
    mpz_set_i128(f1,f.c1); mpz_set_i128(f2,f.c2); mpz_set_i128(g1,g.c1); mpz_set_i128(g2,g.c2);
    mpz_mul(det,f1,g2); mpz_mul(t1,f2,g1); mpz_sub(det,det,t1);
    mpz_abs(ad, det);
    if (mpz_sgn(ad) > 0) {
        if (mpz_sgn(det) > 0) { mpz_set(a00,g2); mpz_neg(a01,f2); mpz_neg(a10,g1); mpz_set(a11,f1); }
        else { mpz_neg(a00,g2); mpz_set(a01,f2); mpz_set(a10,g1); mpz_neg(a11,f1); }
        #define SOLV_F4(DST, A, B, FC, GC) do { \
            mpz_set_i128(t1, FC); mpz_mul(num, A, t1); mpz_set_i128(t2, GC); mpz_mul(t2, B, t2); \
            mpz_add(num, num, t2); mpz_neg(num, num); mpz_mul_2exp(num, num, 32); \
            mpz_fdiv_q(q, num, ad); \
            if (!mpz_fits_i128(q)) goto done_sl4; \
            DST = mpz_get_i128(q); \
        } while(0)
        SOLV_F4(sl.p0, a00, a01, f.c0, g.c0);
        SOLV_F4(sl.p3, a00, a01, f.c3, g.c3);
        SOLV_F4(sl.p4, a00, a01, f.c4, g.c4);
        SOLV_F4(sl.q0, a10, a11, f.c0, g.c0);
        SOLV_F4(sl.q3, a10, a11, f.c3, g.c3);
        SOLV_F4(sl.q4, a10, a11, f.c4, g.c4);
        #undef SOLV_F4
        mpz_abs(t1,g2); mpz_set_i128(t2,f.err); mpz_mul(num,t1,t2);
        mpz_abs(t1,f2); mpz_set_i128(t2,g.err); mpz_mul(t1,t1,t2); mpz_add(num,num,t1);
        mpz_mul_2exp(num,num,32); mpz_cdiv_q(q,num,ad);
        if (!mpz_fits_i128(q)) goto done_sl4;
        sl.e1 = mpz_get_i128(q) + 3;
        mpz_abs(t1,g1); mpz_set_i128(t2,f.err); mpz_mul(num,t1,t2);
        mpz_abs(t1,f1); mpz_set_i128(t2,g.err); mpz_mul(t1,t1,t2); mpz_add(num,num,t1);
        mpz_mul_2exp(num,num,32); mpz_cdiv_q(q,num,ad);
        if (!mpz_fits_i128(q)) goto done_sl4;
        sl.e2 = mpz_get_i128(q) + 3;
        i128 dx = i128_abs(sl.p3) + i128_abs(sl.p4) + sl.e1;
        i128 dy = i128_abs(sl.q3) + i128_abs(sl.q4) + sl.e2;
        if (dx < 4 * S_I128 && dy < 4 * S_I128) sl.valid = 1;
    }
done_sl4:
    mpz_clears(f1,f2,g1,g2,det,ad,a00,a01,a10,a11,t1,t2,num,q,NULL);
    return sl;
}

static inline int l4_slice_empty(const KL4Slice *sl) {
    if (!sl->valid) return 0;
    i128 dx = i128_abs(sl->p3) + i128_abs(sl->p4) + sl->e1;
    i128 dy = i128_abs(sl->q3) + i128_abs(sl->q4) + sl->e2;
    return (sl->p0 + dx < -S_I128) || (S_I128 < sl->p0 - dx) ||
           (sl->q0 + dy < -S_I128) || (S_I128 < sl->q0 - dy);
}

static inline KDA kda_substL4(KDA a, const KL4Slice *sl) {
    if (!sl->valid) return a;
    KDA r;
    r.c0 = a.c0 + safe_mul2_edivS(a.c1, sl->p0, a.c2, sl->q0);
    r.c1 = 0; r.c2 = 0;
    r.c3 = a.c3 + safe_mul2_edivS(a.c1, sl->p3, a.c2, sl->q3);
    r.c4 = a.c4 + safe_mul2_edivS(a.c1, sl->p4, a.c2, sl->q4);
    r.err = a.err + e5Cmul(i128_abs(a.c1), sl->e1) + e5Cmul(i128_abs(a.c2), sl->e2) + 4;
    return r;
}
static inline KDCA kdca_substL4(KDCA a, const KL4Slice *sl) {
    if (!sl->valid) return a;
    KDCA r = {kda_substL4(a.re, sl), kda_substL4(a.im, sl)};
    return r;
}

static inline void k_rect_dist(i128 x0, i128 x1, i128 y0, i128 y1, i128 *lo2, i128 *hi2) {
    i128 dxl = e5AbsLo(x0,x1), dyl = e5AbsLo(y0,y1), dxh = e5AbsHi(x0,x1), dyh = e5AbsHi(y0,y1);
    *lo2 = dxl*dxl + dyl*dyl; *hi2 = dxh*dxh + dyh*dyh;
}

static int k_check_prune_v3(unsigned cm, i128 d0N, i128 d0D, i128 rB1, i128 rB4, i128 rA4,
                            KE5Box B, uint64_t m0, uint64_t m1) {
    if ((m0 | m1) == 0) return 1;
    if (!(0 <= B.y0 && 0 < B.vr0 && 0 < B.yp0 && B.vr1 <= S_I128 && B.yp1 <= S_I128)) return 0;
    i128 r0 = e5Fmul(B.vr0, B.vr0), r1 = e5Cmul(B.vr1, B.vr1);
    i128 x0 = e5Fmul(B.yp0, B.yp0), x1 = e5Cmul(B.yp1, B.yp1);
    i128 rx0 = e5Fmul(r0, x0), rx1 = e5Cmul(r1, x1);
    if (15 * S_I128 <= 16 * rx0) return 1;

    i128 ux0, ux1, a1x0, a1x1, b1x0, b1x1, at4x0, at4x1, bt4x0, bt4x1;
    if (cm == 0) {
        ux0 = B.x0; ux1 = B.x1;
        a1x0 = S_I128 + B.x0; a1x1 = S_I128 + B.x1;
        b1x0 = x0 - B.x1; b1x1 = x1 - B.x0;
        at4x0 = r0 - B.x1; at4x1 = r1 - B.x0;
        bt4x0 = rx0 + B.x0; bt4x1 = rx1 + B.x1;
    } else if (cm == 1) {
        ux0 = x0 + B.x0; ux1 = x1 + B.x1;
        a1x0 = S_I128 + x0 + B.x0; a1x1 = S_I128 + x1 + B.x1;
        b1x0 = -B.x1; b1x1 = -B.x0;
        at4x0 = r0 - x1 - B.x1; at4x1 = r1 - x0 - B.x0;
        bt4x0 = x0 + rx0 + B.x0; bt4x1 = x1 + rx1 + B.x1;
    } else if (cm == 2) {
        ux0 = B.x0 - rx1; ux1 = B.x1 - rx0;
        a1x0 = S_I128 - rx1 + B.x0; a1x1 = S_I128 - rx0 + B.x1;
        b1x0 = x0 + rx0 - B.x1; b1x1 = x1 + rx1 - B.x0;
        at4x0 = r0 + rx0 - B.x1; at4x1 = r1 + rx1 - B.x0;
        bt4x0 = B.x0; bt4x1 = B.x1;
    } else {
        ux0 = r0 + B.x0; ux1 = r1 + B.x1;
        a1x0 = S_I128 + r0 + B.x0; a1x1 = S_I128 + r1 + B.x1;
        b1x0 = x0 - r1 - B.x1; b1x1 = x1 - r0 - B.x0;
        at4x0 = -B.x1; at4x1 = -B.x0;
        bt4x0 = r0 + rx0 + B.x0; bt4x1 = r1 + rx1 + B.x1;
    }

    i128 uLo2, uHi2; k_rect_dist(ux0, ux1, B.y0, B.y1, &uLo2, &uHi2);
    if (4 * S_I128 * S_I128 < uLo2) return 1;

    i128 a1Lo2, a1Hi2, b1Lo2, b1Hi2, at4Lo2, at4Hi2, bt4Lo2, bt4Hi2;
    k_rect_dist(a1x0, a1x1, B.y0, B.y1, &a1Lo2, &a1Hi2);
    k_rect_dist(b1x0, b1x1, -B.y1, -B.y0, &b1Lo2, &b1Hi2);
    k_rect_dist(at4x0, at4x1, -B.y1, -B.y0, &at4Lo2, &at4Hi2);
    k_rect_dist(bt4x0, bt4x1, B.y0, B.y1, &bt4Lo2, &bt4Hi2);

    i128 dMax = i128_max(i128_abs(r1 - x0), i128_abs(r0 - x1));
    if (d0N > 0 && d0D > 0 &&
        dMax * d0D <= d0N * S_I128 &&
        b1Hi2 * d0D * d0D <= 100 * d0N * d0N * S_I128 * S_I128) return 1;

    i128 rB1_2 = rB1 * rB1, rB4_2 = rB4 * rB4, rA4_2 = rA4 * rA4;
    if (cm == 0) {
        if ((rB1 > 0 && b1Hi2 <= rB1_2) || (rB4 > 0 && bt4Hi2 <= rB4_2) || (rA4 > 0 && at4Hi2 <= rA4_2)) return 1;
    } else if (cm == 1) {
        if (rB1 <= 0 || rB1_2 < b1Lo2 || (rA4 > 0 && at4Hi2 <= rA4_2 && at4Hi2 < b1Lo2)) return 1;
    } else if (cm == 2) {
        if (rB4 <= 0 || rB4_2 < bt4Lo2) return 1;
    } else {
        if (rA4 <= 0 || rA4_2 < at4Lo2 || (rB1 > 0 && b1Hi2 <= rB1_2 && b1Hi2 < at4Lo2)) return 1;
    }

    if (r0 <= 0 || x0 <= 0) return 0;

    int zc = (a1Lo2 <= 0) + (b1Lo2 <= 0) + (at4Lo2 <= 0) + (bt4Lo2 <= 0);
    if (zc >= 2) return 0;

    int may_poleL4 =
        (4 * a1Hi2 <= S_I128 * S_I128 && b1Lo2 > 0 && at4Lo2 > 0 && bt4Lo2 > 0) ||
        (4 * bt4Hi2 <= rx0 * rx0 && a1Lo2 > 0 && b1Lo2 > 0 && at4Lo2 > 0) ||
        (4 * at4Hi2 <= r0 * r0 && a1Lo2 > 0 && b1Lo2 > 0 && bt4Lo2 > 0) ||
        (4 * b1Hi2 <= x0 * x0 && a1Lo2 > 0 && at4Lo2 > 0 && bt4Lo2 > 0);

    int may_hg3 = (uLo2 > 0) && (a1Hi2 < at4Lo2 || b1Hi2 < a1Lo2 || at4Hi2 < a1Lo2 || bt4Hi2 < a1Lo2);

    if (!may_poleL4 && !may_hg3) return 0;

    {
        double Sd = (double)S_N_U64, S2d = Sd * Sd;
        double vr0d = (double)B.vr0 / Sd, vr1d = (double)B.vr1 / Sd;
        double yp0d = (double)B.yp0 / Sd, yp1d = (double)B.yp1 / Sd;
        double r0d = (double)r0 / Sd, r1d = (double)r1 / Sd;
        double x0d = (double)x0 / Sd, x1d = (double)x1 / Sd;
        double rx0d = (double)rx0 / Sd;
        double uLod = sqrt((double)uLo2 / S2d), uHid = sqrt((double)uHi2 / S2d);
        double a1Lod = sqrt((double)a1Lo2 / S2d), a1Hid = sqrt((double)a1Hi2 / S2d);
        double b1Lod = sqrt((double)b1Lo2 / S2d), b1Hid = sqrt((double)b1Hi2 / S2d);
        double at4Lod = sqrt((double)at4Lo2 / S2d), at4Hid = sqrt((double)at4Hi2 / S2d);
        double bt4Lod = sqrt((double)bt4Lo2 / S2d), bt4Hid = sqrt((double)bt4Hi2 / S2d);
        double vr0_3 = vr0d * r0d, vr1_3 = vr1d * r1d;
        double y0_3 = yp0d * x0d, y1_3 = yp1d * x1d;
        double y0_5 = y0_3 * x0d, y1_5 = y1_3 * x1d;
        double y0_6 = y0_3 * y0_3;
        double m5Max = y1_3 / ((1.0 + x0d) * (1.0 + x0d));
        int pass_fast = 0;

        if (may_poleL4 && vr0_3 > 0 && y0_5 > 0 && y0_6 > 0 && rx0d > 0) {
            double u32Max = uHid * sqrt(uHid);
            double c1Hi = (a1Lod > 0) ? pow(a1Lod, -1.5) : 1e300;
            double c2Hi = (b1Lod > 0) ? pow(b1Lod, -1.5) : 1e300;
            double c3Hi = (at4Lod > 0) ? pow(at4Lod, -1.5) : 1e300;
            double c4Hi = (bt4Lod > 0) ? pow(bt4Lod, -1.5) : 1e300;
            double wReLo = 1.0 - y1_3 * vr1_3;
            double wImLo = (B.vr1 < B.yp0) ? (y0_3 - vr1_3) : ((B.yp1 < B.vr0) ? (vr0_3 - y1_3) : 0.0);
            if (!pass_fast && 2.0 * a1Hid <= 1.01 && b1Lo2 > 0 && at4Lo2 > 0 && bt4Lo2 > 0 && wReLo > 0) {
                double p3 = a1Hid * sqrt(a1Hid);
                double epsG = p3 * (y1_5 * c2Hi + m5Max + c3Hi + y1_5 * c4Hi + m5Max / vr0_3);
                double epsQ = p3 * u32Max * (y1_3 * c2Hi + (y1_3 * c4Hi + c3Hi) / r0d);
                double qP = epsQ + 2.5 * a1Hid;
                if (0.95 * 2.0 * (qP + epsG + epsG * qP) < wReLo) pass_fast = 1;
            }
            if (!pass_fast && 2.0 * bt4Hid <= 1.01 * rx0d && a1Lo2 > 0 && b1Lo2 > 0 && at4Lo2 > 0 && wReLo > 0) {
                double p3 = bt4Hid * sqrt(bt4Hid);
                double epsG = p3 * (c1Hi + y1_5 * c2Hi + m5Max + c3Hi + m5Max / vr0_3) / y0_5;
                double epsQ = p3 * u32Max * ((y1_3 * c2Hi + c1Hi) / vr0d + c3Hi / vr0_3) / y0_6;
                double qP = epsQ + 2.5 * (bt4Hid / rx0d);
                if (0.95 * 2.0 * (qP + epsG + epsG * qP) < wReLo) pass_fast = 1;
            }
            if (!pass_fast && 2.0 * at4Hid <= 1.01 * r0d && a1Lo2 > 0 && b1Lo2 > 0 && bt4Lo2 > 0 && wImLo > 0) {
                double p3 = at4Hid * sqrt(at4Hid);
                double epsG = p3 * (c1Hi + y1_5 * c2Hi + m5Max + y1_5 * c4Hi + m5Max / vr0_3);
                double epsQ = p3 * u32Max * ((y1_3 * c2Hi + c1Hi) / vr0d + y1_3 * c4Hi / vr0_3);
                double qP = epsQ + 2.5 * (at4Hid / r0d);
                if (0.95 * 2.0 * (qP + epsG + epsG * qP) < wImLo) pass_fast = 1;
            }
            if (!pass_fast && 2.0 * b1Hid <= 1.01 * x0d && a1Lo2 > 0 && at4Lo2 > 0 && bt4Lo2 > 0 && wImLo > 0) {
                double p3 = b1Hid * sqrt(b1Hid);
                double epsG = p3 * (c1Hi + m5Max + c3Hi + y1_5 * c4Hi + m5Max / vr0_3) / y0_5;
                double epsQ = p3 * u32Max * (c1Hi + (y1_3 * c4Hi + c3Hi) / r0d) / y0_6;
                double qP = epsQ + 2.5 * (b1Hid / x0d);
                if (0.95 * 2.0 * (qP + epsG + epsG * qP) < wImLo) pass_fast = 1;
            }
        }
        if (!pass_fast && may_hg3) {
            double h1Lo = (a1Hid > 0) ? pow(a1Hid, -2.5) : 0, h1Hi = (a1Lod > 0) ? pow(a1Lod, -2.5) : 1e300;
            double h2Lo = (b1Hid > 0) ? y0_5 * pow(b1Hid, -2.5) : 0, h2Hi = (b1Lod > 0) ? y1_5 * pow(b1Lod, -2.5) : 1e300;
            double h3Lo = (at4Hid > 0) ? pow(at4Hid, -2.5) : 0, h3Hi = (at4Lod > 0) ? pow(at4Lod, -2.5) : 1e300;
            double h4Lo = (bt4Hid > 0) ? y0_5 * pow(bt4Hid, -2.5) : 0, h4Hi = (bt4Lod > 0) ? y1_5 * pow(bt4Lod, -2.5) : 1e300;
            int dom = 0;
            if (b1Lo2 > 0 && at4Lo2 > 0 && bt4Lo2 > 0 && 0.95 * (h2Hi + h3Hi + h4Hi) < h1Lo) dom = 1;
            else if (a1Lo2 > 0 && at4Lo2 > 0 && bt4Lo2 > 0 && 0.95 * (h1Hi + h3Hi + h4Hi) < h2Lo) dom = 2;
            else if (a1Lo2 > 0 && b1Lo2 > 0 && bt4Lo2 > 0 && 0.95 * (h1Hi + h2Hi + h4Hi) < h3Lo) dom = 3;
            else if (a1Lo2 > 0 && b1Lo2 > 0 && at4Lo2 > 0 && 0.95 * (h1Hi + h2Hi + h3Hi) < h4Lo) dom = 4;
            if (dom > 0) {
                double SpMin = 1.0 + x0d, SpMax = 1.0 + x1d + m5Max;
                double c1Lo = pow(a1Hid, -1.5), c1Hi = (a1Lod > 0) ? pow(a1Lod, -1.5) : 1e300;
                double c2Lo = y0_5 * pow(b1Hid, -1.5), c2Hi = (b1Lod > 0) ? y1_5 * pow(b1Lod, -1.5) : 1e300;
                double c3vLo = r0d * pow(at4Hid, -1.5), c3vHi = (at4Lod > 0) ? r1d * pow(at4Lod, -1.5) : 1e300;
                double c4vLo = r0d * y0_5 * pow(bt4Hid, -1.5), c4vHi = (bt4Lod > 0) ? r1d * y1_5 * pow(bt4Lod, -1.5) : 1e300;
                double m5Ovr = m5Max / vr0d, C0Max = sqrt(r1d * r1d + 1.0 / r0d);
                double GqLo = 0, diffLo = 0, ratioLo = 0;
                if (dom == 1) {
                    double rg1 = c2Hi + m5Max, rg4v = c3vHi + c4vHi + m5Ovr, rg4 = vr1d * rg4v;
                    GqLo = r0d * c1Lo - r1d * rg1 - rg4v; diffLo = c1Lo - rg1 - rg4;
                    double p3 = pow(a1Hid, 1.5), rQ = r1d * y1_3 * pow(b1Lod, -1.5) + pow(at4Lod, -1.5) + y1_3 * pow(bt4Lod, -1.5);
                    double nr = r0d - p3 * (r1d * rg1 + rg4v), dr = r1d + p3 * rQ;
                    if (nr > 0 && dr > 0) ratioLo = nr / dr;
                } else if (dom == 2) {
                    double rg1 = c1Hi + m5Max, rg4v = c3vHi + c4vHi + m5Ovr, rg4 = vr1d * rg4v;
                    GqLo = r0d * c2Lo - r1d * rg1 - rg4v; diffLo = c2Lo - rg1 - rg4;
                    double p3 = pow(b1Hid, 1.5), rQ = r1d * pow(a1Lod, -1.5) + pow(at4Lod, -1.5) + y1_3 * pow(bt4Lod, -1.5);
                    double nr = r0d * y0_5 - p3 * (r1d * rg1 + rg4v), dr = r1d * y1_3 + p3 * rQ;
                    if (nr > 0 && dr > 0) ratioLo = nr / dr;
                } else if (dom == 3) {
                    double rg1 = c1Hi + c2Hi + m5Max, rg4v = c4vHi + m5Ovr;
                    GqLo = c3vLo - r1d * rg1 - rg4v; diffLo = vr0d * c3vLo - rg1 - vr1d * rg4v;
                    double p3 = pow(at4Hid, 1.5), rQ = r1d * (y1_3 * pow(b1Lod, -1.5) + pow(a1Lod, -1.5)) + y1_3 * pow(bt4Lod, -1.5);
                    double nr = r0d - p3 * (r1d * rg1 + rg4v), dr = 1.0 + p3 * rQ;
                    if (nr > 0 && dr > 0) ratioLo = nr / dr;
                } else {
                    double rg1 = c1Hi + c2Hi + m5Max, rg4v = c3vHi + m5Ovr;
                    GqLo = c4vLo - r1d * rg1 - rg4v; diffLo = vr0d * c4vLo - rg1 - vr1d * rg4v;
                    double p3 = pow(bt4Hid, 1.5), rQ = r1d * (y1_3 * pow(b1Lod, -1.5) + pow(a1Lod, -1.5)) + pow(at4Lod, -1.5);
                    double nr = r0d * y0_5 - p3 * (r1d * rg1 + rg4v), dr = y1_3 + p3 * rQ;
                    if (nr > 0 && dr > 0) ratioLo = nr / dr;
                }
                if (GqLo > 0 && diffLo > 0 && ratioLo > 0) {
                    double tau3Lo = GqLo / (SpMax * C0Max);
                    double E2Lo = 1.0 + cbrt(tau3Lo * tau3Lo), ELo = sqrt(E2Lo);
                    if (uHid > 0 && ELo > 0) {
                        double f0wBr = ratioLo / uHid - 1.0 / E2Lo;
                        if (f0wBr > 0) {
                            double F0wLo = (tau3Lo / ELo) * f0wBr, MtotLo = SpMin * E2Lo;
                            double F1zLo = pow(uLod, 1.5) * diffLo / sqrt(1.0 + r1d * r1d * r1d);
                            double OmMax = m5Max * m5Max * (1.0 + x1d) * (1.0 - x0d) * (1.0 - x0d);
                            if (0.95 * OmMax < MtotLo * F0wLo * F1zLo) pass_fast = 1;
                        }
                    }
                }
            }
        }
        if (!pass_fast) return 0;
    }

    mpz_t mdN, mdD, mr1, mr4, mrA; mpz_inits(mdN, mdD, mr1, mr4, mrA, NULL);
    mpz_set_i128(mdN, d0N); mpz_set_i128(mdD, d0D);
    mpz_set_i128(mr1, rB1); mpz_set_i128(mr4, rB4); mpz_set_i128(mrA, rA4);
    GE5Box GB; gbox_init(&GB); ke5box_to_ge5box(&B, &GB);
    int res = big_e5CartCheckPrune(cm, mdN, mdD, mr1, mr4, mrA, &GB, m0, m1);
    gbox_clear(&GB); mpz_clears(mdN, mdD, mr1, mr4, mrA, NULL);
    return res;
}

static inline i128 big_sqrt_ceil_sq2(i128 a, i128 b) {
    mpz_t ma, mb, s, r, rem;
    mpz_inits(ma, mb, s, r, rem, NULL);
    mpz_set_i128(ma, a); mpz_mul(ma, ma, ma);
    mpz_set_i128(mb, b); mpz_mul(mb, mb, mb);
    mpz_add(s, ma, mb);
    if (mpz_sgn(s) <= 0) { mpz_clears(ma, mb, s, r, rem, NULL); return 0; }
    mpz_sqrtrem(r, rem, s);
    if (mpz_sgn(rem) > 0) mpz_add_ui(r, r, 1);
    i128 out = mpz_fits_i128(r) ? mpz_get_i128(r) : (g_ov_flag = 1, 0);
    mpz_clears(ma, mb, s, r, rem, NULL);
    return out;
}

static inline i128 big_sqrt_floor_sq2(i128 a, i128 b) {
    mpz_t ma, mb, s, r;
    mpz_inits(ma, mb, s, r, NULL);
    mpz_set_i128(ma, a); mpz_mul(ma, ma, ma);
    mpz_set_i128(mb, b); mpz_mul(mb, mb, mb);
    mpz_add(s, ma, mb);
    if (mpz_sgn(s) <= 0) { mpz_clears(ma, mb, s, r, NULL); return 0; }
    mpz_sqrt(r, s);
    i128 out = mpz_fits_i128(r) ? mpz_get_i128(r) : (g_ov_flag = 1, 0);
    mpz_clears(ma, mb, s, r, NULL);
    return out;
}

static inline i128 big_cdiv_mulS(i128 num, i128 den) {
    if (den <= 0) { g_ov_flag = 1; return 0; }
    mpz_t mn, md, q; mpz_inits(mn, md, q, NULL);
    mpz_set_i128(mn, num); mpz_mul_2exp(mn, mn, 32);
    mpz_set_i128(md, den);
    mpz_cdiv_q(q, mn, md);
    i128 out = mpz_fits_i128(q) ? mpz_get_i128(q) : (g_ov_flag = 1, 0);
    mpz_clears(mn, md, q, NULL);
    return out;
}

static inline void cmulS(i128 ar, i128 ai, i128 br, i128 bi, i128 *or_, i128 *oi) {
    *or_ = safe_mul2_edivS(ar, br, -ai, bi);
    *oi  = safe_mul2_edivS(ar, bi, ai, br);
}

static int kda_inv_nohint(KDA a, KDA *out) {
    i128 r = kda_rad(a);
    if (a.c0 <= r || a.c0 <= 0) return 0;
    i128 qHi = big_cdiv_mulS(r, a.c0);
    if (qHi >= S_I128 || g_ov_flag) return 0;
    i128 omqLo = S_I128 - qHi;
    mpz_t num, den, q; mpz_inits(num, den, q, NULL);
    mpz_set_ui(num, 1); mpz_mul_2exp(num, num, 64);
    mpz_set_i128(den, a.c0); mpz_fdiv_q(q, num, den);
    i128 inv0 = mpz_fits_i128(q) ? mpz_get_i128(q) : (g_ov_flag = 1, 0);
    mpz_clears(num, den, q, NULL);
    if (g_ov_flag) return 0;
    i128 d1 = -safe_mul_edivS(inv0, inv0);
    i128 q2 = e5Cmul(qHi, qHi);
    i128 remQ = big_cdiv_mulS(q2, omqLo);
    i128 err = e5Cmul(inv0 + 1, remQ) + e5Cmul(i128_abs(d1) + 2 * edivS(inv0) + 4, a.err) + e5Cmul(2, r) + 12;
    *out = (KDA){inv0, safe_mul_edivS(d1,a.c1), safe_mul_edivS(d1,a.c2), safe_mul_edivS(d1,a.c3), safe_mul_edivS(d1,a.c4), err};
    return !g_ov_flag;
}

static int kda_pow23_nohint(KDA a, KDA *out) {
    i128 r = kda_rad(a);
    if (a.c0 <= r || a.c0 <= 0) return 0;
    i128 qHi = big_cdiv_mulS(r, a.c0);
    if (qHi >= S_I128 || g_ov_flag) return 0;
    i128 omqLo = S_I128 - qHi;
    mpz_t n0, b0z, b1z, t, den, q; mpz_inits(n0, b0z, b1z, t, den, q, NULL);
    mpz_set_i128(n0, a.c0); mpz_mul(n0, n0, n0); mpz_mul_2exp(n0, n0, 32);
    big_fastCbrtFloor(b0z, n0);
    mpz_add_ui(b1z, b0z, 1); mpz_mul(t, b1z, b1z); mpz_mul(t, t, b1z);
    if (mpz_cmp(t, n0) < 0) { mpz_clears(n0, b0z, b1z, t, den, q, NULL); return 0; }
    i128 base = mpz_fits_i128(b0z) ? mpz_get_i128(b0z) : (g_ov_flag = 1, 0);
    mpz_mul_ui(t, b0z, 2); mpz_mul_2exp(t, t, 32);
    mpz_set_i128(den, a.c0); mpz_mul_ui(den, den, 3);
    mpz_fdiv_q(q, t, den);
    i128 d1 = mpz_fits_i128(q) ? mpz_get_i128(q) : (g_ov_flag = 1, 0);
    mpz_set_i128(t, omqLo); mpz_mul(t, t, t); mpz_mul_2exp(t, t, 32);
    big_fastCbrtFloor(b0z, t);
    i128 omq23Lo = mpz_get_i128(b0z);
    mpz_clears(n0, b0z, b1z, t, den, q, NULL);
    if (g_ov_flag) return 0;
    i128 remQ = S_I128 - ediv_pos(2 * qHi, 3) - omq23Lo;
    if (remQ < 0) remQ = 0;
    i128 err = e5Cmul(base + 2, remQ) + e5Cmul(d1 + 2, a.err) + e5Cmul(2, r) + 16;
    *out = (KDA){base, safe_mul_edivS(d1,a.c1), safe_mul_edivS(d1,a.c2), safe_mul_edivS(d1,a.c3), safe_mul_edivS(d1,a.c4), err};
    return !g_ov_flag;
}

static int kda_sqrt_nohint(KDA a, KDA *out) {
    i128 r = kda_rad(a);
    if (a.c0 <= r || a.c0 <= 0) return 0;
    i128 qHi = big_cdiv_mulS(r, a.c0);
    if (qHi >= S_I128 || g_ov_flag) return 0;
    i128 omqLo = S_I128 - qHi;
    mpz_t n0, b0z, b1z, t, den, q; mpz_inits(n0, b0z, b1z, t, den, q, NULL);
    mpz_set_i128(n0, a.c0); mpz_mul_2exp(n0, n0, 32);
    big_fastSqrtFloor(b0z, n0);
    mpz_add_ui(b1z, b0z, 1); mpz_mul(t, b1z, b1z);
    if (mpz_sgn(b0z) <= 0 || mpz_cmp(t, n0) < 0) { mpz_clears(n0, b0z, b1z, t, den, q, NULL); return 0; }
    i128 base = mpz_fits_i128(b0z) ? mpz_get_i128(b0z) : (g_ov_flag = 1, 0);
    if (base <= 0 || g_ov_flag) { mpz_clears(n0, b0z, b1z, t, den, q, NULL); return 0; }
    mpz_set_ui(t, 1); mpz_mul_2exp(t, t, 64);
    mpz_mul_ui(den, b0z, 2); mpz_fdiv_q(q, t, den);
    i128 d1 = mpz_fits_i128(q) ? mpz_get_i128(q) : (g_ov_flag = 1, 0);
    mpz_clears(n0, b0z, b1z, t, den, q, NULL);
    if (g_ov_flag) return 0;
    i128 omq12Lo = e5SqrtFloorN(omqLo * S_I128);
    i128 remQ = S_I128 - ediv2(qHi) - omq12Lo;
    if (remQ < 0) remQ = 0;
    i128 err = e5Cmul(base + 2, remQ) + e5Cmul(d1 + 2, a.err) + e5Cmul(2, r) + 16;
    *out = (KDA){base, safe_mul_edivS(d1,a.c1), safe_mul_edivS(d1,a.c2), safe_mul_edivS(d1,a.c3), safe_mul_edivS(d1,a.c4), err};
    return !g_ov_flag;
}

static int kda_cbrt_nohint(KDA a, KDA *out) {
    i128 r = kda_rad(a);
    if (a.c0 <= r || a.c0 <= 0) return 0;
    i128 qHi = big_cdiv_mulS(r, a.c0);
    if (qHi >= S_I128 || g_ov_flag) return 0;
    i128 omqLo = S_I128 - qHi;
    mpz_t n0, b0z, b1z, t, den, q; mpz_inits(n0, b0z, b1z, t, den, q, NULL);
    mpz_set_i128(n0, a.c0); mpz_mul_2exp(n0, n0, 64);
    big_fastCbrtFloor(b0z, n0);
    mpz_add_ui(b1z, b0z, 1); mpz_mul(t, b1z, b1z); mpz_mul(t, t, b1z);
    if (mpz_cmp(t, n0) < 0) { mpz_clears(n0, b0z, b1z, t, den, q, NULL); return 0; }
    i128 base = mpz_fits_i128(b0z) ? mpz_get_i128(b0z) : (g_ov_flag = 1, 0);
    mpz_mul_2exp(t, b0z, 32);
    mpz_set_i128(den, a.c0); mpz_mul_ui(den, den, 3);
    mpz_fdiv_q(q, t, den);
    i128 d1 = mpz_fits_i128(q) ? mpz_get_i128(q) : (g_ov_flag = 1, 0);
    mpz_set_i128(t, omqLo); mpz_mul_2exp(t, t, 64);
    big_fastCbrtFloor(b0z, t);
    i128 omq13Lo = mpz_get_i128(b0z);
    mpz_clears(n0, b0z, b1z, t, den, q, NULL);
    if (g_ov_flag) return 0;
    i128 remQ = S_I128 - ediv_pos(qHi, 3) - omq13Lo;
    if (remQ < 0) remQ = 0;
    i128 err = e5Cmul(base + 2, remQ) + e5Cmul(d1 + 2, a.err) + e5Cmul(2, r) + 16;
    *out = (KDA){base, safe_mul_edivS(d1,a.c1), safe_mul_edivS(d1,a.c2), safe_mul_edivS(d1,a.c3), safe_mul_edivS(d1,a.c4), err};
    return !g_ov_flag;
}

static inline int kdca_cube_sum_nz(KDCA A, KDCA B) {
    if (kdca_hi(A) < kdca_lo(B) || kdca_hi(B) < kdca_lo(A)) return 1;
    if (!kdca_nonzero(kdca_add(A, B))) return 0;
    KDA halfNeg = {-ediv2(S_I128), 0,0,0,0, 0};
    KDA s3hPos  = {3719550787LL, 0,0,0,0, 1};
    KDA s3hNeg  = {-3719550787LL, 0,0,0,0, 1};
    KDCA w1 = {halfNeg, s3hPos}, w2 = {halfNeg, s3hNeg};
    if (!kdca_nonzero(kdca_add(A, kdca_mul(w1, B)))) return 0;
    return kdca_nonzero(kdca_add(A, kdca_mul(w2, B)));
}

typedef struct {
    KDCA a;
    i128 wr, wi, w2r, w2i, w3r, w3i, w5r, w5i;
    i128 qHi, omqLo, sOmq, RHi, eA;
} InvSqrtBase;

static KDCA build_pow_from_scalar(KDCA a, i128 p, i128 br, i128 bi, i128 dr, i128 di, i128 remQ, i128 RHi, i128 eA) {
    i128 d1r = ediv2(-(p * dr));
    i128 d1i = ediv2(-(p * di));
    i128 bAbs = big_sqrt_ceil_sq2(br, bi) + 4;
    i128 dAbs = big_sqrt_ceil_sq2(d1r, d1i) + 4;
    i128 bSc    = e5Cmul(bAbs, p * 256 + 16);
    i128 bAbsHi = bAbs + bSc + 16;
    i128 errSc  = bSc + e5Cmul(dAbs, e5Cmul(RHi, (p + 2) * 256 + 16));
    i128 err    = e5Cmul(bAbsHi, remQ) + e5Cmul(dAbs, eA) + errSc + e5Cmul(16, RHi) + 32;
    i128 c1r, c1i, c2r, c2i, c3r, c3i, c4r, c4i;
    cmulS(d1r, d1i, a.re.c1, a.im.c1, &c1r, &c1i);
    cmulS(d1r, d1i, a.re.c2, a.im.c2, &c2r, &c2i);
    cmulS(d1r, d1i, a.re.c3, a.im.c3, &c3r, &c3i);
    cmulS(d1r, d1i, a.re.c4, a.im.c4, &c4r, &c4i);
    KDCA out = {{br, c1r, c2r, c3r, c4r, err}, {bi, c1i, c2i, c3i, c4i, err}};
    return out;
}

static int make_scalar_inv_sqrt(int upper, KDCA a, InvSqrtBase *out) {
    i128 c0r = a.re.c0, c0i = a.im.c0;
    i128 ac0Lo = big_sqrt_floor_sq2(c0r, c0i);
    if (ac0Lo <= 0 || g_ov_flag) return 0;
    i128 rr = kda_rad(a.re), ri = kda_rad(a.im);
    i128 RHi = big_sqrt_ceil_sq2(rr, ri);
    if (RHi >= ac0Lo || g_ov_flag) return 0;
    i128 qHi = big_cdiv_mulS(RHi, ac0Lo);
    if (qHi >= S_I128 - 100 || g_ov_flag) return 0;
    i128 omqLo = S_I128 - qHi;
    i128 sOmq = e5SqrtFloorN(omqLo * S_I128);
    if (sOmq <= 0) return 0;

    double p, q, x, y, r;                                    /* 1 / root(c0): the complex division by Smith's rule, two of its steps fused */
    root_of((double)c0r / (double)S_N_U64, (double)c0i / (double)S_N_U64, &p, &q);
    if (fabs(p) < fabs(q)) { r = p / q; y = FUSED(p, r, q); x = r / y; y = -1 / y; }
    else { r = q / p; x = FUSED(q, r, p); y = -r / x; x = 1 / x; }
    i128 wr = (i128)llround(x * (double)S_N_U64);
    i128 wi = (i128)llround(y * (double)S_N_U64);

    int ok_br = upper ? (wi < wr) : (0 < wr + wi);
    if (!ok_br) {
        wr = -wr; wi = -wi;
        ok_br = upper ? (wi < wr) : (0 < wr + wi);
        if (!ok_br) return 0;
    }
    i128 lim46 = ((i128)1 << 46);
    if (i128_abs(wr) >= lim46 || i128_abs(wi) >= lim46) return 0;

    mpz_t mwr, mwi, w2r, w2i, rr1, ri1, S3, norm2, lim, t1, t2;
    mpz_inits(mwr, mwi, w2r, w2i, rr1, ri1, S3, norm2, lim, t1, t2, NULL);
    mpz_set_i128(mwr, wr); mpz_set_i128(mwi, wi);
    mpz_mul(w2r, mwr, mwr); mpz_mul(t1, mwi, mwi); mpz_sub(w2r, w2r, t1);
    mpz_mul(w2i, mwr, mwi); mpz_mul_2exp(w2i, w2i, 1);
    mpz_set_i128(t1, c0r); mpz_mul(rr1, t1, w2r); mpz_set_i128(t2, c0i); mpz_mul(t2, t2, w2i); mpz_sub(rr1, rr1, t2);
    mpz_set_ui(S3, 1); mpz_mul_2exp(S3, S3, 96); mpz_sub(rr1, rr1, S3);
    mpz_set_i128(t1, c0r); mpz_mul(ri1, t1, w2i); mpz_set_i128(t2, c0i); mpz_mul(t2, t2, w2r); mpz_add(ri1, ri1, t2);
    mpz_mul(norm2, rr1, rr1); mpz_mul(t1, ri1, ri1); mpz_add(norm2, norm2, t1);
    mpz_set_ui(lim, 128); mpz_mul_2exp(lim, lim, 64); mpz_mul(lim, lim, lim);
    int ok_sc = (mpz_cmp(norm2, lim) <= 0);
    mpz_clears(mwr, mwi, w2r, w2i, rr1, ri1, S3, norm2, lim, t1, t2, NULL);
    if (!ok_sc) return 0;

    i128 w2r_s, w2i_s, w3r, w3i, w5r, w5i;
    cmulS(wr, wi, wr, wi, &w2r_s, &w2i_s);
    cmulS(w2r_s, w2i_s, wr, wi, &w3r, &w3i);
    cmulS(w3r, w3i, w2r_s, w2i_s, &w5r, &w5i);
    i128 eA = big_sqrt_ceil_sq2(a.re.err, a.im.err);
    if (g_ov_flag) return 0;
    *out = (InvSqrtBase){a, wr, wi, w2r_s, w2i_s, w3r, w3i, w5r, w5i, qHi, omqLo, sOmq, RHi, eA};
    return 1;
}

static KDCA inv_sqrt_pow1(const InvSqrtBase *b) {
    mpz_t num, den, q; mpz_inits(num, den, q, NULL);
    mpz_set_ui(num, 1); mpz_mul_2exp(num, num, 64);
    mpz_set_i128(den, b->sOmq); mpz_cdiv_q(q, num, den);
    i128 rem1 = mpz_fits_i128(q) ? (mpz_get_i128(q) - (S_I128 + ediv2(b->qHi))) : (g_ov_flag = 1, 0);
    mpz_clears(num, den, q, NULL);
    if (rem1 < 0) rem1 = 0;
    return build_pow_from_scalar(b->a, 1, b->wr, b->wi, b->w3r, b->w3i, rem1, b->RHi, b->eA);
}

static KDCA inv_sqrt_pow3(const InvSqrtBase *b) {
    mpz_t num, den, q; mpz_inits(num, den, q, NULL);
    mpz_set_ui(num, 1); mpz_mul_2exp(num, num, 96);
    mpz_set_i128(den, b->omqLo); mpz_set_i128(q, b->sOmq); mpz_mul(den, den, q);
    mpz_cdiv_q(q, num, den);
    i128 rem3 = mpz_fits_i128(q) ? (mpz_get_i128(q) - (S_I128 + b->qHi + ediv2(b->qHi))) : (g_ov_flag = 1, 0);
    mpz_clears(num, den, q, NULL);
    if (rem3 < 0) rem3 = 0;
    return build_pow_from_scalar(b->a, 3, b->w3r, b->w3i, b->w5r, b->w5i, rem3, b->RHi, b->eA);
}

static KDCA inv_sqrt_pow5(const InvSqrtBase *b) {
    i128 w7r, w7i;
    cmulS(b->w5r, b->w5i, b->w2r, b->w2i, &w7r, &w7i);
    mpz_t num, den, q; mpz_inits(num, den, q, NULL);
    mpz_set_ui(num, 1); mpz_mul_2exp(num, num, 128);
    mpz_set_i128(den, b->omqLo); mpz_mul(den, den, den);
    mpz_set_i128(q, b->sOmq); mpz_mul(den, den, q);
    mpz_cdiv_q(q, num, den);
    i128 rem5 = mpz_fits_i128(q) ? (mpz_get_i128(q) - (S_I128 + 2 * b->qHi + ediv2(b->qHi))) : (g_ov_flag = 1, 0);
    mpz_clears(num, den, q, NULL);
    if (rem5 < 0) rem5 = 0;
    return build_pow_from_scalar(b->a, 5, b->w5r, b->w5i, w7r, w7i, rem5, b->RHi, b->eA);
}

static int make_scalar_sqrt_u4(KDCA a, i128 *out_kr, i128 *out_ki, KDCA *out) {
    i128 c0r = a.re.c0, c0i = a.im.c0;
    i128 ac0Lo = big_sqrt_floor_sq2(c0r, c0i);
    if (ac0Lo <= 0 || g_ov_flag) return 0;
    i128 rr = kda_rad(a.re), ri = kda_rad(a.im);
    i128 RHi = big_sqrt_ceil_sq2(rr, ri);
    if (RHi >= ac0Lo || g_ov_flag) return 0;
    i128 qHi = big_cdiv_mulS(RHi, ac0Lo);
    if (qHi >= S_I128 - 100 || g_ov_flag) return 0;
    i128 omqLo = S_I128 - qHi;
    i128 sOmq = e5SqrtFloorN(omqLo * S_I128);
    if (sOmq <= 0) return 0;

    double x, y, h = 1.0 / sqrt(2.0);                        /* root(c0), as the root of -i c0 times (1 + i) / root(2) */
    root_of((double)c0i / (double)S_N_U64, -(double)c0r / (double)S_N_U64, &x, &y);
    i128 kr = (i128)llround((x * h - y * h) * (double)S_N_U64);
    i128 ki = (i128)llround((x * h + y * h) * (double)S_N_U64);
    i128 lim46 = ((i128)1 << 46);
    if (i128_abs(kr) >= lim46 || i128_abs(ki) >= lim46) return 0;

    mpz_t mkr, mki, kSq, kLoZ, er, ei, norm2, lim, num, den, q;
    mpz_inits(mkr, mki, kSq, kLoZ, er, ei, norm2, lim, num, den, q, NULL);
    mpz_set_i128(mkr, kr); mpz_set_i128(mki, ki);
    mpz_mul(kSq, mkr, mkr); mpz_mul(er, mki, mki); mpz_add(kSq, kSq, er);
    big_e5SqrtFloorN(kLoZ, kSq);
    if (mpz_sgn(kLoZ) <= 0 || !mpz_fits_i128(kLoZ)) {
        mpz_clears(mkr,mki,kSq,kLoZ,er,ei,norm2,lim,num,den,q,NULL); return 0;
    }
    i128 kLo = mpz_get_i128(kLoZ);
    mpz_mul(er, mkr, mkr); mpz_mul(ei, mki, mki); mpz_sub(er, er, ei);
    mpz_set_i128(num, c0r); mpz_mul_2exp(num, num, 32); mpz_sub(er, er, num);
    mpz_mul(ei, mkr, mki); mpz_mul_2exp(ei, ei, 1);
    mpz_set_i128(num, c0i); mpz_mul_2exp(num, num, 32); mpz_sub(ei, ei, num);
    mpz_mul(norm2, er, er); mpz_mul(num, ei, ei); mpz_add(norm2, norm2, num);
    mpz_set_ui(lim, 64); mpz_mul_2exp(lim, lim, 32); mpz_mul(lim, lim, lim);
    int ok = (mpz_cmp(norm2, lim) <= 0);
    i128 d1r = 0, d1i = 0, d1Abs = 0;
    if (ok) {
        mpz_mul_ui(den, kSq, 2);
        mpz_mul_2exp(num, mkr, 64); mpz_fdiv_q(q, num, den);
        d1r = mpz_fits_i128(q) ? mpz_get_i128(q) : (g_ov_flag = 1, 0);
        mpz_neg(num, mki); mpz_mul_2exp(num, num, 64); mpz_fdiv_q(q, num, den);
        d1i = mpz_fits_i128(q) ? mpz_get_i128(q) : (g_ov_flag = 1, 0);

        mpz_set_ui(num, 1); mpz_mul_2exp(num, num, 64);
        mpz_mul_ui(den, kLoZ, 2);
        mpz_cdiv_q(q, num, den);
        d1Abs = mpz_fits_i128(q) ? (mpz_get_i128(q) + 2) : (g_ov_flag = 1, 0);
    }
    mpz_clears(mkr, mki, kSq, kLoZ, er, ei, norm2, lim, num, den, q, NULL);
    if (!ok || g_ov_flag) return 0;

    i128 kAbs = big_sqrt_ceil_sq2(kr, ki) + 4;
    i128 rem1 = big_cdiv_mulS(S_I128, sOmq) - (S_I128 + ediv2(qHi));
    if (rem1 < 0) rem1 = 0;
    i128 kSc = big_cdiv_mulS(128, kLo);
    i128 eA  = e5Cmul(d1Abs, a.re.err + a.im.err);
    i128 err = e5Cmul(kAbs, ediv_pos(rem1 + 2, 3)) + kSc + e5Cmul(4, RHi) + eA + 32;
    i128 c1r, c1i, c2r, c2i, c3r, c3i, c4r, c4i;
    cmulS(d1r, d1i, a.re.c1, a.im.c1, &c1r, &c1i);
    cmulS(d1r, d1i, a.re.c2, a.im.c2, &c2r, &c2i);
    cmulS(d1r, d1i, a.re.c3, a.im.c3, &c3r, &c3i);
    cmulS(d1r, d1i, a.re.c4, a.im.c4, &c4r, &c4i);
    if (g_ov_flag) return 0;
    *out_kr = kr; *out_ki = ki;
    *out = (KDCA){{kr, c1r, c2r, c3r, c4r, err}, {ki, c1i, c2i, c3i, c4i, err}};
    return 1;
}

typedef struct {
    KDCA uC;
    KDA vrD, yD, rhoD, xD, y3D, y5D, vr3D, opxD, opVr2D, opVr6D, opY6D, m5D, SpD;
    int hasInvDen; KDA invSpOp6;
    InvSqrtBase bA1, bB1, bAt4, bBt4;
    KDCA iA1_3, iB1_3, iAt4_3, iBt4_3;
    KDCA y5B1_3, y5Bt4_3, y3B1_3, y3Bt4_3;
    i128 SpLo, SpHi, opVr6Lo, opVr6Hi;
    int smallU, yStar;
    KDCA kap3Disk;
    int haveKap; i128 kr, ki; KDCA kap, kap3;
    int p0, p1;
    int hasG2, hasG3;
    KDCA iA1, y3B1_1, iAt4, y3Bt4_1;
    KDA vr5, rho2, rho6, m5SqOp4, Sp5Op5;
    int hasFacBc; KDA facBc;
    KDCA iA1_5, y5B1_5, iAt4_5, y5Bt4_5;
    KDA spOp6Om;
} KSetup3;

static int k_build_setup_v3(unsigned cm, KE5Box B, KSetup3 *st) {
    memset(st, 0, sizeof(*st));
    if (!(0 <= B.y0 && 0 < B.vr0 && 0 < B.yp0 && B.vr1 <= S_I128 && B.yp1 <= S_I128)) return 0;
    g_ov_flag = 0;
    KDCA wC = {{e5Mid(B.x0,B.x1), e5Rad(B.x0,B.x1), 0,0,0,0},
               {e5Mid(B.y0,B.y1), 0, e5Rad(B.y0,B.y1), 0,0,0}};
    st->vrD = (KDA){e5Mid(B.vr0,B.vr1), 0,0, e5Rad(B.vr0,B.vr1), 0,0};
    st->yD  = (KDA){e5Mid(B.yp0,B.yp1), 0,0,0, e5Rad(B.yp0,B.yp1), 0};
    st->rhoD = kda_mul(st->vrD, st->vrD);
    st->xD   = kda_mul(st->yD, st->yD);
    st->y3D  = kda_mul(st->xD, st->yD);
    st->y5D  = kda_mul(st->y3D, st->xD);
    st->vr3D = kda_mul(st->rhoD, st->vrD);
    st->opxD = kda_add(kda_const(S_I128), st->xD);
    KDA opx2D = kda_mul(st->opxD, st->opxD), invOpx2;
    if (!kda_inv_nohint(opx2D, &invOpx2)) return 0;
    st->m5D = kda_mul(st->y3D, invOpx2);
    st->SpD = kda_add(st->opxD, st->m5D);
    st->SpLo = kda_lo(st->SpD); st->SpHi = kda_hi(st->SpD);
    if (!(0 < kda_lo(st->m5D) && 0 < st->SpLo)) return 0;

    KDA rxD = kda_mul(st->rhoD, st->xD);
    KDCA rA1, rB1, rAt4, rBt4;
    if (cm == 0) {
        st->uC = wC;
        rA1  = kdca_add(kdca_const1(), st->uC);
        rB1  = kdca_sub(kdca_of_real(st->xD), st->uC);
        rAt4 = kdca_sub(kdca_of_real(st->rhoD), st->uC);
        rBt4 = kdca_add(kdca_of_real(rxD), st->uC);
    } else if (cm == 1) {
        st->uC = kdca_add(kdca_of_real(st->xD), wC);
        rA1  = kdca_add(kdca_const1(), st->uC);
        rB1  = kdca_neg(wC);
        rAt4 = kdca_sub(kdca_of_real(st->rhoD), st->uC);
        rBt4 = kdca_add(kdca_of_real(rxD), st->uC);
    } else if (cm == 2) {
        st->uC = kdca_sub(wC, kdca_of_real(rxD));
        rA1  = kdca_add(kdca_const1(), st->uC);
        rB1  = kdca_sub(kdca_of_real(st->xD), st->uC);
        rAt4 = kdca_sub(kdca_of_real(st->rhoD), st->uC);
        rBt4 = wC;
    } else {
        st->uC = kdca_add(kdca_of_real(st->rhoD), wC);
        rA1  = kdca_add(kdca_const1(), st->uC);
        rB1  = kdca_sub(kdca_of_real(st->xD), st->uC);
        rAt4 = kdca_neg(wC);
        rBt4 = kdca_add(kdca_of_real(rxD), st->uC);
    }

    if (!make_scalar_inv_sqrt(1, rA1, &st->bA1) || !make_scalar_inv_sqrt(0, rB1, &st->bB1) ||
        !make_scalar_inv_sqrt(0, rAt4, &st->bAt4) || !make_scalar_inv_sqrt(1, rBt4, &st->bBt4)) return 0;
    if (g_ov_flag) return 0;

    st->iA1_3  = inv_sqrt_pow3(&st->bA1);
    st->iB1_3  = inv_sqrt_pow3(&st->bB1);
    st->iAt4_3 = inv_sqrt_pow3(&st->bAt4);
    st->iBt4_3 = inv_sqrt_pow3(&st->bBt4);
    st->opVr2D = kda_add(kda_const(S_I128), st->rhoD);
    st->opVr6D = kda_add(kda_const(S_I128), kda_mul(st->vr3D, st->vr3D));
    st->opY6D  = kda_add(kda_const(S_I128), kda_mul(st->y3D, st->y3D));
    st->hasInvDen = kda_inv_nohint(kda_mul(st->SpD, st->opVr6D), &st->invSpOp6);
    st->y5B1_3  = kdca_rscale(st->y5D, st->iB1_3);
    st->y5Bt4_3 = kdca_rscale(st->y5D, st->iBt4_3);
    st->y3B1_3  = kdca_rscale(st->y3D, st->iB1_3);
    st->y3Bt4_3 = kdca_rscale(st->y3D, st->iBt4_3);
    st->opVr6Lo = i128_max(S_I128, kda_lo(st->opVr6D));
    st->opVr6Hi = kda_hi(st->opVr6D);

    i128 urMax = kda_maxabs(st->uC.re), uiMax = kda_maxabs(st->uC.im);
    i128 uMax = big_sqrt_ceil_sq2(urMax, uiMax);
    i128 rx0 = e5Fmul(e5Fmul(B.vr0, B.vr0), e5Fmul(B.yp0, B.yp0));
    st->smallU = (100 * uMax <= rx0);
    st->yStar  = st->smallU && (85 * S_I128 <= 100 * B.yp0 && 100 * B.yp1 <= 92 * S_I128);
    st->kap3Disk = kdca_disk(e5Cmul(uMax, e5SqrtCeilN(uMax * S_I128)));
    if (make_scalar_sqrt_u4(st->uC, &st->kr, &st->ki, &st->kap)) {
        st->haveKap = 1; st->kap3 = kdca_mul(st->uC, st->kap);
    } else {
        st->haveKap = 0; st->kap = kdca_const1(); st->kap3 = st->kap3Disk;
    }

    st->p0 = (st->bBt4.qHi >= st->bA1.qHi && st->bBt4.qHi >= st->bB1.qHi && st->bBt4.qHi >= st->bAt4.qHi) ? 0 :
             (st->bA1.qHi  >= st->bB1.qHi && st->bA1.qHi  >= st->bAt4.qHi) ? 1 :
             (st->bB1.qHi  >= st->bAt4.qHi) ? 2 : 3;
    st->p1 = (st->p0 == 0) ? 1 : ((st->p0 == 1) ? 0 : ((st->p0 == 2) ? 3 : 2));
    return !g_ov_flag;
}

static void k_ensure_g2(KSetup3 *st) {
    if (st->hasG2) return;
    g_ov_flag = 0;
    st->iA1 = inv_sqrt_pow1(&st->bA1);
    KDCA iB1 = inv_sqrt_pow1(&st->bB1);
    st->iAt4 = inv_sqrt_pow1(&st->bAt4);
    KDCA iBt4 = inv_sqrt_pow1(&st->bBt4);
    st->y3B1_1 = kdca_rscale(st->y3D, iB1);
    st->y3Bt4_1 = kdca_rscale(st->y3D, iBt4);
    st->rho2 = kda_mul(st->rhoD, st->rhoD);
    KDA rho3 = kda_mul(st->rho2, st->rhoD);
    st->rho6 = kda_mul(rho3, rho3);
    st->vr5  = kda_mul(st->rho2, st->vrD);
    KDA opVr2_2 = kda_mul(st->opVr2D, st->opVr2D), opVr2_4 = kda_mul(opVr2_2, opVr2_2);
    st->m5SqOp4 = kda_mul(kda_mul(st->m5D, st->m5D), opVr2_4);
    KDA Sp2 = kda_mul(st->SpD, st->SpD), Sp5 = kda_mul(kda_mul(Sp2, Sp2), st->SpD);
    KDA opY6_2 = kda_mul(st->opY6D, st->opY6D), opY6_5 = kda_mul(kda_mul(opY6_2, opY6_2), st->opY6D);
    st->Sp5Op5 = kda_mul(Sp5, opY6_5);
    st->hasFacBc = kda_cbrt_nohint(st->Sp5Op5, &st->facBc);
    st->hasG2 = 1;
}

static void k_ensure_g3(KSetup3 *st) {
    if (st->hasG3) return;
    g_ov_flag = 0;
    st->iA1_5 = inv_sqrt_pow5(&st->bA1);
    st->y5B1_5 = kdca_rscale(st->y5D, inv_sqrt_pow5(&st->bB1));
    st->iAt4_5 = inv_sqrt_pow5(&st->bAt4);
    st->y5Bt4_5 = kdca_rscale(st->y5D, inv_sqrt_pow5(&st->bBt4));
    KDA omxD = kda_sub(kda_const(S_I128), st->xD);
    KDA OmD = kda_mul(kda_mul(kda_mul(st->m5D, st->m5D), st->opxD), kda_mul(omxD, omxD));
    KDA opVr6_2 = kda_mul(st->opVr6D, st->opVr6D), opVr6_4 = kda_mul(opVr6_2, opVr6_2);
    st->spOp6Om = kda_mul(kda_mul(st->SpD, opVr6_4), OmD);
    st->hasG3 = 1;
}

static int k_compute_tau2e_v3(int needED, int slValid, const KSetup3 *st, KDA Spt3_v,
                              KDA *tau2D, KDA *E2D, KDA *ED) {
    int aff_ok = 0;
    if (st->hasInvDen) {
        g_ov_flag = 0;
        KDA tau3D = kda_mul(Spt3_v, st->invSpOp6);
        if (!g_ov_flag && kda_pow23_nohint(tau3D, tau2D)) {
            *E2D = kda_add(kda_const(S_I128), *tau2D);
            if (!needED) { *ED = kda_const(0); aff_ok = 1; }
            else if (!g_ov_flag && kda_sqrt_nohint(*E2D, ED)) aff_ok = 1;
        }
    }
    if (!aff_ok) {
        g_ov_flag = 0;
        i128 sptLo = kda_lo(Spt3_v), sptHi = kda_hi(Spt3_v);
        i128 tau3Lo = (sptLo > 0) ? ediv_pos(sptLo * S_I128, e5Cmul(st->SpHi, st->opVr6Hi)) : 0;
        i128 tau3Hi = big_cdiv_mulS(sptHi, e5Fmul(st->SpLo, st->opVr6Lo));
        mpz_t t1, t2; mpz_inits(t1, t2, NULL);
        i128 t2Lo = 0, t2Hi = 0;
        if (tau3Lo > 0) {
            mpz_set_i128(t1, tau3Lo); mpz_mul(t1, t1, t1); mpz_mul_2exp(t1, t1, 32);
            big_e5CbrtFloorN(t2, t1);
            t2Lo = mpz_fits_i128(t2) ? mpz_get_i128(t2) : (g_ov_flag = 1, 0);
        }
        mpz_set_i128(t1, tau3Hi); mpz_mul(t1, t1, t1); mpz_mul_2exp(t1, t1, 32);
        big_e5CbrtCeilN(t2, t1);
        t2Hi = mpz_fits_i128(t2) ? mpz_get_i128(t2) : (g_ov_flag = 1, 0);
        i128 e2Lo = S_I128 + t2Lo, e2Hi = S_I128 + t2Hi;
        if (slValid) {
            *tau2D = (KDA){e5Mid(t2Lo, t2Hi), e5Rad(t2Lo, t2Hi), 0,0,0, 0};
            *E2D   = (KDA){e5Mid(e2Lo, e2Hi), e5Rad(e2Lo, e2Hi), 0,0,0, 0};
        } else {
            *tau2D = (KDA){e5Mid(t2Lo, t2Hi), 0,0,0,0, e5Rad(t2Lo, t2Hi)};
            *E2D   = (KDA){e5Mid(e2Lo, e2Hi), 0,0,0,0, e5Rad(e2Lo, e2Hi)};
        }
        if (needED) {
            mpz_set_i128(t1, e2Lo); mpz_mul_2exp(t1, t1, 32); big_e5SqrtFloorN(t2, t1);
            i128 eLo = mpz_fits_i128(t2) ? mpz_get_i128(t2) : (g_ov_flag = 1, 0);
            mpz_set_i128(t1, e2Hi); mpz_mul_2exp(t1, t1, 32); big_e5SqrtCeilN(t2, t1);
            i128 eHi = mpz_fits_i128(t2) ? mpz_get_i128(t2) : (g_ov_flag = 1, 0);
            *ED = (KDA){e5Mid(eLo, eHi), 0,0,0,0, e5Rad(eLo, eHi)};
        } else *ED = kda_const(0);
        mpz_clears(t1, t2, NULL);
    }
    return aff_ok;
}

static int k_check_g2_v3(KSetup3 *st, const KL4Slice *sl,
                         int sA1, int sB1, int sA4, int sB4, int vrBit, int s1, int s4, int db,
                         KDA Spt3_v, KDA tau2D, KDA E2D, KDCA g1_2, KDCA M0k_2, KDCA u_2, KDA M0re_2) {
    k_ensure_g2(st);
    g_ov_flag = 0;
    KDA vr3 = st->vr3D, vr_s = kda_sign(vrBit, st->vrD);
    KDA opVr6 = st->opVr6D, opVr2 = st->opVr2D, opY6 = st->opY6D;
    KDCA cy5 = {kda_const(S_I128), kda_sign(!db, st->y5D)};
    KDCA v3_cf0z = {kda_sign(s1, st->vr5), kda_sign(s4 ^ (!vrBit), kda_const(S_I128))};
    KDCA F0zh_0 = kdca_sub(kdca_mulI(kdca_rscale(kda_mul(opY6, Spt3_v), v3_cf0z)),
                           kdca_rscale(kda_mul(opVr6, vr3), kdca_mul(M0k_2, cy5)));
    KDCA F1z_0 = kdca_neg(kdca_add(kdca_mulI(kdca_of_real(kda_sign(s1, Spt3_v))), kdca_rscale(opVr6, g1_2)));
    KDCA Yh_0 = kdca_neg(kdca_add(kdca_rscale(kda_mul(st->SpD, E2D), F0zh_0),
                                  kdca_rscale(kda_mul(kda_mul(kda_mul(tau2D, st->SpD), opVr2), kda_mul(opY6, vr3)), F1z_0)));
    KDCA p1 = kdca_substL4(kdca_add(kdca_add(kdca_sign(sA1, st->iA1), kdca_sign(sB1, st->y3B1_1)), kdca_of_real(st->m5D)), sl);
    KDCA vr_p4v = kdca_substL4(kdca_add(kdca_of_real(st->m5D), kdca_rscale(st->vrD, kdca_add(kdca_sign(sA4, st->iAt4), kdca_sign(sB4, st->y3Bt4_1)))), sl);
    KDA spt_t2 = kda_mul(Spt3_v, tau2D);
    KDCA br_re_p = kdca_rscale(vr_s, kdca_sub(kdca_mulI(kdca_of_real(kda_sign(s1, spt_t2))), kdca_rscale(opVr6, p1)));
    KDCA br_im_p = kdca_mulI(kdca_sub(kdca_mulI(kdca_of_real(kda_sign(s4, spt_t2))), kdca_rscale(opVr6, vr_p4v)));
    KDCA br_P = kdca_sub(br_re_p, br_im_p);
    if (g_ov_flag) return 0;
    if (st->haveKap && kda_nonzero(M0re_2) && st->hasFacBc) {
        KDA facA_in = kda_mul(st->m5SqOp4, kda_mul(M0re_2, M0re_2));
        KDA facA;
        if (!g_ov_flag && kda_cbrt_nohint(facA_in, &facA)) {
            KDA facB = kda_mul(kda_mul(st->rho2, E2D), st->facBc);
            KDCA A_P = kdca_rscale(facA, Yh_0);
            KDCA B_P = kdca_rscale(kda_sign(!vrBit, facB), br_P);
            return (!g_ov_flag) && kdca_cube_sum_nz(A_P, B_P);
        }
    }
    g_ov_flag = 0;
    KDCA uYh = kdca_mul(u_2, Yh_0), uM0kYh = kdca_mul(kdca_mul(u_2, M0k_2), Yh_0);
    KDCA T1_0 = kdca_rscale(st->m5SqOp4, kdca_mul(kdca_sqr3(uM0kYh), uYh));
    KDA E6 = kda_mul(kda_mul(E2D, E2D), E2D);
    KDCA br3 = kdca_mul(kdca_sqr3(br_P), br_P);
    KDCA T2_0 = kdca_rscale(kda_sign(!vrBit, kda_mul(kda_mul(st->rho6, E6), st->Sp5Op5)), br3);
    if (g_ov_flag) return 0;
    if (kdca_hi(T1_0) < kdca_lo(T2_0) || kdca_hi(T2_0) < kdca_lo(T1_0)) return 1;
    return kdca_nonzero(kdca_add(T1_0, T2_0));
}

static int k_check_hg3_v3(KSetup3 *st, const KL4Slice *sl,
                          int sA1, int sB1, int sA4, int sB4, int vrBit, int s1, int s4, int db,
                          KDA Spt3_v, KDA E2D, KDA ED, KDCA g1_2, KDCA M0k_2, KDCA u_2, KDCA kap_2, KDCA kap3_2, KDA M0re_2) {
    k_ensure_g3(st);
    g_ov_flag = 0;
    int H_nz = (st->smallU && sA1 == sB1 && sA4 == sB4);
    if (!H_nz) {
        KDCA h1 = kdca_sub(kdca_sign(sB1, st->y5B1_5), kdca_sign(sA1, st->iA1_5));
        KDCA h4 = kdca_sub(kdca_sign(sA4, st->iAt4_5), kdca_sign(sB4, st->y5Bt4_5));
        H_nz = (!g_ov_flag) && kdca_nonzero(kdca_substL4(kdca_add(h1, kdca_sign(vrBit, kdca_mulI(h4))), sl));
    }
    if (!H_nz) return 0;
    KDA vr_s = kda_sign(vrBit, st->vrD), opVr6 = st->opVr6D;
    KDA E4 = kda_mul(E2D, E2D);
    KDCA b0 = {kda_const(S_I128), kda_sign(db, st->y3D)};
    KDCA vrC0s = {kda_sign(!s4, kda_const(S_I128)), kda_sign(s1 ^ vrBit, st->vr3D)};
    KDCA F1z_0 = kdca_neg(kdca_add(kdca_mulI(kdca_of_real(kda_sign(s1, Spt3_v))), kdca_rscale(opVr6, g1_2)));
    KDA S_d = kda_mul(st->SpD, E2D);
    KDA omFac = kda_mul(kda_mul(st->spOp6Om, vr_s), E4);
    #define TRY_KS(KS_VAL) ({ \
        g_ov_flag = 0; \
        KDA M_abs = kda_sign((KS_VAL), M0re_2); \
        KDA Mtot_P = kda_add(kda_mul(kda_mul(S_d, M_abs), kda_mul(ED, opVr6)), kda_mul(kda_mul(st->opY6D, Spt3_v), st->opVr2D)); \
        KDCA F0w_P = kdca_neg(kdca_rscale(Spt3_v, kdca_add( \
            kdca_rscale(kda_mul(kda_mul(st->opY6D, Spt3_v), E2D), kdca_mul(kdca_sign((KS_VAL), kap_2), vrC0s)), \
            kdca_rscale(kda_mul(kda_mul(M_abs, opVr6), vr_s), b0)))); \
        KDCA F1z_P = kdca_mul(kdca_sign((KS_VAL), kap3_2), F1z_0); \
        KDCA G3_P = kdca_add(kdca_mul(kdca_rscale(Mtot_P, F0w_P), F1z_P), kdca_of_real(kda_mul(omFac, kda_mul(M_abs, M_abs)))); \
        (!g_ov_flag) && kdca_nonzero(G3_P); \
    })
    #define TRY_REG0() ({ \
        g_ov_flag = 0; \
        KDCA Mtot_0 = kdca_add(kdca_rscale(kda_mul(S_d, kda_mul(ED, opVr6)), kdca_mul(st->kap3Disk, M0k_2)), \
                               kdca_of_real(kda_mul(kda_mul(st->opY6D, Spt3_v), st->opVr2D))); \
        KDCA F0w_0 = kdca_neg(kdca_rscale(Spt3_v, kdca_add( \
            kdca_rscale(kda_mul(kda_mul(st->opY6D, Spt3_v), E2D), vrC0s), \
            kdca_rscale(kda_mul(opVr6, vr_s), kdca_mul(kdca_mul(u_2, M0k_2), b0))))); \
        KDCA uM0k = kdca_mul(u_2, M0k_2); \
        KDCA G3_r0 = kdca_add(kdca_mul(kdca_mul(Mtot_0, F0w_0), F1z_0), kdca_rscale(omFac, kdca_mul(uM0k, M0k_2))); \
        (!g_ov_flag) && kdca_nonzero(G3_r0); \
    })
    if (st->haveKap && kda_nonzero(M0re_2)) {
        if (TRY_KS(M0re_2.c0 < 0)) return 1;
        return TRY_REG0();
    }
    if (TRY_REG0()) return 1;
    if (!st->haveKap) return 0;
    i128 mLo = kda_loS(M0re_2), mHi = kda_hiS(M0re_2);
    if (0 < mHi && !TRY_KS(0)) return 0;
    if (mLo < 0 && !TRY_KS(1)) return 0;
    return 1;
    #undef TRY_KS
    #undef TRY_REG0
}

static int k_check_l4_cancel(const KSetup3 *st, int sA1, int sB1, int sA4, int sB4, int vrBit, int eb, int db,
                             int which_pole, KDA *out_f1, KDA *out_f2, int *out_ov) {
    g_ov_flag = 0;
    KDCA W1 = {kda_const(S_I128), kda_sign(eb ^ vrBit, st->vr3D)};
    KDCA b0c = {kda_const(S_I128), kda_sign(!db, st->y3D)};
    KDCA W2 = kdca_mul(st->kap3, b0c);
    KDA vr3_s = kda_sign(vrBit, st->vr3D);
    KDCA P, G_p, G_r, Q_p, Q_r;
    if (which_pole == 0) {
        P = st->iBt4_3;
        G_p = kdca_mulI(kdca_of_real(kda_sign(sB4, kda_mul(st->vr3D, st->y5D))));
        KDCA g1 = kdca_add(kdca_add(kdca_sign(sA1, st->iA1_3), kdca_sign(sB1, st->y5B1_3)), kdca_of_real(st->m5D));
        KDCA g4_r = kdca_add(kdca_rscale(st->vr3D, kdca_sign(sA4, st->iAt4_3)), kdca_of_real(st->m5D));
        G_r = kdca_add(kdca_rscale(vr3_s, g1), kdca_mulI(g4_r));
        Q_p = kdca_neg(kdca_sign(vrBit, kdca_mulI(kdca_of_real(kda_sign(sB4, st->y3D)))));
        KDCA q1 = kdca_rscale(st->rhoD, kdca_sub(kdca_sign(sB1, st->y3B1_3), kdca_sign(sA1, st->iA1_3)));
        KDCA q4_r = kdca_neg(kdca_sign(sA4, st->iAt4_3));
        Q_r = kdca_sub(q1, kdca_sign(vrBit, kdca_mulI(q4_r)));
    } else if (which_pole == 1) {
        P = st->iA1_3;
        G_p = kdca_of_real(kda_sign(sA1, vr3_s));
        KDCA g1_r = kdca_add(kdca_sign(sB1, st->y5B1_3), kdca_of_real(st->m5D));
        KDCA g4 = kdca_add(kdca_rscale(st->vr3D, kdca_add(kdca_sign(sA4, st->iAt4_3), kdca_sign(sB4, st->y5Bt4_3))), kdca_of_real(st->m5D));
        G_r = kdca_add(kdca_rscale(vr3_s, g1_r), kdca_mulI(g4));
        Q_p = kdca_of_real(kda_neg(kda_sign(sA1, st->rhoD)));
        KDCA q1_r = kdca_rscale(st->rhoD, kdca_sign(sB1, st->y3B1_3));
        KDCA q4 = kdca_sub(kdca_sign(sB4, st->y3Bt4_3), kdca_sign(sA4, st->iAt4_3));
        Q_r = kdca_sub(q1_r, kdca_sign(vrBit, kdca_mulI(q4)));
    } else if (which_pole == 2) {
        P = st->iB1_3;
        G_p = kdca_of_real(kda_sign(sB1, kda_mul(vr3_s, st->y5D)));
        KDCA g1_r = kdca_add(kdca_sign(sA1, st->iA1_3), kdca_of_real(st->m5D));
        KDCA g4 = kdca_add(kdca_rscale(st->vr3D, kdca_add(kdca_sign(sA4, st->iAt4_3), kdca_sign(sB4, st->y5Bt4_3))), kdca_of_real(st->m5D));
        G_r = kdca_add(kdca_rscale(vr3_s, g1_r), kdca_mulI(g4));
        Q_p = kdca_of_real(kda_sign(sB1, kda_mul(st->rhoD, st->y3D)));
        KDCA q1_r = kdca_rscale(st->rhoD, kdca_neg(kdca_sign(sA1, st->iA1_3)));
        KDCA q4 = kdca_sub(kdca_sign(sB4, st->y3Bt4_3), kdca_sign(sA4, st->iAt4_3));
        Q_r = kdca_sub(q1_r, kdca_sign(vrBit, kdca_mulI(q4)));
    } else {
        P = st->iAt4_3;
        G_p = kdca_mulI(kdca_of_real(kda_sign(sA4, st->vr3D)));
        KDCA g1 = kdca_add(kdca_add(kdca_sign(sA1, st->iA1_3), kdca_sign(sB1, st->y5B1_3)), kdca_of_real(st->m5D));
        KDCA g4_r = kdca_add(kdca_rscale(st->vr3D, kdca_sign(sB4, st->y5Bt4_3)), kdca_of_real(st->m5D));
        G_r = kdca_add(kdca_rscale(vr3_s, g1), kdca_mulI(g4_r));
        Q_p = kdca_sign(vrBit, kdca_mulI(kdca_of_real(kda_sign(sA4, kda_const(S_I128)))));
        KDCA q1 = kdca_rscale(st->rhoD, kdca_sub(kdca_sign(sB1, st->y3B1_3), kdca_sign(sA1, st->iA1_3)));
        KDCA q4_r = kdca_sign(sB4, st->y3Bt4_3);
        Q_r = kdca_sub(q1, kdca_sign(vrBit, kdca_mulI(q4_r)));
    }
    KDCA Ct = kdca_mul(W1, G_p), Rt = kdca_mul(W1, G_r);
    KDCA Cm = kdca_mul(W2, Q_p), Rm = kdca_mul(W2, Q_r);
    KDA detC = kda_sub(kda_mul(Ct.re, Cm.im), kda_mul(Cm.re, Ct.im));
    KDA F1 = kda_add(kda_mul(detC, P.re), kda_sub(kda_mul(Ct.re, Rm.im), kda_mul(Cm.re, Rt.im)));
    KDA F2 = kda_add(kda_mul(kda_neg(detC), P.im), kda_sub(kda_mul(Ct.im, Rm.im), kda_mul(Cm.im, Rt.im)));
    if (out_f1) *out_f1 = F1;
    if (out_f2) *out_f2 = F2;
    if (out_ov) *out_ov = g_ov_flag;
    if (g_ov_flag) return 0;
    return kda_nonzero(F1) || kda_nonzero(F2) || k_check_L4_empty6(F1, F2);
}

static void k_tighten_re_elim(const KSetup3 *st, const KL4Slice *sl,
                              int sA1, int sB1, int sA4, int sB4, int vrBit, int eb, int db, int p0,
                              KDA *t3re_2, KDA *M0re_2) {
    g_ov_flag = 0;
    KDCA W1 = {kda_const(S_I128), kda_sign(eb ^ vrBit, st->vr3D)};
    KDCA b0c = {kda_const(S_I128), kda_sign(!db, st->y3D)};
    KDCA W2 = kdca_mul(st->kap3, b0c);
    KDA D_w = kda_substL4(kda_sub(kda_mul(W1.re, W2.im), kda_mul(W1.im, W2.re)), sl);
    if (g_ov_flag || !kda_nonzero(D_w)) return;
    KDA vr3_s = kda_sign(vrBit, st->vr3D), alpha, beta; KDCA Elim;
    if (p0 == 0) {
        alpha = kda_const(S_I128); beta = kda_mul(vr3_s, st->xD);
        KDA omrx = kda_sub(kda_const(S_I128), kda_mul(st->rhoD, st->xD));
        KDCA tA1 = kdca_rscale(kda_mul(vr3_s, omrx), kdca_sign(sA1, st->iA1_3));
        KDCA tB1 = kdca_rscale(kda_mul(vr3_s, st->opVr2D), kdca_sign(sB1, st->y5B1_3));
        KDCA tAt4 = kdca_mulI(kdca_rscale(kda_mul(st->vr3D, st->opxD), kdca_sign(sA4, st->iAt4_3)));
        KDCA tm5 = {kda_mul(vr3_s, st->m5D), st->m5D};
        Elim = kdca_add(kdca_add(tA1, tB1), kdca_add(tAt4, tm5));
    } else if (p0 == 1) {
        alpha = st->rhoD; beta = vr3_s;
        KDA omrx = kda_sub(kda_const(S_I128), kda_mul(st->rhoD, st->xD));
        KDCA tB1 = kdca_rscale(kda_mul(kda_mul(vr3_s, st->rhoD), st->opxD), kdca_sign(sB1, st->y3B1_3));
        KDCA tAt4 = kdca_mulI(kdca_rscale(kda_mul(st->vr3D, st->opVr2D), kdca_sign(sA4, st->iAt4_3)));
        KDCA tBt4 = kdca_neg(kdca_mulI(kdca_rscale(kda_mul(st->vr3D, omrx), kdca_sign(sB4, st->y3Bt4_3))));
        KDCA tm5 = {kda_mul(kda_mul(vr3_s, st->rhoD), st->m5D), kda_mul(st->rhoD, st->m5D)};
        Elim = kdca_add(kdca_add(tB1, tAt4), kdca_add(tBt4, tm5));
    } else if (p0 == 3) {
        alpha = kda_const(S_I128); beta = kda_neg(vr3_s);
        KDA xmr = kda_sub(st->xD, st->rhoD);
        KDCA tB1 = kdca_rscale(kda_mul(vr3_s, xmr), kdca_sign(sB1, st->y3B1_3));
        KDCA tA1 = kdca_rscale(kda_mul(vr3_s, st->opVr2D), kdca_sign(sA1, st->iA1_3));
        KDCA tBt4 = kdca_mulI(kdca_rscale(kda_mul(st->vr3D, st->opxD), kdca_sign(sB4, st->y3Bt4_3)));
        KDCA tm5 = {kda_mul(vr3_s, st->m5D), st->m5D};
        Elim = kdca_add(kdca_add(tB1, tA1), kdca_add(tBt4, tm5));
    } else {
        alpha = st->rhoD; beta = kda_neg(kda_mul(vr3_s, st->xD));
        KDA rmx = kda_sub(st->rhoD, st->xD);
        KDCA tAt4 = kdca_mulI(kdca_rscale(kda_mul(st->vr3D, rmx), kdca_sign(sA4, st->iAt4_3)));
        KDCA tA1 = kdca_rscale(kda_mul(kda_mul(vr3_s, st->rhoD), st->opxD), kdca_sign(sA1, st->iA1_3));
        KDCA tBt4 = kdca_mulI(kdca_rscale(kda_mul(st->vr3D, st->opVr2D), kdca_sign(sB4, st->y5Bt4_3)));
        KDCA tm5 = {kda_mul(kda_mul(vr3_s, st->rhoD), st->m5D), kda_mul(st->rhoD, st->m5D)};
        Elim = kdca_add(kdca_add(tAt4, tA1), kdca_add(tBt4, tm5));
    }
    KDA aDw = kda_mul(kda_substL4(alpha, sl), D_w), bDw = kda_neg(kda_mul(kda_substL4(beta, sl), D_w));
    KDCA W1s = kdca_substL4(W1, sl), W2s = kdca_substL4(W2, sl), Es = kdca_substL4(Elim, sl);
    KDA num_t3 = kda_mul(kda_substL4(st->opVr6D, sl), kdca_mul(W2s, Es).im);
    KDA w2sq = kda_add(kda_mul(W2s.re, W2s.re), kda_mul(W2s.im, W2s.im));
    KDA num_M0 = kda_mul(w2sq, kdca_mul(W1s, Es).im);
    KDA invA, invB; int sgnA = (aDw.c0 < 0);
    if (!g_ov_flag && kda_inv_nohint(kda_sign(sgnA, aDw), &invA)) {
        KDA cand = kda_mul(kda_sign(sgnA, num_t3), invA);
        if (!g_ov_flag && kda_rad(cand) < kda_rad(*t3re_2)) *t3re_2 = cand;
    }
    g_ov_flag = 0; int sgnB = (bDw.c0 < 0);
    if (kda_nonzero(bDw) && kda_inv_nohint(kda_sign(sgnB, bDw), &invB)) {
        KDA cand = kda_mul(kda_sign(sgnB, num_M0), invB);
        if (!g_ov_flag && kda_rad(cand) < kda_rad(*M0re_2)) *M0re_2 = cand;
    }
}

static void pack_push48(mpz_t acc, int *sh, i128 v) {
    u128 zz = (v >= 0) ? ((u128)v * 2ULL) : ((u128)(-v) * 2ULL - 1ULL);
    if (zz >= (u128)POW48_U64) { fprintf(stderr, "FATAL: 48-bit scalar overflow\n"); exit(9); }
    mpz_t t; mpz_init(t);
    mpz_set_ui(t, (uint64_t)zz);
    mpz_mul_2exp(t, t, (mp_bitcnt_t)(*sh));
    mpz_add(acc, acc, t);
    mpz_clear(t);
    *sh += 48;
}

static void pack_scalar_hints_mpz(const KSetup3 *st, int include_kap, mpz_t acc) {
    mpz_set_ui(acc, 0);
    int sh = 0;
    pack_push48(acc, &sh, st->bA1.wr);  pack_push48(acc, &sh, st->bA1.wi);
    pack_push48(acc, &sh, st->bB1.wr);  pack_push48(acc, &sh, st->bB1.wi);
    pack_push48(acc, &sh, st->bAt4.wr); pack_push48(acc, &sh, st->bAt4.wi);
    pack_push48(acc, &sh, st->bBt4.wr); pack_push48(acc, &sh, st->bBt4.wi);
    if (include_kap) { pack_push48(acc, &sh, st->kr); pack_push48(acc, &sh, st->ki); }
}

static char *mpz_to_hex_str(const mpz_t z) {
    char *raw = mpz_get_str(NULL, 16, z);
    size_t len = strlen(raw);
    char *out = (char *)malloc(len + 3);
    out[0] = '0'; out[1] = 'x'; memcpy(out + 2, raw, len + 1);
    free(raw);
    return out;
}

typedef struct {
    uint64_t kR[2], kM0[2], kM1[2];
    uint64_t kG2_0[2], kG3_0[2], kF_0[2];
    uint64_t kG2_1[2], kG3_1[2], kF_1[2];
    int nt2_0, ng2_0, ng3_0;
    int nt2_1, ng2_1, ng3_1;
} MaskEvalRes;

static void k_eval_masks_v3(KSetup3 *st, int useU5, const uint64_t mask[2], MaskEvalRes *res) {
    memset(res, 0, sizeof(*res));
    for (int grp = 0; grp < 32; grp++) {
        int base = grp * 4;
        uint64_t gbits = (mask[base >> 6] >> (base & 63)) & 0xFULL;
        if (!gbits) continue;
        int sg = grp >> 1, vrBit = grp & 1;
        int sA1 = (sg >> 3) & 1, sB1 = (sg >> 2) & 1, sA4 = (sg >> 1) & 1, sB4 = sg & 1;
        if (st->yStar && (sg == 10 || sg == 5)) {
            uint64_t b = gbits << (base & 63);
            res->kG2_0[base >> 6] |= b; res->kG3_0[base >> 6] |= b; res->kF_0[base >> 6] |= b;
            res->kG2_1[base >> 6] |= b; res->kG3_1[base >> 6] |= b; res->kF_1[base >> 6] |= b;
            continue;
        }
        g_ov_flag = 0;
        KDCA g1 = kdca_add(kdca_add(kdca_sign(sA1, st->iA1_3), kdca_sign(sB1, st->y5B1_3)), kdca_of_real(st->m5D));
        KDCA g4 = kdca_add(kdca_rscale(st->vr3D, kdca_add(kdca_sign(sA4, st->iAt4_3), kdca_sign(sB4, st->y5Bt4_3))), kdca_of_real(st->m5D));
        KDCA Gqv = kdca_add(kdca_rscale(kda_sign(vrBit, st->vr3D), g1), kdca_mulI(g4));
        if (g_ov_flag) continue;

        KDCA twoQp = {{0,0,0,0,0,0},{0,0,0,0,0,0}}; int have_twoQp = 0;
        for (int eb = 0; eb < 2; eb++) {
            uint64_t ebits = (gbits >> (eb * 2)) & 3ULL;
            if (!ebits) continue;
            g_ov_flag = 0;
            KDCA t3C = kdca_mul1I(Gqv, kda_sign(eb ^ vrBit, st->vr3D));
            if (!g_ov_flag && kda_nonzero(t3C.im)) {
                uint64_t b = ebits << ((base + eb * 2) & 63);
                res->kR[base>>6]|=b; res->kM0[base>>6]|=b; res->kM1[base>>6]|=b;
                res->kG2_0[base>>6]|=b; res->kG3_0[base>>6]|=b; res->kF_0[base>>6]|=b;
                res->kG2_1[base>>6]|=b; res->kG3_1[base>>6]|=b; res->kF_1[base>>6]|=b;
                continue;
            }
            if (!have_twoQp) {
                KDCA q1 = kdca_rscale(st->rhoD, kdca_sub(kdca_sign(sB1, st->y3B1_3), kdca_sign(sA1, st->iA1_3)));
                KDCA q4 = kdca_sub(kdca_sign(sB4, st->y3Bt4_3), kdca_sign(sA4, st->iAt4_3));
                twoQp = kdca_sub(q1, kdca_sign(vrBit, kdca_mulI(q4)));
                have_twoQp = 1;
            }
            for (int db = 0; db < 2; db++) {
                if (!(ebits & (1ULL << db))) continue;
                int idx = base + eb * 2 + db;
                uint64_t bbit = 1ULL << (idx & 63);
                g_ov_flag = 0;
                KDCA M0k = kdca_mul1I(twoQp, kda_sign(!db, st->y3D));
                KDCA M0 = st->haveKap ? kdca_mul(st->kap3, M0k) : kdca_mul(st->kap3Disk, M0k);
                if (g_ov_flag) continue;
                if (st->haveKap && (kda_nonzero(M0.im) || k_check_L4_empty6(t3C.im, M0.im))) {
                    res->kM0[idx>>6]|=bbit; res->kM1[idx>>6]|=bbit;
                    res->kG2_0[idx>>6]|=bbit; res->kG3_0[idx>>6]|=bbit; res->kF_0[idx>>6]|=bbit;
                    res->kG2_1[idx>>6]|=bbit; res->kG3_1[idx>>6]|=bbit; res->kF_1[idx>>6]|=bbit;
                    continue;
                }
                KL4Slice sl0 = st->haveKap ? k_make_L4_slice4(t3C.im, M0.im) : (KL4Slice){0,0,0,0,0,0,0,0,0};
                if (st->haveKap && l4_slice_empty(&sl0)) {
                    res->kM0[idx>>6]|=bbit; res->kM1[idx>>6]|=bbit;
                    res->kG2_0[idx>>6]|=bbit; res->kG3_0[idx>>6]|=bbit; res->kF_0[idx>>6]|=bbit;
                    res->kG2_1[idx>>6]|=bbit; res->kG3_1[idx>>6]|=bbit; res->kF_1[idx>>6]|=bbit;
                    continue;
                }

                res->nt2_0++;
                {
                    KDA t3re_2 = kda_substL4(t3C.re, &sl0), M0re_2 = kda_substL4(M0.re, &sl0);
                    KDCA M0k_2 = kdca_substL4(M0k, &sl0), u_2 = kdca_substL4(st->uC, &sl0);
                    KDCA g1_2 = kdca_substL4(g1, &sl0), kap_2 = kdca_substL4(st->kap, &sl0), kap3_2 = kdca_substL4(st->kap3, &sl0);
                    i128 tLo = kda_loS(t3re_2), tHi = kda_hiS(t3re_2);
                    int ok_g2 = 1, ok_g3 = 1, ok_any = 1;
                    for (int s4 = 0; s4 < 2 && (ok_g2 || ok_any); s4++) {
                        if (s4 ? !(tLo < 0) : !(0 < tHi)) continue;
                        int s1 = eb ^ s4;
                        KDA Spt3_v = kda_sign(s4, t3re_2), tau2D_f, E2D_f, ED_f;
                        int aff1 = k_compute_tau2e_v3(1, sl0.valid, st, Spt3_v, &tau2D_f, &E2D_f, &ED_f);
                        int r2_f = k_check_g2_v3(st, &sl0, sA1, sB1, sA4, sB4, vrBit, s1, s4, db, Spt3_v, tau2D_f, E2D_f, g1_2, M0k_2, u_2, M0re_2);
                        int r3_f = k_check_hg3_v3(st, &sl0, sA1, sB1, sA4, sB4, vrBit, s1, s4, db, Spt3_v, E2D_f, ED_f, g1_2, M0k_2, u_2, kap_2, kap3_2, M0re_2);
                        int r2_t2 = r2_f;
                        if (!aff1) {
                            KDA tau2D_0, E2D_0, ED_0;
                            if (k_compute_tau2e_v3(0, sl0.valid, st, Spt3_v, &tau2D_0, &E2D_0, &ED_0)) {
                                r2_t2 = k_check_g2_v3(st, &sl0, sA1, sB1, sA4, sB4, vrBit, s1, s4, db, Spt3_v, tau2D_0, E2D_0, g1_2, M0k_2, u_2, M0re_2);
                            }
                        }
                        if (!r2_t2) ok_g2 = 0;
                        if (!r3_f) ok_g3 = 0;
                        if (!r2_f && !r3_f) ok_any = 0;
                    }
                    if (ok_g2) { res->kG2_0[idx>>6] |= bbit; res->ng2_0++; }
                    if (ok_g3) { res->kG3_0[idx>>6] |= bbit; res->ng3_0++; }
                    if (ok_any) res->kF_0[idx>>6] |= bbit;
                }

                if (!useU5) continue;

                int k2a = 0, ov2a = 0;
                KL4Slice sl = sl0;
                if (st->haveKap) {
                    KDA f1a, f2a, f1b, f2b; int ovA = 0, ovB = 0;
                    if (k_check_l4_cancel(st, sA1, sB1, sA4, sB4, vrBit, eb, db, st->p0, &f1a, &f2a, &ovA)) k2a = 1;
                    else if (k_check_l4_cancel(st, sA1, sB1, sA4, sB4, vrBit, eb, db, st->p1, &f1b, &f2b, &ovB)) k2a = 1;
                    else if (ovA || ovB) ov2a = 1;
                    else if (k_check_L4_empty6(f1a, f1b) || k_check_L4_empty6(f1a, f2b) ||
                             k_check_L4_empty6(f2a, f1b) || k_check_L4_empty6(f2a, f2b)) k2a = 1;
                    else {
                        KDA cands[4][2] = {{f1a, f1b}, {f1a, f2b}, {f2a, f1b}, {f2a, f2b}};
                        for (int ci = 0; ci < 4; ci++) {
                            KL4Slice sl2 = k_make_L4_slice4(cands[ci][0], cands[ci][1]);
                            if (sl2.valid && (!sl.valid || (sl2.e1 + sl2.e2 < sl.e1 + sl.e2))) sl = sl2;
                        }
                        if (sl.valid && l4_slice_empty(&sl)) k2a = 1;
                    }
                }
                if (k2a) {
                    res->kM1[idx>>6]|=bbit; res->kG2_1[idx>>6]|=bbit; res->kG3_1[idx>>6]|=bbit; res->kF_1[idx>>6]|=bbit;
                    continue;
                }
                if (ov2a) continue;
                res->nt2_1++;
                {
                    KDA t3re_2 = kda_substL4(t3C.re, &sl), M0re_2 = kda_substL4(M0.re, &sl);
                    if (st->haveKap) {
                        k_tighten_re_elim(st, &sl, sA1, sB1, sA4, sB4, vrBit, eb, db, st->p0, &t3re_2, &M0re_2);
                        k_tighten_re_elim(st, &sl, sA1, sB1, sA4, sB4, vrBit, eb, db, st->p1, &t3re_2, &M0re_2);
                    }
                    KDCA M0k_2 = kdca_substL4(M0k, &sl), u_2 = kdca_substL4(st->uC, &sl);
                    KDCA g1_2 = kdca_substL4(g1, &sl), kap_2 = kdca_substL4(st->kap, &sl), kap3_2 = kdca_substL4(st->kap3, &sl);
                    i128 tLo = kda_loS(t3re_2), tHi = kda_hiS(t3re_2);
                    int ok_g2 = 1, ok_g3 = 1, ok_any = 1;
                    for (int s4 = 0; s4 < 2 && (ok_g2 || ok_any); s4++) {
                        if (s4 ? !(tLo < 0) : !(0 < tHi)) continue;
                        int s1 = eb ^ s4;
                        KDA Spt3_v = kda_sign(s4, t3re_2), tau2D_f, E2D_f, ED_f;
                        int aff1 = k_compute_tau2e_v3(1, sl.valid, st, Spt3_v, &tau2D_f, &E2D_f, &ED_f);
                        int r2_f = k_check_g2_v3(st, &sl, sA1, sB1, sA4, sB4, vrBit, s1, s4, db, Spt3_v, tau2D_f, E2D_f, g1_2, M0k_2, u_2, M0re_2);
                        int r3_f = k_check_hg3_v3(st, &sl, sA1, sB1, sA4, sB4, vrBit, s1, s4, db, Spt3_v, E2D_f, ED_f, g1_2, M0k_2, u_2, kap_2, kap3_2, M0re_2);
                        int r2_t2 = r2_f;
                        if (!aff1) {
                            KDA tau2D_0, E2D_0, ED_0;
                            if (k_compute_tau2e_v3(0, sl.valid, st, Spt3_v, &tau2D_0, &E2D_0, &ED_0)) {
                                r2_t2 = k_check_g2_v3(st, &sl, sA1, sB1, sA4, sB4, vrBit, s1, s4, db, Spt3_v, tau2D_0, E2D_0, g1_2, M0k_2, u_2, M0re_2);
                            }
                        }
                        if (!r2_t2) ok_g2 = 0;
                        if (!r3_f) ok_g3 = 0;
                        if (!r2_f && !r3_f) ok_any = 0;
                    }
                    if (ok_g2) { res->kG2_1[idx>>6] |= bbit; res->ng2_1++; }
                    if (ok_g3) { res->kG3_1[idx>>6] |= bbit; res->ng3_1++; }
                    if (ok_any) res->kF_1[idx>>6] |= bbit;
                }
            }
        }
    }
}

enum { NT_PRUNE=0, NT_SPLIT=1, NT_MASK=2, NT_LR=3, NT_LM=4, NT_LG2=5, NT_LG3=6, NT_LFULL=7 };

typedef struct Node {
    int kind;
    int split_k, tier, use2a, flag, g3first;
    uint64_t drop[2];
    char *hex;
    struct Node *c1, *c2;
    int active, nR, nM, nG2, nG3, nF, nMask, nPrune, n2A, t2bits;
    double weight;
} Node;

static Node *new_node(int kind) { Node *n = (Node *)calloc(1, sizeof(Node)); n->kind = kind; return n; }
static void free_tree(Node *n) { if (!n) return; free(n->hex); free_tree(n->c1); free_tree(n->c2); free(n); }
static long g_fail = 0;

static int stored(const KSetup3 *st, int with_kap, char **hex) {
    mpz_t h; mpz_init(h); pack_scalar_hints_mpz(st, with_kap, h); *hex = mpz_to_hex_str(h); return 1;
}

static Node *solve_rec_v3(unsigned cm, int useU5, i128 d0N, i128 d0D, i128 rB1, i128 rB4, i128 rA4,
                          KE5Box B, uint64_t mask[2], int depth) {

    int pr = k_check_prune_v3(cm, d0N, d0D, rB1, rB4, rA4, B, mask[0], mask[1]);
    if (pr) {
        Node *n = new_node(NT_PRUNE); n->nPrune = 1; return n;
    }

    KSetup3 st;
    int ok_setup = k_build_setup_v3(cm, B, &st);

    uint64_t next_mask[2] = {mask[0], mask[1]};
    uint64_t drop_mask[2] = {0, 0};
    int drop_tier = 0, drop_2a = 0, drop_kap = 0;
    char *drop_hex = NULL;

    if (ok_setup) {
        MaskEvalRes mr;
        k_eval_masks_v3(&st, useU5, mask, &mr);

        int mpop = __builtin_popcountll(mask[0]) + __builtin_popcountll(mask[1]);
        char *hstr = NULL;

        if ((mask[0] & ~mr.kR[0]) == 0 && (mask[1] & ~mr.kR[1]) == 0) {
            if (stored(&st, 0, &hstr)) {
                Node *n = new_node(NT_LR);
                n->hex = hstr;
                n->active = 1; n->nR = 1; n->weight = 0.5 + 0.01 * mpop;
                return n;
            }
        }
        if (st.haveKap && (mask[0] & ~mr.kM0[0]) == 0 && (mask[1] & ~mr.kM0[1]) == 0) {
            if (stored(&st, 1, &hstr)) {
                Node *n = new_node(NT_LM); n->use2a = 0;
                n->hex = hstr;
                n->active = 1; n->nM = 1; n->weight = 0.6 + 0.02 * mpop;
                return n;
            }
        }
        if (useU5 && st.haveKap && (mask[0] & ~mr.kM1[0]) == 0 && (mask[1] & ~mr.kM1[1]) == 0) {
            if (stored(&st, 1, &hstr)) {
                Node *n = new_node(NT_LM); n->use2a = 1;
                n->hex = hstr;
                n->active = 1; n->nM = 1; n->n2A = 1; n->weight = 0.8 + 0.04 * mpop + 0.25 * mr.nt2_0;
                return n;
            }
        }
        if ((mask[0] & ~mr.kG2_0[0]) == 0 && (mask[1] & ~mr.kG2_0[1]) == 0) {
            if (stored(&st, st.haveKap, &hstr)) {
                Node *n = new_node(NT_LG2); n->use2a = 0; n->flag = st.haveKap;
                n->hex = hstr;
                n->active = 1; n->nG2 = 1; n->t2bits = mr.nt2_0; n->weight = 0.8 + 0.35 * mr.nt2_0;
                return n;
            }
        }
        if ((mask[0] & ~mr.kG3_0[0]) == 0 && (mask[1] & ~mr.kG3_0[1]) == 0) {
            if (stored(&st, st.haveKap, &hstr)) {
                Node *n = new_node(NT_LG3); n->use2a = 0; n->flag = st.haveKap;
                n->hex = hstr;
                n->active = 1; n->nG3 = 1; n->t2bits = mr.nt2_0; n->weight = 0.8 + 0.35 * mr.nt2_0;
                return n;
            }
        }
        if ((mask[0] & ~mr.kF_0[0]) == 0 && (mask[1] & ~mr.kF_0[1]) == 0) {
            int g3f = (mr.ng3_0 > mr.ng2_0);
            if (stored(&st, st.haveKap, &hstr)) {
                Node *n = new_node(NT_LFULL); n->use2a = 0; n->flag = st.haveKap; n->g3first = g3f;
                n->hex = hstr;
                n->active = 1; n->nF = 1; n->t2bits = mr.nt2_0; n->weight = 1.0 + 0.55 * mr.nt2_0;
                return n;
            }
        }
        if (useU5) {
            if ((mask[0] & ~mr.kG2_1[0]) == 0 && (mask[1] & ~mr.kG2_1[1]) == 0) {
                if (stored(&st, st.haveKap, &hstr)) {
                    Node *n = new_node(NT_LG2); n->use2a = 1; n->flag = st.haveKap;
                    n->hex = hstr;
                    n->active = 1; n->nG2 = 1; n->n2A = 1; n->t2bits = mr.nt2_1;
                    n->weight = 1.0 + 0.65 * mr.nt2_1 + 0.20 * (mr.nt2_0 - mr.nt2_1);
                    return n;
                }
            }
            if ((mask[0] & ~mr.kG3_1[0]) == 0 && (mask[1] & ~mr.kG3_1[1]) == 0) {
                if (stored(&st, st.haveKap, &hstr)) {
                    Node *n = new_node(NT_LG3); n->use2a = 1; n->flag = st.haveKap;
                    n->hex = hstr;
                    n->active = 1; n->nG3 = 1; n->n2A = 1; n->t2bits = mr.nt2_1;
                    n->weight = 1.0 + 0.65 * mr.nt2_1 + 0.20 * (mr.nt2_0 - mr.nt2_1);
                    return n;
                }
            }
            if ((mask[0] & ~mr.kF_1[0]) == 0 && (mask[1] & ~mr.kF_1[1]) == 0) {
                int g3f = (mr.ng3_1 > mr.ng2_1);
                if (stored(&st, st.haveKap, &hstr)) {
                    Node *n = new_node(NT_LFULL); n->use2a = 1; n->flag = st.haveKap; n->g3first = g3f;
                    n->hex = hstr;
                    n->active = 1; n->nF = 1; n->n2A = 1; n->t2bits = mr.nt2_1;
                    n->weight = 1.2 + 0.85 * mr.nt2_1 + 0.20 * (mr.nt2_0 - mr.nt2_1);
                    return n;
                }
            }
        }

        int pR  = __builtin_popcountll(mr.kR[0])  + __builtin_popcountll(mr.kR[1]);
        int pM0 = st.haveKap ? (__builtin_popcountll(mr.kM0[0]) + __builtin_popcountll(mr.kM0[1])) : 0;
        int pM1 = (useU5 && st.haveKap) ? (__builtin_popcountll(mr.kM1[0]) + __builtin_popcountll(mr.kM1[1])) : 0;
        if (useU5 && mpop >= 28 && pM1 >= pM0 + 16 && pM1 >= 28) {
            if (stored(&st, 1, &drop_hex)) {
                drop_mask[0] = mr.kM1[0]; drop_mask[1] = mr.kM1[1]; drop_tier = 1; drop_2a = 1; drop_kap = 1;
                next_mask[0] = mask[0] & ~mr.kM1[0]; next_mask[1] = mask[1] & ~mr.kM1[1];
            }
        } else if (mpop >= 28 && pM0 >= pR + 8 && pM0 >= 28) {
            if (stored(&st, 1, &drop_hex)) {
                drop_mask[0] = mr.kM0[0]; drop_mask[1] = mr.kM0[1]; drop_tier = 1; drop_2a = 0; drop_kap = 1;
                next_mask[0] = mask[0] & ~mr.kM0[0]; next_mask[1] = mask[1] & ~mr.kM0[1];
            }
        } else if (mpop >= 28 && pR >= 28) {
            if (stored(&st, 0, &drop_hex)) {
                drop_mask[0] = mr.kR[0]; drop_mask[1] = mr.kR[1]; drop_tier = 0; drop_2a = 0; drop_kap = 0;
                next_mask[0] = mask[0] & ~mr.kR[0]; next_mask[1] = mask[1] & ~mr.kR[1];
            }
        }
    }

    double dx  = (double)(B.x1 - B.x0) / (double)S_N_U64;
    double dy  = (double)(B.y1 - B.y0) / (double)S_N_U64;
    double dvr = (double)(B.vr1 - B.vr0) / (double)S_N_U64;
    double dyp = (double)(B.yp1 - B.yp0) / (double)S_N_U64;
    double mx  = 0.5 * (double)(B.x0 + B.x1) / (double)S_N_U64;
    double my  = 0.5 * (double)(B.y0 + B.y1) / (double)S_N_U64;
    double mvr = 0.5 * (double)(B.vr0 + B.vr1) / (double)S_N_U64;
    double myp = 0.5 * (double)(B.yp0 + B.yp1) / (double)S_N_U64;
    double rho = mvr * mvr, x = myp * myp;
    double ws[4];
    if (cm == 0) {
        double d0  = fmax(1e-4, length_of(mx, my));
        double dA1 = fmax(1e-4, length_of(1.0 + mx, my));
        double dB1 = fmax(1e-4, length_of(x - mx, my));
        double dA4 = fmax(1e-4, length_of(rho - mx, my));
        double dB4 = fmax(1e-4, length_of(rho * x + mx, my));
        double dmin = fmin(d0, fmin(fmin(dA1, dB1), fmin(dA4, dB4)));
        ws[0] = dx / dmin; ws[1] = dy / dmin;
        ws[2] = fmax(1.5 * dvr / mvr, fmax(2.0 * mvr * dvr / dA4, 2.0 * mvr * x * dvr / dB4));
        ws[3] = fmax(1.0 * dyp / myp, fmax(2.0 * myp * dyp / dB1, 2.0 * rho * myp * dyp / dB4));
    } else if (cm == 1) {
        double dw  = fmax(1e-5, length_of(mx, my));
        double dA4 = fmax(1e-3, length_of(rho - x - mx, my));
        ws[0] = dx / fmin(dw, dA4); ws[1] = dy / fmin(dw, dA4);
        ws[2] = fmax(1.5 * dvr / mvr, 2.0 * mvr * dvr / dA4);
        ws[3] = fmax(1.5 * dyp / myp, 2.0 * myp * dyp / dA4);
    } else if (cm == 2) {
        double dw  = fmax(1e-5, length_of(mx, my));
        double d0  = fmax(1e-3, length_of(mx - rho * x, my));
        double dA1 = fmax(1e-3, length_of(1.0 - rho * x + mx, my));
        double dm  = fmin(dw, fmin(d0, dA1));
        ws[0] = dx / dm; ws[1] = dy / dm;
        ws[2] = fmax(1.5 * dvr / mvr, 2.0 * mvr * x * dvr / fmin(d0, dA1));
        ws[3] = fmax(1.5 * dyp / myp, 2.0 * rho * myp * dyp / fmin(d0, dA1));
    } else {
        double dw  = fmax(1e-5, length_of(mx, my));
        double dB1 = fmax(1e-3, length_of(x - rho - mx, my));
        ws[0] = dx / fmin(dw, dB1); ws[1] = dy / fmin(dw, dB1);
        ws[2] = fmax(1.5 * dvr / mvr, 2.0 * mvr * dvr / dB1);
        ws[3] = fmax(1.5 * dyp / myp, 2.0 * myp * dyp / dB1);
    }

    int k = 0; for (int i = 1; i < 4; i++) if (ws[i] > ws[k]) k = i;
    i128 wid = (k == 0) ? (B.x1 - B.x0) : ((k == 1) ? (B.y1 - B.y0) : ((k == 2) ? (B.vr1 - B.vr0) : (B.yp1 - B.yp0)));
    if (wid <= 2 || depth >= 60) { g_fail++; free(drop_hex); return new_node(NT_PRUNE); }

    KE5Box R, L = kbox_split(B, k, &R);
    Node *c1 = solve_rec_v3(cm, useU5, d0N, d0D, rB1, rB4, rA4, L, next_mask, depth + 1);
    Node *c2 = solve_rec_v3(cm, useU5, d0N, d0D, rB1, rB4, rA4, R, next_mask, depth + 1);

    Node *sp = new_node(NT_SPLIT);
    sp->split_k = k; sp->c1 = c1; sp->c2 = c2;
    sp->active = c1->active + c2->active; sp->weight = c1->weight + c2->weight;
    sp->nR = c1->nR + c2->nR; sp->nM = c1->nM + c2->nM;
    sp->nG2 = c1->nG2 + c2->nG2; sp->nG3 = c1->nG3 + c2->nG3; sp->nF = c1->nF + c2->nF;
    sp->nMask = c1->nMask + c2->nMask; sp->nPrune = c1->nPrune + c2->nPrune;
    sp->n2A = c1->n2A + c2->n2A; sp->t2bits = c1->t2bits + c2->t2bits;

    if ((drop_mask[0] | drop_mask[1]) != 0) {
        Node *mn = new_node(NT_MASK);
        mn->tier = drop_tier; mn->use2a = drop_2a; mn->flag = drop_kap;
        mn->drop[0] = drop_mask[0]; mn->drop[1] = drop_mask[1];
        mn->hex = drop_hex; mn->c1 = sp;
        int dpop = __builtin_popcountll(drop_mask[0]) + __builtin_popcountll(drop_mask[1]);
        mn->active = sp->active + 1;
        mn->weight = sp->weight + (drop_2a ? (0.9 + 0.06 * dpop) : (0.6 + 0.02 * dpop));
        mn->nR = sp->nR; mn->nM = sp->nM; mn->nG2 = sp->nG2; mn->nG3 = sp->nG3; mn->nF = sp->nF;
        mn->nMask = sp->nMask + 1; mn->nPrune = sp->nPrune; mn->n2A = sp->n2A + drop_2a; mn->t2bits = sp->t2bits;
        return mn;
    }
    return sp;
}

static void fmt_i128(FILE *f, i128 v) {
    if (v < 0) fprintf(f, "(-%lld)", (long long)(-v));
    else fprintf(f, "%lld", (long long)v);
}
static void fmt_box_ctor(FILE *f, const char *ctor, KE5Box B) {
    fprintf(f, "(%s ", ctor);
    fmt_i128(f, B.x0); fputc(' ', f); fmt_i128(f, B.x1); fputc(' ', f);
    fmt_i128(f, B.y0); fputc(' ', f); fmt_i128(f, B.y1); fputc(' ', f);
    fmt_i128(f, B.vr0); fputc(' ', f); fmt_i128(f, B.vr1); fputc(' ', f);
    fmt_i128(f, B.yp0); fputc(' ', f); fmt_i128(f, B.yp1); fputc(')', f);
}
static void fmt_box(FILE *f, KE5Box B) { fmt_box_ctor(f, "E5B", B); }
static void fmt_mask_hex(FILE *f, uint64_t m0, uint64_t m1) {
    if (m1 == 0) fprintf(f, "0x%llx", (unsigned long long)m0);
    else fprintf(f, "0x%llx%016llx", (unsigned long long)m1, (unsigned long long)m0);
}

/* ---- the text ---------------------------------------------------------------------------------------------------------------------------------------------- */
/* The files were written in two steps. The first program cut every tree into parts of at most part_tests tests and weight part_weight; a second one put such
   parts together into the files of today and cut them anew into pieces c0, c1, .. of at most piece_tests tests and weight piece_weight, where all tests of a part
   have its mean weight. mark() repeats this, so that no cut has to be stored. */
typedef struct { int leaf, named, tests; double weight; } Mark;
static int two, part_tests, piece_tests, digits, pieces;     /* two = the second form of the test (OKU5V3) */
static double part_weight, piece_weight;
static FILE *out;
static Mark *M;                                              /* the marks of all nodes in the order node, first half, second half */
static long marks, room, at;
static const char *TF[2] = {"false", "true"};

static void small_tree(const Node *n) {                      /* a tree with at most one test */
    switch (n->kind) {
    case NT_PRUNE: fputs("p", out); return;
    case NT_LR: fprintf(out, "(lR (nat_lit %s))", n->hex); return;
    case NT_LM:
        if (two) fprintf(out, "(lM %s (nat_lit %s))", TF[n->use2a], n->hex); else fprintf(out, "(lM (nat_lit %s))", n->hex);
        return;
    case NT_LG2: case NT_LG3:
        fprintf(out, "(%s ", n->kind == NT_LG2 ? "lG2" : "lG3");
        if (two) fprintf(out, "%s ", TF[n->use2a]);
        fprintf(out, "%s (nat_lit %s))", TF[n->flag], n->hex);
        return;
    case NT_LFULL:
        fputs("(lFull ", out);
        if (two) fprintf(out, "%s ", TF[n->use2a]);
        fprintf(out, "%s %s (nat_lit %s))", TF[n->g3first], TF[n->flag], n->hex);
        return;
    case NT_MASK:
        fprintf(out, "(m %d ", n->tier);
        if (two) fprintf(out, "%s ", TF[n->use2a]);
        fputs("(nat_lit ", out); fmt_mask_hex(out, n->drop[0], n->drop[1]); fprintf(out, ") %s (nat_lit %s) ", TF[n->flag], n->hex);
        small_tree(n->c1); fputs(")", out);
        return;
    default:
        fprintf(out, "(s %d ", n->split_k); small_tree(n->c1); fputs(" ", out); small_tree(n->c2); fputs(")", out);
    }
}

static void named_tree(const Node *n) {                      /* a tree without a test above the parts: with the full names */
    const char *name = two ? "E5PackU5" : "E5PackCart";
    if (n->kind == NT_PRUNE) { fprintf(out, "%s.p", name); return; }
    fprintf(out, "(%s.s %d ", name, n->split_k); named_tree(n->c1); fputs(" ", out); named_tree(n->c2); fputs(")", out);
}

static long mark(const Node *n, int in_part, double mean) {  /* mean = weight of a test of this part */
    if (marks >= room) { room = room ? 2 * room : 1024; M = realloc(M, room * sizeof(Mark)); if (!M) exit(9); }
    long i = marks++, a, b;
    Mark m = {0, 0, 0, 0};
    if (!in_part) {
        mean = 2.0;
        if (n->active == 0 && n->nPrune <= 64) { m.leaf = m.named = m.tests = 1; m.weight = mean; M[i] = m; return i; }
        if ((n->active <= part_tests && n->weight <= part_weight && n->active > 0) || n->kind >= NT_LR) {
            char t[64]; snprintf(t, sizeof t, "%.*f", digits, n->weight);     /* the second program read the weight of a part in this form */
            in_part = 1; if (n->active > 0 && atof(t) > 0) mean = atof(t) / n->active;
        }
    }
    if (in_part && ((n->active <= 1 && n->nPrune <= 32) || n->kind == NT_PRUNE || n->kind >= NT_LR)) {
        m.leaf = 1; m.tests = n->kind != NT_PRUNE; m.weight = n->kind == NT_PRUNE ? 0.05 : mean;
    } else if (n->kind == NT_MASK) {
        a = mark(n->c1, in_part, mean); m.tests = 1 + M[a].tests; m.weight = mean + M[a].weight;
    } else {
        a = mark(n->c1, in_part, mean); b = mark(n->c2, in_part, mean); m.tests = M[a].tests + M[b].tests; m.weight = M[a].weight + M[b].weight;
    }
    M[i] = m;
    return i;
}

static void inner(const Node *n) {                           /* the tree of one piece */
    Mark m = M[at++];
    if (m.named && n->kind == NT_PRUNE) { fputs("(", out); named_tree(n); fputs(")", out); }
    else if (m.named) named_tree(n);
    else if (m.leaf) small_tree(n);
    else if (n->kind == NT_MASK) {
        fprintf(out, "(m (nat_lit %d) ", n->tier);
        if (two) fprintf(out, "%s ", TF[n->use2a]);
        fputs("(nat_lit ", out); fmt_mask_hex(out, n->drop[0], n->drop[1]); fprintf(out, ") %s (nat_lit %s) ", TF[n->flag], n->hex);
        inner(n->c1); fputs(")", out);
    } else { fprintf(out, "(s (nat_lit %d) ", n->split_k); inner(n->c1); fputs(" ", out); inner(n->c2); fputs(")", out); }
}

static void above(const Node *n, const char *claim, unsigned chart, KE5Box b, uint64_t m0, uint64_t m1, FILE *proof) {      /* the pieces, and how they are put together */
    Mark m = M[at];
    if (m.leaf || (m.weight <= piece_weight && m.tests <= piece_tests)) {
        int c = pieces++;
        fprintf(out, "private theorem c%d : %s ", c, claim); fmt_box(out, b); fputs(" ", out); fmt_mask_hex(out, m0, m1);
        fputs(" := Exists.intro ", out); inner(n); fputs(" (by decide +kernel)\n", out);
        fprintf(proof, "c%d", c);
        return;
    }
    at++;
    if (n->kind == NT_MASK) {
        char *rest; size_t size; FILE *f = open_memstream(&rest, &size); if (!f) exit(9);
        above(n->c1, claim, chart, b, m0 & ~n->drop[0], m1 & ~n->drop[1], f); fclose(f);
        int k = pieces++;
        if (two) fprintf(proof, "(packE5U5V3_mask_ok %d %s %s %s rfl k%d %s)", n->tier, TF[n->use2a], TF[n->flag], n->hex, k, rest);
        else fprintf(proof, "(packE5CartV3_mask_ok %d %s %s rfl k%d %s)", n->tier, TF[n->flag], n->hex, k, rest);
        fprintf(out, "private theorem k%d : %s %u %d ", k, two ? "e5U5CheckActive" : "e5CartCheckActive", chart, n->tier);
        if (two) fprintf(out, "%s ", TF[n->use2a]);
        fprintf(out, "%s ", TF[n->flag]); fmt_box(out, b); fputs(" ", out); fmt_mask_hex(out, n->drop[0], n->drop[1]);
        fprintf(out, " %s = true := by decide +kernel\n", n->hex);
        free(rest);
        return;
    }
    KE5Box second, first = kbox_split(b, n->split_k, &second);
    fprintf(proof, "(%s %d rfl ", two ? "packE5U5V3_split_ok" : "packE5CartV3_split_ok", n->split_k);
    above(n->c1, claim, chart, first, m0, m1, proof); fputs(" ", proof); above(n->c2, claim, chart, second, m0, m1, proof); fputs(")", proof);
}

int main(int c, char **v) {
    char name[200], path[1000], claim[200];
    int boxes, r;
    if (c != 2) { fprintf(stderr, "cells FOLDER < LINES\n"); return 2; }
    while ((r = scanf(" T %199s %d %d %lf %d %d", name, &two, &part_tests, &part_weight, &digits, &boxes)) == 6) {
        char *body, *last; size_t zb, zl;
        FILE *end = open_memstream(&last, &zl); out = open_memstream(&body, &zb); if (!end || !out) return 9;
        pieces = 0; piece_weight = two ? 110 : 140; piece_tests = two ? 50 : 85;
        for (int j = 0; j < boxes; j++) {
            unsigned chart; long long d[5], x[8]; unsigned long long hi, lo;
            if (scanf("%u %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %llx %llx", &chart, d, d + 1, d + 2, d + 3, d + 4,
                      x, x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, x + 7, &hi, &lo) != 16) { fprintf(stderr, "%s: a box is not readable\n", name); return 3; }
            KE5Box b = {x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]};
            uint64_t m[2] = {lo, hi};
            g_fail = 0;
            Node *n = solve_rec_v3(chart, two, d[0], d[1], d[2], d[3], d[4], b, m, 0);
            if (g_fail) { fprintf(stderr, "%s: box %d is not settled\n", name, j); return 4; }
            snprintf(claim, sizeof claim, "%s %u %lld %lld %lld %lld %lld", two ? "OKU5V3" : "OKV3", chart, d[0], d[1], d[2], d[3], d[4]);
            marks = at = 0; mark(n, 0, 0);
            fprintf(end, "theorem sub_%d : %s ", j, claim); fmt_box(end, b); fputs(" ", end); fmt_mask_hex(end, m[0], m[1]); fputs(" :=\n  ", end);
            above(n, claim, chart, b, m[0], m[1], end); fputs("\n", end);
            free_tree(n);
        }
        fclose(out); fclose(end);
        if (snprintf(path, sizeof path, "%s/%s.lean", v[1], name) >= (int)sizeof path) return 5;
        FILE *f = fopen(path, "w"); if (!f) { perror(path); return 5; }
        fprintf(f, "/- Packed pure-Init E5 shard %s (%d chunks, %d subtrees). Zero defs. ASCII only. -/\nimport %s\n\nset_option Elab.async false\nset_option autoImplicit false\n\n"
                "namespace %s\nopen Smale6AllMasses.P77E5C2Core5V2 Smale6AllMasses.P77E5C2Core5V3 %s\n\n", name, pieces, boxes, two ? "P77E5C2GlueU5_v3" : "P77E5C2Glue_v3", name,
                two ? "Smale6AllMasses.P77E5C2U5V3 E5PackU5" : "E5PackCart");
        fwrite(body, 1, zb, f); fputc('\n', f); fwrite(last, 1, zl, f); fprintf(f, "\nend %s\n", name);
        if (fclose(f)) { perror(path); return 5; }
        free(body); free(last);
    }
    if (r != EOF) { fprintf(stderr, "a line is not readable\n"); return 3; }
    return 0;
}

/* seams.c: the numbers of a seam between two pieces of a fold, computed again out of its seed.
   A line on the input:  A2 A3 J0  X1..X6 W V1..V5  MODE R1..R12  RFAC  LP LM  TP TM  T
     A2, A3: the two masses, unit 2^-60;  J0: the unknown whose derivative along the fold is set to 1;  X, W, V: a rough start (decimal numbers);
     MODE: 0 = the radii of the pair by the rule below, 1 = the twelve radii are given (R1..R12, else zeros);  RFAC: factor of the first rule for the radii of the two solutions;
     LP, LM: the size of these radii if the second rule set it (decimal numbers), else 0;  TP, TM: the size of the radii of the narrow enclosures;  T: their chart, 0 or 3.
   A line on the output: x (6), w, v (5), radii (12), inverse (144), root of w (2), its radius, then for each of the two solutions x + s v, x - s v: in chart 3 centre (12), radii (6), inverse (72), and the same for the
   narrow enclosure in chart T.  All numbers are whole, unit 2^-60, rounded to the nearest; radii are rounded up.
   Build: gcc -O2 seams.c -o seams -lflint -lgmp -lm   (FLINT 3) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <flint/flint.h>
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/acb_mat.h>
#define PREC 384
#include "equations.h"
static void out(const arb_t x) { arf_t t; fmpz_t z; arf_init(t); fmpz_init(z); arf_mul_2exp_si(t, arb_midref(x), 60); arf_get_fmpz(z, t, ARF_RND_NEAR); putchar(' '); fmpz_print(z); fmpz_clear(z); arf_clear(t); }
static void outc(const acb_t x) { out(acb_realref(x)); out(acb_imagref(x)); }
static void round60(arb_t y, const arb_t x) { arf_t t; fmpz_t z; arf_init(t); fmpz_init(z); arf_mul_2exp_si(t, arb_midref(x), 60); arf_get_fmpz(z, t, ARF_RND_NEAR); arb_set_fmpz(y, z); arb_mul_2exp_si(y, y, -60); fmpz_clear(z); arf_clear(t); }
static void ceil60(fmpz_t z, const arb_t x, slong add) { arf_t t; arf_init(t); arf_mul_2exp_si(t, arb_midref(x), 60); arf_get_fmpz(z, t, ARF_RND_CEIL); fmpz_add_si(z, z, add); arf_clear(t); }
static void arb_of(arb_t y, const fmpz_t z) { arb_set_fmpz(y, z); arb_mul_2exp_si(y, y, -60); }
static void mid(acb_t x) { mag_zero(arb_radref(acb_realref(x))); mag_zero(arb_radref(acb_imagref(x))); }
static void norm1(arb_t s, const acb_mat_t A, slong i) { arb_t a; arb_init(a); arb_zero(s); for (slong j = 0; j < acb_mat_ncols(A); j++) { acb_abs(a, acb_mat_entry(A, i, j), PREC); arb_add(s, s, a, PREC); } arb_clear(a); }
/* the twelve equations of a pair x + s v, x - s v with s^2 = w: even and odd part in s; unknowns x, w and v without v[j0] = 1 */
static void pair(acb_mat_t E, acb_mat_t D, const acb_struct *z, int j0, const acb_t m2, const acb_t m3) {
    acb_t s, t, u; acb_struct v[6], y[6]; acb_t F[2][6]; acb_mat_t J[2]; acb_init(s); acb_init(t); acb_init(u); for (int i = 0; i < 6; i++) { acb_init(v + i); acb_init(y + i); acb_init(F[0][i]); acb_init(F[1][i]); } acb_mat_init(J[0], 6, 6); acb_mat_init(J[1], 6, 6);
    acb_sqrt(s, z + 6, PREC); for (int i = 0, k = 7; i < 6; i++) if (i == j0) acb_one(v + i); else acb_set(v + i, z + k++);
    for (int g = 0; g < 2; g++) { acb_t w[6]; for (int i = 0; i < 6; i++) { acb_init(w[i]); acb_mul(t, s, v + i, PREC); if (g) acb_sub(w[i], z + i, t, PREC); else acb_add(w[i], z + i, t, PREC); } equations(F[g], J[g], (const acb_t *)w, m2, m3, 3, PREC); for (int i = 0; i < 6; i++) acb_clear(w[i]); }
    for (int l = 0; l < 6; l++) {
        acb_add(t, F[0][l], F[1][l], PREC); acb_mul_2exp_si(acb_mat_entry(E, l, 0), t, -1); acb_sub(t, F[0][l], F[1][l], PREC); acb_mul_2exp_si(t, t, -1); acb_div(acb_mat_entry(E, 6 + l, 0), t, s, PREC);
        acb_t a, b; acb_init(a); acb_init(b);
        for (int i = 0, k = 7; i < 6; i++) { acb_add(t, acb_mat_entry(J[0], l, i), acb_mat_entry(J[1], l, i), PREC); acb_mul_2exp_si(t, t, -1); acb_sub(u, acb_mat_entry(J[0], l, i), acb_mat_entry(J[1], l, i), PREC); acb_mul_2exp_si(u, u, -1);
            acb_set(acb_mat_entry(D, l, i), t); acb_div(acb_mat_entry(D, 6 + l, i), u, s, PREC); if (i != j0) { acb_mul(acb_mat_entry(D, l, k), u, s, PREC); acb_set(acb_mat_entry(D, 6 + l, k), t); k++; }
            acb_addmul(a, t, v + i, PREC); acb_addmul(b, u, v + i, PREC); }
        /* by w: even part  (dF+ v - dF- v) / 4 s,  odd part  (dF+ v + dF- v) / 4 s^2 - (F+ - F-) / 4 s^3 */
        acb_div(t, b, s, PREC); acb_mul_2exp_si(acb_mat_entry(D, l, 6), t, -1); acb_sub(t, a, acb_mat_entry(E, 6 + l, 0), PREC); acb_div(t, t, z + 6, PREC); acb_mul_2exp_si(acb_mat_entry(D, 6 + l, 6), t, -1); acb_clear(a); acb_clear(b); }
    acb_clear(s); acb_clear(t); acb_clear(u); for (int i = 0; i < 6; i++) { acb_clear(v + i); acb_clear(y + i); acb_clear(F[0][i]); acb_clear(F[1][i]); } acb_mat_clear(J[0]); acb_mat_clear(J[1]); }
/* Newton's method for the six equations; Y = inverse of the derivatives at the solution */
static int newton(acb_t y[6], acb_mat_t Y, int chart, const acb_t m2, const acb_t m3) { acb_t F[6]; acb_mat_t J, B, X; for (int i = 0; i < 6; i++) acb_init(F[i]); acb_mat_init(J, 6, 6); acb_mat_init(B, 6, 1); acb_mat_init(X, 6, 1); int ok = 0;
    for (int k = 0; k < 60; k++) { equations(F, J, (const acb_t *)y, m2, m3, chart, PREC); for (int i = 0; i < 6; i++) { acb_set(acb_mat_entry(B, i, 0), F[i]); mid(acb_mat_entry(B, i, 0)); for (int j = 0; j < 6; j++) mid(acb_mat_entry(J, i, j)); } if (!acb_mat_solve(X, J, B, PREC)) break;
        double d = 0; for (int i = 0; i < 6; i++) { acb_sub(y[i], y[i], acb_mat_entry(X, i, 0), PREC); mid(y[i]); arf_t a; arf_init(a); acb_get_abs_ubound_arf(a, acb_mat_entry(X, i, 0), 53); double e = arf_is_zero(a) ? -1e9 : arf_get_d(a, ARF_RND_UP) > 0 ? 1.0 * fmpz_get_si(ARF_EXPREF(a)) : -1e9; if (k == 0 || i == 0 || e > d) d = i ? (e > d ? e : d) : e; arf_clear(a); }
        if (d < -190) { ok = 1; break; } }
    if (ok) { equations(F, J, (const acb_t *)y, m2, m3, chart, PREC); ok = acb_mat_inv(Y, J, PREC); } for (int i = 0; i < 6; i++) acb_clear(F[i]); acb_mat_clear(J); acb_mat_clear(B); acb_mat_clear(X); return ok; }
int main(void) {
    static char line[1 << 14]; acb_t m2, m3; acb_init(m2); acb_init(m3); acb_struct z[12], q[12]; for (int i = 0; i < 12; i++) { acb_init(z + i); acb_init(q + i); } acb_mat_t E, D, R, X, Y; acb_mat_init(E, 12, 1); acb_mat_init(D, 12, 12); acb_mat_init(R, 12, 12); acb_mat_init(X, 12, 1); acb_mat_init(Y, 6, 6);
    fmpz_t f, rad[12], rho; fmpz_init(f); fmpz_init(rho); for (int i = 0; i < 12; i++) fmpz_init(rad[i]); arb_t a, b, c, e, h, lam, rfac, given[2], narrow[2], asc; arb_init(a); arb_init(b); arb_init(c); arb_init(e); arb_init(h); arb_init(lam); arb_init(rfac); arb_init(given[0]); arb_init(given[1]); arb_init(narrow[0]); arb_init(narrow[1]); arb_init(asc); arb_t u[6]; for (int i = 0; i < 6; i++) arb_init(u[i]);
    while (fgets(line, sizeof line, stdin)) { char *t = strtok(line, " \n"); if (!t) continue; int ok = 1; fmpz_set_str(f, t, 10); acb_set_fmpz(m2, f); acb_mul_2exp_si(m2, m2, -60); fmpz_set_str(f, strtok(NULL, " \n"), 10); acb_set_fmpz(m3, f); acb_mul_2exp_si(m3, m3, -60); int j0 = atoi(strtok(NULL, " \n"));
        for (int i = 0; i < 12; i++) { acb_zero(z + i); arb_set_str(acb_realref(z + i), strtok(NULL, " \n"), PREC); mid(z + i); } int mode = atoi(strtok(NULL, " \n")); for (int i = 0; i < 12; i++) fmpz_set_str(rad[i], strtok(NULL, " \n"), 10); arb_set_str(rfac, strtok(NULL, " \n"), PREC); arb_set_str(given[0], strtok(NULL, " \n"), PREC); arb_set_str(given[1], strtok(NULL, " \n"), PREC); arb_set_str(narrow[0], strtok(NULL, " \n"), PREC); arb_set_str(narrow[1], strtok(NULL, " \n"), PREC); int T = atoi(strtok(NULL, " \n"));
        int done = 0; for (int k = 0; k < 60 && ok && !done; k++) { pair(E, D, z, j0, m2, m3); for (int i = 0; i < 12; i++) { mid(acb_mat_entry(E, i, 0)); for (int j = 0; j < 12; j++) mid(acb_mat_entry(D, i, j)); } if (!acb_mat_solve(X, D, E, PREC)) { ok = 0; break; } done = 1; for (int i = 0; i < 12; i++) { acb_sub(z + i, z + i, acb_mat_entry(X, i, 0), PREC); arb_zero(acb_imagref(z + i)); mid(z + i); if (mag_cmp_2exp_si(arb_radref(acb_realref(z + i)), -400) > 0) done = 0; arf_t v; arf_init(v); acb_get_abs_ubound_arf(v, acb_mat_entry(X, i, 0), 53); if (arf_cmpabs_2exp_si(v, -180) > 0) done = 0; arf_clear(v); } }
        if (!ok || !done) { puts("-"); fflush(stdout); continue; }
        pair(E, D, z, j0, m2, m3); if (!acb_mat_inv(R, D, PREC)) { puts("-"); fflush(stdout); continue; }
        if (mode == 0) { /* 2^60 times: 10^-12, eight times the error of the rounded solution, 10^-13 times the norm of the inverse; the greatest, and 4096 */
            for (int i = 0; i < 12; i++) { acb_zero(q + i); round60(acb_realref(q + i), acb_realref(z + i)); } pair(E, D, q, j0, m2, m3); acb_mat_mul(X, R, E, PREC); fmpz_t g; fmpz_init(g); arb_set_str(a, "1e-12", PREC); ceil60(f, a, 0);
            for (int i = 0; i < 12; i++) { acb_abs(a, acb_mat_entry(X, i, 0), PREC); arb_mul_2exp_si(a, a, 3); ceil60(g, a, 0); if (fmpz_cmp(g, f) > 0) fmpz_set(f, g); norm1(b, R, i); arb_set_str(c, "1e-13", PREC); arb_mul(b, b, c, PREC); ceil60(g, b, 0); if (fmpz_cmp(g, f) > 0) fmpz_set(f, g); } fmpz_add_si(f, f, 4096); for (int i = 0; i < 12; i++) fmpz_set(rad[i], f); fmpz_clear(g); }
        for (int i = 0; i < 12; i++) out(acb_realref(z + i)); for (int i = 0; i < 12; i++) { putchar(' '); fmpz_print(rad[i]); } for (int i = 0; i < 12; i++) for (int j = 0; j < 12; j++) out(acb_realref(acb_mat_entry(R, i, j)));
        acb_t s, sc; acb_init(s); acb_init(sc); acb_sqrt(s, z + 6, PREC); round60(acb_realref(sc), acb_realref(s)); round60(acb_imagref(sc), acb_imagref(s)); outc(sc); acb_abs(asc, sc, PREC);
        /* radius of the root: 2 (|w - s^2| + 2 radius of w + 64 units) / |s|, and 16 */
        acb_mul(s, sc, sc, PREC); acb_sub(s, z + 6, s, PREC); acb_abs(a, s, PREC); arb_of(b, rad[6]); arb_mul_2exp_si(b, b, 1); arb_add(a, a, b, PREC); arb_set_si(b, 64); arb_mul_2exp_si(b, b, -60); arb_add(a, a, b, PREC); arb_mul_2exp_si(a, a, 1); arb_div(a, a, asc, PREC); ceil60(rho, a, 16); putchar(' '); fmpz_print(rho);
        for (int g = 0; g < 2; g++) { acb_t y[6], v; acb_init(v); for (int i = 0; i < 6; i++) acb_init(y[i]); acb_sqrt(s, z + 6, PREC);
            for (int i = 0, k = 7; i < 6; i++) { if (i == j0) acb_one(v); else acb_set(v, z + k++); acb_mul(v, v, s, PREC); if (g) acb_sub(y[i], z + i, v, PREC); else acb_add(y[i], z + i, v, PREC); mid(y[i]); }
            if (!newton(y, Y, 3, m2, m3)) { ok = 0; for (int i = 0; i < 180; i++) printf(" -"); acb_clear(v); for (int i = 0; i < 6; i++) acb_clear(y[i]); continue; }
            arb_set(lam, given[g]); for (int i = 0; i < 6; i++) norm1(u[i], Y, i);
            if (arb_is_zero(lam)) for (int i = 0, k = 7; i < 6; i++) { /* first rule: twice what the pair allows this unknown, times rfac, over the row of the inverse */
                if (i == j0) acb_one(v); else acb_set(v, z + k); arb_of(h, rad[i]); if (i != j0) { arb_of(a, rho); arb_add(a, a, asc, PREC); arb_of(b, rad[k]); arb_addmul(h, a, b, PREC); k++; } arb_of(a, rho); acb_abs(b, v, PREC); arb_addmul(h, a, b, PREC); arb_one(a); arb_mul_2exp_si(a, a, -50); arb_add(h, h, a, PREC);
                acb_mul(v, v, sc, PREC); if (g) acb_neg(v, v); acb_add(v, v, z + i, PREC); acb_sub(v, v, y[i], PREC); acb_abs(a, v, PREC); arb_add(h, h, a, PREC); arb_mul_2exp_si(h, h, 1); arb_mul(h, h, rfac, PREC); arb_div(h, h, u[i], PREC); if (arb_gt(h, lam)) arb_set(lam, h); }
            for (int i = 0; i < 6; i++) outc(y[i]); for (int i = 0; i < 6; i++) { arb_mul(a, lam, u[i], PREC); ceil60(f, a, 64); putchar(' '); fmpz_print(f); } for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) outc(acb_mat_entry(Y, i, j));
            acb_t x[6]; for (int i = 0; i < 6; i++) { acb_init(x[i]); acb_set(x[i], y[i]); } if (T == 0) { acb_inv(x[0], y[0], PREC); acb_mul(v, y[0], y[1], PREC); acb_inv(x[1], v, PREC); acb_div(x[5], y[5], y[0], PREC); for (int i = 0; i < 6; i++) mid(x[i]); }
            if (T == 0 && !newton(x, Y, 0, m2, m3)) { ok = 0; for (int i = 0; i < 90; i++) printf(" -"); } else { for (int i = 0; i < 6; i++) outc(x[i]); for (int i = 0; i < 6; i++) { norm1(u[i], Y, i); arb_mul(a, narrow[g], u[i], PREC); ceil60(f, a, 4096); putchar(' '); fmpz_print(f); } for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) outc(acb_mat_entry(Y, i, j)); }
            for (int i = 0; i < 6; i++) acb_clear(x[i]); acb_clear(v); for (int i = 0; i < 6; i++) acb_clear(y[i]); }
        acb_clear(s); acb_clear(sc); putchar('\n'); fflush(stdout); }
    return 0; }

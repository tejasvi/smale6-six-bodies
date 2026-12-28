/* fold.c: a pair of solutions X + s V, X - s V with s^2 = w over a box of (m2, m3): Newton's method in the twelve numbers X0 .. X5, w, V0, V1, V3, V4, V5 at 25 points of the box.
   Every step is written out, so that all processors give the same digits (compile with -ffp-contract=off).  sky: the form of the last digits, 0 = as computed on a processor without
   AVX-512, 1 = with it.  This file takes in all others: equations.c, dsolve.c, fit.c (boxes), exact.c, chart.c (points). */
#include <stdlib.h>
#include "equations.c"
#define MAXN 24
#include "dsolve.c"
static int newton(double m2, double m3, double *Z, int sky) {
  double J[144], E[12], b[12], d[12];
  for (int k = 0; k < 40; k++) { derivatives(m2, m3, Z, J); equations(m2, m3, Z, E); for (int i = 0; i < 12; i++) b[i] = -E[i]; dsolve(1, 12, J, b, d, sky); double a = 0, c = 0;
    for (int i = 0; i < 12; i++) { Z[i] = Z[i] + d[i]; if (fabs(d[i]) > a) a = fabs(d[i]); if (fabs(Z[i]) > c) c = fabs(Z[i]); } if (a < 1e-14 * (1 + c)) return 1; if (!(a < 1e300)) return 0; }
  equations(m2, m3, Z, E); double a = 0; for (int i = 0; i < 12; i++) if (fabs(E[i]) > a) a = fabs(E[i]); return a < 1e-11; }
/* seed: m2, m3 and the twelve numbers of a pair nearby; G[25][12] the pairs at the points of the box, in rows */
int points(const double *seed, double m2, double m3, double h2, double h3, int sky, double *G) {
  double Z[12], row[12]; memcpy(Z, seed + 2, sizeof Z); for (int k = 1; k <= 4; k++) { double s = 0.25 * k; if (!newton(seed[0] + s * (m2 - seed[0]), seed[1] + s * (m3 - seed[1]), Z, sky)) return 1; }
  memcpy(row, Z, sizeof row); for (int i = 0; i < 5; i++) { double a = -1 + 0.5 * i; if (!newton(m2 + h2 * a, m3, row, sky)) return 2; memcpy(Z, row, sizeof Z);
    for (int j = 0; j < 5; j++) { double b = -1 + 0.5 * j; if (!newton(m2 + h2 * a, m3 + h3 * b, Z, sky)) return 3; memcpy(G + 12 * (5 * i + j), Z, sizeof Z); } } return 0; }
#include "fit.c"
#include "exact.c"

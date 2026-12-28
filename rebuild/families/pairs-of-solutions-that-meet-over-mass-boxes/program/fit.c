/* NOTICE.  This file was written for these texts, but the order of its operations is that of routines of LAPACK (https://github.com/Reference-LAPACK/lapack), so that the last digits are theirs.
   Changed: written in another language, for small matrices, without the guards against overflow.  The notice of LAPACK:

   Copyright (c) 1992-2023 The University of Tennessee and The University
                           of Tennessee Research Foundation.  All rights
                           reserved.
   Copyright (c) 2000-2023 The University of California Berkeley. All
                           rights reserved.
   Copyright (c) 2006-2023 The University of Colorado Denver.  All rights
                           reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

   - Redistributions of source code must retain the above copyright
     notice, this list of conditions and the following disclaimer.

   - Redistributions in binary form must reproduce the above copyright
     notice, this list of conditions and the following disclaimer listed
     in this license in the documentation and/or other materials
     provided with the distribution.

   - Neither the name of the copyright holders nor the names of its
     contributors may be used to endorse or promote products derived from
     this software without specific prior written permission.

   The copyright holders provide no reassurances that the source code
   provided does not infringe any patent, copyright, or any other
   intellectual property rights of third parties.  The copyright holders
   disclaim any liability to any recipient for claims brought against
   recipient by any third party for infringement of that parties
   intellectual property rights.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
   "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
   LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
   A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
   OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
   SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
   LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
   DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
   THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
   OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE. */
/* fit.c: the least squares fit of 1, a, b, a^2, a b, b^2 to twelve numbers at 25 points, as LAPACK's dgelsd does it (QR factors, bidiagonal form, singular values), and the inverse of a
   12 x 12 matrix: every step by itself, because the last digits hang on it.  The factors of the 25 x 6 matrix are the same for all boxes: fit_numbers.h. */
#include "fit_numbers.h"
static void reflect(int m, double (*C)[12], const double *v, double tau, int sky) {      /* rows of C, v[0] = 1 */
  if (tau == 0) return; int k = m; while (k > 1 && v[k - 1] == 0) k--; double w[12]; const double *x = v + 1; double (*D)[12] = C + 1; int n = k - 1, n3 = n & 3, n1 = n - n3;
  for (int j = 0; j < 12; j++) { double y = 0; if (n1) { double l[4] = {0, 0, 0, 0}; for (int i = 0; i < n1; i += 4) for (int q = 0; q < 4; q++) l[q] = fma(D[i + q][j], x[i + q], l[q]); y = y + ((l[0] + l[2]) + (l[1] + l[3])); }
    if (n3 == 1) y = fma(D[n1][j], x[n1], y); else if (n3 == 2) y = y + fma(D[n1][j], x[n1], D[n1 + 1][j] * x[n1 + 1]); else if (n3 == 3) y = y + fma(D[n1 + 2][j], x[n1 + 2], fma(D[n1][j], x[n1], D[n1 + 1][j] * x[n1 + 1]));
    w[j] = y + C[0][j]; }
  for (int j = 0; j < 12; j++) C[0][j] = sky ? fma(-tau, w[j], C[0][j]) : C[0][j] + -tau * w[j];
  int n16 = sky ? n : n & -16; for (int j = 0; j < 12; j++) { double f = -tau * w[j]; for (int i = 0; i < n; i++) D[i][j] = i < n16 ? fma(f, x[i], D[i][j]) : D[i][j] + f * x[i]; } }
void fit(double (*G)[12], double (*X)[12], int sky) {      /* G 25 x 12 is used up, X 6 x 12 */
  const Form *f = FORM + sky;
  double v[25]; for (int j = 0; j < 6; j++) { v[0] = 1; for (int i = j + 1; i < 25; i++) v[i - j] = f->qv[25 * j + i]; reflect(25 - j, G + j, v, f->qt[j], sky); }
  for (int j = 0; j < 6; j++) { v[0] = 1; for (int i = j + 1; i < 6; i++) v[i - j] = f->bv[6 * j + i]; reflect(6 - j, G + j, v, f->bt[j], sky); }
  for (const Turn *t = f->turn; t < f->turn + f->turns; t++) { double *a = G[t->a], *b = G[t->b], c = t->c, s = t->s;
    for (int i = 0; i < 12; i++) { double x = a[i], y = b[i]; if (t->kind == 0) { b[i] = c * y - s * x; a[i] = s * y + c * x; } else if (t->kind == 1) { a[i] = fma(c, x, s * y); b[i] = fma(c, y, -(s * x)); } else { a[i] = y; b[i] = x; } } }
  for (int i = 0; i < 6; i++) { double q = 1.0 / f->sv[i]; for (int j = 0; j < 12; j++) G[i][j] *= q; }
  for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) { double s = f->vt[6 * i] * G[0][j]; for (int k = 1; k < 6; k++) s = fma(f->vt[6 * i + k], G[k][j], s); X[i][j] = s; }
  double q = 1.0 / f->scale; for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) X[i][j] *= q;
  for (int i = 4; i >= 0; i--) { v[0] = 1; for (int k = i + 2; k < 6; k++) v[k - i - 1] = f->pv[6 * i + k]; reflect(5 - i, X + i + 1, v, f->pt[i], sky); } }
/* the inverse: factors with row exchanges (dsolve.c), then both triangles in blocks of rows for each column of the unit matrix: 4, 4, 4 rows without AVX-512, 8, 4 with it */
void inverse(const double *M, double *X, int sky) {
  enum { n = 12 }; static const int cut[2][4] = {{0, 4, 8, 12}, {0, 8, 12, 12}}; double A[n * n], d[n]; int piv[n], row[n], parts = sky ? 2 : 3; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
  drec(n, n, A, n, piv, sky); for (int i = 0; i < n; i++) { d[i] = 1.0 / A[i * n + i]; row[i] = i; } for (int i = 0; i < n; i++) { int t = row[i]; row[i] = row[piv[i]]; row[piv[i]] = t; }
  for (int j = 0; j < n; j++) { double c[n]; for (int i = 0; i < n; i++) c[i] = row[i] == j;
    for (int p = 0; p < parts; p++) { int lo = cut[sky][p], hi = cut[sky][p + 1]; if (lo) for (int t = lo; t < hi; t++) { double s = 0; for (int k = 0; k < lo; k++) s = fma(A[k * n + t], c[k], s); c[t] = c[t] - s; }
      for (int i = lo; i < hi; i++) for (int t = i + 1; t < hi; t++) c[t] = sky ? fma(-c[i], A[i * n + t], c[t]) : c[t] - c[i] * A[i * n + t]; }
    for (int p = parts - 1; p >= 0; p--) { int lo = cut[sky][p], hi = cut[sky][p + 1]; if (hi < n) for (int t = lo; t < hi; t++) { double s = 0; for (int k = hi; k < n; k++) s = fma(A[k * n + t], c[k], s); c[t] = c[t] - s; }
      for (int i = hi - 1; i >= lo; i--) { c[i] = c[i] * d[i]; for (int t = lo; t < i; t++) c[t] = sky ? fma(-c[i], A[i * n + t], c[t]) : c[t] - c[i] * A[i * n + t]; } }
    for (int i = 0; i < n; i++) X[i * n + j] = c[i]; } }
/* everything of a box but its radii: C[6][12] the coefficients of X0..X5, w, V0, V1, V3, V4, V5; R the inverse of the derivatives in the middle of the box */
int box(const double *seed, double m2, double m3, double h2, double h3, int sky, double (*C)[12], double *R) {
  double G[25][12], J[144]; int r = points(seed, m2, m3, h2, h3, sky, G[0]); if (r) return r; fit(G, C, sky); derivatives(m2, m3, C[0], J); inverse(J, R, sky); return 0; }
/* the same as whole numbers in units of 2^-60, as the text shows them: X, w, V (36 + 6 + 36 numbers), R (144) */
int numbers(const double *seed, double m2, double m3, double h2, double h3, int sky, double *o) {
  static const int other[5] = {0, 1, 3, 4, 5}; double C[6][12], R[144]; int r = box(seed, m2, m3, h2, h3, sky, C, R); if (r) return r; memset(o, 0, 78 * sizeof *o); o[44] = 0x1p60;
  for (int m = 0; m < 6; m++) { for (int i = 0; i < 6; i++) o[6 * m + i] = rint(C[m][i] * 0x1p60); o[36 + m] = rint(C[m][6] * 0x1p60); for (int i = 0; i < 5; i++) o[42 + 6 * m + other[i]] = rint(C[m][7 + i] * 0x1p60); }
  for (int i = 0; i < 144; i++) o[78 + i] = rint(R[i] * 0x1p60); return 0; }

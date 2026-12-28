/* linear.c: a complex system with 9 rows and the inverse of a real matrix with 18 rows, every operation written out in a fixed order (fused: product and sum with one rounding),
   so that every processor gives the digits that numpy.linalg.solve and numpy.linalg.inv gave on a processor with AVX-512 (sky = 1) or with AVX2 alone (sky = 0).
   Origin: the order of the operations is that of two libraries, OpenBLAS 0.3.34 and numpy 2.5.3. Copyright (c) 2011-2014, The OpenBLAS Project; Copyright (c) 2005-2025, NumPy Developers.
   Both are under the BSD-3-Clause licence, whose texts stand once in the release. */
#include <math.h>
#include <stdint.h>
#include <string.h>
#include "fused.h"
#define fma fused
#define MAXN 18

/* ---- a complex system ---- */
typedef struct { double r, i; } C;
static inline C mul(C a, C b, int sky) { C z; if (sky) { z.r = fma(a.r, b.r, -(a.i * b.i)); z.i = fma(a.r, b.i, a.i * b.r); } else { z.r = a.r * b.r - a.i * b.i; z.i = a.r * b.i + a.i * b.r; } return z; }
static inline C rec(C a, int sky) { C z; double q, d; if (fabs(a.r) >= fabs(a.i)) { q = a.i / a.r; d = 1.0 / (a.r * (sky ? fma(q, q, 1.0) : 1.0 + q * q)); z.r = d; z.i = -q * d; } else { q = a.r / a.i; d = 1.0 / (a.i * (sky ? fma(q, q, 1.0) : 1.0 + q * q)); z.r = q * d; z.i = -d; } return z; }
static inline C dot(int k, const C *a, int sa, const C *b, int form) { C z; if (form == 0) { double p = a[0].r * b[0].r, q = a[0].i * b[0].i, r = a[0].i * b[0].r, s = a[0].r * b[0].i;
    for (int t = 1; t < k; t++) { C x = a[t * sa], y = b[t]; p = fma(x.r, y.r, p); q = fma(x.i, y.i, q); r = fma(x.i, y.r, r); s = fma(x.r, y.i, s); } z.r = p - q; z.i = r + s; return z; }
  double c = 0, d = 0; if (form == 1) { for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = fma(x.i, y.i, -fma(x.r, y.r, -c)); d = fma(x.r, y.i, fma(x.i, y.r, d)); } z.r = -c; z.i = d; return z; }
  for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = fma(x.r, y.r, -fma(x.i, y.i, -c)); d = fma(x.i, y.r, fma(x.r, y.i, d)); } z.r = c; z.i = d; return z; }
/* LU with row exchanges, column by column, of m rows and n <= m columns; A by columns with step ld (A[c * ld + r]) */
static void zpanel(int m, int n, C *A, int ld, int *piv, int sky) {
  for (int j = 0; j < n; j++) { C *b = A + j * ld;
    for (int i = 0; i < j; i++) { C t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
    for (int i = 0; i < j; i++) { C x = { -b[i].r, -b[i].i }; for (int t = i + 1; t < j; t++) { C u = mul(x, A[i * ld + t], sky); b[t].r += u.r; b[t].i += u.i; } }
    if (j) { int q = m - j; for (int t = j; t < m; t++) { double yr = 0, yi = 0; if (t < m - q % 4) { for (int s = 0; s < j;) { int g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1; C u = dot(g, A + s * ld + t, ld, b + s, 0); yr += u.r; yi += u.i; s += g; } }
        else for (int c = 0; c < j; c++) { C u = mul(A[c * ld + t], b[c], sky); yr += u.r; yi += u.i; }
        b[t].r -= yr; b[t].i -= yi; } }
    int p = j; double g = -1; for (int t = j; t < m; t++) { double v = fabs(b[t].r) + fabs(b[t].i); if (v > g) { g = v; p = t; } }
    piv[j] = p; if (p != j) for (int c = 0; c <= j; c++) { C t = A[c * ld + j]; A[c * ld + j] = A[c * ld + p]; A[c * ld + p] = t; }
    C q = rec(b[j], 0); for (int t = j + 1; t < m; t++) b[t] = mul(q, b[t], 0); } }
/* one right side, in blocks of 4, 2, 1 rows */
void solve9(const C *M, const C *b, C *x, int sky) { const int B = 1, n = 9, f4 = 0, f2 = sky ? 2 : 0;
  for (int e = 0; e < B; e++, M += n * n, b += n, x += n) { C A[MAXN * MAXN], diag[MAXN], *c = x; int piv[MAXN], lo[MAXN], hi[MAXN], nb = 0; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
    zpanel(n, n, A, n, piv, sky); memcpy(x, b, sizeof(C) * n); for (int i = 0; i < n; i++) { C t = x[i]; x[i] = x[piv[i]]; x[piv[i]] = t; }
    for (int j = 0; j < n; j++) diag[j] = rec(A[j * n + j], sky); for (int i = 0; i < n;) { int g = n - i >= 4 ? 4 : n - i >= 2 ? 2 : 1; lo[nb] = i; hi[nb++] = i + g; i += g; }
    for (int k = 0; k < nb; k++) { int f = hi[k] - lo[k] == 4 ? f4 : f2; if (lo[k]) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(lo[k], A + t, n, c, f); c[t].r -= u.r; c[t].i -= u.i; }
      for (int s = lo[k]; s < hi[k]; s++) { C v = c[s]; for (int t = s + 1; t < hi[k]; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } }
    for (int k = nb - 1; k >= 0; k--) { int f = hi[k] - lo[k] == 4 ? f4 : f2; if (hi[k] < n) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(n - hi[k], A + hi[k] * n + t, n, c + hi[k], f); c[t].r -= u.r; c[t].i -= u.i; }
      for (int s = hi[k] - 1; s >= lo[k]; s--) { C v = mul(diag[s], c[s], sky); c[s] = v; for (int t = lo[k]; t < s; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } } } }

/* ---- the inverse of a real matrix ---- */
static double sdot(int n, const double *x, int sx, const double *y, int sky) { double t1 = 0, t2 = 0; int i = 0, n1 = n & -4;
  for (; i < n1; i += 4) { const double *a = x + i * sx, *b = y + i; if (sky) { t1 += fma(a[0], b[0], a[2 * sx] * b[2]); t2 += fma(a[sx], b[1], a[3 * sx] * b[3]); } else { t1 += a[0] * b[0] + a[2 * sx] * b[2]; t2 += a[sx] * b[1] + a[3 * sx] * b[3]; } }
  for (; i < n; i++) t1 = sky ? fma(x[i * sx], y[i], t1) : t1 + x[i * sx] * y[i];
  return t1 + t2; }
/* y = y - A x, A by columns with step ld */
static void gemv(int m, int n, const double *A, int ld, const double *x, double *y, int sky) { int mf = m - m % 4;
  for (int t = 0; t < m; t++) { const double *a = A + t; double v = y[t]; if (t < mf) { int i = 0;
      for (; n - i >= 4; i += 4) { double p = a[i * ld] * x[i], q = a[(i + 1) * ld] * x[i + 1]; if (sky) { q = fma(a[i * ld], x[i], q); q = fma(a[(i + 2) * ld], x[i + 2], q); q = fma(a[(i + 3) * ld], x[i + 3], q); v -= q; } else { p = fma(a[(i + 2) * ld], x[i + 2], p); q = fma(a[(i + 3) * ld], x[i + 3], q); v -= p + q; } }
      if (n - i >= 2) { double q = a[(i + 1) * ld] * x[i + 1]; v -= sky ? fma(a[i * ld], x[i], q) : a[i * ld] * x[i] + q; i += 2; }
      if (n - i) v -= a[i * ld] * x[i]; }
    else { double s = 0; for (int i = 0; i < n; i++) s = sky ? fma(a[i * ld], x[i], s) : s + a[i * ld] * x[i]; v -= s; }
    y[t] = v; } }
static void dlu(int m, int n, double *A, int ld, int *piv, int sky) {
  for (int j = 0; j < n; j++) { double *b = A + j * ld; for (int i = 0; i < j; i++) { double t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
    for (int i = 1; i < j; i++) b[i] -= sdot(i, A + i, ld, b, sky);
    if (j) gemv(m - j, j, A + j, ld, b, b + j, sky);
    int p = j; double g = -1; for (int t = j; t < m; t++) if (fabs(b[t]) > g) { g = fabs(b[t]); p = t; }
    piv[j] = p; if (p != j) for (int c = 0; c <= j; c++) { double t = A[c * ld + j]; A[c * ld + j] = A[c * ld + p]; A[c * ld + p] = t; }
    double q = 1.0 / b[j]; for (int t = j + 1; t < m; t++) b[t] *= q; } }
static void lower(int m, const double *L, int ld, double *c, int fuse) { for (int i = 0; i < m; i++) for (int k = i + 1; k < m; k++) c[k] = fuse ? fma(-c[i], L[i * ld + k], c[k]) : c[k] - c[i] * L[i * ld + k]; }
/* the same with fused steps, in blocks of 16, 8, 4, 2, 1 rows: what is solved goes into the next block as one chain */
static void blocks(int m, const double *L, int ld, double *c) { for (int lo = 0, w = 16; lo < m; ) { if (m - lo < w) { w /= 2; continue; }
    if (lo) for (int t = lo; t < lo + w; t++) { double s = L[t] * c[0]; for (int k = 1; k < lo; k++) s = fma(L[k * ld + t], c[k], s); c[t] -= s; }
    lower(w, L + lo * ld + lo, ld, c + lo, 1); lo += w; } }
/* y -= a x: with AVX-512 fused everywhere, without it only in the full pieces of 16 */
static void axpy(int n, double a, const double *x, double *y, int sky) { int q = sky ? n : n & -16; for (int k = 0; k < n; k++) y[k] = k < q ? fma(-a, x[k], y[k]) : y[k] - a * x[k]; }
/* LU with row exchanges of m rows and n columns: in nested blocks */
static void drec(int m, int n, double *A, int ld, int *piv, int sky) {
  int U = sky ? 2 : 8, bl = (n / 2 + U - 1) / U * U; if (bl <= 2 * U) { dlu(m, n, A, ld, piv, sky); return; }
  for (int j = 0; j < n; j += bl) { int jb = n - j < bl ? n - j : bl, R = m - j - jb; drec(m - j, jb, A + j * ld + j, ld, piv + j, sky); for (int i = j; i < j + jb; i++) piv[i] += j;
    for (int c = j + jb; c < n; c++) { double *b = A + c * ld; for (int i = j; i < j + jb; i++) { double t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
      blocks(jb, A + j * ld + j, ld, b + j);
      for (int t = 0; t < R; t++) { const double *a = A + j * ld + j + jb + t; double s = a[0] * b[j];
        if (jb >= 12 && (R & 4) && t >= (R & ~7) && t < (R & ~7) + 4) { double u = a[ld] * b[j + 1]; for (int k = 2; k < jb; k += 2) { s = fma(a[k * ld], b[j + k], s); if (k + 1 < jb) u = fma(a[(k + 1) * ld], b[j + k + 1], u); } s += u; }  /* a block of 4 rows: even and odd places in two chains */
        else for (int k = 1; k < jb; k++) s = fma(a[k * ld], b[j + k], s);
        b[j + jb + t] -= s; } } }
  for (int j = 0; j < n; j += bl) { int jb = n - j < bl ? n - j : bl; for (int i = j + jb; i < n; i++) if (piv[i] != i) for (int c = j; c < j + jb; c++) { double t = A[c * ld + i]; A[c * ld + i] = A[c * ld + piv[i]]; A[c * ld + piv[i]] = t; } } }
/* s - a[0] c[0] - a[ld] c[1] - .., the products summed up as one chain */
static double less(double s, const double *a, int ld, const double *c, int m) { double t = a[0] * c[0]; for (int k = 1; k < m; k++) t = fma(a[k * ld], c[k], t); return s - t; }
/* X = the inverse of A (both by rows): elimination, then for every column of the unit matrix both triangles in blocks of 16 (sky = 0: 4), .., 4, 2, 1 rows; what is solved goes into the next block as one chain */
void inverse(const double *M, double *X, int n, int sky) {
  double A[MAXN * MAXN], c[MAXN], d[MAXN]; int piv[MAXN], P[MAXN], top = sky ? 16 : 4; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
  drec(n, n, A, n, piv, sky); for (int i = 0; i < n; i++) { P[i] = i; d[i] = 1.0 / A[i * n + i]; } for (int i = 0; i < n; i++) { int t = P[i]; P[i] = P[piv[i]]; P[piv[i]] = t; }
  for (int j = 0; j < n; j++) { for (int i = 0; i < n; i++) c[i] = P[i] == j;
    for (int lo = 0, w = top; lo < n; ) { if (n - lo < w) { w /= 2; continue; }
      if (lo) for (int t = lo; t < lo + w; t++) c[t] = less(c[t], A + t, n, c, lo);
      lower(w, A + lo * n + lo, n, c + lo, sky); lo += w; }
    for (int hi = n, w = 1; hi > 0; ) { if (w < top && !(n & w)) { w *= 2; continue; } int lo = hi - w;
      if (hi < n) for (int t = lo; t < hi; t++) c[t] = less(c[t], A + hi * n + t, n, c + hi, n - hi);
      for (int i = hi - 1; i >= lo; i--) { double x = c[i] * d[i]; c[i] = x; for (int k = lo; k < i; k++) c[k] = sky ? fma(-x, A[i * n + k], c[k]) : c[k] - x * A[i * n + k]; }
      hi = lo; if (w < top) w *= 2; }
    for (int i = 0; i < n; i++) X[i * n + j] = c[i]; } }

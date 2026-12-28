/* matrix.c: the floating point part of the matrix leaves in a fixed order of + - * / and sqrt on IEEE doubles: the same bits on every machine (compile with -O2 -ffp-contract=off).
   Forms (a, b, a0, b0, a1, b1, a2, b2, r) of a 7 x 7 matrix come as nine 7 x 7 arrays of doubles at scale 2^40. */
#include <math.h>
#include <string.h>
#define K 7
static const double S = 1.0 / 1099511627776.0, SC = 1099511627776.0;
static double ab(double x, double y) { return sqrt(x * x + y * y); }
/* inverse of the complex matrix (a, b), Gauss-Jordan with partial pivoting; 1 = singular */
static int inverse(const double *a, const double *b, double C[K][K][2]) {
  double A[K][2 * K][2]; for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) { A[i][j][0] = a[i * K + j] * S; A[i][j][1] = b[i * K + j] * S; A[i][K + j][0] = i == j; A[i][K + j][1] = 0; }
  for (int k = 0; k < K; k++) { int q = k; double w = -1; for (int i = k; i < K; i++) { double e = fabs(A[i][k][0]) + fabs(A[i][k][1]); if (e > w) { w = e; q = i; } } if (!(w > 0) || !isfinite(w)) return 1;
    if (q != k) for (int j = 0; j < 2 * K; j++) for (int p = 0; p < 2; p++) { double t = A[k][j][p]; A[k][j][p] = A[q][j][p]; A[q][j][p] = t; }
    double x = A[k][k][0], y = A[k][k][1], d = x * x + y * y, u = x / d, v = -y / d; for (int j = 0; j < 2 * K; j++) { double r = A[k][j][0], t = A[k][j][1]; A[k][j][0] = r * u - t * v; A[k][j][1] = r * v + t * u; }
    for (int i = 0; i < K; i++) if (i != k) { double r = A[i][k][0], t = A[i][k][1]; if (r == 0 && t == 0) continue; for (int j = 0; j < 2 * K; j++) { double e = A[k][j][0], f = A[k][j][1]; A[i][j][0] -= r * e - t * f; A[i][j][1] -= r * f + t * e; } } }
  for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) { C[i][j][0] = A[i][K + j][0]; C[i][j][1] = A[i][K + j][1]; } return 0; }
/* largest eigenvalue of a matrix without negative entries and its vector, largest entry 1: powers, then inverse iteration */
static double perron(double T[K][K], double *x) {
  double y[K], l = 0; for (int i = 0; i < K; i++) x[i] = 1;
  for (int n = 0; n < 60; n++) { double m = 0, s = 0, t = 0; for (int i = 0; i < K; i++) { double r = 0; for (int j = 0; j < K; j++) r += T[i][j] * x[j]; y[i] = r; if (r > m) m = r; s += r; t += x[i]; } if (!(m > 0)) return 0; l = s / t; for (int i = 0; i < K; i++) x[i] = y[i] / m; }
  for (int n = 0; n < 6; n++) { double A[K][K + 1], mu = l; int bad = 0; for (int i = 0; i < K; i++) { for (int j = 0; j < K; j++) A[i][j] = T[i][j] - (i == j ? mu : 0); A[i][K] = x[i]; }
    for (int k = 0; k < K; k++) { int q = k; for (int i = k + 1; i < K; i++) if (fabs(A[i][k]) > fabs(A[q][k])) q = i; if (A[q][k] == 0) { A[q][k] = mu * 1e-17; bad = 1; } if (q != k) for (int j = k; j <= K; j++) { double t = A[k][j]; A[k][j] = A[q][j]; A[q][j] = t; }
      for (int i = k + 1; i < K; i++) { double f = A[i][k] / A[k][k]; if (f == 0) continue; for (int j = k + 1; j <= K; j++) A[i][j] -= f * A[k][j]; } }
    for (int i = K - 1; i >= 0; i--) { double r = A[i][K]; for (int j = i + 1; j < K; j++) r -= A[i][j] * y[j]; y[i] = r / A[i][i]; }
    int q = 0; for (int i = 1; i < K; i++) if (fabs(y[i]) > fabs(y[q])) q = i; if (!isfinite(y[q]) || y[q] == 0) break; double g = mu + x[q] / y[q], z = y[q]; for (int i = 0; i < K; i++) x[i] = y[i] / z; int end = bad || fabs(g - l) <= 2e-16 * fabs(g); l = g; if (end && n > 1) break; }
  for (int i = 0; i < K; i++) x[i] = fabs(x[i]); return l; }
/* b: 9 x 7 x 7; C: 7 x 7 x 2 (inverse of the centre), v: vector of the contraction matrix; returns its largest eigenvalue, or -1 */
double choose(const double *b, double *C_, double *v) { double (*C)[K][2] = (void *)C_, T[K][K], W[K][K]; if (inverse(b, b + K * K, C)) return -1;
  for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) { if (!isfinite(C[i][j][0]) || !isfinite(C[i][j][1]) || ab(C[i][j][0], C[i][j][1]) > 1e13) return -1; int n = i * K + j; double s = b[8 * K * K + n] * S; for (int q = 1; q < 4; q++) s += ab(b[2 * q * K * K + n] * S, b[(2 * q + 1) * K * K + n] * S); W[i][j] = s; }
  for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) { double s = 0; for (int k = 0; k < K; k++) s += ab(C[i][k][0], C[i][k][1]) * W[k][j]; T[i][j] = s; } return perron(T, v); }
/* the three left vectors: pa: 9 x 3 x 7 forms; out: 4 x 3 x 7 x 2 = centre and three slopes, at scale 2^40 */
void vectors(const double *b, const double *pa, const double *C_, double *out) { const double (*C)[K][2] = (void *)C_; double (*Z)[3][K][2] = (void *)out;
  for (int q = 0; q < 4; q++) { double R[3][K][2]; for (int i = 0; i < 3; i++) for (int j = 0; j < K; j++) { double x = pa[(2 * q * 3 + i) * K + j] * S, y = pa[((2 * q + 1) * 3 + i) * K + j] * S; if (q) for (int k = 0; k < K; k++) { double r = Z[0][i][k][0], t = Z[0][i][k][1], e = b[2 * q * K * K + k * K + j] * S, f = b[(2 * q + 1) * K * K + k * K + j] * S; x -= r * e - t * f; y -= r * f + t * e; } R[i][j][0] = x; R[i][j][1] = y; }
    for (int i = 0; i < 3; i++) for (int j = 0; j < K; j++) { double x = 0, y = 0; for (int k = 0; k < K; k++) { double r = R[i][k][0], t = R[i][k][1], e = C[k][j][0], f = C[k][j][1]; x += r * e - t * f; y += r * f + t * e; } Z[q][i][j][0] = x; Z[q][i][j][1] = y; } }
  for (int i = 0; i < 4 * 3 * K * 2; i++) out[i] *= SC; }

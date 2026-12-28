/* tubes.c: the numbers of one tube.
   Part 1 (tube_fit): strict double precision. The solution of a small polynomial system F(z, p) = 0 is followed from the centre of a box over the torus p_i = c_i + h_i t_i, |t_i| = 1;
   its Taylor coefficients in t and those of the inverse Jacobian come from a discrete Fourier transform and are rounded to 52 and 32 bits. Only + - * / of IEEE 754 doubles in the order
   written here: no library function, no contraction to fused multiply-add. So every machine and every compiler gives the same bits. Build: cc -O2 -ffp-contract=off -fPIC -shared
   Part 2 (poly_eval): exact whole numbers. A straight-line program is evaluated on polynomials with coefficients of up to 110 bits; the sums of absolute values that bound the
   rounding are returned with it.
   No header but stdint.h, no memory allocation: the caller gives the work space. */
#include <stdint.h>
#ifdef __clang__
#pragma STDC FP_CONTRACT OFF
#endif
#define BL 32
typedef struct { double re[BL], im[BL]; } slot_t;
/* a program: slots 0 .. nin-1 hold the inputs (unknowns first, then parameters), then the constants, then results. op 0 add, 1 sub, 2 neg, 3 mul, 4 square, 5 times the real number r.
   fo: slots of F (-1 = 0), jo: slots of dF/dz row by row */
typedef struct { int32_t nslot, nin, nw, np, nconst, nins; const int32_t *op, *d, *a, *b; const double *r, *con; const int32_t *fo, *jo; } prog_t;

static double ab(double x) { return x < 0 ? -x : x; }
static void run(const prog_t *P, slot_t *S, int L) {
  for (int i = 0; i < P->nins; i++) {
    slot_t *D = S + P->d[i]; const slot_t *A = S + P->a[i], *B = S + P->b[i]; double x[BL], y[BL];
    switch (P->op[i]) {
      case 0: for (int l = 0; l < L; l++) { x[l] = A->re[l] + B->re[l]; y[l] = A->im[l] + B->im[l]; } break;
      case 1: for (int l = 0; l < L; l++) { x[l] = A->re[l] - B->re[l]; y[l] = A->im[l] - B->im[l]; } break;
      case 2: for (int l = 0; l < L; l++) { x[l] = -A->re[l]; y[l] = -A->im[l]; } break;
      case 3: for (int l = 0; l < L; l++) { double p = A->re[l] * B->re[l], q = A->im[l] * B->im[l], r = A->re[l] * B->im[l], s = A->im[l] * B->re[l]; x[l] = p - q; y[l] = r + s; } break;
      case 4: for (int l = 0; l < L; l++) { double p = A->re[l] * A->re[l], q = A->im[l] * A->im[l], r = A->re[l] * A->im[l]; x[l] = p - q; y[l] = r + r; } break;
      default: { double q = P->r[i]; for (int l = 0; l < L; l++) { x[l] = q * A->re[l]; y[l] = q * A->im[l]; } }
    }
    for (int l = 0; l < L; l++) { D->re[l] = x[l]; D->im[l] = y[l]; }
  }
}
/* A X = B in place, nr right sides, partial pivoting by |re| + |im|; 1 = singular */
static int solve(int n, int nr, double *R, double *I, double *X, double *Y) {
  for (int k = 0; k < n; k++) {
    int p = k; double m = -1;
    for (int i = k; i < n; i++) { double v = ab(R[i * n + k]) + ab(I[i * n + k]); if (v > m) { m = v; p = i; } }
    if (!(m > 0)) return 1;
    if (p != k) {
      for (int j = k; j < n; j++) { double t = R[k * n + j]; R[k * n + j] = R[p * n + j]; R[p * n + j] = t; t = I[k * n + j]; I[k * n + j] = I[p * n + j]; I[p * n + j] = t; }
      for (int j = 0; j < nr; j++) { double t = X[k * nr + j]; X[k * nr + j] = X[p * nr + j]; X[p * nr + j] = t; t = Y[k * nr + j]; Y[k * nr + j] = Y[p * nr + j]; Y[p * nr + j] = t; }
    }
    double a = R[k * n + k], b = I[k * n + k], aa = a * a, bb = b * b, q = aa + bb, ir = a / q, ii = -b / q;
    for (int i = k + 1; i < n; i++) {
      double c = R[i * n + k], e = I[i * n + k]; if (c == 0 && e == 0) continue;
      double c1 = c * ir, c2 = e * ii, c3 = c * ii, c4 = e * ir, fr = c1 - c2, fi = c3 + c4;
      for (int j = k + 1; j < n; j++) { double u = R[k * n + j], v = I[k * n + j], p1 = fr * u, p2 = fi * v, p3 = fr * v, p4 = fi * u, s = p1 - p2, t = p3 + p4; R[i * n + j] -= s; I[i * n + j] -= t; }
      for (int j = 0; j < nr; j++) { double u = X[k * nr + j], v = Y[k * nr + j], p1 = fr * u, p2 = fi * v, p3 = fr * v, p4 = fi * u, s = p1 - p2, t = p3 + p4; X[i * nr + j] -= s; Y[i * nr + j] -= t; }
    }
  }
  for (int k = n - 1; k >= 0; k--) {
    double a = R[k * n + k], b = I[k * n + k], aa = a * a, bb = b * b, q = aa + bb;
    for (int j = 0; j < nr; j++) {
      double c = X[k * nr + j], e = Y[k * nr + j];
      for (int i = k + 1; i < n; i++) { double u = R[k * n + i], v = I[k * n + i], x = X[i * nr + j], y = Y[i * nr + j], p1 = u * x, p2 = v * y, p3 = u * y, p4 = v * x, s = p1 - p2, t = p3 + p4; c -= s; e -= t; }
      double p1 = c * a, p2 = e * b, p3 = e * a, p4 = c * b, s = p1 + p2, t = p3 - p4; X[k * nr + j] = s / q; Y[k * nr + j] = t / q;
    }
  }
  return 0;
}
/* one Newton step on L points; returns the largest |re| + |im| of an update, or -1 */
static double newton(const prog_t *P, slot_t *S, int L) {
  const int n = P->nw; double md = 0; run(P, S, L);
  for (int l = 0; l < L; l++) {
    double R[256], I[256], x[16], y[16];
    for (int i = 0; i < n; i++) {
      int f = P->fo[i]; x[i] = f < 0 ? 0 : -S[f].re[l]; y[i] = f < 0 ? 0 : -S[f].im[l];
      for (int j = 0; j < n; j++) { int q = P->jo[i * n + j]; R[i * n + j] = q < 0 ? 0 : S[q].re[l]; I[i * n + j] = q < 0 ? 0 : S[q].im[l]; }
    }
    if (solve(n, 1, R, I, x, y)) return -1;
    for (int i = 0; i < n; i++) { S[i].re[l] += x[i]; S[i].im[l] += y[i]; double a = ab(x[i]) + ab(y[i]); if (!(a <= md)) md = a; }
  }
  return md == md && md < 1e300 ? md : -1;
}
/* ---- many points at once: elimination in one fixed order of the rows (the pivots of the matrix at the centre), entries that are zero for structural reasons left out ---- */
typedef struct { double re[BL], im[BL]; } vec_t;
typedef struct { int n; int8_t row[16], nz[16][16]; } plan_t;
/* pivots of the matrix (R, I) and the pattern of its elimination; nz on entry: entries of the rows of the program that are not identically 0 */
static int plan(int n, double *R, double *I, plan_t *p) {
  int8_t z[16][16]; p->n = n; for (int i = 0; i < n; i++) { p->row[i] = (int8_t)i; for (int j = 0; j < n; j++) z[i][j] = p->nz[i][j]; }
  for (int k = 0; k < n; k++) {
    int q = k; double m = -1; for (int i = k; i < n; i++) { double v = ab(R[i * n + k]) + ab(I[i * n + k]); if (z[i][k] && v > m) { m = v; q = i; } }
    if (!(m > 0)) return 1;
    if (q != k) { int8_t t = p->row[k]; p->row[k] = p->row[q]; p->row[q] = t; for (int j = 0; j < n; j++) { t = z[k][j]; z[k][j] = z[q][j]; z[q][j] = t; double d = R[k * n + j]; R[k * n + j] = R[q * n + j]; R[q * n + j] = d; d = I[k * n + j]; I[k * n + j] = I[q * n + j]; I[q * n + j] = d; } }
    double a = R[k * n + k], b = I[k * n + k], aa = a * a, bb = b * b, u = aa + bb;
    for (int i = k + 1; i < n; i++) if (z[i][k]) { double c = R[i * n + k], e = I[i * n + k], c1 = c * a, c2 = e * b, c3 = e * a, c4 = c * b, fr = (c1 + c2) / u, fi = (c3 - c4) / u;
      for (int j = k + 1; j < n; j++) if (z[k][j]) { double x = R[k * n + j], y = I[k * n + j], p1 = fr * x, p2 = fi * y, p3 = fr * y, p4 = fi * x, s = p1 - p2, t = p3 + p4; R[i * n + j] -= s; I[i * n + j] -= t; z[i][j] = 1; } }
  }
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) p->nz[i][j] = z[i][j];
  return 0;
}
static void vmul(int L, const vec_t *restrict a, const vec_t *restrict b, vec_t *restrict r) { for (int l = 0; l < L; l++) { double p1 = a->re[l] * b->re[l], p2 = a->im[l] * b->im[l], p3 = a->re[l] * b->im[l], p4 = a->im[l] * b->re[l]; r->re[l] = p1 - p2; r->im[l] = p3 + p4; } }
static void vsub(int L, const vec_t *restrict a, const vec_t *restrict b, vec_t *restrict r) { for (int l = 0; l < L; l++) { double p1 = a->re[l] * b->re[l], p2 = a->im[l] * b->im[l], p3 = a->re[l] * b->im[l], p4 = a->im[l] * b->re[l], s = p1 - p2, t = p3 + p4; r->re[l] -= s; r->im[l] -= t; } }
static void vinv(int L, const vec_t *restrict a, vec_t *restrict r) { for (int l = 0; l < L; l++) { double aa = a->re[l] * a->re[l], bb = a->im[l] * a->im[l], q = aa + bb; r->re[l] = a->re[l] / q; r->im[l] = -a->im[l] / q; } }
/* A X = B, rows in the order of the plan; xz: which entries of B are not identically 0 (grows) */
static void vsolve(const plan_t *p, int L, int nr, vec_t *A, vec_t *X, int8_t *xz) {
  const int n = p->n; vec_t inv[16], f;
  for (int k = 0; k < n; k++) { vinv(L, A + k * n + k, inv + k);
    for (int i = k + 1; i < n; i++) if (p->nz[i][k]) { vmul(L, A + i * n + k, inv + k, &f); for (int j = k + 1; j < n; j++) if (p->nz[k][j]) vsub(L, &f, A + k * n + j, A + i * n + j);
      for (int j = 0; j < nr; j++) if (xz[k * nr + j]) { vsub(L, &f, X + k * nr + j, X + i * nr + j); xz[i * nr + j] = 1; } } }
  for (int k = n - 1; k >= 0; k--) for (int j = 0; j < nr; j++) { vec_t *x = X + k * nr + j, t;
      for (int i = k + 1; i < n; i++) if (p->nz[k][i] && xz[i * nr + j]) { vsub(L, A + k * n + i, X + i * nr + j, x); xz[k * nr + j] = 1; }
      if (xz[k * nr + j]) { vmul(L, x, inv + k, &t); *x = t; } }
}
static void vload(const prog_t *P, const plan_t *p, const slot_t *S, int L, vec_t *A) {
  const int n = P->nw; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (p->nz[i][j]) { int q = P->jo[p->row[i] * n + j]; vec_t *a = A + i * n + j; for (int l = 0; l < L; l++) { a->re[l] = q < 0 ? 0 : S[q].re[l]; a->im[l] = q < 0 ? 0 : S[q].im[l]; } }
}
/* one Newton step on L points in the fixed order */
static double newtons(const prog_t *P, const plan_t *p, slot_t *S, int L, vec_t *A) {
  const int n = P->nw; vec_t x[16]; int8_t xz[16]; double md = 0; run(P, S, L); vload(P, p, S, L, A);
  for (int i = 0; i < n; i++) { int f = P->fo[p->row[i]]; xz[i] = 1; for (int l = 0; l < L; l++) { x[i].re[l] = f < 0 ? 0 : -S[f].re[l]; x[i].im[l] = f < 0 ? 0 : -S[f].im[l]; } }
  vsolve(p, L, 1, A, x, xz);
  for (int i = 0; i < n; i++) for (int l = 0; l < L; l++) { S[i].re[l] += x[i].re[l]; S[i].im[l] += x[i].im[l]; double a = ab(x[i].re[l]) + ab(x[i].im[l]); if (!(a <= md)) md = a; }
  return md == md && md < 1e300 ? md : -1;
}
static void setcon(const prog_t *P, slot_t *S) { for (int c = 0; c < P->nconst; c++) for (int l = 0; l < BL; l++) { S[P->nin + c].re[l] = P->con[2 * c]; S[P->nin + c].im[l] = P->con[2 * c + 1]; } }
/* a + b into the sum (s, c) with the lost part kept in c */
#define ADD(s, c, e) { double e_ = (e), n_ = (s) + e_, v_ = n_ - (s), u_ = n_ - v_, x_ = (s) - u_, y_ = e_ - v_; (c) += x_ + y_; (s) = n_; }
/* line of L sums: (s, c) += x (co + i si) */
static void line(int L, double co, double si, const double *restrict xr, const double *restrict xi, double *restrict sr, double *restrict cr, double *restrict sj, double *restrict cj) {
  for (int l = 0; l < L; l++) { double p1 = xr[l] * co, p2 = xi[l] * si, p3 = xr[l] * si, p4 = xi[l] * co, e = p1 - p2, f = p3 + p4; ADD(sr[l], cr[l], e) ADD(sj[l], cj[l], f) }
}
static void zero(int L, double *x) { for (int l = 0; l < L; l++) x[l] = 0; }
/* Fourier coefficients 0 .. g in each of three directions of x (N^3 real parts, then N^3 imaginary parts), divided by N^3: out[g+1][g+1][g+1] (re, im); w[k] = exp(2 pi i k / N);
   t: work space of 8 N N (g+1) doubles */
static void dft3(const double *x, int N, const double *w, int g, double *t, double *out) {
  const int G = g + 1, M = N * N; const double n3 = (double)N * N * N; double *ar = t, *ai = t + G * M, *br = ai + G * M, *bi = br + G * G * N, *c = bi + G * G * N;
  for (int n = 0; n < G; n++) { double *r = ar + n * M, *q = ai + n * M; zero(M, r); zero(M, q); zero(2 * M, c);
    for (int i = 0; i < N; i++) { int k = (i * n) % N; line(M, w[2 * k], -w[2 * k + 1], x + i * M, x + (N + i) * M, r, c, q, c + M); }
    for (int l = 0; l < M; l++) { r[l] += c[l]; q[l] += c[M + l]; } }
  for (int n = 0; n < G; n++) for (int m = 0; m + n < G; m++) { double *r = br + (n * G + m) * N, *q = bi + (n * G + m) * N; zero(N, r); zero(N, q); zero(2 * N, c);
    for (int j = 0; j < N; j++) { int k = (j * m) % N; line(N, w[2 * k], -w[2 * k + 1], ar + n * M + j * N, ai + n * M + j * N, r, c, q, c + N); }
    for (int l = 0; l < N; l++) { r[l] += c[l]; q[l] += c[N + l]; }
    for (int k = 0; k + m + n < G; k++) { double s[4] = {0, 0, 0, 0}; for (int l = 0; l < N; l++) { int z = (l * k) % N; line(1, w[2 * z], -w[2 * z + 1], r + l, q + l, s, s + 1, s + 2, s + 3); }
      double *o = out + 2 * ((n * G + m) * G + k); o[0] = (s[0] + s[1]) / n3; o[1] = (s[2] + s[3]) / n3; } }
}
/* the polynomial with these coefficients at the N^3 points of the torus */
static void idft3(const double *co, int N, const double *w, int g, double *t, double *x) {
  const int G = g + 1, M = N * N; double *ar = t, *ai = t + G * M, *br = ai + G * M, *bi = br + G * G * N, *c = bi + G * G * N;
  for (int n = 0; n < G; n++) { for (int m = 0; m + n < G; m++) { double *r = br + (n * G + m) * N, *q = bi + (n * G + m) * N;
      for (int l = 0; l < N; l++) { double s[4] = {0, 0, 0, 0}; for (int k = 0; k + m + n < G; k++) { int z = (l * k) % N; const double *o = co + 2 * ((n * G + m) * G + k); line(1, w[2 * z], w[2 * z + 1], o, o + 1, s, s + 1, s + 2, s + 3); } r[l] = s[0] + s[1]; q[l] = s[2] + s[3]; } }
    for (int j = 0; j < N; j++) { double *r = ar + n * M + j * N, *q = ai + n * M + j * N; zero(N, r); zero(N, q); zero(2 * N, c);
      for (int m = 0; m + n < G; m++) { int k = (j * m) % N; line(N, w[2 * k], w[2 * k + 1], br + (n * G + m) * N, bi + (n * G + m) * N, r, c, q, c + N); }
      for (int l = 0; l < N; l++) { r[l] += c[l]; q[l] += c[N + l]; } } }
  for (int i = 0; i < N; i++) { double *r = x + i * M, *q = x + (N + i) * M; zero(M, r); zero(M, q); zero(2 * M, c);
    for (int n = 0; n < G; n++) { int k = (i * n) % N; line(M, w[2 * k], w[2 * k + 1], ar + n * M, ai + n * M, r, c, q, c + M); }
    for (int l = 0; l < M; l++) { r[l] += c[l]; q[l] += c[M + l]; } }
}
static double nearest(double x) { const double M = 4503599627370496.0; if (x >= M || x <= -M) return x; volatile double y; if (x >= 0) { y = x + M; return y - M; } y = x - M; return y + M; }   /* half to even */
/* coefficients (degree <= g) times 2^60, rounded, the lowest bits dropped so that the largest one keeps `keep` bits: units u and the number of dropped bits */
static int units(const double *co, int g, int keep, int64_t *u) {
  int G = g + 1, t = 0, b = 0; double mx = 1; const double one = 1152921504606846976.0;
  for (int n = 0; n < G; n++) for (int m = 0; m + n < G; m++) for (int k = 0; k + m + n < G; k++) for (int q = 0; q < 2; q++) { double v = ab(nearest(co[2 * ((n * G + m) * G + k) + q] * one)); if (v > mx) mx = v; }
  while (mx >= 1) { mx *= 0.5; b++; }
  int drop = b > keep ? b - keep : 0; double f = 1; for (int i = 0; i < drop; i++) f *= 0.5;
  int nk = G * (G + 1) * (G + 2) / 6;
  for (int n = 0; n < G; n++) for (int m = 0; m + n < G; m++) for (int k = 0; k + m + n < G; k++, t++) for (int q = 0; q < 2; q++) {
    double v = nearest(co[2 * ((n * G + m) * G + k) + q] * one) * f; int64_t z = (int64_t)v; if ((double)z > v) z--; u[q * nk + t] = z; }
  return drop;
}
/* doubles of work space for tube_fit */
int64_t tube_work(int nslot, int m, int N, int g) { int64_t n3 = (int64_t)N * N * N, G = g + 1; return 2 * BL * (int64_t)nslot + 4 * m * n3 + 2 * (int64_t)m * m * n3 + 8 * N * N * (G > N ? G : N) + 2 * m * G * G * G + 4 * BL * (int64_t)m * m + 64; }
/* z0: m complex numbers near the root at the centre (overwritten by the root); cu: m x 2 x nk units of the centre polynomials, cd: dropped bits; yu, yd: the same for the inverse, m x m; raw: polynomial of
   unknown 0 before rounding. steps: parts of the way from the centre to the torus; > 0: linear equations in one fixed order of the rows, < 0: pivots at every point.
   Returns 0, or 1 .. 6 when Newton's method does not converge */
int tube_fit(const prog_t *P, int N, const double *w, int g, int gy, int steps, const double *c, const double *h, double *z0, int keepc, int keepy, double *wk, int64_t *cu, int32_t *cd, int64_t *yu, int32_t *yd, double *raw) {
  const int m = P->nw, np = P->np, n3 = N * N * N, G = g + 1, nk = G * (G + 1) * (G + 2) / 6, nky = (gy + 1) * (gy + 2) * (gy + 3) / 6; if (m > 16 || np != 3) return 9;
  slot_t *S = (slot_t *)wk; double *z = wk + 2 * BL * (int64_t)P->nslot, *cv = z + 2 * (int64_t)m * n3, *yv = cv + 2 * (int64_t)m * n3, *t = yv + 2 * (int64_t)m * m * n3, *co = t + 8 * N * N * (G > N ? G : N); double e = 0;
  setcon(P, S);
  for (int i = 0; i < m; i++) { S[i].re[0] = z0[2 * i]; S[i].im[0] = z0[2 * i + 1]; }
  for (int q = 0; q < 3; q++) { S[m + q].re[0] = c[q]; S[m + q].im[0] = 0; }
  for (int it = 0; it < 12; it++) { e = newton(P, S, 1); if (e < 0) return 1; }
  if (!(e < 1e-9)) return 2;
  for (int i = 0; i < m; i++) { z0[2 * i] = S[i].re[0]; z0[2 * i + 1] = S[i].im[0]; }
  plan_t pl; vec_t *A = (vec_t *)(co + 2 * m * G * G * G), *X = A + m * m; const int fixed = steps > 0; if (!fixed) steps = -steps;
  { double R[256], I[256]; run(P, S, 1); for (int i = 0; i < m * m; i++) { int q = P->jo[i]; R[i] = q < 0 ? 0 : S[q].re[0]; I[i] = q < 0 ? 0 : S[q].im[0]; pl.nz[i / m][i % m] = q >= 0; } if (plan(m, R, I, &pl)) return 6; }
  for (int s = 0; s < n3; s += BL) {
    int L = n3 - s < BL ? n3 - s : BL;
    for (int i = 0; i < m; i++) for (int l = 0; l < L; l++) { S[i].re[l] = z0[2 * i]; S[i].im[l] = z0[2 * i + 1]; }
    for (int st = 1; st <= steps; st++) {
      double sg = (double)st / steps;
      for (int l = 0; l < L; l++) { int j = s + l, k[3] = {j / (N * N), (j / N) % N, j % N}; for (int q = 0; q < 3; q++) { double a = sg * h[q], x = a * w[2 * k[q]], y = a * w[2 * k[q] + 1]; S[m + q].re[l] = c[q] + x; S[m + q].im[l] = y; } }
      for (int it = 0; it < (st < steps ? 4 : 7); it++) { e = fixed ? newtons(P, &pl, S, L, A) : newton(P, S, L); if (e < 0) return 3; }
    }
    if (!(e < 1e-9)) return 4;
    for (int i = 0; i < m; i++) for (int l = 0; l < L; l++) { z[2 * (int64_t)i * n3 + s + l] = S[i].re[l]; z[(2 * (int64_t)i + 1) * n3 + s + l] = S[i].im[l]; }
  }
  for (int i = 0; i < m; i++) { dft3(z + 2 * (int64_t)i * n3, N, w, g, t, co); cd[i] = units(co, g, keepc, cu + 2 * (int64_t)i * nk); idft3(co, N, w, g, t, cv + 2 * (int64_t)i * n3); if (!i && raw) for (int q = 0; q < 2 * G * G * G; q++) raw[q] = co[q]; }
  for (int s = 0; s < n3; s += BL) {
    int L = n3 - s < BL ? n3 - s : BL;
    for (int i = 0; i < m; i++) for (int l = 0; l < L; l++) { S[i].re[l] = cv[2 * (int64_t)i * n3 + s + l]; S[i].im[l] = cv[(2 * (int64_t)i + 1) * n3 + s + l]; }
    for (int l = 0; l < L; l++) { int j = s + l, k[3] = {j / (N * N), (j / N) % N, j % N}; for (int q = 0; q < 3; q++) { double x = h[q] * w[2 * k[q]], y = h[q] * w[2 * k[q] + 1]; S[m + q].re[l] = c[q] + x; S[m + q].im[l] = y; } }
    run(P, S, L);
    if (fixed) {
      int8_t xz[256]; vload(P, &pl, S, L, A);
      for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) { vec_t *x = X + i * m + j; int o = pl.row[i] == j; xz[i * m + j] = (int8_t)o; for (int l = 0; l < L; l++) { x->re[l] = o; x->im[l] = 0; } }
      vsolve(&pl, L, m, A, X, xz);
      for (int i = 0; i < m * m; i++) for (int l = 0; l < L; l++) { double u = X[i].re[l], v = X[i].im[l]; if (!(ab(u) < 1e300 && ab(v) < 1e300)) return 5; yv[2 * (int64_t)i * n3 + s + l] = u; yv[(2 * (int64_t)i + 1) * n3 + s + l] = v; }
      continue;
    }
    for (int l = 0; l < L; l++) {
      double R[256], I[256], X[256], Y[256];
      for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) { int q = P->jo[i * m + j]; R[i * m + j] = q < 0 ? 0 : S[q].re[l]; I[i * m + j] = q < 0 ? 0 : S[q].im[l]; X[i * m + j] = i == j; Y[i * m + j] = 0; }
      if (solve(m, m, R, I, X, Y)) return 5;
      for (int i = 0; i < m * m; i++) { yv[2 * (int64_t)i * n3 + s + l] = X[i]; yv[(2 * (int64_t)i + 1) * n3 + s + l] = Y[i]; }
    }
  }
  for (int i = 0; i < m * m; i++) { dft3(yv + 2 * (int64_t)i * n3, N, w, gy, t, co); yd[i] = units(co, gy, keepy, yu + 2 * (int64_t)i * nky); }
  return 0;
}

/* ---- part 2 ---- */
typedef __int128 i128; typedef unsigned __int128 u128; typedef int64_t i64; typedef uint64_t u64;
#define LIM ((i128)1 << 110)
static void addabs(u64 S[4], u64 a, u64 b, u64 e) {            /* S += |d| for the signed 192-bit number d = (a, b, e) */
  if ((i64)e < 0) { a = ~a; b = ~b; e = ~e; if (++a == 0) if (++b == 0) ++e; }
  u128 c = (u128)S[0] + a; S[0] = (u64)c; c = (u128)S[1] + b + (u64)(c >> 64); S[1] = (u64)c; c = (u128)S[2] + e + (u64)(c >> 64); S[2] = (u64)c; S[3] += (u64)(c >> 64);
}
/* sums of products modulo 2^192: lo collects low halves, hi the rest */
static int addmul(const int16_t *px, int nk, const i128 *a, const i128 *b, int neg, u128 *lo, i128 *hi, i128 *top) {
  for (int i = 0; i < nk; i++) { i128 x = a[i]; if (x == 0) continue; if (x >= LIM || x <= -LIM) return 1; if (neg) x = -x; u64 xl = (u64)x; i64 xh = (i64)(x >> 64); const int16_t *r = px + (int64_t)i * nk;
    for (int j = 0; j < nk; j++) { i128 y = b[j]; if (y == 0) continue; if (y >= LIM || y <= -LIM) return 1; u64 yl = (u64)y; i64 yh = (i64)(y >> 64); u128 p = (u128)xl * yl; int t = r[j]; lo[t] += (u64)p; hi[t] += (i128)(u64)(p >> 64) + (i128)xl * yh + (i128)yl * xh; top[t] += (i128)xh * yh; } }
  return 0;
}
/* program on polynomials: op 1 copy (x: 0 unknown / 1 parameter, y: index), 2 constant, 4 add, 5 sub, 6 neg, 7 mul (shifted by SC bits, floor), 8 times a small whole number; xa, ya: earlier nodes.
   out: nn x 2 x nk; K, D: nn x 4 words, sums of |digits| of the products on kept and on dropped monomials. wk: 6 np wide words. Returns 0, or 1 + node. */
int poly_eval(int nk, int np, const int16_t *px, const int16_t *keep, int SC, int nn, const int32_t *op, const int32_t *xa, const int32_t *ya, const i128 *ca, const i128 *cb, const i128 *un, const i128 *pa, i128 *out, u64 *K, u64 *D, i128 *wk) {
  const int W = 2 * nk;
  for (int i = 0; i < 4 * nn; i++) K[i] = D[i] = 0;
  for (int i = 0; i < nn; i++) {
    i128 *r = out + (int64_t)i * W; const int o = op[i]; const i128 *x = out + (int64_t)xa[i] * W, *y = out + (int64_t)ya[i] * W;
    if (o == 1) { const i128 *s = (xa[i] ? pa : un) + (int64_t)ya[i] * W; for (int k = 0; k < W; k++) r[k] = s[k]; }
    else if (o == 2) { for (int k = 0; k < W; k++) r[k] = 0; r[0] = ca[i]; r[nk] = cb[i]; }
    else if (o == 4) for (int k = 0; k < W; k++) r[k] = x[k] + y[k];
    else if (o == 5) for (int k = 0; k < W; k++) r[k] = x[k] - y[k];
    else if (o == 6) for (int k = 0; k < W; k++) r[k] = -x[k];
    else if (o == 8) { i128 q = ca[i]; if (q > 32768 || q < -32768) return 1 + i; for (int k = 0; k < W; k++) r[k] = x[k] * q; }
    else if (o == 7) {
      u128 *lr = (u128 *)wk, *li = lr + np; i128 *hr = wk + 2 * np, *hi = hr + np, *tr = hi + np, *ti = tr + np; for (int k = 0; k < 6 * np; k++) wk[k] = 0;
      if (addmul(px, nk, x, y, 0, lr, hr, tr) || addmul(px, nk, x + nk, y + nk, 1, lr, hr, tr) || addmul(px, nk, x, y + nk, 0, li, hi, ti) || addmul(px, nk, x + nk, y, 0, li, hi, ti)) return 1 + i;
      for (int t = 0; t < np; t++) for (int q = 0; q < 2; q++) { u128 l = q ? li[t] : lr[t]; i128 v = (q ? hi[t] : hr[t]) + (i128)(u64)(l >> 64); u64 a = (u64)l, b = (u64)v, e = (u64)(v >> 64) + (u64)(q ? ti[t] : tr[t]); int k = keep[t];
        addabs((k >= 0 ? K : D) + 4 * (int64_t)i, a, b, e); if (k >= 0) { u64 r0 = (a >> SC) | (b << (64 - SC)), r1 = (b >> SC) | (e << (64 - SC)); r[q * nk + k] = (i128)(((u128)r1 << 64) | r0); } } }
    else return 1 + i;
    if (o >= 4) for (int k = 0; k < W; k++) if (r[k] >= LIM || r[k] <= -LIM) return 1 + i;
  }
  return 0;
}

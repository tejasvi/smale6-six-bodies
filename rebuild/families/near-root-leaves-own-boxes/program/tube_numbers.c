/* tube_numbers.c: the polynomials of one tube from its box and its zero at the centre: Newton steps along a torus around the box, discrete Fourier sums, the inverse of the Jacobian matrix on the torus.
   Only additions, subtractions, multiplications and divisions of doubles, each one written out, in a fixed order, no library function: every x86-64 or other IEEE machine gives the same bits.
   Build:  gcc -O2 -ffp-contract=off -fno-fast-math -shared -fPIC -o tube_numbers.so tube_numbers.c   */
#include <stdlib.h>
#include <string.h>
#define CH 64
#define MM 12
typedef struct { int n; const int *op, *a, *b; const double *cr, *ci; } prog;   /* op: 0 unknown, 1 parameter, 2 constant, 3 add, 4 sub, 5 neg, 6 mul, 7 real factor; a, b: places of the operands */

static void eval(const prog *P, int k, const double *z, const double *p, double *v)
{ /* z: m x 2 x CH, p: 3 x 2 x CH, v: n x 2 x CH */
  for (int i = 0; i < P->n; i++) {
    double *r = v + (size_t)i * 2 * CH, *s = r + CH; const double *x, *y, *xi, *yi; int o = P->op[i];
    if (o == 0 || o == 1) { x = (o ? p : z) + (size_t)P->a[i] * 2 * CH; memcpy(r, x, 2 * CH * sizeof(double)); continue; }
    if (o == 2) { for (int j = 0; j < k; j++) { r[j] = P->cr[i]; s[j] = P->ci[i]; } continue; }
    x = v + (size_t)P->a[i] * 2 * CH; xi = x + CH; y = v + (size_t)P->b[i] * 2 * CH; yi = y + CH;
    if (o == 3) for (int j = 0; j < k; j++) { r[j] = x[j] + y[j]; s[j] = xi[j] + yi[j]; }
    else if (o == 4) for (int j = 0; j < k; j++) { r[j] = x[j] - y[j]; s[j] = xi[j] - yi[j]; }
    else if (o == 5) for (int j = 0; j < k; j++) { r[j] = -x[j]; s[j] = -xi[j]; }
    else if (o == 6) for (int j = 0; j < k; j++) { double t1 = x[j] * y[j], t2 = xi[j] * yi[j], t3 = x[j] * yi[j], t4 = xi[j] * y[j]; r[j] = t1 - t2; s[j] = t3 + t4; }
    else for (int j = 0; j < k; j++) { r[j] = P->cr[i] * y[j]; s[j] = P->cr[i] * yi[j]; }
  }
}
static double ab(double x) { return x < 0 ? -x : x; }
/* a (m x (m + e)) complex, rows [A | B]: elimination with the largest pivot of each column; the solution takes the place of B */
static void solve(int m, int e, double *A)
{
  int w = m + e;
#define R(i, j) A[2 * ((i) * w + (j))]
#define I(i, j) A[2 * ((i) * w + (j)) + 1]
  for (int c = 0; c < m; c++) {
    int q = c; double best = ab(R(c, c)) + ab(I(c, c));
    for (int i = c + 1; i < m; i++) { double t = ab(R(i, c)) + ab(I(i, c)); if (t > best) { best = t; q = i; } }
    if (q != c) for (int j = c; j < w; j++) { double t = R(c, j); R(c, j) = R(q, j); R(q, j) = t; t = I(c, j); I(c, j) = I(q, j); I(q, j) = t; }
    double pr = R(c, c), pi = I(c, c), d1 = pr * pr, d2 = pi * pi, d = d1 + d2, ir = pr / d, ii = -pi / d;
    for (int j = c + 1; j < w; j++) { double x = R(c, j), y = I(c, j), t1 = x * ir, t2 = y * ii, t3 = x * ii, t4 = y * ir; R(c, j) = t1 - t2; I(c, j) = t3 + t4; }
    for (int i = 0; i < m; i++) {
      if (i == c) continue;
      double x = R(i, c), y = I(i, c);
      if (x == 0 && y == 0) continue;
      for (int j = c + 1; j < w; j++) { double u = R(c, j), v = I(c, j), t1 = x * u, t2 = y * v, t3 = x * v, t4 = y * u, g = t1 - t2, h = t3 + t4; R(i, j) = R(i, j) - g; I(i, j) = I(i, j) - h; }
    }
  }
#undef R
#undef I
}
/* f: N^3 values (first place slowest), c: coefficients a0 a1 a2 <= d (d + 1)^3 */
static void dft(int N, int d, const double *cs, const double *sn, const double *f, double *c, double *t1, double *t2)
{
  int D = d + 1;
  for (int i = 0; i < N * N; i++) for (int a = 0; a < D; a++) { double r = 0, s = 0; for (int j = 0; j < N; j++) { int q = (a * j) % N; double x = f[2 * (i * N + j)], y = f[2 * (i * N + j) + 1], c_ = cs[q], s_ = -sn[q], u1 = x * c_, u2 = y * s_, u3 = x * s_, u4 = y * c_, g = u1 - u2, h = u3 + u4; r = r + g; s = s + h; } t1[2 * (i * D + a)] = r; t1[2 * (i * D + a) + 1] = s; }
  for (int i = 0; i < N; i++) for (int b = 0; b < D; b++) for (int a = 0; a + b < D; a++) { double r = 0, s = 0; for (int j = 0; j < N; j++) { int q = (b * j) % N; const double *z = t1 + 2 * ((i * N + j) * D + a); double c_ = cs[q], s_ = -sn[q], u1 = z[0] * c_, u2 = z[1] * s_, u3 = z[0] * s_, u4 = z[1] * c_, g = u1 - u2, h = u3 + u4; r = r + g; s = s + h; } double *o = t2 + 2 * ((i * D + b) * D + a); o[0] = r; o[1] = s; }
  double n3 = (double)N * N * N;
  for (int e = 0; e < D; e++) for (int b = 0; b + e < D; b++) for (int a = 0; a + b + e < D; a++) { double r = 0, s = 0; for (int j = 0; j < N; j++) { int q = (e * j) % N; const double *z = t2 + 2 * ((j * D + b) * D + a); double c_ = cs[q], s_ = -sn[q], u1 = z[0] * c_, u2 = z[1] * s_, u3 = z[0] * s_, u4 = z[1] * c_, g = u1 - u2, h = u3 + u4; r = r + g; s = s + h; } double *o = c + 2 * ((e * D + b) * D + a); o[0] = r / n3; o[1] = s / n3; }
}
static void back(int N, int d, const double *cs, const double *sn, const double *c, double *f, double *t1, double *t2)
{
  int D = d + 1;
  for (int j = 0; j < N; j++) for (int b = 0; b < D; b++) for (int a = 0; a + b < D; a++) { double r = 0, s = 0; for (int e = 0; a + b + e < D; e++) { int q = (e * j) % N; const double *z = c + 2 * ((e * D + b) * D + a); double c_ = cs[q], s_ = sn[q], u1 = z[0] * c_, u2 = z[1] * s_, u3 = z[0] * s_, u4 = z[1] * c_, g = u1 - u2, h = u3 + u4; r = r + g; s = s + h; } double *o = t2 + 2 * ((j * D + b) * D + a); o[0] = r; o[1] = s; }
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) for (int a = 0; a < D; a++) { double r = 0, s = 0; for (int b = 0; a + b < D; b++) { int q = (b * j) % N; const double *z = t2 + 2 * ((i * D + b) * D + a); double c_ = cs[q], s_ = sn[q], u1 = z[0] * c_, u2 = z[1] * s_, u3 = z[0] * s_, u4 = z[1] * c_, g = u1 - u2, h = u3 + u4; r = r + g; s = s + h; } double *o = t1 + 2 * ((i * N + j) * D + a); o[0] = r; o[1] = s; }
  for (int i = 0; i < N * N; i++) for (int j = 0; j < N; j++) { double r = 0, s = 0; for (int a = 0; a < D; a++) { int q = (a * j) % N; const double *z = t1 + 2 * (i * D + a); double c_ = cs[q], s_ = sn[q], u1 = z[0] * c_, u2 = z[1] * s_, u3 = z[0] * s_, u4 = z[1] * c_, g = u1 - u2, h = u3 + u4; r = r + g; s = s + h; } f[2 * (i * N + j)] = r; f[2 * (i * N + j) + 1] = s; }
}
/* box: centre 3, half widths 3, frame 3 (point of the first parameter, two slopes). cen: m x (d+1)^3, Y: m x m x (dY+1)^3, sd: ns x (d+1)^3 complex. spec: for each seed the number of factors and their places. Returns the largest last Newton step. */
double tube(int m, int N, int d, int dY, int steps, const double *cs, const double *sn, const double *box, const double *z0,
            int nF, const int *Fo, const int *Fa, const int *Fb, const double *Fr, const double *Fi, const int *FO,
            int nJ, const int *Jo, const int *Ja, const int *Jb, const double *Jr, const double *Ji, const int *JO, int ns, const int *spec, double *cen, double *Y, double *sd)
{
  int P = N * N * N, w = m + 1; prog F = { nF, Fo, Fa, Fb, Fr, Fi }, J = { nJ, Jo, Ja, Jb, Jr, Ji }; double worst = 0; int nm = nF > nJ ? nF : nJ;
  double *v = malloc(sizeof(double) * (size_t)nm * 2 * CH), *zz = malloc(sizeof(double) * (size_t)m * 2 * P), *f = malloc(sizeof(double) * 2 * P * (size_t)(m * m + m + 1)), *A = malloc(sizeof(double) * 2 * CH * (size_t)m * (2 * m)), *t1 = malloc(sizeof(double) * 2 * P * 2), *t2 = malloc(sizeof(double) * 2 * P * 2);
  double z[MM * 2 * CH], p[3 * 2 * CH];
  for (int from = 0; from < P; from += CH) {
    int k = P - from < CH ? P - from : CH;
    for (int i = 0; i < m; i++) for (int j = 0; j < k; j++) { z[i * 2 * CH + j] = z0[2 * i]; z[i * 2 * CH + CH + j] = z0[2 * i + 1]; }
    for (int st = 1; st <= steps + 1; st++) {
      double sg = st > steps ? 1.0 : (double)st / steps;
      for (int j = 0; j < k; j++) { int q = from + j, i0 = q / (N * N), i1 = q / N % N, i2 = q % N; double h0 = sg * box[3], h1 = sg * box[4], h2 = sg * box[5], x = box[0] + h0 * cs[i0], y = h0 * sn[i0], e = x - box[6];
        p[j] = x; p[CH + j] = y; double u = box[1] + h1 * cs[i1], g = box[7] * e; p[2 * CH + j] = u + g; u = h1 * sn[i1]; g = box[7] * y; p[3 * CH + j] = u + g; u = box[2] + h2 * cs[i2]; g = box[8] * e; p[4 * CH + j] = u + g; u = h2 * sn[i2]; g = box[8] * y; p[5 * CH + j] = u + g; }
      for (int it = 0; it < (st > steps ? 3 : 3); it++) {
        eval(&F, k, z, p, v); for (int i = 0; i < m; i++) { double *r = v + (size_t)FO[i] * 2 * CH; for (int j = 0; j < k; j++) { A[2 * ((j * m + i) * w + m)] = r[j]; A[2 * ((j * m + i) * w + m) + 1] = r[CH + j]; } }
        eval(&J, k, z, p, v); for (int i = 0; i < m; i++) for (int l = 0; l < m; l++) { double *r = v + (size_t)JO[i * m + l] * 2 * CH; for (int j = 0; j < k; j++) { A[2 * ((j * m + i) * w + l)] = r[j]; A[2 * ((j * m + i) * w + l) + 1] = r[CH + j]; } }
        double big = 0;
        for (int j = 0; j < k; j++) { double *a = A + 2 * (size_t)j * m * w; solve(m, 1, a); for (int i = 0; i < m; i++) { double x = a[2 * (i * w + m)], y = a[2 * (i * w + m) + 1]; z[i * 2 * CH + j] -= x; z[i * 2 * CH + CH + j] -= y; double t = ab(x) + ab(y); if (!(t <= big)) big = t; } }
        if (st > steps && it == 2 && !(big <= worst)) worst = big;
      }
    }
    for (int i = 0; i < m; i++) for (int j = 0; j < k; j++) { zz[2 * ((size_t)i * P + from + j)] = z[i * 2 * CH + j]; zz[2 * ((size_t)i * P + from + j) + 1] = z[i * 2 * CH + CH + j]; }
  }
  int D3 = (d + 1) * (d + 1) * (d + 1), E3 = (dY + 1) * (dY + 1) * (dY + 1);
  for (int i = 0; i < m; i++) { dft(N, d, cs, sn, zz + 2 * (size_t)i * P, cen + 2 * (size_t)i * D3, t1, t2); back(N, d, cs, sn, cen + 2 * (size_t)i * D3, f + 2 * (size_t)i * P, t1, t2); }
  double *yv = f + 2 * (size_t)m * P;
  for (int from = 0; from < P; from += CH) {
    int k = P - from < CH ? P - from : CH, w2 = 2 * m;
    for (int i = 0; i < m; i++) for (int j = 0; j < k; j++) { z[i * 2 * CH + j] = f[2 * ((size_t)i * P + from + j)]; z[i * 2 * CH + CH + j] = f[2 * ((size_t)i * P + from + j) + 1]; }
    for (int j = 0; j < k; j++) { int q = from + j, i0 = q / (N * N), i1 = q / N % N, i2 = q % N; double x = box[0] + box[3] * cs[i0], y = box[3] * sn[i0], e = x - box[6];
      p[j] = x; p[CH + j] = y; double u = box[1] + box[4] * cs[i1], g = box[7] * e; p[2 * CH + j] = u + g; u = box[4] * sn[i1]; g = box[7] * y; p[3 * CH + j] = u + g; u = box[2] + box[5] * cs[i2]; g = box[8] * e; p[4 * CH + j] = u + g; u = box[5] * sn[i2]; g = box[8] * y; p[5 * CH + j] = u + g; }
    eval(&J, k, z, p, v); memset(A, 0, sizeof(double) * 2 * CH * (size_t)m * (2 * m));
    for (int i = 0; i < m; i++) { for (int l = 0; l < m; l++) { double *r = v + (size_t)JO[i * m + l] * 2 * CH; for (int j = 0; j < k; j++) { A[2 * ((j * m + i) * w2 + l)] = r[j]; A[2 * ((j * m + i) * w2 + l) + 1] = r[CH + j]; } } for (int j = 0; j < k; j++) A[2 * ((j * m + i) * w2 + m + i)] = 1.0; }
    for (int j = 0; j < k; j++) { double *a = A + 2 * (size_t)j * m * w2; solve(m, m, a); for (int i = 0; i < m; i++) for (int l = 0; l < m; l++) { yv[2 * ((size_t)(i * m + l) * P + from + j)] = a[2 * (i * w2 + m + l)]; yv[2 * ((size_t)(i * m + l) * P + from + j) + 1] = a[2 * (i * w2 + m + l) + 1]; } }
  }
  for (int i = 0; i < m * m; i++) dft(N, dY, cs, sn, yv + 2 * (size_t)i * P, Y + 2 * (size_t)i * E3, t1, t2);
  for (int s = 0, at = 0; s < ns; s++) { int n = spec[at++]; for (int q = 0; q < P; q++) { double r = 1, i_ = 0; for (int l = 0; l < n; l++) { const double *x = zz + 2 * ((size_t)spec[at + l] * P + q); double u1 = r * x[0], u2 = i_ * x[1], u3 = r * x[1], u4 = i_ * x[0]; r = u1 - u2; i_ = u3 + u4; } double d1 = r * r, d2 = i_ * i_, dd = d1 + d2; f[2 * q] = r / dd; f[2 * q + 1] = -i_ / dd; } at += n; dft(N, d, cs, sn, f, sd + 2 * (size_t)s * D3, t1, t2); }
  free(v); free(zz); free(f); free(A); free(t1); free(t2); return worst;
}

/* the zero followed along a straight line of real parameters from a to b in n steps; returns the last Newton step */
double follow(int m, int n, const double *a, const double *b, double *z0,
              int nF, const int *Fo, const int *Fa, const int *Fb, const double *Fr, const double *Fi, const int *FO,
              int nJ, const int *Jo, const int *Ja, const int *Jb, const double *Jr, const double *Ji, const int *JO)
{
  int w = m + 1, nm = nF > nJ ? nF : nJ; prog F = { nF, Fo, Fa, Fb, Fr, Fi }, J = { nJ, Jo, Ja, Jb, Jr, Ji }; double *v = malloc(sizeof(double) * (size_t)nm * 2 * CH), *A = malloc(sizeof(double) * 2 * (size_t)m * w), z[MM * 2 * CH], p[3 * 2 * CH], big = 0;
  memset(p, 0, sizeof p); for (int i = 0; i < m; i++) { z[i * 2 * CH] = z0[2 * i]; z[i * 2 * CH + CH] = z0[2 * i + 1]; }
  for (int st = 0; st <= n; st++) for (int it = 0; it < 5; it++) {
    for (int i = 0; i < 3; i++) { double e = b[i] - a[i], g = e * ((double)st / n); p[i * 2 * CH] = a[i] + g; }
    eval(&F, 1, z, p, v); for (int i = 0; i < m; i++) { double *r = v + (size_t)FO[i] * 2 * CH; A[2 * (i * w + m)] = r[0]; A[2 * (i * w + m) + 1] = r[CH]; }
    eval(&J, 1, z, p, v); for (int i = 0; i < m; i++) for (int l = 0; l < m; l++) { double *r = v + (size_t)JO[i * m + l] * 2 * CH; A[2 * (i * w + l)] = r[0]; A[2 * (i * w + l) + 1] = r[CH]; }
    solve(m, 1, A); big = 0; for (int i = 0; i < m; i++) { double x = A[2 * (i * w + m)], y = A[2 * (i * w + m) + 1]; z[i * 2 * CH] -= x; z[i * 2 * CH + CH] -= y; double t = ab(x) + ab(y); if (!(t <= big)) big = t; }
  }
  for (int i = 0; i < m; i++) { z0[2 * i] = z[i * 2 * CH]; z0[2 * i + 1] = z[i * 2 * CH + CH]; }
  free(v); free(A); return big;
}

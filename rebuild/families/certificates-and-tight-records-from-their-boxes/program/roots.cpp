/* roots.cpp: the solution of the six equations over a small box of two parameters, as polynomials of degree 2.
   Standard input, one line a record:   K T c0 c1 re0 im0 .. re5 im5
     K = 0 or 1: the plain or the huge form of the equations;  T = 0: the parameters are r2, r3 themselves, T = 1: half their sum and half their difference;
     c0 c1: the middle of the box (whole numbers, units 2^-80);  re im: a rough solution (six complex numbers, decimal)
     or  K T c0 c1 -n :  the polynomials of the n-th last record before this one, taken at c0 c1, are the rough solution.
   Answer: the 72 coefficients of the solution about c0 c1 (real parts of the six unknowns, then imaginary parts; for each the terms 1, y, y^2, x, x y, x^2), rounded
   to units 2^-80, or NO and a reason.
   A line  I  asks for the inverse of the matrix of derivatives of the six equations by the six unknowns, at the middle of the last box, and for its derivatives along the
   two parameters: 3 times 72 numbers (real parts of the 6 x 6 entries, row by row, then imaginary parts), rounded to units 2^-80.
   Compile:  g++ -O2 -o roots roots.cpp -lgmp */
#include <gmp.h>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <vector>
#include "small_steps.h"
#include "matrix_steps.h"

static const int S = 256;                       // fixed point: units 2^-S
typedef std::complex<double> cd;

struct Z {                                      // a complex number in fixed point
  mpz_t r, i;
  Z() { mpz_init(r); mpz_init(i); }
  Z(const Z &o) { mpz_init_set(r, o.r); mpz_init_set(i, o.i); }
  Z &operator=(const Z &o) { mpz_set(r, o.r); mpz_set(i, o.i); return *this; }
  ~Z() { mpz_clear(r); mpz_clear(i); }
};
static mpz_t W1, W2;                            // working numbers

/* a truncated series in x, y: 1, x, y, xx, xy, yy */
static const int LEFT[15] = {0, 0, 1, 0, 2, 0, 1, 3, 0, 1, 2, 4, 0, 2, 5}, RIGHT[15] = {0, 1, 0, 2, 0, 3, 1, 0, 4, 2, 1, 0, 5, 2, 0}, SUM[15] = {0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5};
struct H {
  Z c[6];
  H() {}
  explicit H(long v) { mpz_set_si(c[0].r, v); mpz_mul_2exp(c[0].r, c[0].r, S); }
};
static H operator+(const H &a, const H &b) { H q; for (int k = 0; k < 6; k++) { mpz_add(q.c[k].r, a.c[k].r, b.c[k].r); mpz_add(q.c[k].i, a.c[k].i, b.c[k].i); } return q; }
static H operator-(const H &a, const H &b) { H q; for (int k = 0; k < 6; k++) { mpz_sub(q.c[k].r, a.c[k].r, b.c[k].r); mpz_sub(q.c[k].i, a.c[k].i, b.c[k].i); } return q; }
static H operator*(const H &a, const H &b) {
  H q;
  for (int k = 0; k < 15; k++) {
    const Z &u = a.c[LEFT[k]], &v = b.c[RIGHT[k]]; Z &w = q.c[SUM[k]];
    if (!mpz_sgn(u.r) && !mpz_sgn(u.i)) continue;
    mpz_addmul(w.r, u.r, v.r); mpz_submul(w.r, u.i, v.i); mpz_addmul(w.i, u.r, v.i); mpz_addmul(w.i, u.i, v.r);
  }
  for (int k = 0; k < 6; k++) { mpz_fdiv_q_2exp(q.c[k].r, q.c[k].r, S); mpz_fdiv_q_2exp(q.c[k].i, q.c[k].i, S); }
  return q;
}
struct D {                                      // a number in double precision with one derivative
  cd v, d;
  D(cd v_ = 0, cd d_ = 0) : v(v_), d(d_) {}
};
static D operator+(const D &a, const D &b) { return D(a.v + b.v, a.d + b.d); }
static D operator-(const D &a, const D &b) { return D(a.v - b.v, a.d - b.d); }
static D operator*(const D &a, const D &b) { return D(a.v * b.v, a.v * b.d + a.d * b.v); }

/* a complex number in fixed point with one derivative */
struct ZD {
  Z v, d;
  ZD() {}
  ZD(const Z &a, const Z &b) : v(a), d(b) {}
};
static ZD operator+(const ZD &a, const ZD &b) { ZD q; mpz_add(q.v.r, a.v.r, b.v.r); mpz_add(q.v.i, a.v.i, b.v.i); mpz_add(q.d.r, a.d.r, b.d.r); mpz_add(q.d.i, a.d.i, b.d.i); return q; }
static ZD operator-(const ZD &a, const ZD &b) { ZD q; mpz_sub(q.v.r, a.v.r, b.v.r); mpz_sub(q.v.i, a.v.i, b.v.i); mpz_sub(q.d.r, a.d.r, b.d.r); mpz_sub(q.d.i, a.d.i, b.d.i); return q; }
static void more(Z &w, const Z &u, const Z &v) { mpz_addmul(w.r, u.r, v.r); mpz_submul(w.r, u.i, v.i); mpz_addmul(w.i, u.r, v.i); mpz_addmul(w.i, u.i, v.r); }
static void shift(Z &w) { mpz_fdiv_q_2exp(w.r, w.r, S); mpz_fdiv_q_2exp(w.i, w.i, S); }
static ZD operator*(const ZD &a, const ZD &b) { ZD q; more(q.v, a.v, b.v); shift(q.v); more(q.d, a.v, b.d); more(q.d, a.d, b.v); shift(q.d); return q; }

struct HD { H v, d; };                          // a series with its derivative by one unknown
static HD operator+(const HD &a, const HD &b) { return HD{a.v + b.v, a.d + b.d}; }
static HD operator-(const HD &a, const HD &b) { return HD{a.v - b.v, a.d - b.d}; }
static HD operator*(const HD &a, const HD &b) { return HD{a.v * b.v, a.v * b.d + a.d * b.v}; }

/* the equations; plain: unknowns a, e, f, d12, d13, d23; huge: a, w = 1/e, s = f/e, d12, d13, t = d23/e */
template <class T> static void rows(int huge, const T &r2, const T &r3, const T *x, const T &one, T *F) {
  const T &a = x[0], &e = x[1], &f = x[2];
  T p = one + r2 * a, a2 = a * a, p2 = p * p, r33 = r3 * r3, e2 = e * e, f2 = f * f, x3 = x[3] * x[3], x4 = x[4] * x[4], x5 = x[5] * x[5], a4 = a2 * a2, p4 = p2 * p2, r34 = r33 * r33, rf = r33 * f2, r4f = r34 * f2;
  F[0] = a2 * p2 + r2 * p2 + r33 * r3 * a2;
  if (!huge) {
    F[1] = f2 * f * (a2 + r2) - a2 - r2 * e2 * e;
    F[2] = x3 * (a2 - one) * (e2 - a2) - a2 * e2;
    F[3] = x4 * (p2 - r33) * (rf - p2) - p2 * rf;
    F[4] = x5 * (p2 - r33 * a2) * (rf * a2 - p2 * e2) - a2 * p2 * e2 * rf;
    F[5] = r4f * x3 * x[3] * (e2 - a4) - x4 * x[4] * (r4f - p4) * e2 - x5 * x[5] * (p4 * e2 - r4f * a4);
  } else {
    F[1] = f2 * f * (a2 + r2) - a2 * e2 * e - r2;
    F[2] = x3 * (a2 - one) * (one - a2 * e2) - a2;
    F[3] = x4 * (p2 - r33) * (rf - p2 * e2) - p2 * rf;
    F[4] = x5 * (p2 - r33 * a2) * (rf * a2 - p2) - a2 * p2 * rf;
    F[5] = r4f * x3 * x[3] * (one - a4 * e2) * e - x4 * x[4] * (r4f - p4 * e2) * e - x5 * x[5] * (p4 - r4f * a4);
  }
}

/* the equations in the charts for a large d23: unknowns a, e, V = p^2 e + r3^2 a^2 f, d12, g, x with d23 = 4096 x (kind 2, 3, 4) or d23 = x; g = d13, or d12 + d13 (kind 5), or
   d13 - d12 (kind 6); the rows carry powers of 2: q8, q24, q36 = 2^-8, 2^-24, 2^-36 */
template <class T> static void rowsV(int kind, const T &r2, const T &r3, const T *x, const T &one, const T *q, T *F) {
  const T &a = x[0], &e = x[1], &V = x[2], &d = x[3], &w = x[5];
  T p = one + r2 * a, m = one + (r2 - r3) * a, P = one + (r2 + r3) * a, a2 = a * a, p2 = p * p, r33 = r3 * r3, K = r33 * a2, N = V - p2 * e, e2 = e * e, N2 = N * N;
  T g = kind == 5 ? x[4] - d : kind == 6 ? x[4] + d : x[4];
  F[0] = a2 * p2 + r2 * p2 + r33 * r3 * a2;
  F[1] = N2 * N * (a2 + r2) - K * K * K * (a2 + r2 * e2 * e);
  F[2] = d * d * (a - one) * (a + one) * (e - a) * (e + a) - a2 * e2;
  F[3] = g * g * (p - r3) * (p + r3) * (r3 * N - p * K) * (r3 * N + p * K) - p2 * r33 * N2;
  T u = w * w * m * P * (N - p * e * r3 * a) * (N + p * e * r3 * a), v = p2 * e2 * N2, s = d * d * d * (e - a2) * (e + a2) * N2, t = g * g * g * (N - p2 * a2) * (N + p2 * a2) * e2, z = a2 * a2 * w * w * w * ((one + one) * p2 * e - V) * V;
  if (kind == 4) { F[1] = q[0] * F[1]; F[3] = q[1] * F[3]; }
  if (kind == 3 || kind == 4) { F[4] = u - q[1] * v; F[5] = q[2] * s - q[2] * t - z; }
  else if (kind == 2) { F[4] = q[3] * u - v; F[5] = s - t - q[4] * z; }
  else { F[4] = u - v; F[5] = s - t - z; }
}

static bool inverse(cd (*J)[6], cd (*Y)[6]) {   // with the largest pivot of each column
  cd M[6][12];
  for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) M[i][j] = j < 6 ? J[i][j] : cd(j - 6 == i ? 1 : 0);
  for (int k = 0; k < 6; k++) {
    int b = k;
    for (int i = k + 1; i < 6; i++) if (std::abs(M[i][k]) > std::abs(M[b][k])) b = i;
    if (!(std::abs(M[b][k]) > 0)) return false;
    if (b != k) for (int j = 0; j < 12; j++) std::swap(M[b][j], M[k][j]);
    cd q = 1.0 / M[k][k];
    for (int j = 0; j < 12; j++) M[k][j] *= q;
    for (int i = 0; i < 6; i++) if (i != k) { cd g = M[i][k]; for (int j = 0; j < 12; j++) M[i][j] -= g * M[k][j]; }
  }
  for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) Y[i][j] = M[i][j + 6];
  return true;
}
static bool jacobian(int huge, cd r2, cd r3, const cd *x, cd (*J)[6], cd *F) {
  D X[6], R[6], one(1);
  for (int j = 0; j < 6; j++) {
    for (int i = 0; i < 6; i++) X[i] = D(x[i], i == j ? 1 : 0);
    rows<D>(huge, D(r2), D(r3), X, one, R);
    for (int i = 0; i < 6; i++) { J[i][j] = R[i].d; F[i] = R[i].v; if (!std::isfinite(R[i].d.real() + R[i].d.imag() + R[i].v.real() + R[i].v.imag())) return false; }
  }
  return true;
}
static double toD(const mpz_t z) { long e; double m = mpz_get_d_2exp(&e, z); return ldexp(m, (int)e - S); }
static void addD(mpz_t z, double v) { if (v == 0) return; int e; double m = frexp(v, &e); mpz_set_d(W1, ldexp(m, 53)); e += S - 53; if (e >= 0) mpz_mul_2exp(W1, W1, e); else mpz_fdiv_q_2exp(W1, W1, -e); mpz_add(z, z, W1); }

/* 6 x 6 matrices in fixed point */
struct M6 { Z a[6][6]; };
static void mulM(M6 &q, const M6 &x, const M6 &y) {
  for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
    Z w;
    for (int k = 0; k < 6; k++) { const Z &u = x.a[i][k], &v = y.a[k][j]; mpz_addmul(w.r, u.r, v.r); mpz_submul(w.r, u.i, v.i); mpz_addmul(w.i, u.r, v.i); mpz_addmul(w.i, u.i, v.r); }
    mpz_fdiv_q_2exp(w.r, w.r, S); mpz_fdiv_q_2exp(w.i, w.i, S); q.a[i][j] = w;
  }
}
static bool first = true;
static void out80(const mpz_t z, int sign) {
  mpz_set_ui(W2, 1); mpz_mul_2exp(W2, W2, S - 81); if (sign > 0) mpz_add(W2, W2, z); else mpz_sub(W2, W2, z); mpz_fdiv_q_2exp(W2, W2, S - 80);
  if (!first) putchar(' ');
  first = false; mpz_out_str(stdout, 10, W2);
}
static void outM(const M6 &m, int sign) { for (int part = 0; part < 2; part++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) out80(part ? m.a[i][j].i : m.a[i][j].r, sign); }

struct Rec {                                    // a record that was computed
  int huge, turned; bool good; mpz_t c[2]; std::vector<H> X;
};
static void parameters(const Rec *q, H &R2, H &R3) {
  H one(1);
  mpz_mul_2exp(R2.c[0].r, q->c[0], S - 80); mpz_mul_2exp(R3.c[0].r, q->c[1], S - 80);
  if (q->turned) { mpz_set(W2, R2.c[0].r); mpz_sub(R2.c[0].r, W2, R3.c[0].r); mpz_add(R3.c[0].r, W2, R3.c[0].r); mpz_set(R2.c[1].r, one.c[0].r); mpz_neg(R2.c[2].r, one.c[0].r); mpz_set(R3.c[1].r, one.c[0].r); mpz_set(R3.c[2].r, one.c[0].r); }
  else { mpz_set(R2.c[1].r, one.c[0].r); mpz_set(R3.c[2].r, one.c[0].r); }
}
/* the inverse of the matrix of derivatives and its own derivatives along the parameters */
static bool inverses(const Rec *q) {
  H R2, R3, one(1), zero; parameters(q, R2, R3);
  HD X[6], F[6]; M6 J[3], Y, T, U;
  for (int j = 0; j < 6; j++) {
    for (int i = 0; i < 6; i++) { X[i].v = q->X[i]; X[i].d = i == j ? one : zero; }
    rows<HD>(q->huge, HD{R2, zero}, HD{R3, zero}, X, HD{one, zero}, F);
    for (int i = 0; i < 6; i++) for (int k = 0; k < 3; k++) J[k].a[i][j] = F[i].d.c[k];
  }
  cd A[6][6], B[6][6];
  for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) A[i][j] = cd(toD(J[0].a[i][j].r), toD(J[0].a[i][j].i));
  if (!inverse(A, B)) return false;
  for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { addD(Y.a[i][j].r, B[i][j].real()); addD(Y.a[i][j].i, B[i][j].imag()); }
  for (int it = 0; it < 6; it++) {              // Y := Y + Y (1 - J Y)
    mulM(T, J[0], Y);
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { mpz_neg(T.a[i][j].r, T.a[i][j].r); mpz_neg(T.a[i][j].i, T.a[i][j].i); if (i == j) mpz_add(T.a[i][j].r, T.a[i][j].r, one.c[0].r); }
    mulM(U, Y, T);
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { mpz_add(Y.a[i][j].r, Y.a[i][j].r, U.a[i][j].r); mpz_add(Y.a[i][j].i, Y.a[i][j].i, U.a[i][j].i); }
  }
  first = true; outM(Y, 1);
  for (int k = 1; k < 3; k++) { mulM(T, Y, J[k]); mulM(U, T, Y); outM(U, -1); }
  putchar('\n');
  return true;
}
/* a number in fixed point as the nearest double */
static double nearest(const mpz_t z) {
  size_t n = mpz_sizeinbase(z, 2);
  if (n <= 53) return ldexp(mpz_get_d(z), -S);
  mpz_abs(W1, z);
  unsigned long c = n - 53; int half = mpz_tstbit(W1, c - 1), rest = mpz_scan1(W1, 0) < c - 1;
  mpz_fdiv_q_2exp(W1, W1, c); if (half && (rest || mpz_odd_p(W1))) mpz_add_ui(W1, W1, 1);
  double v = ldexp(mpz_get_d(W1), (int)c - S); return mpz_sgn(z) < 0 ? -v : v;
}
static void roundD(mpz_t z) { double v = nearest(z); mpz_set_ui(z, 0); addD(z, v); }
/* the matrix of derivatives by the unknowns and by r2, r3 at the middle, as doubles; round = 1: r2 and r3 are first rounded to doubles */
static void derivatives(const Rec *q, int round, cd (*J)[6], cd (*P)[2]) {
  H R2, R3, one(1); parameters(q, R2, R3); const Z e = one.c[0], o;
  if (round) { roundD(R2.c[0].r); roundD(R3.c[0].r); }
  ZD X[6], F[6];
  for (int j = 0; j < 8; j++) {
    for (int i = 0; i < 6; i++) X[i] = ZD(q->X[i].c[0], i == j ? e : o);
    rows<ZD>(q->huge, ZD(R2.c[0], j == 6 ? e : o), ZD(R3.c[0], j == 7 ? e : o), X, ZD(e, o), F);
    for (int i = 0; i < 6; i++) { cd v(nearest(F[i].d.r), nearest(F[i].d.i)); if (j < 6) J[i][j] = v; else P[i][j - 6] = v; }
  }
}
static double middleD(const mpz_t c) { mpz_t z; mpz_init(z); mpz_mul_2exp(z, c, S - 80); double v = nearest(z); mpz_clear(z); return v; }
static Z two(int n) { Z h; mpz_set_ui(h.r, 1); mpz_mul_2exp(h.r, h.r, S + n); return h; }
static cx pair(cd z) { cx c = {z.real(), z.imag()}; return c; }
static void outU(double v) { mpz_set_d(W2, nearbyint(ldexp(v, 80))); if (!first) putchar(' '); first = false; mpz_out_str(stdout, 10, W2); }
static void outX(const cx *m, int n) { for (int part = 0; part < 2; part++) for (int i = 0; i < n; i++) outU(part ? m[i].i : m[i].r); }
/* the inverse Y, its two derivatives and the slopes of the solution in double precision, as the program made them that wrote the texts: numpy's inverse and products, and for the
   derivatives a quotient of differences with the step 1e-6 times a parameter */
static bool made(const Rec *q, int sky, int round, const int *ks) {
  cd J[6][6], P[6][2]; derivatives(q, round, J, P);
  for (int i = 0; i < 6; i++) { double w = ldexp(1., ks[i]); for (int j = 0; j < 6; j++) J[i][j] = cd(J[i][j].real() * w, J[i][j].imag() * w); for (int j = 0; j < 2; j++) P[i][j] = cd(P[i][j].real() * w, P[i][j].imag() * w); }
  cx A[36], Z[36], N[36], P0[12], dx[12], x[6], y[6];
  for (int i = 0; i < 6; i++) {
    for (int j = 0; j < 6; j++) A[6 * i + j] = pair(J[i][j]);
    cx a = pair(P[i][0]), b = pair(P[i][1]); P0[2 * i] = q->turned ? add(a, b) : a; P0[2 * i + 1] = q->turned ? add(minus(a), b) : b;
    x[i].r = nearest(q->X[i].c[0].r); x[i].i = nearest(q->X[i].c[0].i);
  }
  if (fixed_zinv(sky, 6, 1, A, Z)) return false;
  for (int i = 0; i < 36; i++) N[i] = minus(Z[i]);
  fixed_zproduct(sky, 6, 6, 2, N, P0, dx);
  double p[2] = {middleD(q->c[0]), middleD(q->c[1])};
  first = true; outX(Z, 36);
  for (int k = 0; k < 2; k++) {
    double h = 1e-6 * (q->turned ? p[0] : p[k]); cx G[2][6][6], D[36], T[36], U[36];
    for (int g = 0; g < 2; g++) {
      double s = g ? -1 : 1, a = p[0] + s * (k == 0 ? h : 0), b = p[1] + s * (k == 1 ? h : 0);
      for (int j = 0; j < 6; j++) { y[j].r = x[j].r + s * dx[2 * j + k].r * h; y[j].i = x[j].i + s * dx[2 * j + k].i * h; }
      (q->huge ? matrix_huge : matrix_plain)(q->turned ? a - b : a, q->turned ? a + b : b, y, G[g]);
      for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { G[g][i][j].r *= ldexp(1., ks[i]); G[g][i][j].i *= ldexp(1., ks[i]); }
    }
    double w = 1.0 / (2 * h);
    for (int i = 0; i < 36; i++) { cx e = sub(G[0][i / 6][i % 6], G[1][i / 6][i % 6]); D[i].r = e.r * w; D[i].i = e.i * w; }
    fixed_zproduct(sky, 6, 6, 6, N, D, T); fixed_zproduct(sky, 6, 6, 6, T, Z, U); outX(U, 36);
  }
  outX(dx, 12); putchar('\n');
  return true;
}
/* the slopes in such a chart in double precision, back in the plain unknowns (but for the third one, whose place holds the slopes of V), and the middle of V */
static bool madeV(const Rec *q, int sky, int kind) {
  if (q->huge) return false;
  H R2, R3, one(1); parameters(q, R2, R3); const Z e = one.c[0], o;
  ZD x[6], r2(R2.c[0], o), r3(R3.c[0], o), n1(e, o);
  for (int i = 0; i < 6; i++) x[i].v = q->X[i].c[0];
  ZD p = n1 + r2 * x[0]; x[2] = p * p * x[1] + r3 * r3 * x[0] * x[0] * x[2];
  if (kind == 5) x[4] = x[3] + x[4];
  if (kind == 6) x[4] = x[4] - x[3];
  if (kind >= 2 && kind <= 4) x[5] = ZD(two(-12), o) * x[5];
  ZD Q[5] = {ZD(two(-8), o), ZD(two(-24), o), ZD(two(-36), o), ZD(two(24), o), ZD(two(36), o)}, X[6], F[6];
  cx A[36], Z1[36], N[36], P0[12], dx[12];
  for (int j = 0; j < 8; j++) {
    for (int i = 0; i < 6; i++) X[i] = ZD(x[i].v, i == j ? e : o);
    rowsV<ZD>(kind, ZD(R2.c[0], j == 6 ? e : o), ZD(R3.c[0], j == 7 ? e : o), X, n1, Q, F);
    for (int i = 0; i < 6; i++) { cx v = {nearest(F[i].d.r), nearest(F[i].d.i)}; if (j < 6) A[6 * i + j] = v; else P0[2 * i + j - 6] = v; }
  }
  if (q->turned) for (int i = 0; i < 6; i++) { cx a = P0[2 * i], b = P0[2 * i + 1]; P0[2 * i] = add(a, b); P0[2 * i + 1] = add(minus(a), b); }
  if (fixed_zinv(sky, 6, 1, A, Z1)) return false;
  for (int i = 0; i < 36; i++) N[i] = minus(Z1[i]);
  fixed_zproduct(sky, 6, 6, 2, N, P0, dx);
  if (kind >= 2 && kind <= 4) for (int k = 10; k < 12; k++) { dx[k].r *= 4096; dx[k].i *= 4096; }
  first = true; outX(dx, 12); out80(x[2].v.r, 1); out80(x[2].v.i, 1); putchar('\n');
  return true;
}
static const int ORDER[6] = {0, 2, 5, 1, 4, 3};   // terms as the texts have them: 1, y, y^2, x, x y, x^2

int main() {
  mpz_init(W1); mpz_init(W2);
  std::deque<Rec *> old;
  std::vector<char> buf(1 << 16);
  while (fgets(buf.data(), (int)buf.size(), stdin)) {
    char *save, *t = strtok_r(buf.data(), " \n", &save);
    if (!t) continue;
    if (*t == 'J') {
      cd J[6][6], P[6][2]; derivatives(old[0], t[1] == '1', J, P);
      for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) printf("%a %a ", J[i][j].real(), J[i][j].imag());
      for (int i = 0; i < 6; i++) for (int j = 0; j < 2; j++) printf("%a %a%s", P[i][j].real(), P[i][j].imag(), i == 5 && j == 1 ? "\n" : " ");
      fflush(stdout); continue;
    }
    if (*t == 'X') { for (int j = 0; j < 6; j++) printf("%a %a%s", nearest(old[0]->X[j].c[0].r), nearest(old[0]->X[j].c[0].i), j < 5 ? " " : "\n"); fflush(stdout); continue; }
    if (*t == 'B') {                            // B A R, or B A R/k0,..,k5: the rows of the equations times 2^k first
      int ks[6] = {0, 0, 0, 0, 0, 0}; if (t[3] == '/') sscanf(t + 4, "%d,%d,%d,%d,%d,%d", ks, ks + 1, ks + 2, ks + 3, ks + 4, ks + 5);
      if (old.empty() || !old[0]->good || !made(old[0], t[1] == '1', t[2] == '1', ks)) printf("NO inverse\n");
      fflush(stdout); continue;
    }
    if (*t == 'V') { if (old.empty() || !old[0]->good || !madeV(old[0], t[1] == '1', t[2] - '0')) printf("NO chart\n"); fflush(stdout); continue; }
    if (*t == 'I') { if (old.empty() || !old[0]->good || !inverses(old[0])) printf("NO inverse\n"); fflush(stdout); continue; }
    Rec *q = new Rec; q->huge = atoi(t); q->turned = atoi(strtok_r(0, " \n", &save));
    for (int k = 0; k < 2; k++) mpz_init_set_str(q->c[k], strtok_r(0, " \n", &save), 10);
    cd x[6]; bool good = true; const char *why = "";
    t = strtok_r(0, " \n", &save);
    char *t2 = strtok_r(0, " \n", &save);
    if (!t2) {                                  // from an earlier record
      int n = -atoi(t);
      if (n < 1 || n > (int)old.size() || old[n - 1]->huge != q->huge || old[n - 1]->turned != q->turned) good = false, why = "no such record before";
      else {
        double d[2];
        for (int k = 0; k < 2; k++) { mpz_sub(W2, q->c[k], old[n - 1]->c[k]); d[k] = ldexp(mpz_get_d(W2), -80); }
        double w[6] = {1, d[0], d[1], d[0] * d[0], d[0] * d[1], d[1] * d[1]};
        for (int j = 0; j < 6; j++) { x[j] = 0; for (int k = 0; k < 6; k++) x[j] += w[k] * cd(toD(old[n - 1]->X[j].c[k].r), toD(old[n - 1]->X[j].c[k].i)); }
      }
    } else {
      double v[12]; v[0] = strtod(t, 0); v[1] = strtod(t2, 0);
      for (int k = 2; k < 12; k++) { t = strtok_r(0, " \n", &save); if (!t) { good = false; why = "numbers missing"; break; } v[k] = strtod(t, 0); }
      for (int j = 0; j < 6; j++) x[j] = cd(v[2 * j], v[2 * j + 1]);
    }
    double c0 = ldexp(mpz_get_d(q->c[0]), -80), c1 = ldexp(mpz_get_d(q->c[1]), -80), r2 = q->turned ? c0 - c1 : c0, r3 = q->turned ? c0 + c1 : c1;
    cd J[6][6], Y[6][6], F[6];
    double last = 1e300;
    for (int it = 0; good && it < 60; it++) {   // Newton steps in double precision
      if (!jacobian(q->huge, r2, r3, x, J, F) || !inverse(J, Y)) { good = false; why = "no inverse"; break; }
      double big = 0;
      for (int i = 0; i < 6; i++) { cd s = 0; for (int j = 0; j < 6; j++) s += Y[i][j] * F[j]; x[i] -= s; big = std::max(big, std::abs(s) / std::max(1e-3, std::abs(x[i]))); }
      if (big < 1e-9 && big >= last * .25) break;
      if (big < 1e-13) break;
      last = big;
      if (it == 59) { good = false; why = "no convergence"; }
    }
    if (good && (!jacobian(q->huge, r2, r3, x, J, F) || !inverse(J, Y))) good = false, why = "no inverse";
    if (good) {
      H R2, R3, one(1), G[6];
      q->X.resize(6);
      parameters(q, R2, R3);
      for (int j = 0; j < 6; j++) { addD(q->X[j].c[0].r, x[j].real()); addD(q->X[j].c[0].i, x[j].imag()); }
      int it = 0;
      for (; it < 60; it++) {                   // corrections with the inverse in double precision, the equations in fixed point
        rows<H>(q->huge, R2, R3, q->X.data(), one, G);
        double big = 0;
        for (int k = 0; k < 6; k++) {
          cd g[6]; for (int j = 0; j < 6; j++) g[j] = cd(toD(G[j].c[k].r), toD(G[j].c[k].i));
          for (int i = 0; i < 6; i++) { cd s = 0; for (int j = 0; j < 6; j++) s += Y[i][j] * g[j]; big = std::max(big, std::abs(s)); addD(q->X[i].c[k].r, -s.real()); addD(q->X[i].c[k].i, -s.imag()); }
        }
        if (!(big < 1e30)) { good = false; why = "corrections grow"; break; }
        if (big < 1e-45) break;
      }
      if (it == 60) good = false, why = "corrections do not end";
    }
    if (!good) printf("NO %s\n", why);
    else {
      for (int part = 0; part < 2; part++) for (int j = 0; j < 6; j++) for (int k = 0; k < 6; k++) {
        const Z &z = q->X[j].c[ORDER[k]];
        mpz_set_ui(W2, 1); mpz_mul_2exp(W2, W2, S - 81); mpz_add(W2, W2, part ? z.i : z.r); mpz_fdiv_q_2exp(W2, W2, S - 80);
        if (part || j || k) putchar(' ');
        mpz_out_str(stdout, 10, W2);
      }
      putchar('\n');
    }
    fflush(stdout);
    q->good = good;
    if (!good) q->X.assign(6, H());
    old.push_front(q);
    if (old.size() > 40) { Rec *z = old.back(); old.pop_back(); mpz_clear(z->c[0]); mpz_clear(z->c[1]); delete z; }
  }
  return 0;
}

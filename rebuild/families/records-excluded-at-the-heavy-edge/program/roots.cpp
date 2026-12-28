/* roots.cpp: the solution of the six equations over a small box of two parameters, as polynomials of degree 2.
   Standard input, one line a record:   K T c0 c1 re0 im0 .. re5 im5
     K = 0 or 1: the plain or the huge form of the equations;  T = 0: the parameters are r2, r3 themselves, T = 1: half their sum and half their difference;
     c0 c1: the middle of the box (whole numbers, units 2^-80);  re im: a rough solution (six complex numbers, decimal)
     or  K T c0 c1 -n :  the polynomials of the n-th last record before this one, taken at c0 c1, are the rough solution.
   Answer: the 72 coefficients of the solution about c0 c1 (real parts of the six unknowns, then imaginary parts; for each the terms 1, y, y^2, x, x y, x^2), rounded
   to units 2^-80, or NO and a reason.   Compile:  g++ -O2 -o roots roots.cpp -lgmp */
#include <gmp.h>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <vector>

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

struct Rec {                                    // a record that was computed
  int huge, turned; mpz_t c[2]; std::vector<H> X;
};
static const int ORDER[6] = {0, 2, 5, 1, 4, 3};   // terms as the texts have them: 1, y, y^2, x, x y, x^2

int main() {
  mpz_init(W1); mpz_init(W2);
  std::deque<Rec *> old;
  std::vector<char> buf(1 << 16);
  while (fgets(buf.data(), (int)buf.size(), stdin)) {
    char *save, *t = strtok_r(buf.data(), " \n", &save);
    if (!t) continue;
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
      mpz_mul_2exp(R2.c[0].r, q->c[0], S - 80); mpz_mul_2exp(R3.c[0].r, q->c[1], S - 80);
      if (q->turned) { mpz_set(W2, R2.c[0].r); mpz_sub(R2.c[0].r, W2, R3.c[0].r); mpz_add(R3.c[0].r, W2, R3.c[0].r); mpz_set(R2.c[1].r, one.c[0].r); mpz_neg(R2.c[2].r, one.c[0].r); mpz_set(R3.c[1].r, one.c[0].r); mpz_set(R3.c[2].r, one.c[0].r); }
      else { mpz_set(R2.c[1].r, one.c[0].r); mpz_set(R3.c[2].r, one.c[0].r); }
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
    if (!good) { q->X.assign(6, H()); }
    old.push_front(q);
    if (old.size() > 40) { Rec *z = old.back(); old.pop_back(); mpz_clear(z->c[0]); mpz_clear(z->c[1]); delete z; }
  }
  return 0;
}

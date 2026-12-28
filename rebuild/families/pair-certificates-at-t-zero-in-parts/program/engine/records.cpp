// records.cpp CHART1 CHART3: the certificates of small boxes ("records") that the search made on its way, computed again one by one. Standard input:
//   T name class pc[3] h[3], then for each of the 11 unknowns 35 real parts, 35 imaginary parts, 2 radii (whole numbers, unit 2^-64)     a certificate with its cubic polynomials
//   N name parent lo[3] hi[3] (whole numbers, unit 2^-80, in the coordinates of the parent, which is a T or an earlier N)               a box
//   A name parent lo[3] hi[3]                                                                                       a box on which the parent's polynomials are taken as affine ones, without a new certificate
// Standard output, for each A: name TAB pc h cR cI rR rI V (whole numbers, unit 2^-80); for each N: name TAB sharp record TAB wide record, as kp_new prints them. The start of Newton's method is the value of the parent's polynomials at the centre of the box; every fused step is written out.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>
#include <string>
typedef double D;
bool kp_new(int cls, const __int128 *lo, const __int128 *hi, const double *x, const double *w0, double *rec, std::string &line); void kp_init(const char *a, const char *b);
struct Cert { int cls; D pc[3], hh[3], P[11][2][35], er[11][2]; };
struct M3 { D c, l[3], q[6], e; };          // a polynomial over a box: value at the centre, slopes, second order, rest
static int MO[35][3]; static const int QI[3][3] = {{0, 1, 2}, {1, 3, 4}, {2, 4, 5}};
static void monomials(const D *A, const D *H, M3 *R) {
  R[0] = M3{1, {0, 0, 0}, {0, 0, 0, 0, 0, 0}, 0};
  for (int m = 1; m < 35; m++) { const int *e = MO[m]; int t = e[2] ? 2 : e[1] ? 1 : 0, f[3] = {e[0], e[1], e[2]}, k = 0; f[t]--; while (MO[k][0] != f[0] || MO[k][1] != f[1] || MO[k][2] != f[2]) k++;
    const M3 &p = R[k]; M3 &r = R[m]; D qn = 0; r.c = p.c * A[t]; for (int s = 0; s < 3; s++) r.l[s] = p.l[s] * A[t]; r.l[t] = fma(p.c, H[t], r.l[t]);
    for (int z = 0; z < 6; z++) { r.q[z] = p.q[z] * A[t]; qn += fabs(p.q[z]); } for (int s = 0; s < 3; s++) r.q[QI[s][t]] = fma(p.l[s], H[t], r.q[QI[s][t]]); r.e = fma(p.e, fabs(A[t]) + H[t], qn * H[t]); } }
static M3 value(const D *p, D e, const M3 *R) {
  M3 z = {0, {0, 0, 0}, {0, 0, 0, 0, 0, 0}, e};
  for (int m = 0; m < 35; m++) { z.c = fma(p[m], R[m].c, z.c); for (int s = 0; s < 3; s++) z.l[s] = fma(p[m], R[m].l[s], z.l[s]); for (int k = 0; k < 6; k++) z.q[k] = fma(p[m], R[m].q[k], z.q[k]); z.e = fma(fabs(p[m]), R[m].e, z.e); }
  return z; }
static void enclose(const Cert &c, const D *Lo, const D *Hi, D *H, M3 *U) {
  D A[3]; for (int t = 0; t < 3; t++) { A[t] = (Lo[t] + Hi[t]) / 2; H[t] = (Hi[t] - Lo[t]) / 2; } M3 R[35]; monomials(A, H, R);
  for (int j = 0; j < 11; j++) for (int im = 0; im < 2; im++) U[2 * j + im] = value(c.P[j][im], std::max(c.er[j][0], c.er[j][1]), R); }
static std::string whole(__int128 v) { if (v == 0) return "0"; bool n = v < 0; if (n) v = -v; std::string r; while (v) { r.insert(r.begin(), char('0' + (int)(v % 10))); v /= 10; } return n ? "-" + r : r; }
static std::string affine(const Cert &c, const D *Lo, const D *Hi, Cert &N) {
  D H[3], wd[3]; M3 U[22]; enclose(c, Lo, Hi, H, U); N.cls = c.cls; memset(N.P, 0, sizeof N.P); std::string o; __int128 mm[3], ww[3];
  for (int t = 0; t < 3; t++) { const long double a = (long double)c.pc[t] + (long double)c.hh[t] * Lo[t], b = (long double)c.pc[t] + (long double)c.hh[t] * Hi[t], u = 18446744073709551616.0L; const __int128 m = (__int128)floorl((a + b) / 2 * u + .5L), w = (__int128)ceill((b - a) / 2 * u) + 16384; mm[t] = m; ww[t] = w; N.pc[t] = (D)((long double)m / u); N.hh[t] = (D)((long double)w / u); wd[t] = N.hh[t] / (c.hh[t] * H[t]); }
  for (int j = 0; j < 11; j++) for (int im = 0; im < 2; im++) { const M3 &z = U[2 * j + im]; N.P[j][im][0] = z.c; D e = z.e; for (int t = 0; t < 3; t++) { N.P[j][im][1 + t] = z.l[t] * wd[t]; e += fabs(z.l[t]) * fabs(wd[t] - 1) * 2; } for (int k = 0; k < 6; k++) e += fabs(z.q[k]); N.er[j][im] = fma(e, 1 + 1e-6, 1e-17); }
  auto big = [](long double x) { return whole((__int128)(x * 1208925819614629174706176.0L)); }; for (int t = 0; t < 3; t++) o += whole(mm[t] * 65536) + " "; for (int t = 0; t < 3; t++) o += whole(ww[t] * 65536) + " ";
  for (int im = 0; im < 2; im++) for (int j = 0; j < 11; j++) o += big(N.P[j][im][0]) + " "; for (int im = 0; im < 2; im++) for (int j = 0; j < 11; j++) o += big(N.er[j][im]) + " ";
  for (int im = 0; im < 2; im++) for (int j = 0; j < 11; j++) for (int t = 0; t < 3; t++) o += big((long double)N.P[j][im][1 + t] / (long double)N.hh[t]) + " "; o.pop_back(); return o; }
static bool record(const Cert &c, const D *Lo, const D *Hi, Cert &N, std::string &js, std::string &jw) {
  D H[3]; M3 U[22]; enclose(c, Lo, Hi, H, U);
  __int128 lo[3], hi[3]; for (int t = 0; t < 3; t++) { const long double a = (long double)c.pc[t] + (long double)c.hh[t] * Lo[t], b = (long double)c.pc[t] + (long double)c.hh[t] * Hi[t], u = 18446744073709551616.0L; const __int128 m = (__int128)floorl((a + b) / 2 * u + .5L), w = (__int128)ceill((b - a) / 2 * u) + 16384; lo[t] = (m - w) * 65536; hi[t] = (m + w) * 65536; }
  D x[22], r[116], r3[116], w0[22]; for (int k = 0; k < 22; k++) x[k] = U[k].c; if (!kp_new(c.cls, lo, hi, x, nullptr, r, js)) return false;
  for (int j = 0; j < 11; j++) for (int im = 0; im < 2; im++) { const M3 &z = U[2 * j + im]; const int a = 11 * im + j; D e = z.e + fabs(z.c - r[6 + a]); for (int t = 0; t < 3; t++) e += fabs(z.l[t] - r[50 + 3 * a + t] * H[t] * c.hh[t]) + fabs(r[50 + 3 * a + t]) * 2e-15; for (int k = 0; k < 6; k++) e += fabs(z.q[k]); w0[a] = std::max(e, r[28 + a]) * 1.001 + 1e-17; }
  if (!kp_new(c.cls, lo, hi, x, w0, r3, jw)) return false;
  N.cls = c.cls; memset(N.P, 0, sizeof N.P); for (int t = 0; t < 3; t++) { N.pc[t] = r[t]; N.hh[t] = r[3 + t]; }
  for (int j = 0; j < 11; j++) for (int im = 0; im < 2; im++) { const int a = 11 * im + j; N.P[j][im][0] = r[6 + a]; for (int t = 0; t < 3; t++) N.P[j][im][1 + t] = r[50 + 3 * a + t] * r[3 + t]; N.er[j][im] = fma(r[28 + a], 1 + 1e-12, 1e-22); }
  return true; }
int main(int, char **av) {
  { int n = 0; for (int d = 0; d <= 4; d++) for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { MO[n][0] = d - i; MO[n][1] = i - j; MO[n][2] = j; n++; } }
  kp_init(av[1], av[2]); std::map<std::string, std::unique_ptr<Cert>> K; std::string l, k, nm, pa; const D S64 = 18446744073709551616.0, S80 = 1208925819614629174706176.0;
  while (std::getline(std::cin, l)) { std::istringstream g(l); g >> k >> nm; auto c = std::make_unique<Cert>();
    if (k == "T") { g >> c->cls; for (D &x : c->pc) { g >> x; x /= S64; } for (D &x : c->hh) { g >> x; x /= S64; } for (int a = 0; a < 11; a++) { for (int im = 0; im < 2; im++) for (D &x : c->P[a][im]) { g >> x; x /= S64; } for (D &x : c->er[a]) { g >> x; x /= S64; } } if (!g) { fprintf(stderr, "input %s\n", nm.c_str()); return 2; } K[nm] = std::move(c); continue; }
    if (k == "F") { K.clear(); continue; }
    D lo[3], hi[3]; g >> pa; for (D &x : lo) { g >> x; x /= S80; } for (D &x : hi) { g >> x; x /= S80; } auto p = K.find(pa); if (!g || p == K.end()) { fprintf(stderr, "input %s, parent %s\n", nm.c_str(), pa.c_str()); return 2; }
    if (k == "A") { printf("%s\t%s\n", nm.c_str(), affine(*p->second, lo, hi, *c).c_str()); K[nm] = std::move(c); continue; }
    std::string js, jw; if (!record(*p->second, lo, hi, *c, js, jw)) { printf("%s\tnone\n", nm.c_str()); continue; } printf("%s\t%s\t%s\n", nm.c_str(), js.c_str(), jw.c_str()); K[nm] = std::move(c); }
  return 0; }

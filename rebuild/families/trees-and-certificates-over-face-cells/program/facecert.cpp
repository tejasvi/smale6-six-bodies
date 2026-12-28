// facecert.cpp: certificates of the face charts by the arithmetic of the C++ search: centre by Newton's method in 64-bit mantissas, V and Y by elimination,
// Y1 from first-order Taylor coefficients, radii by iteration in double precision.  Everything is plain x86-64 arithmetic in a fixed order, so the numbers are the
// same on every such processor (g++ -O3 -std=c++17, no -march, no -ffast-math).
// facecert GRAPHDIR < jobs            a job = one file of certificates (all on one branch of one chart):
//   F name chart rule n
//   rule: how the radii were grown:  7 = smallest radii with T(r) < .98 r,  1xxx = the same with .xxx instead of .98,  5 = factor 1.25, then 1.02 r tested again,  1 = factor 1.25,  2 = 1.02 times rule 1
//   then n blocks, one a certificate:  M  lo lo lo hi hi hi  state  [12 numbers: start]  24 corrections  k  k pairs
//     M = bits of the mantissa of the inverse (0: whole numbers), the box of the leaf in (sig, w, s) in whole numbers at 2^-80, state '.' = the start follows from the leaf before, 's' = start of its own, 12 whole numbers at 2^-80
//     corrections in units of the last place: centre (re im re im ..), radii (re .. im ..); pairs: number of a slope (0 .. 35), its correction; 36 + number of an entry of the inverse and its packed value (entries that are zero but for roundings);
//       612 + number of a radius, or 624 + number of a part of the centre, and the whole number itself (where a correction would not do)
//   (fit writes a start as bits and 12 whole numbers at 2^-bits)
//   answer: the head and one line "W P" a certificate (width in decimal, packed number in hexadecimal digits)
// facecert GRAPHDIR fit < jobs        finds the corrections: blocks  M  box  30 numbers (pc h cR cI rR rI)  W  sum  v  [36 slopes when v = 1 or 2, then P when v = 2];  rule 0 = find it out
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <quadmath.h>
#include <string>
#include <vector>
typedef long double LD;
typedef double v4d __attribute__((vector_size(32)));
// THE FUSED STEPS (a b + c with one rounding) STAND WRITTEN OUT: compile with -ffp-contract=off, then every compiler gives the same digits, on processors with and without such an instruction.
static inline double fm(double a, double b, double c) { return __builtin_fma(a, b, c); }
static inline v4d fm(v4d a, v4d b, v4d c) { v4d r; for (int k = 0; k < 4; k++) r[k] = __builtin_fma(a[k], b[k], c[k]); return r; }
struct C { LD r, i; };
static inline C operator+(C a, C b) { return {a.r + b.r, a.i + b.i}; }
static inline C operator-(C a, C b) { return {a.r - b.r, a.i - b.i}; }
static inline C operator*(C a, C b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline LD ab2(C a) { return a.r * a.r + a.i * a.i; }
static inline LD ab(C a) { return sqrtl(ab2(a)); }
static inline C operator/(C a, C b) { LD d = ab2(b); return {(a.r * b.r + a.i * b.i) / d, (a.i * b.r - a.r * b.i) / d}; }
static int MON[84][3], IDX[20][20], CNT[7] = {1, 4, 10, 20, 35, 56, 84}, DEG[84];
static void tables() {
  int n = 0; std::map<std::vector<int>, int> m;
  for (int d = 0; d <= 6; d++) for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { int c = d - a - b; MON[n][0] = a; MON[n][1] = b; MON[n][2] = c; DEG[n] = d; m[{a, b, c}] = n++; }
  for (int i = 0; i < 20; i++) for (int j = 0; j < 20; j++) IDX[i][j] = m[{MON[i][0] + MON[j][0], MON[i][1] + MON[j][1], MON[i][2] + MON[j][2]}];
}
struct Chart {
  std::string name; int N, g, conj, n; std::vector<char> op; std::vector<int> a, b; std::vector<C> c; int F[6], S[36], P[18];
  std::vector<int> oF, oFS, oA;
};
static const double RND = 39.0 * 8.271806125530277e-25;   // roundings of one real product, in units of 2^-80
static bool loadChart(const std::string &dir, const std::string &nm, Chart &c) {
  FILE *f = fopen((dir + "/" + nm + ".dag").c_str(), "r"); if (!f) return false;
  char buf[512], w[256]; if (!fgets(buf, 512, f)) return false;
  if (sscanf(buf, "chart %255s %d %d %d %d", w, &c.N, &c.g, &c.conj, &c.n) != 5) return false;
  c.name = w; c.op.resize(c.n); c.a.assign(c.n, -1); c.b.assign(c.n, -1); c.c.assign(c.n, {0, 0});
  for (int i = 0; i < c.n; i++) {
    if (!fgets(buf, 512, f)) return false; c.op[i] = buf[0]; char *p = buf + 1;
    if (buf[0] == 'c') { c.c[i].r = ldexpl(strtold(p, &p), -80); c.c[i].i = ldexpl(strtold(p, &p), -80); }
    else { c.a[i] = strtol(p, &p, 10); if (strchr("+-*", buf[0])) c.b[i] = strtol(p, &p, 10); }
  }
  auto rd = [&](int *x, int k) { char q[4]; if (fscanf(f, "%3s", q) != 1) return false; for (int i = 0; i < k; i++) if (fscanf(f, "%d", x + i) != 1) return false; return true; };
  if (!rd(c.F, 6) || !rd(c.S, 36) || !rd(c.P, 18)) return false; fclose(f);
  auto reach = [&](std::vector<int> r) { std::vector<char> s(c.n, 0); std::vector<int> st = r, o; while (!st.empty()) { int x = st.back(); st.pop_back(); if (s[x]) continue; s[x] = 1; if (c.op[x] != 'c' && c.op[x] != 'v') { st.push_back(c.a[x]); if (c.b[x] >= 0) st.push_back(c.b[x]); } } for (int i = 0; i < c.n; i++) if (s[i]) o.push_back(i); return o; };
  std::vector<int> r(c.F, c.F + 6); c.oF = reach(r); r.insert(r.end(), c.S, c.S + 36); c.oFS = reach(r); r.insert(r.end(), c.P, c.P + 18); c.oA = reach(r);
  return true;
}
static std::vector<C> NV;
static void evalNum(const Chart &c, const std::vector<int> &o, const LD p[3], const C X[6]) {
  if ((int)NV.size() < c.n) NV.resize(c.n);
  C *v = NV.data();
  for (int i : o) switch (c.op[i]) {
    case 'c': v[i] = c.c[i]; break;
    case 'v': v[i] = c.a[i] < 3 ? C{p[c.a[i]], 0} : X[c.a[i] - 3]; break;
    case '+': v[i] = v[c.a[i]] + v[c.b[i]]; break;
    case '-': v[i] = v[c.a[i]] - v[c.b[i]]; break;
    case '*': v[i] = v[c.a[i]] * v[c.b[i]]; break;
    case 'n': v[i] = {-v[c.a[i]].r, -v[c.a[i]].i}; break;
    case 'j': v[i] = {v[c.a[i]].r, -v[c.a[i]].i}; break;
  }
}
// LU solve of 6 x 6 with m right sides (rows B[i][*]); false when singular
static bool solve(C A[6][6], C *B, int m) {
  for (int k = 0; k < 6; k++) {
    int p = k; LD b = 0; for (int i = k; i < 6; i++) { LD q = ab2(A[i][k]); if (q > b) { b = q; p = i; } }
    if (!(b > 0) || !std::isfinite((double)b)) return false;
    if (p != k) { for (int j = 0; j < 6; j++) std::swap(A[p][j], A[k][j]); for (int j = 0; j < m; j++) std::swap(B[p * m + j], B[k * m + j]); }
    C d = C{1, 0} / A[k][k];
    for (int i = k + 1; i < 6; i++) { C f = A[i][k] * d; for (int j = k + 1; j < 6; j++) A[i][j] = A[i][j] - f * A[k][j]; for (int j = 0; j < m; j++) B[i * m + j] = B[i * m + j] - f * B[k * m + j]; }
  }
  for (int k = 5; k >= 0; k--) { C d = C{1, 0} / A[k][k]; for (int j = 0; j < m; j++) { C s = B[k * m + j]; for (int i = k + 1; i < 6; i++) s = s - A[k][i] * B[i * m + j]; B[k * m + j] = s * d; } }
  return true;
}
static void getJ(const Chart &c, C A[6][6]) { for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) A[i][j] = NV[c.S[i * 6 + j]]; }
// Newton at p from X; *first = first relative step; true when converged
static bool newton(const Chart &c, const LD p[3], C X[6], LD *first, LD lim) {
  LD prev = 1e300L; for (int it = 0; it < 14; it++) {
    evalNum(c, c.oFS, p, X); C A[6][6], B[6]; getJ(c, A); for (int i = 0; i < 6; i++) B[i] = NV[c.F[i]];
    if (!solve(A, B, 1)) return false;
    LD rel = 0; for (int i = 0; i < 6; i++) { LD q = ab(B[i]) / std::max(ab(X[i]), (LD)1e-3); if (!(q <= rel)) rel = q; }
    if (!std::isfinite((double)rel)) return false;
    if (it == 0) { if (first) *first = rel; if (rel > lim) return false; }
    for (int i = 0; i < 6; i++) X[i] = X[i] - B[i];
    if (rel < 1e-15L || (it >= 1 && rel < 1e-11L && rel > prev / 4)) return true; prev = rel;
  }
  return false;
}
// ---------- Taylor models of degree 3 ----------
struct Work { std::vector<double> re, im, m, T, e; std::vector<unsigned char> dg; } W_;
static double THR = 0.98;
static void tmPoly(const Chart &c, const double pc[3], const double h[3], const C X[6], const C V[6][3]) {
  Work &w = W_; if ((int)w.dg.size() < c.n) { w.re.resize(c.n * 20L); w.im.resize(c.n * 20L); w.m.resize(c.n * 8L); w.T.resize(c.n * 12L); w.e.resize(c.n * 4L); w.dg.resize(c.n); }
  double *RE = w.re.data(), *IM = w.im.data();
  for (int i : c.oFS) {
    double *re = RE + 20L * i, *im = IM + 20L * i; int d = 0;
    switch (c.op[i]) {
      case 'c': re[0] = c.c[i].r; im[0] = c.c[i].i; break;
      case 'v': { int k = c.a[i]; d = 1; if (k < 3) { re[0] = pc[k]; im[0] = 0; for (int t = 0; t < 3; t++) { re[1 + t] = t == k ? h[t] : 0; im[1 + t] = 0; } } else { k -= 3; re[0] = X[k].r; im[0] = X[k].i; for (int t = 0; t < 3; t++) { re[1 + t] = (double)V[k][t].r * h[t]; im[1 + t] = (double)V[k][t].i * h[t]; } } break; }
      case '+': case '-': { int A = c.a[i], B = c.b[i]; int da = w.dg[A], db = w.dg[B]; d = std::max(da, db); const double *x = RE + 20L * A, *y = RE + 20L * B, *xi = IM + 20L * A, *yi = IM + 20L * B; double sg = c.op[i] == '+' ? 1 : -1;
        int na = CNT[da], nb = CNT[db], n = CNT[d]; for (int k = 0; k < n; k++) { re[k] = (k < na ? x[k] : 0) + sg * (k < nb ? y[k] : 0); im[k] = (k < na ? xi[k] : 0) + sg * (k < nb ? yi[k] : 0); } break; }
      case 'n': case 'j': { int A = c.a[i]; d = w.dg[A]; int n = CNT[d]; double s = c.op[i] == 'n' ? -1 : 1; for (int k = 0; k < n; k++) { re[k] = s * RE[20L * A + k]; im[k] = -IM[20L * A + k]; } break; }
      case '*': { int A = c.a[i], B = c.b[i]; if (w.dg[A] > w.dg[B]) std::swap(A, B); int da = w.dg[A], db = w.dg[B], ds = da + db; d = std::min(ds, 3); int na = CNT[da], nb = CNT[db], n = CNT[ds];
        v4d acc[84]; for (int k = 0; k < n; k++) acc[k] = v4d{0, 0, 0, 0}; const double *x = RE + 20L * A, *xi = IM + 20L * A, *y = RE + 20L * B, *yi = IM + 20L * B; v4d bv[20]; for (int k = 0; k < nb; k++) bv[k] = v4d{y[k], yi[k], yi[k], y[k]};
        for (int p = 0; p < na; p++) { if (x[p] == 0 && xi[p] == 0) continue; v4d av = v4d{x[p], xi[p], x[p], xi[p]}; const int *ix = IDX[p]; for (int q = 0; q < nb; q++) acc[ix[q]] = fm(av, bv[q], acc[ix[q]]); }
        int no = CNT[d]; for (int k = 0; k < no; k++) { re[k] = acc[k][0] - acc[k][1]; im[k] = acc[k][2] + acc[k][3]; }
        double *T = w.T.data() + 12L * i; for (int k = 0; k < 12; k++) T[k] = 0; for (int k = 20; k < n; k++) { double *t = T + 4 * (DEG[k] - 4); for (int s = 0; s < 4; s++) t[s] += fabs(acc[k][s]); } break; }
    }
    w.dg[i] = d; double *m = w.m.data() + 8L * i; for (int k = 0; k < 8; k++) m[k] = 0; for (int k = 0; k < CNT[d]; k++) { m[DEG[k]] += fabs(re[k]); m[4 + DEG[k]] += fabs(im[k]); }
  }
}
// error pass at isotropic scale (powers l[0..6]); off = 0: radii 0 (rows F), 2: radii r (slopes)
static void errPass(const Chart &c, const std::vector<int> &o, const double l[7], const double *r, int off) {
  Work &w = W_; double *E = w.e.data() + off; const double *M = w.m.data(), *TT = w.T.data();
  auto mg = [&](int i, int im) { const double *m = M + 8L * i + 4 * im; return m[0] + l[1] * m[1] + l[2] * m[2] + l[3] * m[3]; };
  for (int i : o) {
    double *e = E + 4L * i;
    switch (c.op[i]) {
      case 'c': e[0] = e[1] = 0; break;
      case 'v': { int k = c.a[i]; if (k < 3 || !r) e[0] = e[1] = 0; else { e[0] = r[k - 3]; e[1] = r[k + 3]; } break; }
      case '+': case '-': { const double *a = E + 4L * c.a[i], *b = E + 4L * c.b[i]; e[0] = a[0] + b[0]; e[1] = a[1] + b[1]; break; }
      case 'n': case 'j': { const double *a = E + 4L * c.a[i]; e[0] = a[0]; e[1] = a[1]; break; }
      case '*': { int A = c.a[i], B = c.b[i]; const double *a = E + 4L * A, *b = E + 4L * B, *T = TT + 12L * i; double aR = mg(A, 0), aI = mg(A, 1), bR = mg(B, 0), bI = mg(B, 1); double t0 = l[4] * T[0] + l[5] * T[4] + l[6] * T[8], t1 = l[4] * T[1] + l[5] * T[5] + l[6] * T[9], t2 = l[4] * T[2] + l[5] * T[6] + l[6] * T[10], t3 = l[4] * T[3] + l[5] * T[7] + l[6] * T[11];
        e[0] = fm(a[1], b[1], fm(bI, a[1], fm(aI, b[1], fm(a[0], b[0], fm(aR, b[0], bR * a[0]))))) + t0 + t1 + 2 * RND;
        e[1] = fm(a[1], b[0], fm(bR, a[1], fm(aI, b[0], fm(a[0], b[1], fm(aR, b[1], bI * a[0]))))) + t2 + t3 + 2 * RND; break; }
    }
  }
}
struct Kr { double yf[12][4], yfT[12][3]; double kR[36][4], kI[36][4], kRT[36][3], kIT[36][3]; double yR[36][2], yI[36][2]; };
static void kraw(const Chart &c, const C Y0[6][6], Kr &K) {
  Work &w = W_; static double YR[36][4], YI[36][4]; double S1r[3][36], S1i[3][36], S0r[36], S0i[36];
  for (int k = 0; k < 36; k++) { int s = c.S[k]; int n = CNT[w.dg[s]]; S0r[k] = w.re[20L * s]; S0i[k] = w.im[20L * s]; for (int t = 0; t < 3; t++) { S1r[t][k] = n > 1 ? w.re[20L * s + 1 + t] : 0; S1i[t][k] = n > 1 ? w.im[20L * s + 1 + t] : 0; } }
  (void)S0r; (void)S0i;
  for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { YR[a * 6 + b][0] = Y0[a][b].r; YI[a * 6 + b][0] = Y0[a][b].i; }
  for (int t = 0; t < 3; t++) { C Z[6][6]; for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { C s = {0, 0}; for (int k = 0; k < 6; k++) s = s + Y0[a][k] * C{S1r[t][k * 6 + b], S1i[t][k * 6 + b]}; Z[a][b] = s; }
    for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { C s = {0, 0}; for (int k = 0; k < 6; k++) s = s + Z[a][k] * Y0[k][b]; YR[a * 6 + b][1 + t] = -s.r; YI[a * 6 + b][1 + t] = -s.i; } }
  for (int k = 0; k < 36; k++) { K.yR[k][0] = fabs(YR[k][0]); K.yI[k][0] = fabs(YI[k][0]); K.yR[k][1] = fabs(YR[k][1]) + fabs(YR[k][2]) + fabs(YR[k][3]); K.yI[k][1] = fabs(YI[k][1]) + fabs(YI[k][2]) + fabs(YI[k][3]); }
  auto prod = [&](int y, int s, bool F, v4d *acc, double T[3][4]) { const double *x = &w.re[20L * s], *xi = &w.im[20L * s]; int nb = CNT[w.dg[s]]; double yr[4], yi[4]; for (int k = 0; k < 4; k++) { yr[k] = YR[y][k]; yi[k] = YI[y][k]; }
    v4d hi[35]; for (int k = 20; k < 35; k++) hi[k] = v4d{0, 0, 0, 0};
    for (int q = F ? 4 : 0; q < nb; q++) { v4d bv = v4d{x[q], xi[q], xi[q], x[q]}; for (int p = 0; p < 4; p++) { int id = IDX[p][q]; v4d z = v4d{yr[p], yi[p], yr[p], yi[p]} * bv; if (id < 20) acc[id] += z; else hi[id] += z; } }
    for (int k = 20; k < 35; k++) for (int j = 0; j < 4; j++) T[0][j] += fabs(hi[k][j]); };
  for (int a = 0; a < 6; a++) {
    v4d acc[20]; for (int k = 0; k < 20; k++) acc[k] = v4d{0, 0, 0, 0}; double T[3][4] = {{0}};
    for (int k = 0; k < 6; k++) prod(a * 6 + k, c.F[k], true, acc, T);
    for (int d = 0; d < 4; d++) K.yf[a][d] = K.yf[a + 6][d] = 0; for (int k = 0; k < 20; k++) { K.yf[a][DEG[k]] += fabs(acc[k][0] - acc[k][1]); K.yf[a + 6][DEG[k]] += fabs(acc[k][2] + acc[k][3]); }
    K.yfT[a][0] = T[0][0] + T[0][1]; K.yfT[a + 6][0] = T[0][2] + T[0][3];
    for (int b = 0; b < 6; b++) { for (int k = 0; k < 20; k++) acc[k] = v4d{0, 0, 0, 0}; memset(T, 0, sizeof(T)); for (int k = 0; k < 6; k++) prod(a * 6 + k, c.S[k * 6 + b], false, acc, T);
      double *kr = K.kR[a * 6 + b], *ki = K.kI[a * 6 + b]; for (int d = 0; d < 4; d++) kr[d] = ki[d] = 0; for (int k = 0; k < 20; k++) { double x = acc[k][0] - acc[k][1], y = acc[k][2] + acc[k][3]; if (k == 0 && a == b) x -= 1; kr[DEG[k]] += fabs(x); ki[DEG[k]] += fabs(y); }
      K.kRT[a * 6 + b][0] = T[0][0] + T[0][1]; K.kIT[a * 6 + b][0] = T[0][2] + T[0][3]; }
  }
}
// radii, newer rule
static bool contract7(const Chart &c, const Kr &K, double lam, double r[12], double *worst, int maxit) {
  double l[7]; l[0] = 1; for (int k = 1; k < 7; k++) l[k] = l[k - 1] * lam; Work &w = W_; double YF[12];
  errPass(c, c.oF, l, nullptr, 0);
  for (int a = 0; a < 6; a++) { double x = 0, y = 0; for (int k = 0; k < 6; k++) { double yr = K.yR[a * 6 + k][0] + lam * K.yR[a * 6 + k][1], yi = K.yI[a * 6 + k][0] + lam * K.yI[a * 6 + k][1]; const double *e = &w.e[4L * c.F[k]]; x += fm(yr, e[0], yi * e[1]) + 2 * RND; y += fm(yr, e[1], yi * e[0]) + 2 * RND; }
    for (int s = 0; s < 2; s++) { const double *f = K.yf[a + 6 * s]; YF[a + 6 * s] = f[0] + l[1] * f[1] + l[2] * f[2] + l[3] * f[3] + l[4] * K.yfT[a + 6 * s][0] + (s ? y : x); } }
  double U = 8.271806125530277e-25; for (int a = 0; a < 12; a++) r[a] = U;
  double A[36], B[36]; for (int k = 0; k < 36; k++) { A[k] = K.kR[k][0] + l[1] * K.kR[k][1] + l[2] * K.kR[k][2] + l[3] * K.kR[k][3] + l[4] * K.kRT[k][0]; B[k] = K.kI[k][0] + l[1] * K.kI[k][1] + l[2] * K.kI[k][2] + l[3] * K.kI[k][3] + l[4] * K.kIT[k][0]; }
  double last = 1e300; const double GF = 1.0 / (THR - 0.003);
  for (int it = 0; it < maxit; it++) {
    errPass(c, c.oFS, l, r, 2); double T[12];
    for (int a = 0; a < 6; a++) { double x = YF[a], y = YF[a + 6];
      for (int b = 0; b < 6; b++) { double p = A[a * 6 + b], q = B[a * 6 + b]; for (int k = 0; k < 6; k++) { double yr = K.yR[a * 6 + k][0] + lam * K.yR[a * 6 + k][1], yi = K.yI[a * 6 + k][0] + lam * K.yI[a * 6 + k][1]; const double *e = &w.e[4L * c.S[k * 6 + b] + 2]; p += fm(yr, e[0], yi * e[1]) + 2 * RND; q += fm(yi, e[0], yr * e[1]) + 2 * RND; }
        x += fm(p, r[b], q * r[b + 6]); y += fm(q, r[b], p * r[b + 6]); }
      T[a] = x; T[a + 6] = y; }
    double wo = 0; bool ok = true; for (int a = 0; a < 12; a++) { double q = T[a] / r[a]; if (!(q <= wo)) wo = q; if (!(T[a] < THR * r[a])) ok = false; }
    if (ok) { *worst = wo; return true; }
    if (!std::isfinite(wo) || (it >= 2 && wo > last)) { *worst = wo; return false; }   // no solution: the ratio rises again
    last = wo; for (int a = 0; a < 12; a++) r[a] = std::max(r[a], fm(GF, T[a], U));
  }
  *worst = last; return false;
}
// radii, older rule: factor 1.25, then 1.02 r tested again
static bool contract5(const Chart &c, const Kr &K, double lam, double r[12], double *worst, int maxit) {
  double l[7]; l[0] = 1; for (int k = 1; k < 7; k++) l[k] = l[k - 1] * lam; Work &w = W_; double YF[12];
  errPass(c, c.oF, l, nullptr, 0);
  for (int a = 0; a < 6; a++) { double x = 0, y = 0; for (int k = 0; k < 6; k++) { double yr = K.yR[a * 6 + k][0] + lam * K.yR[a * 6 + k][1], yi = K.yI[a * 6 + k][0] + lam * K.yI[a * 6 + k][1]; const double *e = &w.e[4L * c.F[k]]; x += fm(yr, e[0], yi * e[1]) + 2 * RND; y += fm(yr, e[1], yi * e[0]) + 2 * RND; }
    for (int s = 0; s < 2; s++) { const double *f = K.yf[a + 6 * s]; YF[a + 6 * s] = f[0] + l[1] * f[1] + l[2] * f[2] + l[3] * f[3] + l[4] * K.yfT[a + 6 * s][0] + (s ? y : x); } }
  double U = 8.271806125530277e-25; for (int a = 0; a < 12; a++) r[a] = U;
  double A[36], B[36]; for (int k = 0; k < 36; k++) { A[k] = K.kR[k][0] + l[1] * K.kR[k][1] + l[2] * K.kR[k][2] + l[3] * K.kR[k][3] + l[4] * K.kRT[k][0]; B[k] = K.kI[k][0] + l[1] * K.kI[k][1] + l[2] * K.kI[k][2] + l[3] * K.kI[k][3] + l[4] * K.kIT[k][0]; }
  double last = 1e300; const double GF = 1.0 / (THR - 0.003);
  for (int it = 0; it < maxit; it++) {
    errPass(c, c.oFS, l, r, 2); double T[12];
    for (int a = 0; a < 6; a++) { double x = YF[a], y = YF[a + 6];
      for (int b = 0; b < 6; b++) { double p = A[a * 6 + b], q = B[a * 6 + b]; for (int k = 0; k < 6; k++) { double yr = K.yR[a * 6 + k][0] + lam * K.yR[a * 6 + k][1], yi = K.yI[a * 6 + k][0] + lam * K.yI[a * 6 + k][1]; const double *e = &w.e[4L * c.S[k * 6 + b] + 2]; p += fm(yr, e[0], yi * e[1]) + 2 * RND; q += fm(yi, e[0], yr * e[1]) + 2 * RND; }
        x += fm(p, r[b], q * r[b + 6]); y += fm(q, r[b], p * r[b + 6]); }
      T[a] = x; T[a + 6] = y; }
    double wo = 0; bool ok = true; for (int a = 0; a < 12; a++) { double q = T[a] / r[a]; if (!(q <= wo)) wo = q; if (!(T[a] < THR * r[a])) ok = false; }
    if (ok) {   // the record carries 1.02 r: test exactly these radii too
      double q[12], U2[12]; for (int a = 0; a < 12; a++) q[a] = 1.02 * r[a]; errPass(c, c.oFS, l, q, 2); bool g = true; double w2 = 0;
      for (int a = 0; a < 6; a++) { double x = YF[a], y = YF[a + 6];
        for (int b = 0; b < 6; b++) { double p = A[a * 6 + b], z = B[a * 6 + b]; for (int k = 0; k < 6; k++) { double yr = K.yR[a * 6 + k][0] + lam * K.yR[a * 6 + k][1], yi = K.yI[a * 6 + k][0] + lam * K.yI[a * 6 + k][1]; const double *e = &w.e[4L * c.S[k * 6 + b] + 2]; p += fm(yr, e[0], yi * e[1]) + 2 * RND; z += fm(yi, e[0], yr * e[1]) + 2 * RND; }
          x += fm(p, q[b], z * q[b + 6]); y += fm(z, q[b], p * q[b + 6]); }
        U2[a] = x; U2[a + 6] = y; }
      for (int a = 0; a < 12; a++) { double t = U2[a] / q[a]; if (!(t < THR)) g = false; if (t > w2) w2 = t; }
      if (g) { for (int a = 0; a < 12; a++) r[a] = q[a]; *worst = w2; return true; }
    }
    if (!std::isfinite(wo) || (it >= 8 && wo > 1e4)) { *worst = wo; return false; }
    if (it >= 14 && wo > 1.0 && wo > 0.999 * last) { *worst = wo; return false; }
    last = wo; for (int a = 0; a < 12; a++) r[a] = std::max(r[a], fm(1.25, T[a], U));
  }
  *worst = last; return false;
}
// radii, oldest rule: factor 1.25, taken at once
static bool contract1(const Chart &c, const Kr &K, double lam, double r[12], double *worst, int maxit) {
  double l[7]; l[0] = 1; for (int k = 1; k < 7; k++) l[k] = l[k - 1] * lam; Work &w = W_; double YF[12];
  errPass(c, c.oF, l, nullptr, 0);
  for (int a = 0; a < 6; a++) { double x = 0, y = 0; for (int k = 0; k < 6; k++) { double yr = K.yR[a * 6 + k][0] + lam * K.yR[a * 6 + k][1], yi = K.yI[a * 6 + k][0] + lam * K.yI[a * 6 + k][1]; const double *e = &w.e[4L * c.F[k]]; x += fm(yr, e[0], yi * e[1]) + 2 * RND; y += fm(yr, e[1], yi * e[0]) + 2 * RND; }
    for (int s = 0; s < 2; s++) { const double *f = K.yf[a + 6 * s]; YF[a + 6 * s] = f[0] + l[1] * f[1] + l[2] * f[2] + l[3] * f[3] + l[4] * K.yfT[a + 6 * s][0] + (s ? y : x); } }
  double U = 8.271806125530277e-25; for (int a = 0; a < 12; a++) r[a] = U;
  double A[36], B[36]; for (int k = 0; k < 36; k++) { A[k] = K.kR[k][0] + l[1] * K.kR[k][1] + l[2] * K.kR[k][2] + l[3] * K.kR[k][3] + l[4] * K.kRT[k][0]; B[k] = K.kI[k][0] + l[1] * K.kI[k][1] + l[2] * K.kI[k][2] + l[3] * K.kI[k][3] + l[4] * K.kIT[k][0]; }
  double last = 1e300; const double GF = 1.0 / (THR - 0.003);
  for (int it = 0; it < maxit; it++) {
    errPass(c, c.oFS, l, r, 2); double T[12];
    for (int a = 0; a < 6; a++) { double x = YF[a], y = YF[a + 6];
      for (int b = 0; b < 6; b++) { double p = A[a * 6 + b], q = B[a * 6 + b]; for (int k = 0; k < 6; k++) { double yr = K.yR[a * 6 + k][0] + lam * K.yR[a * 6 + k][1], yi = K.yI[a * 6 + k][0] + lam * K.yI[a * 6 + k][1]; const double *e = &w.e[4L * c.S[k * 6 + b] + 2]; p += fm(yr, e[0], yi * e[1]) + 2 * RND; q += fm(yi, e[0], yr * e[1]) + 2 * RND; }
        x += fm(p, r[b], q * r[b + 6]); y += fm(q, r[b], p * r[b + 6]); }
      T[a] = x; T[a + 6] = y; }
    double wo = 0; bool ok = true; for (int a = 0; a < 12; a++) { double q = T[a] / r[a]; if (!(q <= wo)) wo = q; if (!(T[a] < 0.995 * r[a])) ok = false; }
    if (ok) { *worst = wo; return true; }
    if (!std::isfinite(wo) || (it >= 8 && wo > 1e4)) { *worst = wo; return false; }
    if (it >= 14 && wo > 1.2 && wo > 0.999 * last) { *worst = wo; return false; }
    last = wo; for (int a = 0; a < 12; a++) r[a] = std::max(r[a], fm(1.25, T[a], U));
  }
  *worst = last; return false;
}
static std::string i128(__int128 v) { if (v == 0) return "0"; bool n = v < 0; unsigned __int128 u = n ? -(unsigned __int128)v : (unsigned __int128)v; char b[48]; int k = 48; while (u) { b[--k] = '0' + (int)(u % 10); u /= 10; } if (n) b[--k] = '-'; return std::string(b + k, 48 - k); }
static std::string SCI(LD v) { LD q = ldexpl(v, 80); if (!(fabsl(q) < 1e200L)) return "OVER"; if (fabsl(q) < 1.6e38L) return i128((__int128)roundl(q)); char b[260]; snprintf(b, 260, "%.0Lf", q); return b; }   // large values: exact digits of the 64-bit float
static __int128 qfl(__float128 v) { return (__int128)floorq(v); }
static __int128 rd(const char *&p) { while (*p == ' ') p++; bool n = *p == '-'; if (n) p++; __int128 v = 0; while (*p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0'); return n ? -v : v; }
static LD ofI(__int128 v) { return ldexpl((LD)v, -80); }
// ---------- packing and SHA-256 ----------
struct Sha { unsigned h[8]; unsigned char b[64]; unsigned long long n; };
static const unsigned KS[64] = {0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
static std::string sha16(const std::string &m) {
  unsigned h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}; std::string s = m; unsigned long long n = 8ull * m.size(); s += (char)0x80; while (s.size() % 64 != 56) s += (char)0; for (int i = 7; i >= 0; i--) s += (char)(n >> (8 * i));
  auto R = [](unsigned x, int k) { return x >> k | x << (32 - k); };
  for (size_t o = 0; o < s.size(); o += 64) { unsigned w[64]; for (int i = 0; i < 16; i++) w[i] = (unsigned)(unsigned char)s[o + 4 * i] << 24 | (unsigned)(unsigned char)s[o + 4 * i + 1] << 16 | (unsigned)(unsigned char)s[o + 4 * i + 2] << 8 | (unsigned char)s[o + 4 * i + 3];
    for (int i = 16; i < 64; i++) w[i] = w[i - 16] + w[i - 7] + (R(w[i - 15], 7) ^ R(w[i - 15], 18) ^ w[i - 15] >> 3) + (R(w[i - 2], 17) ^ R(w[i - 2], 19) ^ w[i - 2] >> 10);
    unsigned a[8]; memcpy(a, h, 32); for (int i = 0; i < 64; i++) { unsigned x = a[7] + (R(a[4], 6) ^ R(a[4], 11) ^ R(a[4], 25)) + ((a[4] & a[5]) ^ (~a[4] & a[6])) + KS[i] + w[i], y = (R(a[0], 2) ^ R(a[0], 13) ^ R(a[0], 22)) + ((a[0] & a[1]) ^ (a[0] & a[2]) ^ (a[1] & a[2])); for (int k = 7; k > 0; k--) a[k] = a[k - 1]; a[4] += x; a[0] = x + y; } for (int k = 0; k < 8; k++) h[k] += a[k]; }
  char b[17]; snprintf(b, 17, "%08x%08x", h[0], h[1]); return b;
}
static int blen(__int128 v) { unsigned __int128 a = v < 0 ? -(unsigned __int128)v : (unsigned __int128)v; int n = 0; while (a) { a >>= 1; n++; } return n; }
struct Bits { std::vector<unsigned char> b; int n = 0; void put(unsigned __int128 v, int w) { b.resize((n + w + 7) / 8, 0); for (int i = 0; i < w; ) { int o = (n + i) & 7, k = std::min(8 - o, w - i); b[(n + i) >> 3] |= (unsigned char)((unsigned)(v & ((1u << k) - 1)) << o); v >>= k; i += k; } n += w; } };
// x^(4 g / N) for a bound x of a box: the power in 113 bits rounded to 64 bits; for the 276 bounds of this list its neighbour above (1) or below (-1).  These are the values that powl of the C library gave
// on the processors on which the tables were made; powl itself is not used, because it rests on instructions that AMD and Intel processors round differently.  Of all bounds in the tables (19,146) no other one is concerned.
static const struct { int g, N, d; const char *x; } EDGE[] = {
  {4, 4, 1, "457046907463769312460800"}, {4, 4, 1, "458665537198643287687168"}, {4, 4, -1, "462596495126194370379776"}, {4, 4, -1, "466758685873013163819008"}, {4, 4, 1, "471383342258367378751488"}, 
  {4, 4, -1, "471845807896902800244736"}, {4, 4, 1, "476932929920792436670464"}, {4, 4, -1, "482482517583217494589440"}, {4, 4, 1, "488263338064910263255040"}, {4, 4, -1, "489188269341981106241536"}, 
  {4, 4, -1, "490806899076855081467904"}, {4, 4, 1, "498206349293421825359872"}, {4, 4, 1, "513467715365090734637056"}, {4, 4, -1, "513930181003626156130304"}, {4, 4, 1, "518092371750444949569536"}, 
  {4, 4, -1, "519479768666051214049280"}, {4, 4, 1, "521792096858728321515520"}, {4, 4, -1, "523526343003236152115200"}, {4, 4, -1, "523873192232137718235136"}, {4, 4, -1, "523988808641771573608448"}, 
  {4, 4, 1, "527197164009111060217856"}, {4, 4, 1, "527254972213927987904512"}, {4, 4, 1, "530694560400535185260544"}, {4, 4, 1, "531966340906507594366976"}, {4, 4, 1, "535087983966621689446400"}, 
  {4, 4, -1, "537284695749664941539328"}, {4, 4, -1, "537978394207468073779200"}, {4, 4, 1, "538440859846003495272448"}, {4, 4, -1, "539943873171243615125504"}, {4, 4, 1, "540290722400145181245440"}, 
  {4, 4, 1, "541793735725385301098496"}, {4, 4, -1, "542776475207273071771648"}, {4, 4, -1, "545030995195133251551232"}, {4, 4, -1, "545320036219217889984512"}, {4, 4, -1, "545609077243302528417792"}, 
  {4, 4, -1, "545782501857753311477760"}, {4, 4, -1, "545898118267387166851072"}, {4, 4, -1, "546418392110739516030976"}, {4, 4, 1, "547805789026345780510720"}, {4, 4, -1, "548730720303416623497216"}, 
  {4, 4, -1, "549308802351585900363776"}, {4, 4, -1, "549453322863628219580416"}, {4, 4, 1, "549771267990121321857024"}, {4, 4, 1, "550002500809389032603648"}, {4, 4, 1, "550811815676826020216832"}, 
  {4, 4, -1, "552199212592432284696576"}, {4, 4, -1, "553008527459869272309760"}, {4, 4, 1, "553586609508038549176320"}, {4, 4, -1, "553817842327306259922944"}, {4, 4, 1, "553991266941757042982912"}, 
  {4, 4, -1, "554049075146573970669568"}, {4, 4, 1, "554742773604377102909440"}, {4, 4, -1, "554858390014010958282752"}, {4, 4, -1, "555147431038095596716032"}, {4, 4, 1, "555378663857363307462656"}, 
  {4, 4, 1, "555436472062180235149312"}, {4, 4, -1, "555580992574222554365952"}, {4, 4, -1, "555609896676631018209280"}, {4, 4, -1, "555754417188673337425920"}, {4, 4, 1, "555927841803124120485888"}, 
  {4, 4, -1, "555956745905532584329216"}, {4, 4, 1, "556852773080194963472384"}, {4, 4, 1, "556881677182603427315712"}, {4, 4, -1, "556910581285011891159040"}, {4, 4, -1, "556925033336216123080704"}, 
  {4, 4, -1, "557026197694645746532352"}, {4, 4, -1, "557084005899462674219008"}, {4, 4, -1, "557344142821138848808960"}, {4, 4, 1, "557517567435589631868928"}, {4, 4, -1, "557980033074125053362176"}, 
  {4, 4, -1, "558037841278941981048832"}, {4, 4, 1, "558153457688575836422144"}, {4, 4, 1, "558500306917477402542080"}, {4, 4, -1, "558558115122294330228736"}, {4, 4, 1, "558673731531928185602048"}, 
  {4, 4, 1, "559136197170463607095296"}, {4, 4, -1, "560292361266802160828416"}, {4, 4, -1, "560581402290886799261696"}, {4, 4, 1, "561332908953506859188224"}, {4, 4, -1, "561621949977591497621504"}, 
  {4, 4, 1, "561679758182408425308160"}, {4, 4, 1, "561795374592042280681472"}, {4, 4, -1, "561853182796859208368128"}, {4, 4, 1, "561910991001676136054784"}, {4, 4, -1, "562026607411309991428096"}, 
  {4, 4, -1, "562402360742620021391360"}, {4, 4, 1, "562431264845028485234688"}, {4, 4, -1, "562604689459479268294656"}, {4, 4, 1, "562835922278746979041280"}, {4, 4, -1, "563240579712465472847872"}, 
  {4, 4, 1, "563298387917282400534528"}, {4, 4, 1, "563385100224507792064512"}, {4, 4, -1, "563645237146183966654464"}, {4, 4, -1, "563789757658226285871104"}, {4, 4, 1, "563876469965451677401088"}, 
  {4, 4, 1, "564281127399170171207680"}, {4, 4, 1, "564338935603987098894336"}, {4, 4, -1, "564801401242522520387584"}, {4, 4, 1, "565032634061790231134208"}, {4, 4, 1, "565263866881057941880832"}, 
  {4, 4, 1, "565321675085874869567488"}, {4, 4, 1, "565437291495508724940800"}, {4, 4, -1, "565581812007551044157440"}, {4, 4, -1, "565639620212367971844096"}, {4, 4, 1, "565654072263572203765760"}, 
  {4, 4, 1, "565899757134044146434048"}, {4, 4, 1, "566246606362945712553984"}, {4, 4, -1, "566477839182213423300608"}, {4, 4, -1, "566824688411114989420544"}, {4, 4, 1, "567055921230382700167168"}, 
  {4, 4, -1, "568269893531538181586944"}, {4, 4, 1, "568790167374890530766848"}, {4, 4, -1, "568847975579707458453504"}, {4, 4, 1, "568905783784524386140160"}, {4, 4, -1, "569079208398975169200128"}, 
  {4, 4, 1, "569165920706200560730112"}, {4, 4, -1, "569223728911017488416768"}, {4, 4, -1, "569339345320651343790080"}, {4, 4, 1, "569483865832693663006720"}, {4, 4, 1, "570061947880862939873280"}, 
  {4, 4, 1, "570177564290496795246592"}, {4, 4, 1, "570293180700130650619904"}, {4, 4, -1, "570813454543482999799808"}, {4, 4, 1, "571131399669976102076416"}, {4, 4, -1, "571218111977201493606400"}, 
  {4, 4, -1, "571247016079609957449728"}, {4, 4, -1, "571449344796469204353024"}, {4, 4, -1, "571550509154898827804672"}, {4, 4, 1, "571579413257307291648000"}, {4, 12, -1, "28334198897217871282176"}, 
  {4, 12, -1, "73196680484479500812288"}, {4, 12, 1, "106253245864567017308160"}, {4, 12, 1, "108614429106001839915008"}, {4, 12, -1, "183581997021557457682432"}, {4, 12, 1, "186533476073350985940992"}, 
  {4, 12, 1, "187714067694068397244416"}, {4, 12, -1, "188894659314785808547840"}, {4, 12, 1, "193617025797655453761536"}, {4, 12, -1, "265928262566596896096256"}, {4, 12, 1, "277143882963412303478784"}, 
  {4, 12, -1, "293377017748276708900864"}, {4, 12, 1, "294262461463814767378432"}, {4, 12, 1, "297213940515608295636992"}, {4, 12, 1, "300608141425170853134336"}, {4, 12, 1, "301346011188119235198976"}, 
  {4, 12, 1, "301862520022183102644224"}, {4, 12, -1, "302083880951067617263616"}, {4, 12, -1, "302231454903657293676544"}, {4, 12, -1, "303412046524374704979968"}, {4, 12, -1, "304592638145092116283392"}, 
  {4, 12, -1, "314037371110831406710784"}, {4, 12, -1, "331746245421592576262144"}, {4, 12, 1, "334107428663027398868992"}, {4, 12, 1, "336468611904462221475840"}, {4, 12, -1, "338829795145897044082688"}, 
  {4, 12, 1, "340010386766614455386112"}, {4, 12, 1, "341190978387331866689536"}, {4, 12, -1, "343552161628766689296384"}, {4, 12, -1, "344732753249484100599808"}, {4, 12, 1, "355358077835940802330624"}, 
  {4, 12, 1, "356538669456658213634048"}, {4, 12, -1, "358899852698093036240896"}, {4, 12, -1, "362441627560245270151168"}, {4, 12, 1, "391366122267821847085056"}, {4, 12, -1, "396088488750691492298752"}, 
  {4, 12, 1, "397859376181767609253888"}, {4, 12, 1, "436523751760262829441024"}, {4, 12, 1, "446263632631181472694272"}, {4, 12, 1, "451576294924409823559680"}, {4, 12, -1, "463058960764729791873024"}, 
  {4, 12, -1, "490691282667221226094592"}, {4, 12, 1, "491963063173193635201024"}, {4, 12, 1, "495662788281477007147008"}, {4, 12, 1, "497975116474154114613248"}, {4, 12, 1, "498437582112689536106496"}, 
  {4, 12, -1, "498900047751224957599744"}, {4, 12, 1, "501443608763169775812608"}, {4, 12, 1, "505258950281087003131904"}, {4, 12, 1, "506010456943707063058432"}, {4, 12, -1, "506068265148523990745088"}, 
  {4, 12, -1, "506819771811144050671616"}, {4, 12, -1, "506877580015960978358272"}, {4, 12, 1, "506993196425594833731584"}, {4, 12, -1, "509999223076075073437696"}, {4, 12, 1, "510057031280892001124352"}, 
  {4, 12, -1, "510172647690525856497664"}, {4, 12, 1, "510692921533878205677568"}, {4, 12, -1, "512774016907287602397184"}, {4, 12, -1, "513352098955456879263744"}, {4, 12, -1, "515548810738500131356672"}, 
  {4, 12, -1, "515780043557767842103296"}, {4, 12, 1, "515895659967401697476608"}, {4, 12, 1, "520404699943122057035776"}, {4, 12, 1, "521329631220192900022272"}, {4, 12, -1, "523873192232137718235136"}, 
  {4, 12, -1, "525260589147743982714880"}, {4, 12, -1, "526532369653716391821312"}, {4, 12, -1, "526879218882617957941248"}, {4, 12, 1, "527226068111519524061184"}, {4, 12, 1, "528035382978956511674368"}, 
  {4, 12, 1, "528266615798224222420992"}, {4, 12, 1, "529654012713830486900736"}, {4, 12, 1, "529769629123464342274048"}, {4, 12, -1, "531388258858338317500416"}, {4, 12, -1, "532544422954676871233536"}, 
  {4, 12, -1, "533122505002846148100096"}, {4, 12, 1, "535087983966621689446400"}, {4, 12, -1, "535319216785889400193024"}, {4, 12, 1, "536417572677411026239488"}, {4, 12, -1, "536475380882227953926144"}, 
  {4, 12, -1, "536822230111129520046080"}, {4, 12, -1, "537284695749664941539328"}, {4, 12, 1, "537631544978566507659264"}, {4, 12, 1, "539597023942342049005568"}, {4, 12, 1, "540290722400145181245440"}, 
  {4, 12, -1, "540521955219412891992064"}, {4, 12, -1, "541100037267582168858624"}, {4, 12, -1, "541331270086849879605248"}, {4, 12, 1, "542082776749469939531776"}, {4, 12, -1, "542314009568737650278400"}, 
  {4, 12, -1, "542371817773554577965056"}, {4, 12, -1, "542487434183188433338368"}, {4, 12, -1, "543065516231357710204928"}, {4, 12, -1, "543643598279526987071488"}, {4, 12, -1, "543990447508428553191424"}, 
  {4, 12, -1, "544048255713245480878080"}, {4, 12, 1, "544684145966231685431296"}, {4, 12, 1, "545377844424034817671168"}, {4, 12, -1, "547574556207078069764096"}, {4, 12, 1, "549308802351585900363776"}, 
  {4, 12, -1, "551967979773164573949952"}, {4, 12, 1, "552083596182798429323264"}, {4, 12, 1, "552314829002066140069888"}, {4, 12, 1, "555089622833278669029376"}, {4, 12, 1, "556361403339251078135808"}, 
  {4, 12, -1, "557401951025955776495616"}, {4, 12, 1, "557748800254857342615552"}, {4, 12, 1, "558326882303026619482112"}, {4, 12, 1, "559483046399365173215232"}, {4, 12, 1, "559829895628266739335168"}, 
  {4, 12, -1, "559945512037900594708480"}, {4, 12, 1, "560176744857168305455104"}, {4, 12, 1, "560523594086069871575040"}, {4, 12, 1, "560986059724605293068288"}, {4, 12, -1, "561332908953506859188224"}, 
  {4, 12, 1, "561564141772774569934848"}, {4, 12, 1, "561679758182408425308160"}, {4, 12, 1, "562026607411309991428096"}, {4, 12, 1, "562142223820943846801408"}, {4, 12, 1, "562604689459479268294656"}, 
  {4, 12, -1, "563876469965451677401088"}, {4, 12, 1, "563963182272677068931072"}, {4, 12, -1, "563992086375085532774400"}, {4, 12, 1, "564454552013620954267648"}, {4, 12, -1, "564917017652156375760896"}, 
  {4, 12, -1, "565148250471424086507520"}, {4, 12, -1, "565495099700325652627456"}, {4, 12, 1, "566420030977396495613952"}, {4, 12, 1, "567113729435199627853824"}, {4, 12, 1, "567460578664101193973760"}, 
  {4, 12, 1, "567807427893002760093696"}, {4, 12, 1, "568298797633946645430272"}, {4, 12, 1, "568327701736355109273600"}, {4, 12, 1, "569079208398975169200128"}, {4, 12, 1, "569426057627876735320064"}, 
  {4, 12, -1, "570004139676046012186624"}, {4, 12, 1, "570119756085679867559936"}, {4, 12, -1, "570697838133849144426496"}, {4, 12, 1, "570929070953116855173120"}, {4, 12, -1, "571102495567567638233088"}, 
  {4, 12, 1, "571420440694060740509696"}, {4, 12, -1, "571449344796469204353024"}, {4, 12, 1, "571536057103694595883008"}, {4, 12, 1, "571637221462124219334656"}, {4, 12, -1, "571666125564532683177984"}, 
  {4, 12, 1, "571738385820553842786304"}
};
static LD powe(int g, int N, __int128 x) {
  LD v = ofI(x); if (2 * g == N) return v * v; if (x == 0) return 0; static std::map<__int128, int> S[2]; static bool full = false;
  if (!full) { for (auto &q : EDGE) { const char *w = q.x; S[q.g == q.N][rd(w)] = q.d; } full = true; }
  LD y = (LD)powq((__float128)v, (__float128)(4.0L * g / N)); auto i = S[g == N].find(x); return i == S[g == N].end() ? y : i->second > 0 ? nextafterl(y, HUGE_VALL) : nextafterl(y, -HUGE_VALL);
}
static __int128 whole(LD v) { return (__int128)roundl(ldexpl(v, 80)); }
struct Num { __int128 a[66]; LD y[576]; std::vector<std::pair<int, int>> own; };   // own: entries of the inverse that stand as they are (number, packed value)
// (W, P) as text "W P" with P in hexadecimal digits
static std::string packed(const Num &D, int M) {
  Bits o; int W = 0; for (int i = 0; i < 66; i++) W = std::max(W, blen(D.a[i])); std::vector<__int128> f; if (!M) { f.resize(576); for (int i = 0; i < 576; i++) { f[i] = whole(D.y[i]); W = std::max(W, blen(f[i])); } } W += 2; unsigned __int128 off = (unsigned __int128)1 << (W - 1);
  for (int i = 0; i < 66; i++) o.put((unsigned __int128)D.a[i] + off, W); if (!M) for (int i = 0; i < 576; i++) o.put((unsigned __int128)f[i] + off, W);
  else for (int i = 0; i < 576; i++) { bool set = false; for (auto &q : D.own) if (q.first == i) { o.put((unsigned)q.second, 8 + M); set = true; } if (set) continue; LD v = roundl(ldexpl(D.y[i], 80)), a = fabsl(v); int e = 0; if (a != 0) { frexpl(a, &e); e = std::max(e - M, 0); } LD m = e > 0 ? floorl(ldexpl(a, -e) + 0.5L) : a; if (m >= ldexpl(1, M)) { e++; m = floorl(ldexpl(a, -e) + 0.5L); } o.put((v < 0 ? 1u : 0u) | (unsigned __int128)e << 1 | (unsigned __int128)m << 8, 8 + M); }
  std::string s = std::to_string(W) + " "; bool z = true; for (int i = (int)o.b.size() - 1; i >= 0; i--) for (int k = 4; k >= 0; k -= 4) { int d = o.b[i] >> k & 15; if (z && !d) continue; z = false; s += "0123456789abcdef"[d]; } return s;
}
// unit of the last place, at 2^80, of a number with so many bits of mantissa
static LD unit(LD v, int bits) { int e; if (v == 0) return 1; frexpl(ldexpl(fabsl(v), 80), &e); return e > bits ? ldexpl(1, e - bits) : 1; }
struct Cert { Num D; C X[6], V[6][3]; LD pc[3], raw[12]; double r[12]; bool ok; };
static bool boxes(const Chart &c, const __int128 lo[3], const __int128 hi[3], __int128 PC[3], __int128 HH[3], LD pcT[3], LD hT[3]) {
  for (int k = 0; k < 3; k++) { __int128 q[2]; for (int e = 0; e < 2; e++) { __float128 v = scalbnq((__float128)(e ? hi[k] : lo[k]), -80), y = k == 0 ? (v == 0 ? 0 : powq(v, (__float128)(4 * c.g) / c.N)) : k == 1 ? sqrtq(v) : v * v * v; y = scalbnq(y, 80); if (e) q[1] = qfl(y) + 2; else { q[0] = qfl(y) - 1; if (q[0] < 0) q[0] = 0; } }
    PC[k] = (q[0] + q[1]) / 2; __int128 h = (q[1] - q[0] + 1) / 2; HH[k] = h + h / 10000 + 2; }
  LD l = powe(c.g, c.N, lo[0]), u = powe(c.g, c.N, hi[0]); pcT[0] = (l + u) / 2; hT[0] = (u - l) / 2; l = sqrtl(ofI(lo[1])); u = sqrtl(ofI(hi[1])); pcT[1] = (l + u) / 2; hT[1] = (u - l) / 2;
  LD a = ofI(lo[2]), b = ofI(hi[2]); l = a * a * a; u = b * b * b; pcT[2] = (l + u) / 2; hT[2] = (u - l) / 2; for (int k = 0; k < 3; k++) hT[k] = hT[k] * 1.0002L + 1e-24L; return true;
}
static bool lin(const Chart &c, const LD q[3], const C Z[6], C Y0[6][6], C V[6][3]) {
  evalNum(c, c.oA, q, Z); C A[6][6], B[54]; getJ(c, A); for (int i = 0; i < 6; i++) for (int j = 0; j < 9; j++) B[i * 9 + j] = j < 6 ? C{(LD)(i == j), 0} : NV[c.P[i * 3 + j - 6]]; if (!solve(A, B, 9)) return false;
  for (int i = 0; i < 6; i++) { for (int j = 0; j < 6; j++) Y0[i][j] = B[i * 9 + j]; for (int k = 0; k < 3; k++) V[i][k] = {-B[i * 9 + 6 + k].r, -B[i * 9 + 6 + k].i}; } return true;
}
static bool radii(const Chart &c, int rule, const LD pcT[3], const LD hT[3], const C X[6], double r[12]) {
  C Z[6], Y0[6][6], V[6][3]; LD f; double p[3], h[3], wo; memcpy(Z, X, sizeof(Z)); newton(c, pcT, Z, &f, 1e9L); for (int k = 0; k < 3; k++) { p[k] = pcT[k]; h[k] = hT[k]; }
  if (!lin(c, pcT, Z, Y0, V)) return false; tmPoly(c, p, h, Z, V); static Kr K; kraw(c, Y0, K); THR = rule > 1000 ? (rule - 1000) / 1000.0 : 0.98;
  bool ok = rule == 7 || rule > 1000 ? contract7(c, K, 1.0, r, &wo, 80) : rule == 5 ? contract5(c, K, 1.0, r, &wo, 80) : contract1(c, K, 1.0, r, &wo, 80); if (rule == 2) for (int i = 0; i < 12; i++) r[i] = 1.02 * r[i];
  return ok;
}
// slope and inverse at the centre X; the 576 numbers of the inverse and the 36 of the slope go into D
template <class T> static bool inverse(const Chart &c, const LD pc[3], const LD hT[3], const C X[6], C V[6][3], Num &D, T slopes) {
  C Y0[6][6], Y1[3][6][6]; double p[3], h[3]; if (!lin(c, pc, X, Y0, V)) return false; for (int k = 0; k < 3; k++) { p[k] = pc[k]; h[k] = hT[k]; }
  for (int i = 0; i < 12; i++) for (int k = 0; k < 3; k++) D.a[30 + 3 * i + k] = whole((double)(i < 6 ? V[i][k].r : V[i - 6][k].i));
  slopes(); C U[6][3]; for (int i = 0; i < 6; i++) for (int k = 0; k < 3; k++) { U[i][k] = {(double)V[i][k].r, (double)V[i][k].i}; if (D.a[30 + 3 * i + k] != whole(U[i][k].r)) U[i][k].r = ofI(D.a[30 + 3 * i + k]); if (D.a[48 + 3 * i + k] != whole(U[i][k].i)) U[i][k].i = ofI(D.a[48 + 3 * i + k]); }
  tmPoly(c, p, h, X, U);
  for (int t = 0; t < 3; t++) { C Q[6][6]; for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { C u = {0, 0}; for (int k = 0; k < 6; k++) { int sn = c.S[k * 6 + j]; if (W_.dg[sn] > 0) u = u + Y0[i][k] * C{W_.re[20L * sn + 1 + t], W_.im[20L * sn + 1 + t]}; } Q[i][j] = u; }
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { C u = {0, 0}; for (int k = 0; k < 6; k++) u = u + Q[i][k] * Y0[k][j]; LD hd = h[t]; Y1[t][i][j] = {-u.r / hd, -u.i / hd}; } }
  for (int t = -1, n = 0; t < 3; t++) for (int i = 0; i < 12; i++) for (int j = 0; j < 12; j++) { C u = t < 0 ? Y0[i % 6][j % 6] : Y1[t][i % 6][j % 6]; D.y[n++] = (i < 6) == (j < 6) ? (double)u.r : i < 6 ? -(double)u.i : (double)u.i; } return true;
}
static char *next() { static char *line = nullptr; static size_t cap = 0; static char *sv = nullptr; while (true) { if (sv) { char *w = strsep(&sv, " \n"); while (w && !*w) w = strsep(&sv, " \n"); if (w) return w; } if (getline(&line, &cap, stdin) < 0) return nullptr; sv = line; } }
static __int128 I() { const char *p = next(); if (!p) exit(3); return rd(p); }
// the 576 entries of the inverse, packed form, out of a text "W P"
static std::vector<unsigned> fields(const std::string &s, int M) {
  size_t k = s.find(' '); int W = atoi(s.c_str()), n = (int)(s.size() - k - 1); std::vector<unsigned> r(576, 0); auto bit = [&](int i) -> unsigned { int d = i / 4; if (d >= n) return 0; char c = s[s.size() - 1 - d]; int v = c <= '9' ? c - '0' : c - 'a' + 10; return v >> (i % 4) & 1; };
  for (int i = 0; i < 576; i++) for (int j = 0; j < 8 + M; j++) r[i] |= bit(66 * W + (8 + M) * i + j) << j; return r;
}
struct Block { std::string P; int M; __int128 lo[3], hi[3]; char s = '.'; C S[6]; int cor[24]; std::vector<std::pair<int, __int128>> vc; __int128 want[30], V[36]; int W = 0, v = 0; std::string sum; };
static const int NONE = 99999999;
static bool near(const C Q[6], const Block &b) { for (int i = 0; i < 6; i++) { C z = {ofI(b.want[6 + i]), ofI(b.want[12 + i])}; if (!(ab(Q[i] - z) < 1e-9L * std::max(ab(z), (LD)1e-3))) return false; } return true; }
// all certificates of a file; st = one letter each: . s right, v S right with corrected slopes, d numbers differ, r radii differ, ? no zero
static void run(const Chart &c, int rule, std::vector<Block> &B, bool fit, std::string &out, std::string &st, bool first) {
  C X[6], V[6][3]; LD pc[3] = {0, 0, 0}, pc0[3]; bool have = false; out.clear(); st.clear();
  for (Block &b : B) {
    if (first && !st.empty()) return;
    __int128 PC[3], HH[3]; LD pcT[3], hT[3], f; boxes(c, b.lo, b.hi, PC, HH, pcT, hT); memcpy(pc0, pc, sizeof(pc)); for (int k = 0; k < 3; k++) pc[k] = ofI(PC[k]);
    bool good = false; std::string own; char s = '.';
    if (have && b.s != 's') { for (int i = 0; i < 6; i++) for (int k = 0; k < 3; k++) { LD d = pc[k] - pc0[k]; X[i] = X[i] + C{V[i][k].r * d, V[i][k].i * d}; } good = newton(c, pc, X, &f, 1e9L) && (!fit || near(X, b)); }
    if (!fit && b.s == 's') { memcpy(X, b.S, sizeof(X)); good = newton(c, pc, X, &f, 1e9L); }
    for (int bits : {10, 20, 40, 60}) { if (!fit || good) break; s = 's'; own = " " + std::to_string(bits);
      auto grid = [&](__int128 v) { __int128 q = (v + ((__int128)1 << (79 - bits))) >> (80 - bits); own += " " + i128(q); return ofI(q << (80 - bits)); }; for (int i = 0; i < 6; i++) { X[i].r = grid(b.want[6 + i]); X[i].i = grid(b.want[12 + i]); }
      good = newton(c, pc, X, &f, 1e9L) && near(X, b); }
    if (!good) { have = false; out += "\n?"; st += '?'; continue; }
    have = true; if (fit) b.vc.clear(); Num D; for (int k = 0; k < 3; k++) { D.a[k] = PC[k]; D.a[3 + k] = HH[k]; } bool box = !fit || !memcmp(D.a, b.want, 6 * sizeof(__int128)), odd = false;
    for (int i = 0; i < 12; i++) { LD &x = i & 1 ? X[i / 2].i : X[i / 2].r; int at = 6 + i / 2 + (i & 1 ? 6 : 0); __int128 u = (__int128)unit(x, 64); if (fit) { __int128 d = b.want[at] - whole(x); if (d % u || d / u > 90000000 || d / u < -90000000) { b.vc.push_back({624 + i, b.want[at]}); d = 0; } b.cor[i] = (int)(d / u); } if (b.cor[i]) x = ofI(whole(x) + u * b.cor[i]); for (auto &q : b.vc) if (q.first == 624 + i) x = ofI(q.second); D.a[at] = whole(x); }
    double r[12]; radii(c, rule, pcT, hT, X, r); bool far = false;
    for (int i = 0; i < 12; i++) { LD q = r[i] + 1e-24; bool over = !(fabsl(q) < 1e14L); __int128 a = over ? 0 : whole(q), u = over ? 1 : (__int128)unit(q, 53); if (fit) { __int128 d = b.want[18 + i] - a; bool w = d % u == 0 && fabsl((LD)d / (LD)u) < 9e7L; b.cor[12 + i] = w ? (int)(d / u) : 0; if (!w) b.vc.push_back({612 + i, b.want[18 + i]}); } D.a[18 + i] = a + u * b.cor[12 + i]; for (auto &q : b.vc) if (q.first == 612 + i) D.a[18 + i] = q.second; }
    auto slopes = [&]() {
      if (fit && b.v) for (int i = 0; i < 36; i++) { __int128 u = (__int128)unit(ofI(D.a[30 + i]), 53), d = b.V[i] - D.a[30 + i]; if (d) { if (d % u || d / u > 90000000 || d / u < -90000000) odd = true; else b.vc.push_back({i, (int)(d / u)}); } }
      for (auto &q : b.vc) if (q.first < 36) D.a[30 + q.first] += (__int128)unit(ofI(D.a[30 + q.first]), 53) * q.second; else if (q.first < 612) D.own.push_back({q.first - 36, (int)q.second}); };
    if (!inverse(c, pc, hT, X, V, D, slopes)) { have = false; out += "\n?"; st += '?'; continue; }
    if (!fit) { out += "\n" + packed(D, b.M); continue; }
    if (fit && b.v == 2 && b.M && !far && !odd && box) { std::string o = packed(D, b.M); std::vector<unsigned> x = fields(o, b.M), y = fields(std::to_string(b.W) + " " + b.P, b.M); if (atoi(o.c_str()) == b.W) for (int i = 0; i < 576; i++) if (x[i] != y[i]) { b.vc.push_back({36 + i, (int)y[i]}); D.own.push_back({i, (int)y[i]}); } }
    bool same = false; if (!far && !odd && box) { auto test = [&]() { std::string z = packed(D, b.M); return atoi(z.c_str()) == b.W && sha16(z) == b.sum; }; same = test();
      for (int a = 0; a < 36 && !same && !b.v; a++) for (int d : {1, -1}) { __int128 u = (__int128)unit(ofI(D.a[30 + a]), 53) * d; D.a[30 + a] += u; if (test()) { same = true; b.vc.push_back({a, d}); } D.a[30 + a] -= u; if (same) break; } }
    st += same ? (b.vc.empty() ? s : s == 's' ? 'S' : 'v') : !box ? 'b' : far ? 'r' : 'd'; out += "\n" + std::to_string(b.M) + (s == 's' ? " s" + own : std::string(" .")); for (int i = 0; i < 24; i++) out += " " + std::to_string(b.cor[i]); out += " " + std::to_string(b.vc.size()); for (auto &q : b.vc) out += " " + std::to_string(q.first) + " " + i128(q.second);
  }
}
int main(int argc, char **argv) {
  tables(); std::map<std::string, Chart> M; std::string dir = argc > 1 ? argv[1] : "."; bool fit = argc > 2 && !strcmp(argv[2], "fit");
  for (char *w = next(); w; w = next()) {
    if (strcmp(w, "F")) { fprintf(stderr, "bad job at %s\n", w); return 2; } std::string name = next(), nm = next(); int rule = I(), n = I(); std::vector<Block> B(n);
    for (Block &b : B) { b.M = I(); for (int k = 0; k < 3; k++) b.lo[k] = I(); for (int k = 0; k < 3; k++) b.hi[k] = I();
      if (fit) { for (int i = 0; i < 30; i++) b.want[i] = I(); b.W = I(); b.sum = next(); b.v = I(); if (b.v) for (int i = 0; i < 36; i++) b.V[i] = I(); if (b.v == 2) b.P = next(); }
      else { b.s = *next(); if (b.s == 's') for (int i = 0; i < 6; i++) { b.S[i].r = ofI(I()); b.S[i].i = ofI(I()); } for (int i = 0; i < 24; i++) b.cor[i] = I(); int k = I(); for (int i = 0; i < k; i++) { int a = I(); __int128 d = I(); b.vc.push_back({a, d}); } } }
    if (!M.count(nm)) { Chart c; if (!loadChart(dir, nm, c)) { printf("F %s %s 0 %d nograph\n", name.c_str(), nm.c_str(), n); continue; } M[nm] = c; } const Chart &c = M[nm]; std::string out, st;
    if (fit && !rule) { // the rule that leaves the fewest certificates open
      std::vector<int> R = {7, 2, 5, 1}; { C X[6]; LD pcT[3], hT[3], f; __int128 PC[3], HH[3]; boxes(c, B[0].lo, B[0].hi, PC, HH, pcT, hT); LD pc[3]; for (int k = 0; k < 3; k++) pc[k] = ofI(PC[k]); for (int i = 0; i < 6; i++) X[i] = {ofI(B[0].want[6 + i]), ofI(B[0].want[12 + i])}; double r[12]; LD lo = 1e30L; if (newton(c, pc, X, &f, 1e9L) && radii(c, 7, pcT, hT, X, r)) for (int i = 0; i < 12; i++) lo = std::min(lo, ofI(B[0].want[18 + i]) / (LD)r[i]); int k = (int)lroundl(1000 * (0.977L / lo + 0.003L)); if (k > 500 && k < 1000 && k != 980) R.push_back(1000 + k); }
      // the rule with the smallest corrections: ranked on the first certificate, the best two on the whole file
      auto cost = [&](size_t m, const std::string &s) { double q = 0; for (size_t i = 0; i < m; i++) { for (int k = 12; k < 24; k++) q += std::log2(1.0 + std::abs((double)B[i].cor[k])); for (auto &z : B[i].vc) if (z.first >= 612 && z.first < 624) q += 70; } for (char z : s) if (z == 'r' || z == 'd' || z == '?' || z == 'b') q += 1000; return q; };
      std::vector<std::pair<double, int>> K; std::string o, s; for (int ru : R) { run(c, ru, B, true, o, s, true); K.push_back({cost(1, s), ru}); } std::stable_sort(K.begin(), K.end()); double best = 1e300;
      for (size_t i = 0; i < 2; i++) { run(c, K[i].second, B, true, o, s, false); double q = cost(B.size(), s); if (q < best) { best = q; rule = K[i].second; out = o; st = s; } if (q < 40.0 * B.size()) break; }
    } else run(c, rule, B, fit, out, st, false);
    if (fit) printf("F %s %s %d %d %s%s\n", name.c_str(), nm.c_str(), rule, n, st.c_str(), out.c_str()); else printf("F %s %d%s\n", name.c_str(), n, out.c_str()); fflush(stdout);
  }
}

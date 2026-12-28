// certmaker.cpp: the pair certificate on a small box around one root of a square system of 11 equations in 11 unknowns with 3 parameters.
//   certmaker make PROGDIR < TABLE > CERTS      a line of the table -> the certificate as one line of JSON, exact
//   certmaker makeY PROGDIR                      the same with the preconditioner Y
//   certmaker find PROGDIR < CERTS > TABLE      FORM TAB certificate line -> a line of the table: the box, the root rounded to a few digits and the corrections (entries in which the arithmetic of the maker's day differs in its last digits)
// A line of the table, fields with TAB: form | pc (3) | h (3) | gR,gM,cd,yd | W,S,SX,SY | root: 22 integers at 2^-B, before them B | corrections of X  index:difference | corrections of the radii  index:difference
// The step itself: root and inverse of the derivative in doubles, both rounded to 2^-48; from there on exact integers at 2^-S (centre polynomials by Newton in power series, preconditioner Y, bound A = |Y F|, contraction matrix B, radii r with A + B r < r).
#include <bits/stdc++.h>
#include <sys/mman.h>
using namespace std;
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
static const int NU = 11, NP = 3, MD = 12, NMX = 455; static int SH = 64, SX = 20, SY = 30, WB = 160; static double SHD = 18446744073709551616., GL = 7.3e47;
static void setp(int w, int s, int sx, int sy) { WB = w; SH = s; SX = sx; SY = sy; SHD = ldexp(1., s); GL = 7.3e47 * ldexp(1., w - 160); }
static int NM_[MD + 2], mon[NMX][3], dgm[NMX]; static uint16_t tab_[NMX][NMX]; static bool bad_; static long ambig = 0;     // bad_: a guard of the kernel would fail
static char *AR; static size_t AP = 0; static const size_t AC = (size_t)3 << 30;
template <class T> static T *al(size_t n) { AP = (AP + 15) & ~(size_t)15; T *p = (T *)(AR + AP); AP += n * sizeof(T); if (AP > AC) { fprintf(stderr, "ARENA FULL\n"); exit(9); } return p; }
static void init() {
  int k = 0;
  for (int d = 0; d <= MD; d++) { for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { mon[k][0] = d - i; mon[k][1] = i - j; mon[k][2] = j; dgm[k] = d; k++; } NM_[d] = k; } NM_[MD + 1] = k;
  static int ix[MD + 1][MD + 1][MD + 1]; for (int i = 0; i < k; i++) ix[mon[i][0]][mon[i][1]][mon[i][2]] = i;
  for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) tab_[i][j] = dgm[i] + dgm[j] <= MD ? ix[mon[i][0] + mon[j][0]][mon[i][1] + mon[j][1]][mon[i][2] + mon[j][2]] : 0;
}
static inline int nm(int d) { return NM_[d]; }
struct PM { i128 *c; int d; u128 e; double bd; u128 *dg; };                                            // coefficients up to degree d, error e (integers at 2^64), bound of the coefficient sum
struct CT { PM r, i; };
static inline u128 ab(i128 x) { return x < 0 ? -(u128)x : (u128)x; }
static void gd(double b) { if (!(b < GL)) bad_ = true; }
static PM zero() { PM p; p.c = al<i128>(1); p.c[0] = 0; p.d = 0; p.e = 0; p.bd = 0; p.dg = nullptr; return p; }
static CT czero() { CT z; z.r = zero(); z.i = zero(); return z; }
static u128 *norms(PM &x) { if (!x.dg) { x.dg = al<u128>(MD + 1); for (int d = 0; d <= MD; d++) x.dg[d] = 0; for (int i = 0, n = nm(x.d); i < n; i++) x.dg[dgm[i]] += ab(x.c[i]); } return x.dg; }
static u128 n1(PM &x) { u128 *g = norms(x), s = 0; for (int d = 0; d <= x.d; d++) s += g[d]; return s; }
static PM pconst(i128 v) { PM p = zero(); p.c[0] = v; p.bd = fabs((double)v); gd(p.bd); return p; }
static PM plin(i128 c, i128 h, int ax) { PM p; p.d = 1; p.c = al<i128>(4); p.c[0] = c; for (int i = 1; i < 4; i++) p.c[i] = mon[i][ax] == 1 ? h : 0; p.e = 0; p.bd = fabs((double)c) + fabs((double)h); p.dg = nullptr; gd(p.bd); return p; }
static PM padd(const PM &x, const PM &y, int sg) {
  PM p; p.d = max(x.d, y.d); int n = nm(p.d), a = nm(x.d), b = nm(y.d); p.c = al<i128>(n); p.dg = nullptr;
  for (int i = 0; i < n; i++) p.c[i] = (i < a ? x.c[i] : 0) + (i < b ? (sg > 0 ? y.c[i] : -y.c[i]) : 0);
  p.e = x.e + y.e; p.bd = x.bd + y.bd; gd(p.bd); return p; }
static PM pneg(const PM &x) { PM p = x; int n = nm(x.d); p.c = al<i128>(n); for (int i = 0; i < n; i++) p.c[i] = -x.c[i]; return p; }
static PM pscale(i64 k, const PM &x) { PM p = x; int n = nm(x.d); p.c = al<i128>(n); for (int i = 0; i < n; i++) p.c[i] = x.c[i] * k; p.e = x.e * (u128)llabs(k); p.bd = x.bd * fabs((double)k); p.dg = nullptr; gd(p.bd); return p; }
static CT cadd(const CT &x, const CT &y) { return {padd(x.r, y.r, 1), padd(x.i, y.i, 1)}; }
static CT csub(const CT &x, const CT &y) { return {padd(x.r, y.r, -1), padd(x.i, y.i, -1)}; }
static CT cneg(const CT &x) { return {pneg(x.r), pneg(x.i)}; }
static CT ckmul(const CT &x, i64 kr, i64 ki) {
  if (ki == 0) return {pscale(kr, x.r), pscale(kr, x.i)};
  if (kr == 0) return {pneg(pscale(ki, x.i)), pscale(ki, x.r)};
  return {padd(pscale(kr, x.r), pscale(ki, x.i), -1), padd(pscale(kr, x.i), pscale(ki, x.r), 1)}; }
static CT ccst(i64 kr, i64 ki) { return {pconst((i128)kr << SH), pconst((i128)ki << SH)}; }
// floor(sum a_u b_v / 2^64) at every kept monomial up to degree D
static u128 lo_[NMX]; static i128 mi_[NMX], hi_[NMX];
static void conv(int D, const i128 *a, int da, const i128 *b, int db, i128 *o, int dr) {
  int n = nm(dr); for (int i = 0; i < n; i++) lo_[i] = 0, mi_[i] = hi_[i] = 0;
  static u64 b0[NMX]; static i64 b1[NMX]; int nb = nm(db); for (int i = 0; i < nb; i++) { b0[i] = (u64)b[i]; b1[i] = (i64)(b[i] >> 64); }
  for (int u = 0, na = nm(da); u < na; u++) { if (a[u] == 0) continue; int du = dgm[u]; if (du > D) break; u64 a0 = (u64)a[u]; i64 a1 = (i64)(a[u] >> 64); int vm = nm(min(db, D - du)); const uint16_t *tb = tab_[u];
    for (int v = 0; v < vm; v++) { int t = tb[v]; u128 p = (u128)a0 * b0[v]; u128 l = lo_[t] + p; hi_[t] += (i128)a1 * b1[v] + (l < p); lo_[t] = l; mi_[t] += (i128)a1 * (i128)b0[v] + (i128)a0 * (i128)b1[v]; } }
  for (int i = 0; i < n; i++) { u128 ml = (u128)(u64)mi_[i] << 64, L = lo_[i] + ml; i128 H = hi_[i] + (mi_[i] >> 64) + (L < ml ? 1 : 0); o[i] = (i128)((u128)H << (128 - SH)) + (i128)(L >> SH); } }
struct Acc { u128 lo = 0, mi = 0, hi = 0; void add(u128 a, u128 b) { if (!a || !b) return; u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64); u128 p = (u128)a0 * b0; lo += p; hi += (lo < p); u128 q = (u128)a1 * b0, r = (u128)a0 * b1; mi += q; mi += r; hi += (u128)a1 * b1; }
  u128 low() { return lo + ((u128)(u64)mi << 64); } u128 fl() { u128 ml = (u128)(u64)mi << 64, L = lo + ml; return ((hi + (mi >> 64) + (L < ml ? 1 : 0)) << (128 - SH)) + (L >> SH); } u128 ceil() { return fl() + ((low() & (((u128)1 << SH) - 1)) ? 1 : 0); } };
static PM mk(i128 *c, int d, u128 e) { PM p; p.c = c; while (d > 0) { bool z = true; for (int i = nm(d - 1); i < nm(d) && z; i++) z = c[i] == 0; if (!z) break; d--; } p.d = d; p.e = e; p.dg = nullptr; u128 s = n1(p); p.bd = (double)s; return p; }
static void hiB(Acc &A, int D, PM &x, PM &y) { u128 *gx = norms(x), *gy = norms(y); u128 tail = 0; int m = y.d; for (int i = max(0, D - y.d); i < D; i++) { /* nDeg(x, i + 1) nTail(y, D - i) */ int from = D - i; tail = 0; for (int d = from; d <= y.d; d++) tail += gy[d]; if (i + 1 <= x.d) A.add(gx[i + 1], tail); } (void)m; }
static CT cmul(int D, CT &x, CT &y, bool ser) {
  PM &a = x.r, &b = x.i, &c = y.r, &d = y.i; gd(2 * ((a.bd + b.bd) * (c.bd + d.bd)));
  static i128 s1[NMX], s2[NMX], s3[NMX], k1[NMX], k2[NMX], k3[NMX]; int dx = max(a.d, b.d), dy = max(c.d, d.d), dr = min(D, dx + dy), n = nm(dr);
  for (int i = 0, m = nm(dx), p = nm(a.d), q = nm(b.d); i < m; i++) s1[i] = (i < p ? a.c[i] : 0) + (i < q ? b.c[i] : 0);
  for (int i = 0, m = nm(dy), p = nm(c.d), q = nm(d.d); i < m; i++) { i128 u = i < p ? c.c[i] : 0, v = i < q ? d.c[i] : 0; s2[i] = u + v; s3[i] = v - u; }
  conv(D, c.c, c.d, s1, dx, k1, dr); conv(D, b.c, b.d, s2, dy, k2, dr); conv(D, a.c, a.d, s3, dy, k3, dr);
  i128 *re = al<i128>(n), *im = al<i128>(n); for (int i = 0; i < n; i++) { re[i] = k1[i] - k2[i]; im[i] = k1[i] + k3[i]; }
  u128 er = 0, ei = 0;
  if (!ser) { u128 na = n1(a), nb = n1(b), nc = n1(c), nd = n1(d); Acc R, I; R.add(na, c.e); R.add(nc, a.e); R.add(nb, d.e); R.add(nd, b.e); R.add(a.e, c.e); R.add(b.e, d.e); hiB(R, D, a, c); hiB(R, D, b, d);
    I.add(na, d.e); I.add(nd, a.e); I.add(nb, c.e); I.add(nc, b.e); I.add(a.e, d.e); I.add(b.e, c.e); hiB(I, D, a, d); hiB(I, D, b, c); er = R.ceil() + 2 * nm(D); ei = I.ceil() + 2 * nm(D);
    if ((double)er > 1e36 || (double)ei > 1e36) bad_ = true; }
  return {mk(re, dr, er), mk(im, dr, ei)}; }
static PM pcast(int Dd, PM &x) { PM p = x; if (x.d <= Dd) return p; u128 *g = norms(x), s = 0; for (int d = Dd + 1; d <= x.d; d++) s += g[d]; p.d = Dd; p.e = x.e + s; p.dg = nullptr; return p; }   // coefficients = prefix; bd kept
static CT ccast(int Dd, CT &x) { return {pcast(Dd, x.r), pcast(Dd, x.i)}; }
static CT csan(CT x) { x.r = mk(x.r.c, x.r.d, 0); x.i = mk(x.i.c, x.i.d, 0); return x; }
static CT cerr_(CT x, u128 er, u128 ei) { x.r.e += er; x.i.e += ei; return x; }
static u128 mag1(PM &x) { return n1(x) + x.e; }
// ---------------- program ----------------
struct Ins { char t; int a, b, c; }; static vector<Ins> PR; static int OU[NU]; struct Prog { vector<Ins> p; int o[NU]; }; static map<string, Prog> PG;
static void rdprog(const string &d, const string &form) { const string &b = form; if (!PG.count(b)) { Prog g; FILE *h = fopen((d + "/" + b + "_lean.prog.txt").c_str(), "r"); if (!h) { fprintf(stderr, "no program for %s\n", b.c_str()); exit(2); } int n; if (fscanf(h, "%d", &n) != 1) exit(2); for (int i = 0; i < n; i++) { Ins x; x.a = x.b = x.c = 0; if (fscanf(h, " %c %d %d %d", &x.t, &x.a, &x.b, &x.c) != 4) exit(2); g.p.push_back(x); } for (int i = 0; i < NU; i++) if (fscanf(h, "%d", g.o + i) != 1) exit(2); fclose(h); PG[b] = g; } PR = PG[b].p; for (int i = 0; i < NU; i++) OU[i] = PG[b].o[i]; }
static void values(int D, vector<CT> &env, bool ser, vector<CT> &V) { V.clear(); V.reserve(PR.size()); for (auto &x : PR) { switch (x.t) { case 'v': V.push_back(env[x.a]); break; case 'c': V.push_back(ccst(x.a, x.b)); break; case 'a': V.push_back(cadd(V[x.a], V[x.b])); break; case 's': V.push_back(csub(V[x.a], V[x.b])); break;
      case 'm': V.push_back(cmul(D, V[x.a], V[x.b], ser)); break; case 'n': V.push_back(cneg(V[x.a])); break; case 'k': V.push_back(ckmul(V[x.a], x.b, x.c)); break; default: exit(3); } } }
struct SL { CT v; array<CT, NU> s; array<char, NU> h; };
static void slopes(int D, vector<CT> &env, bool ser, vector<SL> &V) { V.clear(); V.resize(PR.size()); for (size_t q = 0; q < PR.size(); q++) { auto &x = PR[q]; SL &r = V[q]; r.h.fill(0);
    if (x.t == 'v') { r.v = env[x.a]; if (x.a >= NP) { r.h[x.a - NP] = 1; r.s[x.a - NP] = ccst(1, 0); } }
    else if (x.t == 'c') r.v = ccst(x.a, x.b);
    else if (x.t == 'a' || x.t == 's') { SL &a = V[x.a], &b = V[x.b]; bool ad = x.t == 'a'; r.v = ad ? cadd(a.v, b.v) : csub(a.v, b.v); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) r.s[j] = ad ? cadd(a.s[j], b.s[j]) : csub(a.s[j], b.s[j]); else if (a.h[j]) r.s[j] = a.s[j]; else if (b.h[j]) r.s[j] = ad ? b.s[j] : cneg(b.s[j]); r.h[j] = a.h[j] | b.h[j]; } }
    else if (x.t == 'm') { SL &a = V[x.a], &b = V[x.b]; r.v = cmul(D, a.v, b.v, ser); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) { CT p = cmul(D, a.v, b.s[j], ser), w = cmul(D, a.s[j], b.v, ser); r.s[j] = cadd(p, w); } else if (b.h[j]) r.s[j] = cmul(D, a.v, b.s[j], ser); else if (a.h[j]) r.s[j] = cmul(D, a.s[j], b.v, ser); r.h[j] = a.h[j] | b.h[j]; } }
    else if (x.t == 'n') { SL &a = V[x.a]; r.v = cneg(a.v); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = cneg(a.s[j]); }
    else { SL &a = V[x.a]; r.v = ckmul(a.v, x.b, x.c); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = ckmul(a.s[j], x.b, x.c); } } }
// ---------------- double precision ----------------
// double precision, written out in + - * / and sqrt and compiled without fused operations: every machine with IEEE arithmetic gets the same bits
struct Z { double r, i; };
static inline Z operator+(Z a, Z b) { return {a.r + b.r, a.i + b.i}; }
static inline Z operator-(Z a, Z b) { return {a.r - b.r, a.i - b.i}; }
static inline Z operator-(Z a) { return {-a.r, -a.i}; }
static inline Z operator*(Z a, Z b) { double x = a.r * b.r, y = a.i * b.i, u = a.r * b.i, v = a.i * b.r; return {x - y, u + v}; }
static inline Z inverse(Z a) { double x = a.r * a.r, y = a.i * a.i, n = x + y; return {a.r / n, -a.i / n}; }
static inline double size(Z a) { double x = a.r * a.r, y = a.i * a.i; return sqrt(x + y); }
typedef array<Z, NU> VU; typedef array<VU, NU> MU;
// the 11 equations and their derivatives at one point
static void feval(const Z *env, VU &F, MU &J) { static vector<Z> V; static vector<VU> G; V.resize(PR.size()); G.resize(PR.size());
  for (size_t q = 0; q < PR.size(); q++) { auto &x = PR[q]; VU &g = G[q]; switch (x.t) {
      case 'v': V[q] = env[x.a]; for (int j = 0; j < NU; j++) g[j] = {x.a - NP == j ? 1. : 0., 0.}; break; case 'c': V[q] = {(double)x.a, (double)x.b}; g.fill({0., 0.}); break;
      case 'a': V[q] = V[x.a] + V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] + G[x.b][j]; break; case 's': V[q] = V[x.a] - V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] - G[x.b][j]; break;
      case 'm': V[q] = V[x.a] * V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] * V[x.b] + V[x.a] * G[x.b][j]; break; case 'n': V[q] = -V[x.a]; for (int j = 0; j < NU; j++) g[j] = -G[x.a][j]; break;
      default: { Z k = {(double)x.b, (double)x.c}; V[q] = V[x.a] * k; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] * k; } } }
  for (int i = 0; i < NU; i++) { F[i] = V[OU[i]]; J[i] = G[OU[i]]; } }
// B = the inverse of A
static bool inv(MU A, MU &B) { for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) B[i][j] = {i == j ? 1. : 0., 0.};
  for (int c = 0; c < NU; c++) { int p = c; for (int i = c; i < NU; i++) if (size(A[i][c]) > size(A[p][c])) p = i; if (size(A[p][c]) < 1e-100) return false; swap(A[c], A[p]); swap(B[c], B[p]); Z q = inverse(A[c][c]);
    for (int j = 0; j < NU; j++) A[c][j] = A[c][j] * q, B[c][j] = B[c][j] * q; for (int i = 0; i < NU; i++) if (i != c) { Z f = A[i][c]; if (f.r == 0. && f.i == 0.) continue; for (int j = 0; j < NU; j++) A[i][j] = A[i][j] - f * A[c][j], B[i][j] = B[i][j] - f * B[c][j]; } } return true; }
// Newton's method from y at the point p
static bool newt(const array<double, 3> &p, VU &y, int it = 30) { Z env[NP + NU]; double m = 1; for (int k = 0; k < it; k++) { for (int i = 0; i < 3; i++) env[i] = {p[i], 0.}; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; VU F; MU J, Q; feval(env, F, J); if (!inv(J, Q)) return false;
    double dm = 0, ym = 0; for (int i = 0; i < NU; i++) { Z d = {0., 0.}; for (int j = 0; j < NU; j++) d = d + Q[i][j] * F[j]; y[i] = y[i] - d; dm = max(dm, size(d)); ym = max(ym, size(y[i])); } m = dm / (1 + ym); if (!(m < 1e3)) return false; if (m < 1e-14) return true; } return m < 1e-10; }
static int gR, gM, cD, yD;
static vector<CT> parEnv(const i128 *pc, const i128 *h) { vector<CT> e; for (int t = 0; t < 3; t++) { CT c; c.r = plin(pc[t], h[t], t); c.i = zero(); e.push_back(c); } return e; }
static CT rnd(CT &x, int D, int s) { CT o; const PM *q[2] = {&x.r, &x.i}; PM *w[2] = {&o.r, &o.i}; for (int k = 0; k < 2; k++) { int d = min(D, q[k]->d), n = nm(d); i128 *c = al<i128>(n); for (int i = 0; i < n; i++) c[i] = ((q[k]->c[i] + ((i128)1 << (s - 1))) >> s) << s; *w[k] = mk(c, d, 0); } return o; }
static double perron(const vector<vector<double>> &B, vector<double> *vv = nullptr) { int n = 2 * NU; vector<double> v(n, 1.), w(n); double l = 0; for (int k = 0; k < 60; k++) { l = 0; for (int i = 0; i < n; i++) { double s = 1e-12; for (int j = 0; j < n; j++) s += B[i][j] * v[j]; w[i] = s; l = max(l, s); } for (int i = 0; i < n; i++) v[i] = w[i] / l; } if (vv) *vv = v; return l; }
// ---------------- one certificate ----------------
struct Cert { string form; i128 pc[3], h[3]; int W = 160, S = 64, SXx = 20, SYy = 30, cfg[4] = {0, 0, 0, 0}; vector<i128> root; int rb = 0; vector<i128> X; vector<vector<i64>> Y; vector<u128> rad; bool ok = false; double worst = 0; string why; };
static bool WY = false;          // makeY: the preconditioner is written too (a certificate that is cut into finer ones needs it)
static bool build(Cert &q) {          // fills q.X (22 lists one after the other, each nm(cD) long, at 2^-(S-SX)) and q.rad
  setp(q.W, q.S, q.SXx, q.SYy); gR = q.cfg[0]; gM = q.cfg[1]; cD = q.cfg[2]; yD = q.cfg[3]; AP = 0; bad_ = false; const double S64 = SHD; const i128 *pcI = q.pc, *hI = q.h; q.ok = false;
  array<double, 3> pc; for (int t = 0; t < 3; t++) pc[t] = (double)pcI[t] / S64; VU y; for (int i = 0; i < NU; i++) y[i] = {ldexp((double)q.root[2 * i], -q.rb), ldexp((double)q.root[2 * i + 1], -q.rb)};
  { VU z = y; if (newt(pc, z)) y = z; else { VU w = y; double best = 1e300; z = y; for (int k = 0; k < 40; k++) { Z env[NP + NU]; for (int i = 0; i < 3; i++) env[i] = {pc[i], 0.}; for (int i = 0; i < NU; i++) env[NP + i] = z[i]; VU F; MU J, Q; feval(env, F, J); if (!inv(J, Q)) break; double dm = 0, ym = 0; for (int i = 0; i < NU; i++) { Z d = {0., 0.}; for (int j = 0; j < NU; j++) d = d + Q[i][j] * F[j]; z[i] = z[i] - d; dm = max(dm, size(d)); ym = max(ym, size(z[i])); } double m = dm / (1 + ym); if (!(m < 1e3)) break; if (m < best) { best = m; w = z; } } if (!(best < 1e-5)) { q.why = "newton"; return false; } y = w; } }          // a badly conditioned root: the iterate with the smallest step
  Z env[NP + NU]; for (int i = 0; i < 3; i++) env[i] = {pc[i], 0.}; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; VU F; MU J, Q; feval(env, F, J); if (!inv(J, Q)) { q.why = "inverse"; return false; }
  auto fx = [&](Z z) { CT c; c.r = pconst(((i128)rint(z.r * 281474976710656.)) << (SH - 48)); c.i = pconst(((i128)rint(z.i * 281474976710656.)) << (SH - 48)); return c; };
  vector<CT> X(NU); vector<vector<CT>> Y0(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) { X[i] = fx(y[i]); for (int j = 0; j < NU; j++) Y0[i][j] = fx(Q[i][j]); }
  vector<CT> V;
  for (int k = 0; k <= cD + 1; k++) { int D = k == 0 ? 0 : min(k, cD); vector<CT> e = parEnv(pcI, hI); if (D == 0) for (auto &c : e) c.r.d = 0; for (auto &x : X) e.push_back(x); values(D, e, true, V); vector<CT> N(NU); for (int a = 0; a < NU; a++) { CT ac = czero(); for (int j = 0; j < NU; j++) { CT p = cmul(D, Y0[a][j], V[OU[j]], true); ac = cadd(ac, p); } N[a] = csub(X[a], ac); } X = N; }
  vector<SL> SV; { vector<CT> e = parEnv(pcI, hI); for (auto &x : X) { CT c = ccast(yD, x); c.r.e = c.i.e = 0; c.r.dg = c.i.dg = nullptr; e.push_back(c); } slopes(yD, e, true, SV); }
  vector<vector<CT>> Y = Y0; { int m = 0; vector<int> sch = {0, 0}; while (m < yD) { m = min(2 * m + 1, yD); sch.push_back(m); } for (int D : sch) { vector<vector<CT>> Z(NU, vector<CT>(NU)), W = Z; for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT ac = czero(); for (int l = 0; l < NU; l++) { SL &s = SV[OU[i]]; if (!s.h[l]) continue; CT js = ccast(D, s.s[l]); js.r.e = js.i.e = 0; js.r.dg = js.i.dg = nullptr; CT p = cmul(D, js, Y[l][j], true); ac = cadd(ac, p); } Z[i][j] = csub(ccst(i == j ? 2 : 0, 0), ac); } for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT ac = czero(); for (int l = 0; l < NU; l++) { CT p = cmul(D, Y[i][l], Z[l][j], true); ac = cadd(ac, p); } W[i][j] = ac; } Y = W; } }
  vector<CT> XR(NU); vector<vector<CT>> YR(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) { XR[i] = rnd(X[i], cD, SX); for (int j = 0; j < NU; j++) YR[i][j] = rnd(Y[i][j], yD, SY); }
  int n1c = nm(cD); q.X.assign((size_t)2 * NU * n1c, 0); for (int i = 0; i < NU; i++) { PM *p[2] = {&XR[i].r, &XR[i].i}; for (int k = 0; k < 2; k++) for (int j = 0; j < nm(p[k]->d) && j < n1c; j++) q.X[(size_t)(2 * i + k) * n1c + j] = p[k]->c[j] >> SX; }
  if (WY) { q.Y.clear(); for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { PM *p[2] = {&YR[i][j].r, &YR[i][j].i}; for (int k = 0; k < 2; k++) { vector<i64> v; for (int l = 0; l < nm(p[k]->d); l++) v.push_back((i64)(p[k]->c[l] >> SY)); q.Y.push_back(v); } } }
  vector<CT> eR = parEnv(pcI, hI); for (auto &x : XR) eR.push_back(x); values(gR, eR, false, V); vector<u128> A(2 * NU); for (int a = 0; a < NU; a++) { CT ac = czero(); for (int j = 0; j < NU; j++) { CT p = cmul(gR, YR[a][j], V[OU[j]], false); ac = cadd(ac, p); } A[a] = mag1(ac.r); A[a + NU] = mag1(ac.i); }
  vector<vector<CT>> YM(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) YM[i][j] = ccast(gM, YR[i][j]);
  const int n = 2 * NU; vector<vector<u128>> B(n, vector<u128>(n)); vector<vector<double>> Bf(n, vector<double>(n)); size_t A1 = AP;
  auto slope = [&](const vector<u128> &rad) { AP = A1; vector<CT> e = parEnv(pcI, hI); for (int j = 0; j < NU; j++) e.push_back(cerr_(ccast(gM, XR[j]), rad[j], rad[j + NU])); slopes(gM, e, false, SV);
    for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) { CT ac = ccst(a == b ? 1 : 0, 0); for (int j = 0; j < NU; j++) { SL &s = SV[OU[j]]; if (!s.h[b]) continue; CT p = cmul(gM, YM[a][j], s.s[b], false); ac = csub(ac, p); } u128 r = mag1(ac.r), i = mag1(ac.i); B[a][b] = B[a + NU][b + NU] = r; B[a][b + NU] = B[a + NU][b] = i; } for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) Bf[a][b] = (double)B[a][b] / S64; };
  q.rad.assign(n, 0); slope(vector<u128>(n, (u128)1 << (SH - 40))); double rh = perron(Bf); if (bad_ || rh >= 1) { q.why = "contraction"; return false; }
  auto fix = [&](double f, vector<double> &r) { r.assign(n, 0); for (int i = 0; i < n; i++) r[i] = (double)A[i]; for (int k = 0; k < 400; k++) { vector<double> w(n); double mx = 0, df = 0; for (int i = 0; i < n; i++) { double s = (double)A[i]; for (int j = 0; j < n; j++) s += Bf[i][j] * r[j]; w[i] = f * s + 64; mx = max(mx, w[i]); df = max(df, fabs(w[i] - r[i]) / w[i]); } r = w; if (mx > 54.2 * SHD) return false; if (df < 1e-4) return true; } return true; };
  vector<double> r; if (!fix(rh > .9 ? min(1.1, .5 + .5 / rh) : 1.1, r)) { q.why = "radii"; return false; } vector<u128> rad(n); for (int i = 0; i < n; i++) rad[i] = (u128)(1.1 * r[i]) + 2;
  for (int k = 0; k < 8; k++) { slope(rad); if (bad_) break; double w = 0; bool ok = true; for (int a = 0; a < n; a++) { Acc L; for (int b = 0; b < n; b++) L.add(B[a][b], rad[b]); L.add(A[a], (u128)1 << SH); u128 fl = L.fl(); if (!(fl < rad[a])) ok = false; w = max(w, (double)fl / (double)rad[a]); } q.worst = w; q.rad = rad; if (ok) { q.ok = true; break; } rh = perron(Bf); if (rh >= 1) break; if (!fix(rh > .9 ? min(1.1, .5 + .5 / rh) : 1.1, r)) break; for (int i = 0; i < n; i++) rad[i] = (u128)(1.1 * r[i]) + 2; }
  if (!q.ok) q.why = "no radii that pass"; return true; }
static string st(i128 v) { if (v == 0) return "0"; bool n = v < 0; u128 u = ab(v); string s; while (u) { s += char('0' + (int)(u % 10)); u /= 10; } if (n) s += '-'; reverse(s.begin(), s.end()); return s; }
static i128 rdi(const char *&p) { while (*p == ' ' || *p == ',') p++; bool n = false; if (*p == '-') { n = true; p++; } if (*p < '0' || *p > '9') { fprintf(stderr, "a number was expected at: %.40s\n", p); exit(4); } i128 v = 0; while (*p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0'); return n ? -v : v; }
static const char *key(const string &l, const char *k) { size_t p = l.find(string("\"") + k + "\":"); if (p == string::npos) return nullptr; const char *q = l.c_str() + p + strlen(k) + 3; while (*q == ' ') q++; return q; }
static vector<i128> arr(const char *p) { vector<i128> o; if (*p != '[') exit(4); p++; while (true) { while (*p == ' ' || *p == ',') p++; if (*p == ']') break; o.push_back(rdi(p)); } return o; }
static bool rdcert(const string &l, Cert &q) {     // FORM TAB {json}; X into q.X padded to full length, rad into q.rad
  size_t t = l.find('\t'); q = Cert(); q.form = l.substr(0, t); const char *p; if (!(p = key(l, "cfg"))) return false; auto c = arr(p); for (int i = 0; i < 4; i++) q.cfg[i] = (int)c[i]; if ((p = key(l, "W"))) q.W = (int)rdi(p); if ((p = key(l, "S"))) q.S = (int)rdi(p); if ((p = key(l, "SX"))) q.SXx = (int)rdi(p); if ((p = key(l, "SY"))) q.SYy = (int)rdi(p);
  auto a = arr(key(l, "pc")), b = arr(key(l, "h")); for (int i = 0; i < 3; i++) { q.pc[i] = a[i]; q.h[i] = b[i]; } auto r = arr(key(l, "rad")); for (auto v : r) q.rad.push_back((u128)v); int n = nm(q.cfg[2]); q.X.assign((size_t)2 * NU * n, 0); p = key(l, "X"); if (*p != '[') return false; p++;
  for (int i = 0; i < NU; i++) { while (*p == ' ' || *p == ',') p++; if (*p != '[') return false; p++; for (int k = 0; k < 2; k++) { while (*p == ' ' || *p == ',') p++; if (*p != '[') return false; p++; int j = 0; while (true) { while (*p == ' ' || *p == ',') p++; if (*p == ']') { p++; break; } i128 v = rdi(p); if (j >= n) { if (v) return false; } else q.X[(size_t)(2 * i + k) * n + j] = v; j++; } } while (*p == ' ') p++; if (*p != ']') return false; p++; }
  return q.rad.size() == 2 * NU; }
static string wrt(const Cert &q, const vector<pair<int, i128>> &dx, const vector<pair<int, i128>> &dr) { string s = q.form + "\t"; for (int i = 0; i < 3; i++) s += (i ? "," : "") + st(q.pc[i]); s += "\t"; for (int i = 0; i < 3; i++) s += (i ? "," : "") + st(q.h[i]); s += "\t"; for (int i = 0; i < 4; i++) s += (i ? "," : "") + to_string(q.cfg[i]); s += "\t" + to_string(q.W) + "," + to_string(q.S) + "," + to_string(q.SXx) + "," + to_string(q.SYy) + "\t" + to_string(q.rb); for (auto v : q.root) s += "," + st(v); s += "\t"; int l = 0; bool f = true; for (auto &x : dx) { s += (f ? "" : ",") + to_string(x.first - l) + ":" + st(x.second); l = x.first; f = false; } s += "\t"; f = true; for (auto &x : dr) { s += (f ? "" : ",") + to_string(x.first) + ":" + st(x.second); f = false; } return s; }
static void setroot(Cert &q, const vector<i128> &c0, int b0, int b) { q.rb = b; q.root.clear(); for (auto v : c0) q.root.push_back(b >= b0 ? v : (i128)llround(ldexp((double)v, b - b0))); if (b >= b0) q.rb = b0; }
// the form of a certificate whose text names only its class: the first field is a list A|B|C; the system whose Newton step at the stored root is the smallest is taken, and it has to be small
static bool pick(Cert &t, const vector<i128> &c0, int b0) { if (t.form.find('|') == string::npos) { rdprog(".", t.form); return true; } stringstream f(t.form); string g, best; double bd = 1e-6, sec = 1e9; setp(t.W, t.S, t.SXx, t.SYy); while (getline(f, g, '|')) { rdprog(".", g); array<double, 3> pc; for (int k = 0; k < 3; k++) pc[k] = (double)t.pc[k] / SHD; VU y; for (int i = 0; i < NU; i++) y[i] = {ldexp((double)c0[2 * i], -b0), ldexp((double)c0[2 * i + 1], -b0)}; VU z = y; if (!newt(pc, z)) continue; double d = 0, m = 1; for (int i = 0; i < NU; i++) d = max(d, size(z[i] - y[i])), m = max(m, size(y[i])); d /= m; if (d < bd) { sec = bd; bd = d; best = g; } else sec = min(sec, d); } if (best.empty()) return false; if (sec < 1e-6 && sec < 1e6 * bd + 1e-12) ambig++; t.form = best; rdprog(".", best); return true; }
static int find0(const string &l, string &best, string &say) { Cert t; if (!rdcert(l, t)) return 3; int n = nm(t.cfg[2]), b0 = t.S - t.SXx; vector<i128> c0; for (int i = 0; i < 2 * NU; i++) c0.push_back(t.X[(size_t)i * n]); if (!pick(t, c0, b0)) { say = "NO FORM"; return 2; } size_t bl = (size_t)-1; int kind = 2; say = "-";
  for (int b : {24, 34, 99}) { Cert q = t; q.X.clear(); q.rad.clear(); setroot(q, c0, b0, b); bool g = build(q); if (!g && q.X.empty()) { say = q.why; continue; } if (q.X.size() != t.X.size()) q.X.assign(t.X.size(), 0); if (q.rad.empty()) q.rad.assign(2 * NU, 0); vector<pair<int, i128>> dx; vector<pair<int, i128>> dr; for (size_t i = 0; i < t.X.size(); i++) if (q.X[i] != t.X[i]) dx.push_back({(int)i, t.X[i] - q.X[i]}); for (int i = 0; i < 2 * NU; i++) if (q.rad[i] != t.rad[i]) dr.push_back({i, (i128)t.rad[i] - (i128)q.rad[i]}); string s = wrt(q, dx, dr); if (s.size() < bl) { bl = s.size(); best = s; kind = dx.empty() && dr.empty() ? 0 : 1; } i128 md = 0; for (auto &x : dx) md = max(md, x.second < 0 ? -x.second : x.second); if (md < ((i128)1 << (24 + t.S - 64))) break; }          // a small distance is rounding noise of the start; a large one is another root: more digits of the start value
  return kind; }
// a text that names only the class of its form: when the first choice needs many corrections, the other forms of the class are tried, the shortest line counts
static int find1(const string &l, FILE *lg, long no) { string best, say; int k = find0(l, best, say); size_t t = l.find('\t'), bar = l.find('|'); if (bar != string::npos && bar < t && k != 3 && (k == 2 || best.size() > 6000)) { stringstream f(l.substr(0, t)); string g; while (getline(f, g, '|')) { string b, w; int q = find0(g + l.substr(t), b, w); if (q < 2 && (k == 2 || b.size() < best.size())) { best = b; k = q; } } }
  if (k == 3) { fprintf(lg, "%ld NOT READ\n", no); puts("NOT READ"); return 3; } if (k == 2) { fprintf(lg, "%ld NO START %s\n", no, say.c_str()); puts("NO START"); return 2; } puts(best.c_str()); return k; }
static bool rdline(const string &l, Cert &q, string &dx, string &dr) { vector<string> f; size_t a = 0; while (true) { size_t b = l.find('\t', a); f.push_back(l.substr(a, b == string::npos ? string::npos : b - a)); if (b == string::npos) break; a = b + 1; } if (f.size() < 8) return false; q = Cert(); q.form = f[0]; const char *p = f[1].c_str(); for (int i = 0; i < 3; i++) q.pc[i] = rdi(p); p = f[2].c_str(); for (int i = 0; i < 3; i++) q.h[i] = rdi(p); p = f[3].c_str(); for (int i = 0; i < 4; i++) q.cfg[i] = (int)rdi(p); p = f[4].c_str(); q.W = (int)rdi(p); q.S = (int)rdi(p); q.SXx = (int)rdi(p); q.SYy = (int)rdi(p); p = f[5].c_str(); q.rb = (int)rdi(p); for (int i = 0; i < 2 * NU; i++) q.root.push_back(rdi(p)); dx = f[6]; dr = f[7]; return true; }
static bool make1(const string &l, string &o) { Cert q; string dx, dr; if (!rdline(l, q, dx, dr)) return false; rdprog(".", q.form); if (!build(q) && q.X.empty()) return false; int n = nm(q.cfg[2]); if (q.X.empty()) q.X.assign((size_t)2 * NU * n, 0); if (q.rad.empty()) q.rad.assign(2 * NU, 0); const char *p = dx.c_str(); int k = 0; while (*p) { k += (int)rdi(p); p++; q.X[k] += rdi(p); if (*p == ',') p++; } p = dr.c_str(); while (*p) { int i = (int)rdi(p); p++; q.rad[i] = (u128)((i128)q.rad[i] + rdi(p)); if (*p == ',') p++; }
  o = "{\"t\": \"cert\", \"form\": \"" + q.form + "\", \"cfg\": ["; for (int i = 0; i < 4; i++) o += (i ? ", " : "") + to_string(q.cfg[i]); o += "], \"W\": " + to_string(q.W) + ", \"S\": " + to_string(q.S) + ", \"SX\": " + to_string(q.SXx) + ", \"SY\": " + to_string(q.SYy) + ", \"pc\": ["; for (int i = 0; i < 3; i++) o += (i ? ", " : "") + st(q.pc[i]); o += "], \"h\": ["; for (int i = 0; i < 3; i++) o += (i ? ", " : "") + st(q.h[i]); o += "], \"rad\": ["; for (int i = 0; i < 2 * NU; i++) o += (i ? ", " : "") + st((i128)q.rad[i]); o += "], \"X\": ["; for (int i = 0; i < NU; i++) { o += i ? ", [" : "["; for (int c = 0; c < 2; c++) { o += c ? ", [" : "["; for (int j = 0; j < n; j++) o += (j ? ", " : "") + st(q.X[(size_t)(2 * i + c) * n + j]); o += "]"; } o += "]"; } o += "]"; if (WY) { o += ", \"Y\": ["; for (size_t i = 0; i < q.Y.size(); i += 2) { o += i ? ", [[" : "[["; for (size_t j = 0; j < q.Y[i].size(); j++) o += (j ? ", " : "") + to_string(q.Y[i][j]); o += "], ["; for (size_t j = 0; j < q.Y[i + 1].size(); j++) o += (j ? ", " : "") + to_string(q.Y[i + 1][j]); o += "]]"; } o += "]"; } o += "}"; return true; }
int main(int argc, char **argv) { if (argc < 3 || chdir(argv[2])) { fprintf(stderr, "certmaker make|makeY|find PROGDIR\n"); return 2; } AR = (char *)mmap(nullptr, AC, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (AR == MAP_FAILED) return 9; init(); string m = argv[1], l; if (m == "makeY") { WY = true; m = "make"; } long no = 0, k[4] = {0, 0, 0, 0}, bad = 0; size_t by = 0;
  while (getline(cin, l)) { if (l.empty()) continue; no++; if (m == "find") k[find1(l, stderr, no)]++; else if (m == "make") { string o; if (!make1(l, o)) { fprintf(stderr, "line %ld cannot be made\n", no); bad++; continue; } puts(o.c_str()); } by += l.size(); }
  if (m == "find") fprintf(stderr, "certificates %ld exact %ld with corrections %ld no start %ld not read %ld two forms fit %ld\n", no, k[0], k[1], k[2], k[3], ambig); else fprintf(stderr, "made %ld refused %ld\n", no - bad, bad); return bad ? 1 : 0; }

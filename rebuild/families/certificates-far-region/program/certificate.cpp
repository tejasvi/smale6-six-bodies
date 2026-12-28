// certificate.cpp: one box of three real parameters, one solution (compiled with -DNUNK=6), two solutions together (-DNUNK=11), three (-DNUNK=16) or five (-DNUNK=26) of a polynomial system -> the numbers of one certificate.
// Every number is an integer with 64 binary places; all products and rounding follow the arithmetic of the Lean check step by step (128-bit integers, polynomials in the three parameters up to degree 12),
// so that the test made here is the test that Lean makes.
// usage: certificate SYSTEM.txt COORDINATES.txt < lines
//   line:  NAME gR,gM,cd,yd  lo0 hi0 lo1 hi1 lo2 hi2 (integers, 80 binary places)  re im .. (start value of every unknown at the middle of the box, a few digits)  [i:k:d ..]
//          the last field: last digits; coefficient k of polynomial i is changed by d in its last place (i = 2 j real part, 2 j + 1 imaginary part of unknown j of the solution; from 2 n on the entries of the inverse, row by row)
//   output: one JSON line a certificate: centre and half widths, radii, solution X and inverse Y as polynomials, hulls of the coordinates HC and of the first unknown A2; or "ok": false
// SYSTEM, COORDINATES: straight-line programs (v variable, c constant, a sum, s difference, m product, k multiple); the last line names the results.
#include <bits/stdc++.h>
using namespace std;
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
// complex numbers with fixed formulas (no library type: its rounding changes with the compiler's options), so that every compiler gives the same last digits; compile with -ffp-contract=off
struct cd { double x, y; cd(double a = 0, double b = 0) : x(a), y(b) {} double real() const { return x; } double imag() const { return y; } };
static inline cd operator+(const cd &a, const cd &b) { return cd(a.x + b.x, a.y + b.y); } static inline cd operator-(const cd &a, const cd &b) { return cd(a.x - b.x, a.y - b.y); } static inline cd operator-(const cd &a) { return cd(-a.x, -a.y); }
static inline cd operator*(const cd &a, const cd &b) { double p = a.x * b.x, q = a.y * b.y, r = a.x * b.y, s = a.y * b.x; return cd(p - q, r + s); } static inline cd inverse(const cd &a) { double n = a.x * a.x + a.y * a.y; return cd(a.x / n, -a.y / n); }
static inline cd &operator+=(cd &a, const cd &b) { a = a + b; return a; } static inline cd &operator-=(cd &a, const cd &b) { a = a - b; return a; } static inline cd &operator*=(cd &a, const cd &b) { a = a * b; return a; } static inline cd operator*(const cd &a, double t) { return cd(a.x * t, a.y * t); }
static inline bool iszero(const cd &a) { return a.x == 0 && a.y == 0; } static inline double abs(const cd &a) { double p = a.x * a.x, q = a.y * a.y; return sqrt(p + q); }
static const int NU = NUNK, NP = 3, MD = 12, NMX = 455, SX = 20, SY = 30, NCO = NUNK == 6 ? 6 : NUNK == 11 ? 13 : 6 * ((NUNK - 1) / 5) - 1, NHC = NUNK == 6 ? 6 : 6 * ((NUNK - 1) / 5) - 1;
static int NM_[MD + 2], mon[NMX][3], dgm[NMX]; static uint16_t tab_[NMX][NMX]; static bool bad_;
static char *AR; static size_t AP = 0; static const size_t AC = (size_t)3 << 30;
template <class T> static T *al(size_t n) { AP = (AP + 15) & ~(size_t)15; T *p = (T *)(AR + AP); AP += n * sizeof(T); if (AP > AC) { fprintf(stderr, "ARENA FULL\n"); exit(9); } return p; }
static void init() {
  int k = 0;
  for (int d = 0; d <= MD; d++) { for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { mon[k][0] = d - i; mon[k][1] = i - j; mon[k][2] = j; dgm[k] = d; k++; } NM_[d] = k; } NM_[MD + 1] = k;
  static int ix[MD + 1][MD + 1][MD + 1]; for (int i = 0; i < k; i++) ix[mon[i][0]][mon[i][1]][mon[i][2]] = i;
  for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) tab_[i][j] = dgm[i] + dgm[j] <= MD ? ix[mon[i][0] + mon[j][0]][mon[i][1] + mon[j][1]][mon[i][2] + mon[j][2]] : 0;
}
static inline int nm(int d) { return NM_[d]; }
struct PM { i128 *c; int d; u128 e; double bd; u128 *dg; };
struct CT { PM r, i; };
static inline u128 ab(i128 x) { return x < 0 ? -(u128)x : (u128)x; }
static void gd(double b) { if (!(b < 7.3e47)) bad_ = true; }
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
static CT ccst(i64 kr, i64 ki) { return {pconst((i128)kr << 64), pconst((i128)ki << 64)}; }

static u128 lo_[NMX]; static i128 mi_[NMX], hi_[NMX];
static void conv(int D, const i128 *a, int da, const i128 *b, int db, i128 *o, int dr) {
  int n = nm(dr); for (int i = 0; i < n; i++) lo_[i] = 0, mi_[i] = hi_[i] = 0;
  static u64 b0[NMX]; static i64 b1[NMX]; int nb = nm(db); for (int i = 0; i < nb; i++) { b0[i] = (u64)b[i]; b1[i] = (i64)(b[i] >> 64); }
  for (int u = 0, na = nm(da); u < na; u++) { if (a[u] == 0) continue; int du = dgm[u]; if (du > D) break; u64 a0 = (u64)a[u]; i64 a1 = (i64)(a[u] >> 64); int vm = nm(min(db, D - du)); const uint16_t *tb = tab_[u];
    for (int v = 0; v < vm; v++) { int t = tb[v]; u128 p = (u128)a0 * b0[v]; u128 l = lo_[t] + p; hi_[t] += (i128)a1 * b1[v] + (l < p); lo_[t] = l; mi_[t] += (i128)a1 * (i128)b0[v] + (i128)a0 * (i128)b1[v]; } }
  for (int i = 0; i < n; i++) o[i] = (hi_[i] << 64) + mi_[i] + (i128)(lo_[i] >> 64); }
struct Acc { u128 lo = 0, mi = 0, hi = 0; void add(u128 a, u128 b) { if (!a || !b) return; u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64); u128 p = (u128)a0 * b0; lo += p; hi += (lo < p); u128 q = (u128)a1 * b0, r = (u128)a0 * b1; mi += q; mi += r; hi += (u128)a1 * b1; }
  u128 fl() { return (hi << 64) + mi + (lo >> 64); } u128 ceil() { return fl() + ((u64)lo ? 1 : 0); } };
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
static PM pcast(int Dd, PM &x) { PM p = x; if (x.d <= Dd) return p; u128 *g = norms(x), s = 0; for (int d = Dd + 1; d <= x.d; d++) s += g[d]; p.d = Dd; p.e = x.e + s; p.dg = nullptr; return p; }
static CT ccast(int Dd, CT &x) { return {pcast(Dd, x.r), pcast(Dd, x.i)}; }
static CT csan(CT x) { x.r = mk(x.r.c, x.r.d, 0); x.i = mk(x.i.c, x.i.d, 0); return x; }
static CT cerr_(CT x, u128 er, u128 ei) { x.r.e += er; x.i.e += ei; return x; }
static u128 mag1(PM &x) { return n1(x) + x.e; }
// ---------------- program ----------------
struct Ins { char t; int a, b, c; }; static vector<Ins> PR; static int OU[NU];
static void rdprog(const char *f) { FILE *h = fopen(f, "r"); if (!h) { fprintf(stderr, "no program\n"); exit(2); } int n; if (fscanf(h, "%d", &n) != 1) exit(2); for (int i = 0; i < n; i++) { Ins x; x.a = x.b = x.c = 0; if (fscanf(h, " %c %d %d %d", &x.t, &x.a, &x.b, &x.c) != 4) exit(2); PR.push_back(x); } for (int i = 0; i < NU; i++) if (fscanf(h, "%d", OU + i) != 1) exit(2); fclose(h); }
static void values(int D, vector<CT> &env, bool ser, vector<CT> &V) { V.clear(); V.reserve(PR.size()); for (auto &x : PR) { switch (x.t) { case 'v': V.push_back(env[x.a]); break; case 'c': V.push_back(ccst(x.a, x.b)); break; case 'a': V.push_back(cadd(V[x.a], V[x.b])); break; case 's': V.push_back(csub(V[x.a], V[x.b])); break;
      case 'm': V.push_back(cmul(D, V[x.a], V[x.b], ser)); break; case 'n': V.push_back(cneg(V[x.a])); break; case 'k': V.push_back(ckmul(V[x.a], x.b, x.c)); break; default: exit(3); } } }
struct SL { CT v; array<CT, NU> s; array<char, NU> h; };
static vector<Ins> PC; static int OC[NCO];
static void rdco(const char *f) { FILE *h = fopen(f, "r"); int n; if (!h || fscanf(h, "%d", &n) != 1) { fprintf(stderr, "no coordinate program\n"); exit(2); } for (int i = 0; i < n; i++) { Ins x; x.a = x.b = x.c = 0; if (fscanf(h, " %c %d %d %d", &x.t, &x.a, &x.b, &x.c) != 4) exit(2); PC.push_back(x); } for (int i = 0; i < NCO; i++) if (fscanf(h, "%d", OC + i) != 1) exit(2); fclose(h); }
static void slopes(int D, vector<CT> &env, bool ser, vector<SL> &V) { V.clear(); V.resize(PR.size()); for (size_t q = 0; q < PR.size(); q++) { auto &x = PR[q]; SL &r = V[q]; r.h.fill(0);
    if (x.t == 'v') { r.v = env[x.a]; if (x.a >= NP) { r.h[x.a - NP] = 1; r.s[x.a - NP] = ccst(1, 0); } }
    else if (x.t == 'c') r.v = ccst(x.a, x.b);
    else if (x.t == 'a' || x.t == 's') { SL &a = V[x.a], &b = V[x.b]; bool ad = x.t == 'a'; r.v = ad ? cadd(a.v, b.v) : csub(a.v, b.v); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) r.s[j] = ad ? cadd(a.s[j], b.s[j]) : csub(a.s[j], b.s[j]); else if (a.h[j]) r.s[j] = a.s[j]; else if (b.h[j]) r.s[j] = ad ? b.s[j] : cneg(b.s[j]); r.h[j] = a.h[j] | b.h[j]; } }
    else if (x.t == 'm') { SL &a = V[x.a], &b = V[x.b]; r.v = cmul(D, a.v, b.v, ser); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) { CT p = cmul(D, a.v, b.s[j], ser), w = cmul(D, a.s[j], b.v, ser); r.s[j] = cadd(p, w); } else if (b.h[j]) r.s[j] = cmul(D, a.v, b.s[j], ser); else if (a.h[j]) r.s[j] = cmul(D, a.s[j], b.v, ser); r.h[j] = a.h[j] | b.h[j]; } }
    else if (x.t == 'n') { SL &a = V[x.a]; r.v = cneg(a.v); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = cneg(a.s[j]); }
    else { SL &a = V[x.a]; r.v = ckmul(a.v, x.b, x.c); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = ckmul(a.s[j], x.b, x.c); } } }
// ---------------- double precision ----------------
typedef array<cd, NU> VU; typedef array<VU, NU> MU;
static void feval(const cd *env, VU &F, MU &J) { static vector<cd> V; static vector<VU> G; V.resize(PR.size()); G.resize(PR.size()); for (size_t q = 0; q < PR.size(); q++) { auto &x = PR[q]; VU &g = G[q]; switch (x.t) {
      case 'v': V[q] = env[x.a]; for (int j = 0; j < NU; j++) g[j] = cd(x.a - NP == j ? 1. : 0.); break; case 'c': V[q] = cd(x.a, x.b); g.fill(cd()); break;
      case 'a': V[q] = V[x.a] + V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] + G[x.b][j]; break; case 's': V[q] = V[x.a] - V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] - G[x.b][j]; break;
      case 'm': V[q] = V[x.a] * V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] * V[x.b] + V[x.a] * G[x.b][j]; break; case 'n': V[q] = -V[x.a]; for (int j = 0; j < NU; j++) g[j] = -G[x.a][j]; break;
      default: { cd k(x.b, x.c); V[q] = V[x.a] * k; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] * k; } } }
  for (int i = 0; i < NU; i++) { F[i] = V[OU[i]]; J[i] = G[OU[i]]; } }
static bool inv(MU A, MU &B) { for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) B[i][j] = cd(i == j ? 1. : 0.); for (int c = 0; c < NU; c++) { int p = c; for (int i = c; i < NU; i++) if (abs(A[i][c]) > abs(A[p][c])) p = i; if (abs(A[p][c]) < 1e-300) return false; swap(A[c], A[p]); swap(B[c], B[p]); cd q = inverse(A[c][c]); for (int j = 0; j < NU; j++) A[c][j] *= q, B[c][j] *= q; for (int i = 0; i < NU; i++) if (i != c) { cd f = A[i][c]; if (iszero(f)) continue; for (int j = 0; j < NU; j++) A[i][j] -= f * A[c][j], B[i][j] -= f * B[c][j]; } } return true; }
static bool newt(const array<double, 3> &p, VU &y, int it = 30) { cd env[NP + NU]; double m = 1; for (int k = 0; k < it; k++) { for (int i = 0; i < 3; i++) env[i] = p[i]; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; VU F; MU J, Q; feval(env, F, J); if (!inv(J, Q)) return false; double dm = 0, ym = 0; for (int i = 0; i < NU; i++) { cd d; for (int j = 0; j < NU; j++) d += Q[i][j] * F[j]; y[i] -= d; dm = max(dm, abs(d)); ym = max(ym, abs(y[i])); } m = dm / (1 + ym); if (!(m < 1e3)) return false; if (m < 1e-14) return true; } return m < 1e-10; }

static bool newtq(const array<double, 3> &p, VU &y, double &q) { cd env[NP + NU]; double m = 1, m1 = 0, m2 = 0; for (int k = 0; k < 12; k++) { for (int i = 0; i < 3; i++) env[i] = p[i]; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; VU F; MU J, Q; feval(env, F, J); if (!inv(J, Q)) return false; double dm = 0; for (int i = 0; i < NU; i++) { cd d; for (int j = 0; j < NU; j++) d += Q[i][j] * F[j]; dm = max(dm, abs(d) / (.02 + abs(y[i]))); y[i] -= d; } m = dm; if (k == 0) m1 = m; if (k == 1) m2 = m; if (!(m < 1e3)) return false; if (m < 1e-13) break; } q = m1 < 1e-9 ? 0 : m2 / m1; return m < 1e-9; }
static bool track(array<double, 3> p0, array<double, 3> p1, VU &y) { double s = 0, ds = .25, sp = -1; VU yp = y; while (s < 1) { double s2 = min(1., s + ds); VU g = y; if (sp >= 0) for (int i = 0; i < NU; i++) g[i] += (y[i] - yp[i]) * ((s2 - s) / (s - sp)); array<double, 3> p; for (int i = 0; i < 3; i++) p[i] = p0[i] + (p1[i] - p0[i]) * s2; VU w = g; double q = 1; bool ok = newtq(p, w, q); double d = 0; for (int i = 0; i < NU; i++) d = max(d, abs(w[i] - g[i]) / (.02 + abs(g[i]))); bool e1 = abs(w[1] - g[1]) < .12 * abs(w[1]) && abs(w[1] - y[1]) < .5 * abs(w[1]); if (ok && q < .15 && d < .05 && e1) { yp = y; sp = s; y = w; s = s2; ds *= 1.6; } else { ds *= .5; if (ds < 1e-8) return false; } } return true; }
// ---------------- certificate ----------------
struct Box { i128 lo[3], hi[3]; VU y; };
struct Res { vector<vector<i128>> HC; vector<i128> A2; bool ok = false, lost = false; double rho = 1e9, resid = 1e9, worst = 1e9; i128 pc[3], h[3]; vector<u128> rad; vector<array<vector<i128>, 2>> X; vector<array<vector<i128>, 2>> Y; VU y; };
static int gR, gM, cD, yD; struct Last { int i, k, d; }; static vector<Last> LAST;
static vector<CT> parEnv(const i128 *pc, const i128 *h) { vector<CT> e; for (int t = 0; t < 3; t++) { CT c; c.r = plin(pc[t], h[t], t); c.i = zero(); e.push_back(c); } return e; }
static CT rnd(CT &x, int D, int s) { CT o; const PM *q[2] = {&x.r, &x.i}; PM *w[2] = {&o.r, &o.i}; for (int k = 0; k < 2; k++) { int d = min(D, q[k]->d), n = nm(d); i128 *c = al<i128>(n); for (int i = 0; i < n; i++) c[i] = s ? ((q[k]->c[i] + ((i128)1 << (s - 1))) >> s) << s : q[k]->c[i]; *w[k] = mk(c, d, 0); } return o; }
static double perron(const vector<vector<double>> &B, vector<double> *vv = nullptr) { int n = 2 * NU; vector<double> v(n, 1.), w(n); double l = 0; for (int k = 0; k < 60; k++) { l = 0; for (int i = 0; i < n; i++) { double s = 1e-12; for (int j = 0; j < n; j++) s = NUNK == 6 ? fma(B[i][j], v[j], s) : s + B[i][j] * v[j]; w[i] = s; l = max(l, s); } for (int i = 0; i < n; i++) v[i] = w[i] / l; } if (vv) *vv = v; return l; }
static Res attempt(const Box &bx, const VU &ystart, array<double, 3> pstart, bool quick) {
  Res R; size_t A0 = AP; bad_ = false; const double S64 = 18446744073709551616.;
  for (int t = 0; t < 3; t++) { i128 c = (bx.lo[t] + bx.hi[t]) >> 17; R.pc[t] = c; i128 w = max(bx.hi[t] - (c << 16), (c << 16) - bx.lo[t]); R.h[t] = (w + 65535) >> 16; }
  array<double, 3> pc; for (int t = 0; t < 3; t++) pc[t] = (double)R.pc[t] / S64; VU y = ystart; if (!track(pstart, pc, y)) { R.lost = true; AP = A0; return R; } R.y = y;
  cd env[NP + NU]; for (int i = 0; i < 3; i++) env[i] = pc[i]; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; VU F; MU J, Q; feval(env, F, J); if (!inv(J, Q)) { R.lost = true; AP = A0; return R; }
  auto fx = [&](cd z) { CT c; c.r = pconst((i128)llround(z.real() * 4294967296. * 65536.) << 16); c.i = pconst((i128)llround(z.imag() * 4294967296. * 65536.) << 16); return c; };
  vector<CT> X(NU); vector<vector<CT>> Y0(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) { X[i] = fx(y[i]); for (int j = 0; j < NU; j++) Y0[i][j] = fx(Q[i][j]); }
  size_t A1; vector<CT> V;
  for (int k = 0; k <= cD + 1; k++) { int D = min(k + 1, cD); if (k == 0) D = 0; else D = min(k, cD); vector<CT> e = parEnv(R.pc, R.h); if (D == 0) for (auto &c : e) c.r.d = 0; for (auto &x : X) e.push_back(x); values(D, e, true, V); vector<CT> N(NU); for (int a = 0; a < NU; a++) { CT ac = czero(); for (int j = 0; j < NU; j++) { CT p = cmul(D, Y0[a][j], V[OU[j]], true); ac = cadd(ac, p); } N[a] = csub(X[a], ac); } X = N; }
  vector<SL> SV; { vector<CT> e = parEnv(R.pc, R.h); for (auto &x : X) { CT c = ccast(yD, x); c.r.e = c.i.e = 0; c.r.dg = c.i.dg = nullptr; e.push_back(c); } slopes(yD, e, true, SV); }
  vector<vector<CT>> Y = Y0; { int m = 0; vector<int> sch = {0, 0}; while (m < yD) { m = min(2 * m + 1, yD); sch.push_back(m); } for (int D : sch) { vector<vector<CT>> Z(NU, vector<CT>(NU)), W = Z; for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT ac = czero(); for (int l = 0; l < NU; l++) { SL &s = SV[OU[i]]; if (!s.h[l]) continue; CT js = ccast(D, s.s[l]); js.r.e = js.i.e = 0; js.r.dg = js.i.dg = nullptr; CT p = cmul(D, js, Y[l][j], true); ac = cadd(ac, p); } Z[i][j] = csub(ccst(i == j ? 2 : 0, 0), ac); } for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT ac = czero(); for (int l = 0; l < NU; l++) { CT p = cmul(D, Y[i][l], Z[l][j], true); ac = cadd(ac, p); } W[i][j] = ac; } Y = W; } }
  vector<CT> XR(NU); vector<vector<CT>> YR(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) { XR[i] = rnd(X[i], cD, SX); for (auto &q : LAST) if (q.i / 2 == i && q.i < 2 * NU) { PM &w = q.i % 2 ? XR[i].i : XR[i].r; int n = nm(cD); i128 *c = al<i128>(n); for (int k = 0; k < n; k++) c[k] = k < nm(w.d) ? w.c[k] : 0; c[q.k] += (i128)q.d << SX; w = mk(c, cD, 0); } for (int j = 0; j < NU; j++) YR[i][j] = rnd(Y[i][j], yD, SY); }
  for (auto &q : LAST) if (q.i >= 2 * NU) { int t = q.i / 2 - NU; CT &z = YR[t / NU][t % NU]; PM &w = q.i % 2 ? z.i : z.r; int n = nm(yD); i128 *c = al<i128>(n); for (int k = 0; k < n; k++) c[k] = k < nm(w.d) ? w.c[k] : 0; c[q.k] += (i128)q.d << SY; w = mk(c, yD, 0); }

  vector<CT> eR = parEnv(R.pc, R.h); for (auto &x : XR) eR.push_back(x); values(gR, eR, false, V); vector<u128> A(2 * NU); double am = 0; for (int a = 0; a < NU; a++) { CT ac = czero(); for (int j = 0; j < NU; j++) { CT p = cmul(gR, YR[a][j], V[OU[j]], false); ac = cadd(ac, p); } A[a] = mag1(ac.r); A[a + NU] = mag1(ac.i); am = max(am, max((double)A[a], (double)A[a + NU])); } R.resid = am / S64;
  vector<vector<CT>> YM(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) YM[i][j] = ccast(gM, YR[i][j]);
  const int n = 2 * NU; vector<vector<u128>> B(n, vector<u128>(n)); vector<vector<double>> Bf(n, vector<double>(n)); A1 = AP;
  auto slope = [&](const vector<u128> &rad) { AP = A1; vector<CT> e = parEnv(R.pc, R.h); for (int j = 0; j < NU; j++) e.push_back(cerr_(ccast(gM, XR[j]), rad[j], rad[j + NU])); slopes(gM, e, false, SV);
    for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) { CT ac = ccst(a == b ? 1 : 0, 0); for (int j = 0; j < NU; j++) { SL &s = SV[OU[j]]; if (!s.h[b]) continue; CT p = cmul(gM, YM[a][j], s.s[b], false); ac = csub(ac, p); } u128 r = mag1(ac.r), i = mag1(ac.i); B[a][b] = B[a + NU][b + NU] = r; B[a][b + NU] = B[a + NU][b] = i; } for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) Bf[a][b] = (double)B[a][b] / S64; };
  slope(vector<u128>(n, (u128)1 << 24)); R.rho = perron(Bf); if (bad_ || R.rho >= 1 || quick) { AP = A0; return R; }
  auto fix = [&](double f, vector<double> &r) { r.assign(n, 0); for (int i = 0; i < n; i++) r[i] = (double)A[i]; for (int k = 0; k < 400; k++) { vector<double> q(n); double mx = 0, df = 0; for (int i = 0; i < n; i++) { double s = (double)A[i]; for (int j = 0; j < n; j++) s = NUNK == 6 ? fma(Bf[i][j], r[j], s) : s + Bf[i][j] * r[j]; q[i] = fma(f, s, 64.); mx = max(mx, q[i]); df = max(df, fabs(q[i] - r[i]) / q[i]); } r = q; if (mx > 1e21) return false; if (df < 1e-4) return true; } return true; };
  vector<double> r; double rh = R.rho; if (!fix(rh > .9 ? min(1.1, .5 + .5 / rh) : 1.1, r)) { AP = A0; return R; } vector<u128> rad(n); for (int i = 0; i < n; i++) rad[i] = (u128)(1.1 * r[i]) + 2;
  for (int k = 0; k < 8; k++) { slope(rad); if (bad_) break; double w = 0; bool ok = true; for (int a = 0; a < n; a++) { Acc L; for (int b = 0; b < n; b++) L.add(B[a][b], rad[b]); L.add(A[a], (u128)1 << 64); u128 fl = L.fl(); if (!(fl < rad[a])) ok = false; w = max(w, (double)fl / (double)rad[a]); } R.worst = w; if (ok) { R.ok = true; R.rad = rad; break; } rh = perron(Bf); if (rh >= 1) break; if (!fix(rh > .9 ? min(1.1, .5 + .5 / rh) : 1.1, r)) break; for (int i = 0; i < n; i++) rad[i] = (u128)(1.1 * r[i]) + 2; }
  if (R.ok) { AP = A1; vector<CT> e = parEnv(R.pc, R.h); for (int j = 0; j < NU; j++) e.push_back(cerr_(ccast(gM, XR[j]), R.rad[j], R.rad[j + NU])); vector<CT> W; swap(PR, PC); values(gM, e, false, W); swap(PR, PC);
    auto hull = [&](CT &c) { return vector<i128>{c.r.c[0], c.i.c[0], (i128)64, (i128)(n1(c.r) - ab(c.r.c[0]) + c.r.e), (i128)(n1(c.i) - ab(c.i.c[0]) + c.i.e)}; };
    for (int o = 0; o < NHC; o++) { vector<i128> h = hull(W[OC[o]]); h.insert(h.begin(), OC[o]); R.HC.push_back(h); } R.A2 = hull(e[3]); if (bad_) R.ok = false; }
  if (R.ok) { auto ex = [&](CT &c, int s) { array<vector<i128>, 2> o; PM *p[2] = {&c.r, &c.i}; for (int k = 0; k < 2; k++) for (int i = 0; i < nm(p[k]->d); i++) o[k].push_back(p[k]->c[i] >> s); return o; }; for (int i = 0; i < NU; i++) R.X.push_back(ex(XR[i], SX)); for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) R.Y.push_back(ex(YR[i][j], SY)); }
  AP = A0; return R; }
static string st(i128 v) { if (v == 0) return "0"; bool n = v < 0; u128 u = ab(v); string s; while (u) { s += char('0' + (int)(u % 10)); u /= 10; } if (n) s += '-'; reverse(s.begin(), s.end()); return s; }
static i128 rd(const string &s) { i128 v = 0; bool n = false; for (char c : s) if (c == '-') n = true; else v = v * 10 + (c - '0'); return n ? -v : v; }
static string arr(const vector<i128> &v) { string s = "["; for (size_t i = 0; i < v.size(); i++) s += (i ? "," : "") + st(v[i]); return s + "]"; }
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: certificate SYSTEM.txt COORDINATES.txt < lines\n"); return 2; } AR = (char *)malloc(AC); init(); rdprog(argv[1]); rdco(argv[2]); string line;
  while (getline(cin, line)) { istringstream ss(line); string name, cfg, w; if (!(ss >> name >> cfg)) continue; if (sscanf(cfg.c_str(), "%d,%d,%d,%d", &gR, &gM, &cD, &yD) != 4) return 2; Box B; for (int t = 0; t < 3; t++) { string a, b; ss >> a >> b; B.lo[t] = rd(a); B.hi[t] = rd(b); }
    VU y; for (auto &z : y) { double a, b; if (!(ss >> a >> b)) return 2; z = cd(a, b); } LAST.clear(); while (ss >> w) { Last q; if (sscanf(w.c_str(), "%d:%d:%d", &q.i, &q.k, &q.d) != 3) return 2; LAST.push_back(q); }
    array<double, 3> p; for (int t = 0; t < 3; t++) p[t] = (double)((B.lo[t] + B.hi[t]) >> 17) / 18446744073709551616.; Res r; bool ok = newt(p, y); if (ok) { r = attempt(B, y, p, false); ok = r.ok; }
    if (!ok) { printf("{\"name\":\"%s\",\"ok\":false}\n", name.c_str()); continue; }
    printf("{\"name\":\"%s\",\"ok\":true,\"pc\":%s,\"h\":%s,\"rad\":%s,\"X\":[", name.c_str(), arr({r.pc[0], r.pc[1], r.pc[2]}).c_str(), arr({r.h[0], r.h[1], r.h[2]}).c_str(), arr(vector<i128>(r.rad.begin(), r.rad.end())).c_str());
    for (int i = 0; i < NU; i++) printf("%s[%s,%s]", i ? "," : "", arr(r.X[i][0]).c_str(), arr(r.X[i][1]).c_str()); printf("],\"Y\":["); for (int i = 0; i < NU * NU; i++) printf("%s[%s,%s]", i ? "," : "", arr(r.Y[i][0]).c_str(), arr(r.Y[i][1]).c_str());
    printf("],\"HC\":["); for (int i = 0; i < NHC; i++) printf("%s%s", i ? "," : "", arr(r.HC[i]).c_str()); printf("],\"A2\":%s}\n", arr(r.A2).c_str()); fflush(stdout); }
  return 0; }

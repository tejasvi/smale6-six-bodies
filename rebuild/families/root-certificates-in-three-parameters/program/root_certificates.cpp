// root_certificates.cpp: Lean modules FLW494.KS / K / KX / KT (certificates that a polynomial system in three parameters has a root, a pair of roots
// or three roots near a given Taylor polynomial over a whole box) out of a short table.
//
//   root_certificates write PROGDIR TABLE OUT [MODULE]     the Lean texts of all lines of TABLE (or of one MODULE) below the folder OUT
//   root_certificates sums  PROGDIR TABLE                  module, SHA-256 and length of its text for every line (TABLE = - : standard input); nothing is written
//   root_certificates read  PROGDIR LIST TABLE LEFT        the other way: LIST = module TAB file with its Lean text; writes the table lines; a line is
//                                                          kept only when the text made out of it is equal to the given text byte for byte, else LEFT names it
//
// WHAT A TABLE LINE HOLDS.  A certificate is: a box (centre pc, half widths h, integers at 2^-64), a Taylor polynomial X of the unknowns, an approximate
// inverse Y of the Jacobian as polynomials, radii.  All of it is a function of the box and of ONE approximate root at its centre: Newton's method in
// double precision, then in integer Taylor arithmetic (all products floor(c / 2^64) at every kept monomial), rounded to 2^-44 (X) and 2^-34 (Y); the radii
// from the row sums of the check itself.  The numbers of our modules were found by a search that came to each box from its neighbour; the last bit of
// its Newton iteration is not known any more, so some coefficients differ by a few rounding units: these differences stand in the line.
//
// The integer arithmetic is the one of the check in the Lean library (word MixTM4), so the hulls printed here are those that the kernel computes.
// Compile:  g++ -O3 -march=x86-64-v3 -ffp-contract=off -std=c++17 -o root_certificates root_certificates.cpp      (no library)
#include <bits/stdc++.h>
#include <sys/stat.h>
using namespace std;
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
static const double S64 = 18446744073709551616.;
[[noreturn]] static void die(const string &s) { fprintf(stderr, "root_certificates: %s\n", s.c_str()); exit(2); }

// ------------------------------------------------------------------ integers and text
static inline u128 ab(i128 x) { return x < 0 ? -(u128)x : (u128)x; }
static string st(u128 u) { if (!u) return "0"; char b[48]; int n = 0; while (u) { b[n++] = char('0' + (int)(u % 10)); u /= 10; } reverse(b, b + n); return string(b, n); }
static string si(i128 v) { return v < 0 ? "-" + st(ab(v)) : st((u128)v); }
static string lit(i128 v) { return v < 0 ? "(" + si(v) + ")" : si(v); }
static i128 rd(const char *&p) { bool n = false; if (*p == '-') n = true, p++; else if (*p == '+') p++; u128 v = 0; if (*p < '0' || *p > '9') die(string("number expected at ") + string(p).substr(0, 30)); while (*p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0'); return n ? -(i128)v : (i128)v; }
typedef vector<u64> Big;                                       // little endian limbs
static string dec(Big a) { while (!a.empty() && !a.back()) a.pop_back(); if (a.empty()) return "0"; vector<u64> ch; const u64 M = 10000000000000000000ull; size_t n = a.size(); while (n) { u64 r = 0; for (size_t i = n; i--;) { u128 t = ((u128)r << 64) | a[i]; a[i] = (u64)(t / M); r = (u64)(t % M); } ch.push_back(r); while (n && !a[n - 1]) n--; } char b[24]; snprintf(b, sizeof b, "%llu", (unsigned long long)ch.back()); string s = b; for (size_t i = ch.size() - 1; i--;) { snprintf(b, sizeof b, "%019llu", (unsigned long long)ch[i]); s += b; } return s; }
static Big undec(const char *&p) { Big a; size_t len = strspn(p, "0123456789"); if (!len) die("long number expected"); size_t f = len % 19; if (!f) f = 19; for (const char *e = p + len; p < e;) { u64 v = 0, m = 1; for (size_t i = 0; i < f; i++) v = v * 10 + (*p++ - '0'), m *= 10; u64 c = v; for (auto &x : a) { u128 t = (u128)x * m + c; x = (u64)t; c = (u64)(t >> 64); } if (c) a.push_back(c); f = 19; } return a; }
static Big packN(const i128 *c, int n, int b) { Big a((size_t)((u64)b * n + 63) / 64 + 2, 0); for (int i = 0; i < n; i++) { u128 v = (u128)(c[i] + ((i128)1 << (b - 1))); u64 q = (u64)b * i; int s = q & 63; size_t w = q >> 6; a[w] |= (u64)v << s; u128 hi = s ? v >> (64 - s) : v >> 64; for (size_t k = w + 1; hi; k++, hi >>= 64) a[k] |= (u64)hi; } return a; }
static bool unpackN(const Big &a, int n, int b, i128 *c) { auto bit = [&](u64 q, int l) { u128 v = 0; for (int g = 0; g < l;) { size_t w = (q + g) >> 6; int s = (q + g) & 63, t = min(64 - s, l - g); u64 x = w < a.size() ? a[w] >> s : 0; if (t < 64) x &= ((u64)1 << t) - 1; v |= (u128)x << g; g += t; } return v; }; for (int i = 0; i < n; i++) c[i] = (i128)bit((u64)b * i, b) - ((i128)1 << (b - 1)); for (u64 q = (u64)b * n; q < 64 * a.size(); q += 32) if (bit(q, 32)) return false; return true; }

// ------------------------------------------------------------------ Taylor polynomials in three variables, integers at 2^-64
static const int NP = 3, MD = 12, NMX = 455;
static int NM_[MD + 2], mon[NMX][3], dgm[NMX]; static uint16_t tab_[NMX][NMX];
static char *AR; static size_t AP = 0; static const size_t AC = (size_t)3 << 30;
template <class T> static T *al(size_t n) { AP = (AP + 15) & ~(size_t)15; T *p = (T *)(AR + AP); AP += n * sizeof(T); if (AP > AC) die("arena full"); return p; }
static inline int nm(int d) { return NM_[d]; }
static void init() {
  int k = 0; for (int d = 0; d <= MD; d++) { for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { mon[k][0] = d - i; mon[k][1] = i - j; mon[k][2] = j; dgm[k] = d; k++; } NM_[d] = k; } NM_[MD + 1] = k;
  static int ix[MD + 1][MD + 1][MD + 1]; for (int i = 0; i < k; i++) ix[mon[i][0]][mon[i][1]][mon[i][2]] = i;
  for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) tab_[i][j] = dgm[i] + dgm[j] <= MD ? ix[mon[i][0] + mon[j][0]][mon[i][1] + mon[j][1]][mon[i][2] + mon[j][2]] : 0;
  AR = (char *)malloc(AC); if (!AR) die("memory"); }
struct PM { i128 *c; int d; u128 e; u128 *dg; };                // coefficients up to degree d, error e
struct CT { PM r, i; };
static PM zero() { PM p; p.c = al<i128>(1); p.c[0] = 0; p.d = 0; p.e = 0; p.dg = nullptr; return p; }
static CT czero() { CT z; z.r = zero(); z.i = zero(); return z; }
static u128 *norms(PM &x) { if (!x.dg) { x.dg = al<u128>(MD + 1); for (int d = 0; d <= MD; d++) x.dg[d] = 0; for (int i = 0, n = nm(x.d); i < n; i++) x.dg[dgm[i]] += ab(x.c[i]); } return x.dg; }
static u128 n1(PM &x) { u128 *g = norms(x), s = 0; for (int d = 0; d <= x.d; d++) s += g[d]; return s; }
static PM pconst(i128 v) { PM p = zero(); p.c[0] = v; return p; }
static PM plin(i128 c, i128 h, int ax) { PM p; p.d = 1; p.c = al<i128>(4); p.c[0] = c; for (int i = 1; i < 4; i++) p.c[i] = mon[i][ax] == 1 ? h : 0; p.e = 0; p.dg = nullptr; return p; }
static PM padd(const PM &x, const PM &y, int sg) { PM p; p.d = max(x.d, y.d); int n = nm(p.d), a = nm(x.d), b = nm(y.d); p.c = al<i128>(n); p.dg = nullptr; for (int i = 0; i < n; i++) p.c[i] = (i < a ? x.c[i] : 0) + (i < b ? (sg > 0 ? y.c[i] : -y.c[i]) : 0); p.e = x.e + y.e; return p; }
static PM pneg(const PM &x) { PM p = x; int n = nm(x.d); p.c = al<i128>(n); for (int i = 0; i < n; i++) p.c[i] = -x.c[i]; return p; }
static PM pscale(i64 k, const PM &x) { PM p = x; int n = nm(x.d); p.c = al<i128>(n); for (int i = 0; i < n; i++) p.c[i] = x.c[i] * k; p.e = x.e * (u128)llabs(k); p.dg = nullptr; return p; }
static CT cadd(const CT &x, const CT &y) { return {padd(x.r, y.r, 1), padd(x.i, y.i, 1)}; }
static CT csub(const CT &x, const CT &y) { return {padd(x.r, y.r, -1), padd(x.i, y.i, -1)}; }
static CT cneg(const CT &x) { return {pneg(x.r), pneg(x.i)}; }
static CT ckmul(const CT &x, i64 kr, i64 ki) { if (ki == 0) return {pscale(kr, x.r), pscale(kr, x.i)}; if (kr == 0) return {pneg(pscale(ki, x.i)), pscale(ki, x.r)}; return {padd(pscale(kr, x.r), pscale(ki, x.i), -1), padd(pscale(kr, x.i), pscale(ki, x.r), 1)}; }
static CT ccst(i64 kr, i64 ki) { return {pconst((i128)kr << 64), pconst((i128)ki << 64)}; }
static CT cdy(int k) { CT c; c.r = pconst((i128)1 << (64 - k)); c.r.e = 1; c.i = zero(); c.i.e = 1; return c; }          // the constant 2^-k
static u128 lo_[NMX]; static i128 mi_[NMX], hi_[NMX], sm_[NMX];
static void conv(int D, const i128 *a, int da, const i128 *b, int db, i128 *o, int dr) {                                   // floor(sum a_u b_v / 2^64) at every kept monomial, exactly
  int n = nm(dr), nb = nm(db), na = nm(da), nbig = 0; for (int i = 0; i < n; i++) lo_[i] = 0, mi_[i] = hi_[i] = sm_[i] = 0;
  static i64 bs[NMX]; static int big[NMX]; double sa = 0, sb = 0; for (int i = 0; i < nb; i++) { i64 q = (i64)b[i]; if ((i128)q == b[i]) bs[i] = q, sb += fabs((double)q); else bs[i] = 0, big[nbig++] = i; }   // nearly all coefficients fit into 64 bits
  for (int i = 0; i < na; i++) { i64 q = (i64)a[i]; if ((i128)q == a[i]) sa += fabs((double)q); } const bool one = sa * sb < 1.6e38;                                                                            // then the short sums stay below 2^127
  auto full = [&](i128 x, i128 y, int t) { u64 x0 = (u64)x, y0 = (u64)y; i64 x1 = (i64)(x >> 64), y1 = (i64)(y >> 64); u128 p = (u128)x0 * y0, l = lo_[t] + p; hi_[t] += (i128)x1 * y1 + (l < p); lo_[t] = l; mi_[t] += (i128)x1 * (i128)y0 + (i128)x0 * (i128)y1; };
  for (int u = 0; u < na; u++) { if (a[u] == 0) continue; int du = dgm[u]; if (du > D) break; int vm = nm(min(db, D - du)); const uint16_t *tb = tab_[u]; const i64 q = (i64)a[u];
    if (one && (i128)q == a[u]) { for (int v = 0; v < vm; v++) sm_[tb[v]] += (i128)q * bs[v]; for (int k = 0; k < nbig && big[k] < vm; k++) full(a[u], b[big[k]], tb[big[k]]); }
    else for (int v = 0; v < vm; v++) full(a[u], b[v], tb[v]); }
  for (int i = 0; i < n; i++) { u128 q = (u64)sm_[i], l = lo_[i] + q; o[i] = ((hi_[i] + (l < q)) << 64) + mi_[i] + (sm_[i] >> 64) + (i128)(l >> 64); } }
struct Acc { u128 lo = 0, mi = 0, hi = 0; void add(u128 a, u128 b) { if (!a || !b) return; u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64); u128 p = (u128)a0 * b0; lo += p; hi += (lo < p); u128 q = (u128)a1 * b0, r = (u128)a0 * b1; mi += q; mi += r; hi += (u128)a1 * b1; }
  u128 fl() { return (hi << 64) + mi + (lo >> 64); } u128 ceil() { return fl() + ((u64)lo ? 1 : 0); } };
static PM mk(i128 *c, int d, u128 e) { PM p; p.c = c; while (d > 0) { bool z = true; for (int i = nm(d - 1); i < nm(d) && z; i++) z = c[i] == 0; if (!z) break; d--; } p.d = d; p.e = e; p.dg = nullptr; return p; }
static void hiB(Acc &A, int D, PM &x, PM &y) { u128 *gx = norms(x), *gy = norms(y); for (int i = max(0, D - y.d); i < D; i++) { u128 tail = 0; for (int d = D - i; d <= y.d; d++) tail += gy[d]; if (i + 1 <= x.d) A.add(gx[i + 1], tail); } }
static CT cmul(int D, CT &x, CT &y, bool ser) {                  // ser: series arithmetic without errors
  PM &a = x.r, &b = x.i, &c = y.r, &d = y.i;
  static i128 s1[NMX], s2[NMX], s3[NMX], k1[NMX], k2[NMX], k3[NMX]; int dx = max(a.d, b.d), dy = max(c.d, d.d), dr = min(D, dx + dy), n = nm(dr);
  for (int i = 0, m = nm(dx), p = nm(a.d), q = nm(b.d); i < m; i++) s1[i] = (i < p ? a.c[i] : 0) + (i < q ? b.c[i] : 0);
  for (int i = 0, m = nm(dy), p = nm(c.d), q = nm(d.d); i < m; i++) { i128 u = i < p ? c.c[i] : 0, v = i < q ? d.c[i] : 0; s2[i] = u + v; s3[i] = v - u; }
  conv(D, c.c, c.d, s1, dx, k1, dr); conv(D, b.c, b.d, s2, dy, k2, dr); conv(D, a.c, a.d, s3, dy, k3, dr);
  i128 *re = al<i128>(n), *im = al<i128>(n); for (int i = 0; i < n; i++) { re[i] = k1[i] - k2[i]; im[i] = k1[i] + k3[i]; }
  u128 er = 0, ei = 0;
  if (!ser) { u128 na = n1(a), nb = n1(b), nc = n1(c), nd = n1(d); Acc R, I; R.add(na, c.e); R.add(nc, a.e); R.add(nb, d.e); R.add(nd, b.e); R.add(a.e, c.e); R.add(b.e, d.e); hiB(R, D, a, c); hiB(R, D, b, d);
    I.add(na, d.e); I.add(nd, a.e); I.add(nb, c.e); I.add(nc, b.e); I.add(a.e, d.e); I.add(b.e, c.e); hiB(I, D, a, d); hiB(I, D, b, c); er = R.ceil() + 2 * nm(D); ei = I.ceil() + 2 * nm(D); }
  return {mk(re, dr, er), mk(im, dr, ei)}; }
static PM pcast(int Dd, PM &x) { PM p = x; if (x.d <= Dd) return p; u128 *g = norms(x), s = 0; for (int d = Dd + 1; d <= x.d; d++) s += g[d]; p.d = Dd; p.e = x.e + s; p.dg = nullptr; return p; }
static CT ccast(int Dd, CT &x) { return {pcast(Dd, x.r), pcast(Dd, x.i)}; }
static CT cerr_(CT x, u128 er, u128 ei) { x.r.e += er; x.i.e += ei; return x; }
static u128 mag1(PM &x) { return n1(x) + x.e; }

// ------------------------------------------------------------------ straight line programs of the rows (files prog_*.txt) and of the hulls
struct Ins { char t; int a, b, c; };
struct Prog { vector<Ins> P; vector<int> out; };
static Prog rdprog(const string &f, int nu) { FILE *h = fopen(f.c_str(), "r"); if (!h) die("no row program " + f); int n; Prog R; if (fscanf(h, "%d", &n) != 1) die(f); for (int i = 0; i < n; i++) { Ins x; x.a = x.b = x.c = 0; if (fscanf(h, " %c %d %d %d", &x.t, &x.a, &x.b, &x.c) != 4) die(f); R.P.push_back(x); } for (int i = 0; i < nu; i++) { int o; if (fscanf(h, "%d", &o) != 1) die(f); R.out.push_back(o); } fclose(h); return R; }
static void values(const vector<Ins> &PR, int D, vector<CT> &env, bool ser, vector<CT> &V) { V.clear(); V.reserve(PR.size()); for (auto &x : PR) { switch (x.t) { case 'v': V.push_back(env[x.a]); break; case 'c': V.push_back(ccst(x.a, x.b)); break; case 'd': V.push_back(cdy(x.a)); break; case 'a': V.push_back(cadd(V[x.a], V[x.b])); break; case 's': V.push_back(csub(V[x.a], V[x.b])); break;
      case 'm': V.push_back(cmul(D, V[x.a], V[x.b], ser)); break; case 'n': V.push_back(cneg(V[x.a])); break; case 'k': V.push_back(ckmul(V[x.a], x.b, x.c)); break; default: die("instruction"); } } }
static vector<Ins> hullprog(const char *s, int nv) { vector<Ins> P; for (int i = 0; i < nv; i++) P.push_back({'v', 4 + i, 0, 0}); istringstream q(s); char t; int a, b; while (q >> t >> a >> b) P.push_back({t, a, b, 0}); return P; }
struct Hull { vector<Ins> P; vector<int> out; };
static const Hull &hull(char kind) {                             // S single root, X special root (1 / e or e near 0), D special root (s near 0), P pair, T three roots
  static map<char, Hull> H; if (H.empty()) {
    H['S'] = {hullprog("m 0 2 m 1 3 m 1 4 m 0 7", 5), {0, 1, 5, 6, 8}}; H['X'] = {hullprog("m 1 3 m 1 4", 5), {0, 1, 2, 5, 6}}; H['D'] = {hullprog("m 0 2 m 0 4", 5), {0, 1, 5, 3, 6}};
    H['P'] = {hullprog("m 0 4 m 1 5 a 10 11 m 0 5 a 4 13 m 2 6 m 3 7 m 1 16 a 15 17 m 2 7 m 3 6 a 19 20 m 2 8 m 3 9 m 1 23 a 22 24 m 2 9 m 3 8 a 26 27 m 0 25 m 1 28 a 29 30 m 0 28 a 25 32 m 0 0 s 34 1 m 2 2 m 3 3 m 37 1 s 36 38", 10), {0, 2, 12, 18, 31, 3, 14, 21, 33, 1}};
    H['T'] = {hullprog("m 0 6 m 2 8 a 15 16 m 0 7 a 18 6 m 1 8 a 19 20 m 0 8 a 22 7 m 3 9 m 3 10 m 4 9 a 25 26 m 3 11 m 4 10 m 5 9 a 28 29 a 31 30 m 4 11 m 5 10 a 33 34 m 5 11 m 2 35 a 24 37 m 1 35 m 2 36 a 39 40 a 27 41 m 1 36 a 32 43 "
                       "m 3 12 m 3 13 m 4 12 a 46 47 m 3 14 m 4 13 m 5 12 a 49 50 a 52 51 m 4 14 m 5 13 a 54 55 m 5 14 m 2 56 a 45 58 m 1 56 m 2 57 a 60 61 a 48 62 m 1 57 a 53 64 m 0 59 m 2 65 a 66 67 m 0 63 a 69 59 m 1 65 a 70 71 m 0 65 a 73 63", 15), {0, 3, 17, 38, 68, 4, 21, 42, 72, 5, 23, 44, 74, 1, 2}}; }
  return H.at(kind); }

// ------------------------------------------------------------------ one certificate
struct Set { int W = 160, gR = 12, gM = 6, cD = 10, yD = 5, sx = 20, sy = 30; char var = 'A'; bool operator==(const Set &o) const { return W == o.W && gR == o.gR && gM == o.gM && cD == o.cD && yD == o.yD && sx == o.sx && sy == o.sy && var == o.var; } };
struct Cert { string code; Set s; i128 pc[3], h[3]; vector<u128> rad; vector<i128> X, Y; vector<array<i128, 5>> HC; i128 A2[4]; i128 K[4] = {0, 0, 0, 0}; };       // X: unknown, re / im, monomial; Y: row, column, re / im, monomial
struct cx { double r, i; };
static inline cx operator+(cx a, cx b) { return {a.r + b.r, a.i + b.i}; } static inline cx operator-(cx a, cx b) { return {a.r - b.r, a.i - b.i}; }
static inline cx operator*(cx a, cx b) { double p = a.r * b.r, q = a.i * b.i, u = a.r * b.i, v = a.i * b.r; return {p - q, u + v}; }
static inline double mag(cx a) { return sqrt(a.r * a.r + a.i * a.i); }
struct Eng { virtual ~Eng() {} virtual bool make(Cert &c, vector<cx> &y, const vector<array<int, 2>> *dX, const vector<array<int, 2>> *dY, const Cert *want, vector<pair<int, i128>> *oX, vector<pair<int, i128>> *oY) = 0; };
typedef vector<pair<int, i128>> Dif;

template <int NU> struct Engine {
  typedef array<cx, NU> VU; typedef array<VU, NU> MU; const Prog &G; char kind; Engine(const Prog &g, char k) : G(g), kind(k) {}
  struct SL { CT v; array<CT, NU> s; array<char, NU> h; };
  void slopes(int D, vector<CT> &env, bool ser, vector<SL> &V) { auto &PR = G.P; V.clear(); V.resize(PR.size()); for (size_t q = 0; q < PR.size(); q++) { auto &x = PR[q]; SL &r = V[q]; r.h.fill(0);
      if (x.t == 'v') { r.v = env[x.a]; if (x.a >= NP) { r.h[x.a - NP] = 1; r.s[x.a - NP] = ccst(1, 0); } }
      else if (x.t == 'c') r.v = ccst(x.a, x.b);
      else if (x.t == 'd') r.v = cdy(x.a);
      else if (x.t == 'a' || x.t == 's') { SL &a = V[x.a], &b = V[x.b]; bool ad = x.t == 'a'; r.v = ad ? cadd(a.v, b.v) : csub(a.v, b.v); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) r.s[j] = ad ? cadd(a.s[j], b.s[j]) : csub(a.s[j], b.s[j]); else if (a.h[j]) r.s[j] = a.s[j]; else if (b.h[j]) r.s[j] = ad ? b.s[j] : cneg(b.s[j]); r.h[j] = a.h[j] | b.h[j]; } }
      else if (x.t == 'm') { SL &a = V[x.a], &b = V[x.b]; r.v = cmul(D, a.v, b.v, ser); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) { CT p = cmul(D, a.v, b.s[j], ser), w = cmul(D, a.s[j], b.v, ser); r.s[j] = cadd(p, w); } else if (b.h[j]) r.s[j] = cmul(D, a.v, b.s[j], ser); else if (a.h[j]) r.s[j] = cmul(D, a.s[j], b.v, ser); r.h[j] = a.h[j] | b.h[j]; } }
      else if (x.t == 'n') { SL &a = V[x.a]; r.v = cneg(a.v); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = cneg(a.s[j]); }
      else { SL &a = V[x.a]; r.v = ckmul(a.v, x.b, x.c); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = ckmul(a.s[j], x.b, x.c); } } }
  // Newton in double precision at the centre
  void feval(const cx *env, VU &F, MU &J) { auto &PR = G.P; static vector<cx> V; static vector<VU> g; V.resize(PR.size()); g.resize(PR.size()); for (size_t q = 0; q < PR.size(); q++) { auto &x = PR[q]; VU &w = g[q]; switch (x.t) {
        case 'v': V[q] = env[x.a]; for (int j = 0; j < NU; j++) w[j] = {x.a - NP == j ? 1. : 0., 0}; break; case 'c': V[q] = {(double)x.a, (double)x.b}; w.fill({0, 0}); break; case 'd': V[q] = {ldexp(1., -x.a), 0}; w.fill({0, 0}); break;
        case 'a': V[q] = V[x.a] + V[x.b]; for (int j = 0; j < NU; j++) w[j] = g[x.a][j] + g[x.b][j]; break; case 's': V[q] = V[x.a] - V[x.b]; for (int j = 0; j < NU; j++) w[j] = g[x.a][j] - g[x.b][j]; break;
        case 'm': V[q] = V[x.a] * V[x.b]; for (int j = 0; j < NU; j++) w[j] = g[x.a][j] * V[x.b] + V[x.a] * g[x.b][j]; break; case 'n': V[q] = {-V[x.a].r, -V[x.a].i}; for (int j = 0; j < NU; j++) w[j] = {-g[x.a][j].r, -g[x.a][j].i}; break;
        default: { cx k = {(double)x.b, (double)x.c}; V[q] = V[x.a] * k; for (int j = 0; j < NU; j++) w[j] = g[x.a][j] * k; } } }
    for (int i = 0; i < NU; i++) { F[i] = V[G.out[i]]; J[i] = g[G.out[i]]; } }
  template <class R> static bool inverse(const MU &A0, MU &B0) {  // Gauss with scaled rows and columns (powers of two)
    struct C { R r, i; }; static C A[NU][NU], B[NU][NU]; R rs[NU], cs[NU]; auto sz = [](cx z) { return max(fabs(z.r), fabs(z.i)); };
    for (int i = 0; i < NU; i++) { double m = 0; for (int j = 0; j < NU; j++) m = max(m, sz(A0[i][j])); if (!(m > 0) || !(m < 1e300)) return false; rs[i] = ldexp((R)1, -ilogb(m)); }
    for (int j = 0; j < NU; j++) { double m = 0; for (int i = 0; i < NU; i++) m = max(m, sz(A0[i][j]) * (double)rs[i]); if (!(m > 0)) return false; cs[j] = ldexp((R)1, -ilogb(m)); }
    for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) A[i][j] = {(R)A0[i][j].r * (rs[i] * cs[j]), (R)A0[i][j].i * (rs[i] * cs[j])}, B[i][j] = {i == j ? (R)1 : (R)0, (R)0};
    auto n2 = [](C z) { return z.r * z.r + z.i * z.i; }; auto mu = [](C a, C b) { R p = a.r * b.r, q = a.i * b.i, u = a.r * b.i, v = a.i * b.r; return C{p - q, u + v}; };
    for (int c = 0; c < NU; c++) { int p = c; for (int i = c; i < NU; i++) if (n2(A[i][c]) > n2(A[p][c])) p = i; R n = n2(A[p][c]); if (!(n > 0)) return false; if (p != c) for (int j = 0; j < NU; j++) swap(A[c][j], A[p][j]), swap(B[c][j], B[p][j]); C q = {A[c][c].r / n, -A[c][c].i / n}; for (int j = 0; j < NU; j++) A[c][j] = mu(A[c][j], q), B[c][j] = mu(B[c][j], q);
      for (int i = 0; i < NU; i++) if (i != c) { C f = A[i][c]; if (f.r == 0 && f.i == 0) continue; for (int j = 0; j < NU; j++) { C u = mu(f, A[c][j]), v = mu(f, B[c][j]); A[i][j].r -= u.r; A[i][j].i -= u.i; B[i][j].r -= v.r; B[i][j].i -= v.i; } } }
    for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) B0[i][j] = {(double)(B[i][j].r * (cs[i] * rs[j])), (double)(B[i][j].i * (cs[i] * rs[j]))}; return true; }
  bool newton(const i128 *pc, VU &y, MU &Q) { cx env[NP + NU]; for (int i = 0; i < NP; i++) env[i] = {(double)pc[i] / S64, 0}; VU F; MU J; double best = 1e300; int same = 0;
    for (int k = 0; k < 60; k++) { for (int i = 0; i < NU; i++) env[NP + i] = y[i]; feval(env, F, J); if (!inverse<double>(J, Q)) return false; double m = 0; VU d; for (int i = 0; i < NU; i++) { d[i] = {0, 0}; for (int j = 0; j < NU; j++) d[i] = d[i] + Q[i][j] * F[j]; m = max(m, mag(d[i]) / (.02 + mag(y[i]))); } if (!(m < 1e6)) return false; for (int i = 0; i < NU; i++) y[i] = y[i] - d[i]; if (m < .5 * best) best = m, same = 0; else if (m < 1e-9 && ++same >= 2) break; if (m < 1e-13) { if (++same >= 2) break; } }
    if (!(best < 1e-8)) return false; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; feval(env, F, J); return J_ = J, true; }
  MU J_;
  static vector<CT> parEnv(const i128 *pc, const i128 *h) { vector<CT> e; for (int t = 0; t < 3; t++) { CT c; c.r = plin(pc[t], h[t], t); c.i = zero(); e.push_back(c); } return e; }
  static CT rnd(CT &x, int D, int s) { CT o; const PM *q[2] = {&x.r, &x.i}; PM *w[2] = {&o.r, &o.i}; for (int k = 0; k < 2; k++) { int d = min(D, q[k]->d), n = nm(d); i128 *c = al<i128>(n); for (int i = 0; i < n; i++) c[i] = s ? ((q[k]->c[i] + ((i128)1 << (s - 1))) >> s) << s : q[k]->c[i]; *w[k] = mk(c, d, 0); } return o; }
  static CT from(const i128 *c, int D, int s) { CT o; PM *w[2] = {&o.r, &o.i}; int n = nm(D); for (int k = 0; k < 2; k++) { i128 *q = al<i128>(n); for (int i = 0; i < n; i++) q[i] = c[k * n + i] << s; *w[k] = mk(q, D, 0); } return o; }
  static void to(CT &x, i128 *c, int D, int s) { PM *p[2] = {&x.r, &x.i}; int n = nm(D); for (int k = 0; k < 2; k++) for (int i = 0; i < n; i++) c[k * n + i] = i < nm(p[k]->d) ? p[k]->c[i] >> s : 0; }
  static double perron(const vector<double> &B) { const int n = 2 * NU; vector<double> v(n, 1.), w(n); double l = 0; for (int k = 0; k < 60; k++) { l = 0; for (int i = 0; i < n; i++) { double s = 1e-12; for (int j = 0; j < n; j++) s = fma(B[i * n + j], v[j], s); w[i] = s; l = max(l, s); } for (int i = 0; i < n; i++) v[i] = w[i] / l; } return l; }

  // X, Y out of the box and the start value y (c.X, c.Y are filled); false: Newton did not converge
  bool series(Cert &c, VU &y) { AP = 0; const Set &s = c.s; const int cD = s.cD, yD = s.yD; MU Q; if (!newton(c.pc, y, Q)) return false; if (s.var == 'A' ? !inverse<double>(J_, Q) : !inverse<long double>(J_, Q)) return false; const Prog &P = G;
    auto cv = [&](double x) { return s.var == 'A' ? (i128)llround(x * 281474976710656.) << 16 : (i128)roundl(ldexpl((long double)x, 64)); }; auto fx = [&](cx z) { CT q; q.r = pconst(cv(z.r)); q.i = pconst(cv(z.i)); return q; };
    vector<CT> X(NU); vector<vector<CT>> Y0(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) { X[i] = fx(y[i]); for (int j = 0; j < NU; j++) Y0[i][j] = fx(Q[i][j]); } vector<CT> V;
    for (int k = 0; k <= cD + 1; k++) { int D = min(k, cD); vector<CT> e = parEnv(c.pc, c.h); if (D == 0) for (auto &q : e) q.r.d = 0; for (auto &x : X) e.push_back(x); values(P.P, D, e, true, V); vector<CT> N(NU); for (int a = 0; a < NU; a++) { CT ac = czero(); for (int j = 0; j < NU; j++) { CT p = cmul(D, Y0[a][j], V[P.out[j]], true); ac = cadd(ac, p); } N[a] = csub(X[a], ac); } X = N; }
    vector<SL> SV; { vector<CT> e = parEnv(c.pc, c.h); for (auto &x : X) { CT q = ccast(yD, x); q.r.e = q.i.e = 0; q.r.dg = q.i.dg = nullptr; e.push_back(q); } slopes(yD, e, true, SV); }
    vector<vector<CT>> Y = Y0; { int m = 0; vector<int> sch = {0, 0}; while (m < yD) { m = min(2 * m + 1, yD); sch.push_back(m); } for (int D : sch) { vector<vector<CT>> Z(NU, vector<CT>(NU)), W = Z; for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT ac = czero(); for (int l = 0; l < NU; l++) { SL &q = SV[P.out[i]]; if (!q.h[l]) continue; CT js = ccast(D, q.s[l]); js.r.e = js.i.e = 0; js.r.dg = js.i.dg = nullptr; CT p = cmul(D, js, Y[l][j], true); ac = cadd(ac, p); } Z[i][j] = csub(ccst(i == j ? 2 : 0, 0), ac); }
          for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT ac = czero(); for (int l = 0; l < NU; l++) { CT p = cmul(D, Y[i][l], Z[l][j], true); ac = cadd(ac, p); } W[i][j] = ac; } Y = W; } }
    int nx = 2 * nm(cD), ny = 2 * nm(yD); c.X.assign((size_t)NU * nx, 0); c.Y.assign((size_t)NU * NU * ny, 0); for (int i = 0; i < NU; i++) { CT q = rnd(X[i], cD, s.sx); to(q, &c.X[(size_t)i * nx], cD, s.sx); for (int j = 0; j < NU; j++) { CT w = rnd(Y[i][j], yD, s.sy); to(w, &c.Y[(size_t)(i * NU + j) * ny], yD, s.sy); } }
    return true; }

  // radii (c.rad) and hulls (c.HC, c.A2) out of the final X, Y; false: the check does not close
  bool finish(Cert &c, bool radii) { AP = 0; const Set &s = c.s; const int n = 2 * NU, gR = s.gR, gM = s.gM; int nx = 2 * nm(s.cD), ny = 2 * nm(s.yD); vector<CT> XR(NU); for (int i = 0; i < NU; i++) XR[i] = from(&c.X[(size_t)i * nx], s.cD, s.sx);
    if (radii) { vector<vector<CT>> YR(NU, vector<CT>(NU)), YM = YR; for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { YR[i][j] = from(&c.Y[(size_t)(i * NU + j) * ny], s.yD, s.sy); YM[i][j] = ccast(gM, YR[i][j]); }
      vector<CT> eR = parEnv(c.pc, c.h), V; for (auto &x : XR) eR.push_back(x); values(G.P, gR, eR, false, V); vector<u128> A(n); for (int a = 0; a < NU; a++) { CT ac = czero(); for (int j = 0; j < NU; j++) { CT p = cmul(gR, YR[a][j], V[G.out[j]], false); ac = cadd(ac, p); } A[a] = mag1(ac.r); A[a + NU] = mag1(ac.i); }
      for (auto &x : XR) norms(x.r), norms(x.i); for (auto &r : YM) for (auto &x : r) norms(x.r), norms(x.i);          // before the mark A1: what is kept below it must not point above it
      vector<u128> B(n * n); vector<double> Bf(n * n); size_t A1 = AP; vector<SL> SV;
      auto slope = [&](const vector<u128> &rad) { AP = A1; vector<CT> e = parEnv(c.pc, c.h); for (int j = 0; j < NU; j++) e.push_back(cerr_(ccast(gM, XR[j]), rad[j], rad[j + NU])); slopes(gM, e, false, SV);
        for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) { CT ac = ccst(a == b ? 1 : 0, 0); for (int j = 0; j < NU; j++) { SL &q = SV[G.out[j]]; if (!q.h[b]) continue; CT p = cmul(gM, YM[a][j], q.s[b], false); ac = csub(ac, p); } u128 r = mag1(ac.r), i = mag1(ac.i); B[a * n + b] = B[(a + NU) * n + b + NU] = r; B[a * n + b + NU] = B[(a + NU) * n + b] = i; } for (int a = 0; a < n * n; a++) Bf[a] = (double)B[a] / S64; };
      auto fix = [&](double f, vector<double> &r) { r.assign(n, 0); for (int i = 0; i < n; i++) r[i] = (double)A[i]; for (int k = 0; k < 400; k++) { vector<double> q(n); double mx = 0, df = 0; for (int i = 0; i < n; i++) { double t = (double)A[i]; for (int j = 0; j < n; j++) t = fma(Bf[i * n + j], r[j], t); q[i] = fma(f, t, 64.); mx = max(mx, q[i]); df = max(df, fabs(q[i] - r[i]) / q[i]); } r = q; if (mx > 1e21) return false; if (df < 1e-4) return true; } return true; };
      slope(vector<u128>(n, (u128)1 << 24)); double rh = perron(Bf); if (!(rh < 1)) return false; vector<double> r; vector<u128> rad(n); auto fac = [](double q) { return q > .9 ? min(1.1, .5 + .5 / q) : 1.1; }; if (!fix(fac(rh), r)) return false; for (int i = 0; i < n; i++) rad[i] = (u128)(1.1 * r[i]) + 2; bool ok = false;
      for (int k = 0; k < 8 && !ok; k++) { slope(rad); ok = true; for (int a = 0; a < n; a++) { Acc L; for (int b = 0; b < n; b++) L.add(B[a * n + b], rad[b]); L.add(A[a], (u128)1 << 64); if (!(L.fl() < rad[a])) ok = false; } if (ok) break; rh = perron(Bf); if (!(rh < 1) || !fix(fac(rh), r)) break; for (int i = 0; i < n; i++) rad[i] = (u128)(1.1 * r[i]) + 2; }
      if (!ok) return false; c.rad = rad; AP = A1; }
    vector<CT> e = parEnv(c.pc, c.h), V; for (int j = 0; j < NU; j++) e.push_back(cerr_(ccast(gM, XR[j]), c.rad[j], c.rad[j + NU])); const Hull &H = hull(kind); values(H.P, gM, e, false, V); auto hd = [&](CT &x, i128 *o) { o[0] = x.r.c[0]; o[1] = x.i.c[0]; o[2] = (i128)(n1(x.r) - ab(x.r.c[0]) + x.r.e); o[3] = (i128)(n1(x.i) - ab(x.i.c[0]) + x.i.e); };
    c.HC.clear(); for (int o : H.out) { array<i128, 5> q; q[0] = o; hd(V[o], &q[1]); c.HC.push_back(q); } hd(e[3], c.A2); return true; }
};

// ------------------------------------------------------------------ modules
struct Module { string name; int ver = 1; string tag; int k0 = 0, total = 0; char kind = 'S', mode = '-'; int cls = 1; string head; vector<Cert> cs; };        // kind S, P, X, T; mode Z, I, K, D of the special roots; head: only when it is not the usual line
static int nuOf(char k) { return k == 'P' ? 11 : k == 'T' ? 16 : 6; }
static const int WT[13][2] = {{2, 3}, {3, 5}, {9, 13}, {19, 25}, {22, 36}, {41, 57}, {51, 71}, {78, 100}, {92, 118}, {114, 162}, {166, 196}, {221, 255}, {221, 261}};
static int width(const vector<i128> &v) { u128 m = 0; for (i128 x : v) m = max(m, ab(x)); int b = 0; while (m) b++, m >>= 1; return b + 2; }
static string usual(const Module &m) { const char *w = m.kind == 'S' ? "single root" : m.kind == 'P' ? "pair" : m.kind == 'T' ? "three roots together" : m.mode == 'Z' ? "special root (mode Z)" : m.mode == 'I' ? "special root (mode I)" : m.mode == 'K' ? "special root (mode K)" : "special root (mode D)"; return "/-! generated by famLoWin1 l494/py/l494_kemit_v" + to_string(m.ver) + ".py (2026-12-23; INPUT 3, line 494): " + w + " " + m.tag + ", certificates " + to_string(m.k0) + " .. of " + to_string(m.total) + " -/"; }
static string text(const Module &m) {
  string o; o.reserve(1 << 20); auto A = [&](const string &s) { o += s; o += '\n'; }; bool W2 = false; for (auto &c : m.cs) W2 |= c.s.W == 192; const int NU = nuOf(m.kind);
  A(m.kind == 'S' ? "import FLW494.ProgS1V1" : m.kind == 'P' ? "import FLW494.ProgK0V1" : m.kind == 'T' ? "import FLW494.ProgT1V1" : m.mode == 'Z' ? "import FLW494.ProgI1V1" : m.mode == 'K' ? "import FLW494.ProgK1V1" : "import FLW494.ProgS1V1"); A("import FLW494.EncV2");
  A(m.kind == 'S' ? "import FLW494.CheckS1V1" : m.kind == 'P' ? "import FLW494.CheckV2" : m.kind == 'T' ? "import FLW494.CheckTV2" : m.mode == 'D' ? "import FLW494.CheckD1V1" : "import FLW494.CheckX1V1"); if (W2) A("import MixTMKitLok192V1");
  A(""); A("set_option autoImplicit false"); A("set_option maxRecDepth 100000"); A("set_option maxHeartbeats 0"); A(""); A(m.head.empty() ? usual(m) : m.head); A(""); A("namespace " + m.name); A(""); A("open MixTM5 MixTMKits5 FLW494"); A("");
  auto ints = [&](const i128 *v, int n) { string s = "["; for (int i = 0; i < n; i++) s += (i ? ", " : "") + lit(v[i]); return s + "]"; }; auto nats = [&](const u128 *v, int n) { string s = "["; for (int i = 0; i < n; i++) s += (i ? ", " : "") + st(v[i]); return s + "]"; }; string cl = to_string(m.cls);
  for (size_t q = 0; q < m.cs.size(); q++) { const Cert &c = m.cs[q]; string nmx = "c" + to_string(q); const Set &s = c.s; int nx = nm(s.cD), ny = nm(s.yD), bx = width(c.X), by = width(c.Y); string W = to_string(s.W);
    A("-- box " + (c.code.empty() ? string("whole") : c.code)); A("def " + nmx + "_pc : List Int := " + ints(c.pc, 3)); A("def " + nmx + "_h : List Int := " + ints(c.h, 3)); A("def " + nmx + "_rR : List Nat := " + nats(&c.rad[0], NU)); A("def " + nmx + "_rI : List Nat := " + nats(&c.rad[NU], NU));
    auto two = [&](const i128 *v, int n, int b) { return "(" + dec(packN(v, n, b)) + ", " + dec(packN(v + n, n, b)) + ")"; };
    o += "def " + nmx + "_Xn : List (Nat × Nat) := ["; for (int i = 0; i < NU; i++) { if (i) o += ",\n "; o += two(&c.X[(size_t)i * 2 * nx], nx, bx); } A("]");
    A("noncomputable def " + nmx + "_X : List MixTM5.CT := " + nmx + "_Xn.map (ctN (pos " + W + " " + to_string(s.cD) + " " + to_string(WT[s.cD][0]) + " " + to_string(WT[s.cD][1]) + ") " + to_string(bx) + " " + to_string(s.sx) + ")");
    o += "def " + nmx + "_Yn : List (List (Nat × Nat)) := ["; for (int i = 0; i < NU; i++) { if (i) o += ",\n "; o += "["; for (int j = 0; j < NU; j++) { if (j) o += ", "; o += two(&c.Y[(size_t)(i * NU + j) * 2 * ny], ny, by); } o += "]"; } A("]");
    A("noncomputable def " + nmx + "_Y : List (List MixTM5.CT) := " + nmx + "_Yn.map fun row => row.map (ctN (pos " + W + " " + to_string(s.yD) + " " + to_string(WT[s.yD][0]) + " " + to_string(WT[s.yD][1]) + ") " + to_string(by) + " " + to_string(s.sy) + ")");
    o += "def " + nmx + "_HC : List HD45.PHD.HullDL := ["; for (size_t i = 0; i < c.HC.size(); i++) { auto &x = c.HC[i]; o += (i ? ", (" : "(") + si(x[0]) + ", " + lit(x[1]) + ", " + lit(x[2]) + ", 64, " + si(x[3]) + ", " + si(x[4]) + ")"; } A("]");
    A("def " + nmx + "_A2 : ℤ × ℤ × ℕ × ℕ × ℕ := (" + lit(c.A2[0]) + ", " + lit(c.A2[1]) + ", 64, " + si(c.A2[2]) + ", " + si(c.A2[3]) + ")"); if (m.kind == 'T') A("def " + nmx + "_K : ℤ × ℤ × ℤ × ℤ := (" + lit(c.K[0]) + ", " + lit(c.K[1]) + ", " + lit(c.K[2]) + ", " + lit(c.K[3]) + ")");
    string kp = s.W == 192 ? " MixTMKitsW192.K" : " K", ck = m.kind == 'S' ? "checkS1" : m.kind == 'P' ? "checkPairHD2" : m.kind == 'T' ? "checkT" : m.mode == 'D' ? "checkD1" : "checkX1", pg = m.kind == 'P' ? "m" : m.kind == 'T' ? "t" : m.mode == 'Z' ? "i" : m.mode == 'K' ? "n" : "s"; string t = "theorem " + nmx + "_ok : " + ck;
    for (int k : {s.gR, s.gM, s.cD, s.yD}) t += kp + to_string(k); for (int k : {s.gR, s.gM}) t += kp + to_string(k) + "_lok"; t += " p" + pg + cl + " o" + pg + cl; for (const char *f : {"_pc", "_h", "_rR", "_rI", "_X", "_Y", "_HC", "_A2"}) t += " " + nmx + f; if (m.kind == 'T') t += " " + nmx + "_K"; A(t + " = true := by decide +kernel"); A(""); }
  A("end " + m.name); A(""); for (size_t q = 0; q < m.cs.size(); q++) A("#print axioms " + m.name + ".c" + to_string(q) + "_ok"); return o; }

// a Lean text of this family back into numbers (without HC, A2: they are computed); false: not of this form
static bool parse(const string &t, const string &name, Module &m) {
  m.name = name; auto P = name.substr(0, 10); m.kind = name.compare(7, 3, "KS.") == 0 ? 'S' : name.compare(7, 3, "KX.") == 0 ? 'X' : name.compare(7, 3, "KT.") == 0 ? 'T' : name.compare(7, 2, "K.") == 0 ? 'P' : '?'; if (m.kind == '?') return false; const int NU = nuOf(m.kind);
  size_t h = t.find("/-! generated by"); if (h == string::npos) return false; string hl = t.substr(h, t.find('\n', h) - h); { size_t a = hl.find("l494_kemit_v"), b = hl.rfind(", certificates "); if (a != string::npos && b != string::npos) { m.ver = atoi(hl.c_str() + a + 12); const char *q = hl.c_str() + b + 15; m.k0 = atoi(q); const char *of = strstr(q, "of "); if (of) m.total = atoi(of + 3); size_t sp = hl.rfind(' ', b - 1); m.tag = hl.substr(sp + 1, b - sp - 1); size_t mo = hl.find("(mode "); m.mode = mo == string::npos ? '-' : hl[mo + 6]; } m.head = hl; }
  size_t p = 0; const char *z = t.c_str(); auto after = [&](const string &w, size_t from) -> const char * { size_t q = t.find(w, from); if (q == string::npos) return nullptr; return z + q + w.size(); };
  for (int q = 0;; q++) { string n = "c" + to_string(q); size_t b = t.find("def " + n + "_pc : List Int := ", p); if (b == string::npos) break; Cert c; size_t bl = t.rfind("-- box ", b); if (bl == string::npos) return false; c.code = t.substr(bl + 7, t.find('\n', bl) - bl - 7); if (c.code == "whole") c.code.clear();
    auto list = [&](const char *s, vector<i128> &v) { if (!s || *s != '[') return false; s++; while (*s != ']') { bool pa = *s == '('; if (pa) s++; v.push_back(rd(s)); if (pa) { if (*s != ')') return false; s++; } if (*s == ',') s++; while (*s == ' ') s++; } return true; };
    vector<i128> pc, hh, rR, rI; if (!list(after("def " + n + "_pc : List Int := ", b), pc) || !list(after("def " + n + "_h : List Int := ", b), hh) || !list(after("def " + n + "_rR : List Nat := ", b), rR) || !list(after("def " + n + "_rI : List Nat := ", b), rI)) return false; if (pc.size() != 3 || hh.size() != 3 || (int)rR.size() != NU || (int)rI.size() != NU) return false;
    for (int i = 0; i < 3; i++) c.pc[i] = pc[i], c.h[i] = hh[i]; for (i128 x : rR) c.rad.push_back((u128)x); for (i128 x : rI) c.rad.push_back((u128)x);
    const char *xm = after("noncomputable def " + n + "_X : List MixTM5.CT := " + n + "_Xn.map (ctN (pos ", b), *ym = after("noncomputable def " + n + "_Y : List (List MixTM5.CT) := " + n + "_Yn.map fun row => row.map (ctN (pos ", b); int bx, by, w2, w3; if (!xm || !ym) return false; if (sscanf(xm, "%d %d %d %d) %d %d)", &c.s.W, &c.s.cD, &w2, &w3, &bx, &c.s.sx) != 6) return false; if (sscanf(ym, "%d %d %d %d) %d %d)", &c.s.W, &c.s.yD, &w2, &w3, &by, &c.s.sy) != 6) return false; if (c.s.cD > MD || c.s.yD > MD || bx > 126 || by > 126) return false;
    const char *th = after("theorem " + n + "_ok : ", b); if (!th) return false; { string l(th, strcspn(th, "\n")); istringstream ss(l); string ck, k1, k2; ss >> ck >> k1 >> k2; auto kn = [](const string &k) { size_t e = k.rfind('K'); return atoi(k.c_str() + e + 1); }; c.s.gR = kn(k1); c.s.gM = kn(k2); size_t e = l.find("_lok p"); e = l.find(" p", l.rfind("_lok")); if (e == string::npos) return false; m.cls = l[e + 3] - '0'; if (c.s.gR > MD || c.s.gM > MD || c.s.gR < 0) return false; }
    int nx = nm(c.s.cD), ny = nm(c.s.yD); c.X.resize((size_t)NU * 2 * nx); c.Y.resize((size_t)NU * NU * 2 * ny);
    auto pairs = [&](const char *s, int cnt, int nn, int bb, i128 *o) { for (int i = 0; i < cnt; i++) for (int k = 0; k < 2; k++) { while (*s && (*s < '0' || *s > '9')) s++; if (!*s) return false; Big a = undec(s); if (!unpackN(a, nn, bb, o + (size_t)(2 * i + k) * nn)) return false; } return true; };
    if (!pairs(after("def " + n + "_Xn : List (Nat × Nat) := [", b), NU, nx, bx, c.X.data())) return false; if (!pairs(after("def " + n + "_Yn : List (List (Nat × Nat)) := [", b), NU * NU, ny, by, c.Y.data())) return false;
    if (m.kind == 'T') { const char *k = after("def " + n + "_K : ℤ × ℤ × ℤ × ℤ := (", b); if (!k) return false; for (int i = 0; i < 4; i++) { while (*k == ' ' || *k == '(' || *k == ',' || *k == ')') k++; c.K[i] = rd(k); } }
    m.cs.push_back(c); p = b + 10; }
  return !m.cs.empty(); }

// ------------------------------------------------------------------ table lines
static string setS(const Set &s) { if (s == Set()) return "A"; Set b; b.var = 'B'; if (s == b) return "B"; char o[96]; snprintf(o, sizeof o, "%d,%d,%d,%d,%d,%d,%d,%c", s.W, s.gR, s.gM, s.cD, s.yD, s.sx, s.sy, s.var); return o; }
static Set setR(const string &t) { Set s; if (t == "A") return s; if (t == "B") { s.var = 'B'; return s; } if (sscanf(t.c_str(), "%d,%d,%d,%d,%d,%d,%d,%c", &s.W, &s.gR, &s.gM, &s.cD, &s.yD, &s.sx, &s.sy, &s.var) != 8) die("settings " + t); return s; }
static string difS(const Dif &d) { string o; int l = -1; for (auto &x : d) { if (x.first != l + 1) o += "," + to_string(x.first - l - 1); o += x.second < 0 ? '-' : '+'; if (ab(x.second) != 1) o += st(ab(x.second)); l = x.first; } return o; }          // [,numbers passed over] sign [size, when not 1]
static void difA(const string &t, vector<i128> &v) { const char *p = t.c_str(); size_t l = 0; while (*p) { if (*p == ',') { u64 g = 0; p++; while (*p >= '0' && *p <= '9') g = g * 10 + (*p++ - '0'); l += g; } bool n = *p == '-'; if (!n && *p != '+') die("difference"); p++; i128 m = 1; if (*p >= '0' && *p <= '9') m = rd(p); if (l >= v.size()) die("difference outside"); v[l++] += n ? -m : m; } }
// box of a certificate foretold from an earlier one of the module: the codes tell which halvings lead from the common box to each
static void foretell(const Cert &a, const string &code, i128 *pc, i128 *h) { for (int t = 0; t < 3; t++) { int n0 = 0, n1_ = 0; i128 p0 = 0, p1 = 0; for (size_t i = 0; i + 1 < a.code.size(); i += 2) if (a.code[i] - '0' == t) p0 = 2 * p0 + (a.code[i + 1] - '0'), n0++; for (size_t i = 0; i + 1 < code.size(); i += 2) if (code[i] - '0' == t) p1 = 2 * p1 + (code[i + 1] - '0'), n1_++;
    int L = max(n0, n1_); if (L > 60) { pc[t] = a.pc[t]; h[t] = a.h[t]; continue; } i128 m = ((2 * p1 + 1) << (L - n1_)) - ((2 * p0 + 1) << (L - n0)); i128 u = a.h[t]; int s = L - n0; /* pc1 = pc0 + m * u / 2^s */ i128 q = m >= 0 ? ((m >> s) * u + (((m & (((i128)1 << s) - 1)) * u) >> s)) : -(((-m) >> s) * u + ((((-m) & (((i128)1 << s) - 1)) * u) >> s)); pc[t] = a.pc[t] + q; h[t] = n1_ >= n0 ? (u + (((i128)1 << (n1_ - n0)) - 1)) >> (n1_ - n0) : u << (n0 - n1_); } }
static vector<double> guess(const Cert &a, const Cert &c, int NU) { int n = nm(a.s.cD); double q[3], pw[3][MD + 1]; for (int t = 0; t < 3; t++) { q[t] = (double)(c.pc[t] - a.pc[t]) / (double)max((i128)1, a.h[t]); pw[t][0] = 1; for (int d = 1; d <= MD; d++) pw[t][d] = pw[t][d - 1] * q[t]; } vector<double> y; double u = ldexp(1., a.s.sx - 64); for (int i = 0; i < 2 * NU; i++) { double s = 0; for (int k = 0; k < n; k++) s += (double)a.X[(size_t)i * n + k] * (pw[0][mon[k][0]] * pw[1][mon[k][1]] * pw[2][mon[k][2]]); y.push_back(s * u); } return y; }

struct World { string dir; map<string, Prog> P; const Prog &prog(const Module &m) { string f = string("prog_") + (m.kind == 'P' ? "m" : m.kind == 'T' ? "t" : m.mode == 'Z' ? "i" : m.mode == 'K' ? "k" : "s") + to_string(m.cls) + "k0.txt"; auto it = P.find(f); if (it == P.end()) it = P.emplace(f, rdprog(dir + "/" + f, nuOf(m.kind))).first; return it->second; } };
template <int NU> static array<cx, NU> toY(const vector<double> &v) { array<cx, NU> y; for (int i = 0; i < NU; i++) y[i] = {v[2 * i], v[2 * i + 1]}; return y; }
static char hk(const Module &m) { return m.kind == 'X' && m.mode == 'D' ? 'D' : m.kind; }

template <int NU> static bool encode(World &w, Module &m, string &line, string &why) {
  Engine<NU> E(w.prog(m), hk(m)); string head = m.head; m.head.clear(); if (usual(m) != head) m.head = head; char b[64]; line = m.name + "\t" + to_string(m.ver) + "\t" + m.tag + "\t" + to_string(m.k0) + "\t" + to_string(m.total) + "\t" + string(1, m.mode) + to_string(m.cls) + "\t" + m.head; char v = 'A'; int tested = 0;
  for (size_t q = 0; q < m.cs.size(); q++) { Cert &c = m.cs[q]; string best; size_t bl = (size_t)-1; vector<double> truth; int n = nm(c.s.cD); for (int i = 0; i < 2 * NU; i++) truth.push_back(ldexp((double)c.X[(size_t)i * n], c.s.sx - 64));
    string bx; { i128 pc[3], h[3]; bool rel = q > 0; if (rel) { foretell(m.cs[0], c.code, pc, h); i128 mx = 0; for (int t = 0; t < 3; t++) mx = max(mx, max((i128)ab(c.pc[t] - pc[t]), (i128)ab(c.h[t] - h[t]))); if (mx > 1000000) rel = false; else if (mx) for (int t = 0; t < 6; t++) bx += (t ? "," : "") + si(t < 3 ? c.pc[t] - pc[t] : c.h[t - 3] - h[t - 3]); } if (!rel) { bx = "!"; for (int t = 0; t < 6; t++) bx += (t ? "," : "") + si(t < 3 ? c.pc[t] : c.h[t - 3]); } }
    size_t cost = 0; char used = v; bool given = q == 0;
    auto attempt = [&](char var, bool given) { Cert d; d.code = c.code; d.s = c.s; d.s.var = var; for (int t = 0; t < 3; t++) d.pc[t] = c.pc[t], d.h[t] = c.h[t]; string sy; vector<double> y0; if (!given) y0 = guess(m.cs[q - 1], c, NU); else for (int i = 0; i < 2 * NU; i++) { snprintf(b, sizeof b, "%.9g", truth[i]); sy += (i ? "," : "") + string(b); y0.push_back(atof(b)); }
      auto y = toY<NU>(y0); if (!E.series(d, y)) return false; for (int i = 0; i < NU; i++) if (!(fabs(y[i].r - truth[2 * i]) + fabs(y[i].i - truth[2 * i + 1]) < 1e-6 * (1 + fabs(truth[2 * i]) + fabs(truth[2 * i + 1])))) return false; Dif dx, dy; for (size_t i = 0; i < c.X.size(); i++) if (c.X[i] != d.X[i]) dx.push_back({(int)i, c.X[i] - d.X[i]}); for (size_t i = 0; i < c.Y.size(); i++) if (c.Y[i] != d.Y[i]) dy.push_back({(int)i, c.Y[i] - d.Y[i]});
      string t = c.code + ";" + setS(d.s) + ";" + bx + ";" + sy + ";" + difS(dx) + ";" + difS(dy); if (t.size() < bl) { bl = t.size(); best = t; cost = difS(dx).size() + difS(dy).size(); used = var; } return true; };
    if (!attempt(v, given) && !given) given = true, attempt(v, true); if (bl == (size_t)-1 || (cost > 40 && tested < 2)) { tested++; char o = v == 'A' ? 'B' : 'A'; size_t c0 = cost; bool had = bl != (size_t)-1; attempt(o, given); if (used == o && (!had || cost * 10 < c0 * 9)) v = o; }
    if (bl == (size_t)-1) { why = "no start leads to certificate " + to_string(q); return false; }
    Cert d = c; bool ok = E.finish(d, true); string ra; if (!ok || d.rad != c.rad) { if (ok) { Dif r; for (int i = 0; i < 2 * NU; i++) if (c.rad[i] != d.rad[i]) r.push_back({i, (i128)c.rad[i] - (i128)d.rad[i]}); ra = difS(r); } else { ra = "!"; for (int i = 0; i < 2 * NU; i++) ra += (i ? "," : "") + st(c.rad[i]); } d.rad = c.rad; E.finish(d, false); } c.HC = d.HC; for (int i = 0; i < 4; i++) c.A2[i] = d.A2[i];
    line += "\t" + best + ";" + ra; if (m.kind == 'T') line += ";" + si(c.K[0]) + "," + si(c.K[1]) + "," + si(c.K[2]) + "," + si(c.K[3]); }
  return true; }

static vector<string> split(const string &s, char c) { vector<string> o; size_t a = 0; for (;;) { size_t b = s.find(c, a); o.push_back(s.substr(a, b == string::npos ? b : b - a)); if (b == string::npos) return o; a = b + 1; } }
static vector<i128> nums(const string &s) { vector<i128> v; const char *p = s.c_str(); while (*p) { v.push_back(rd(p)); if (*p == ',') p++; } return v; }
template <int NU> static void decode(World &w, Module &m, const vector<string> &F) {
  Engine<NU> E(w.prog(m), hk(m)); for (size_t q = 7; q < F.size(); q++) { vector<string> f = split(F[q], ';'); if (f.size() < 7) die("line of " + m.name); Cert c; c.code = f[0]; c.s = setR(f[1]); size_t k = m.cs.size();
    if (!f[2].empty() && f[2][0] == '!') { auto v = nums(f[2].substr(1)); for (int t = 0; t < 3; t++) c.pc[t] = v.at(t), c.h[t] = v.at(t + 3); } else { if (!k) die("first box of " + m.name); foretell(m.cs[0], c.code, c.pc, c.h); if (!f[2].empty()) { auto v = nums(f[2]); for (int t = 0; t < 3; t++) c.pc[t] += v.at(t), c.h[t] += v.at(t + 3); } }
    vector<double> y0; if (f[3].empty()) { if (!k) die("first start of " + m.name); y0 = guess(m.cs[k - 1], c, NU); } else for (auto &x : split(f[3], ',')) y0.push_back(atof(x.c_str())); auto y = toY<NU>(y0); if (!E.series(c, y)) die("Newton fails in " + m.name + " certificate " + to_string(k)); difA(f[4], c.X); difA(f[5], c.Y); bool gv = !f[6].empty() && f[6][0] == '!';
    if (gv) { for (i128 x : nums(f[6].substr(1))) c.rad.push_back((u128)x); if (!E.finish(c, false)) die("hulls"); } else { if (!E.finish(c, true)) die("the check does not close in " + m.name + " certificate " + to_string(k)); if (!f[6].empty()) { vector<i128> v(2 * NU, 0); difA(f[6], v); for (int i = 0; i < 2 * NU; i++) c.rad[i] = (u128)((i128)c.rad[i] + v[i]); E.finish(c, false); } }
    if (m.kind == 'T') { auto v = nums(f.at(7)); for (int i = 0; i < 4; i++) c.K[i] = v.at(i); } m.cs.push_back(c); } }
static string fromLine(World &w, const string &l, string &name) { vector<string> F = split(l, '\t'); if (F.size() < 8) die("table line"); Module m; m.name = name = F[0]; m.ver = atoi(F[1].c_str()); m.tag = F[2]; m.k0 = atoi(F[3].c_str()); m.total = atoi(F[4].c_str()); m.mode = F[5].at(0); m.cls = F[5].at(1) - '0'; m.head = F[6]; m.kind = m.name.compare(7, 3, "KS.") == 0 ? 'S' : m.name.compare(7, 3, "KX.") == 0 ? 'X' : m.name.compare(7, 3, "KT.") == 0 ? 'T' : 'P'; if (m.kind == 'P') decode<11>(w, m, F); else if (m.kind == 'T') decode<16>(w, m, F); else decode<6>(w, m, F); return text(m); }

// SHA-256 (FIPS 180-4), for the way "sums"
static string sha256(const string &t) {
  static const uint32_t K[64] = {0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
  uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19}; string m = t; m += (char)0x80; while (m.size() % 64 != 56) m += (char)0; u64 n = (u64)t.size() * 8; for (int i = 7; i >= 0; i--) m += (char)(n >> (8 * i)); auto rr = [](uint32_t x, int k) { return (x >> k) | (x << (32 - k)); };
  for (size_t p = 0; p < m.size(); p += 64) { uint32_t w[64], a[8]; for (int i = 0; i < 16; i++) w[i] = (uint32_t)(uint8_t)m[p + 4 * i] << 24 | (uint32_t)(uint8_t)m[p + 4 * i + 1] << 16 | (uint32_t)(uint8_t)m[p + 4 * i + 2] << 8 | (uint8_t)m[p + 4 * i + 3]; for (int i = 16; i < 64; i++) w[i] = (rr(w[i - 2], 17) ^ rr(w[i - 2], 19) ^ (w[i - 2] >> 10)) + w[i - 7] + (rr(w[i - 15], 7) ^ rr(w[i - 15], 18) ^ (w[i - 15] >> 3)) + w[i - 16]; memcpy(a, h, 32);
    for (int i = 0; i < 64; i++) { uint32_t x = a[7] + (rr(a[4], 6) ^ rr(a[4], 11) ^ rr(a[4], 25)) + ((a[4] & a[5]) ^ (~a[4] & a[6])) + K[i] + w[i], y = (rr(a[0], 2) ^ rr(a[0], 13) ^ rr(a[0], 22)) + ((a[0] & a[1]) ^ (a[0] & a[2]) ^ (a[1] & a[2])); for (int j = 7; j > 0; j--) a[j] = a[j - 1]; a[4] += x; a[0] = x + y; } for (int i = 0; i < 8; i++) h[i] += a[i]; }
  char o[65]; for (int i = 0; i < 8; i++) snprintf(o + 8 * i, 9, "%08x", h[i]); return o; }

static string slurp(const string &f) { ifstream i(f, ios::binary); if (!i) die("cannot read " + f); return string((istreambuf_iterator<char>(i)), istreambuf_iterator<char>()); }
int main(int argc, char **argv) {
  if (argc < 5 && !(argc == 3 && string(argv[1]) == "pipe") && !(argc == 4 && string(argv[1]) == "sums")) { fprintf(stderr, "root_certificates write PROGDIR TABLE OUT [MODULE]\nroot_certificates read PROGDIR LIST TABLE LEFT\n"); return 2; } init(); World w; w.dir = argv[2]; string mode = argv[1], l;
  if (mode == "write") { ifstream t(argv[3]); if (!t) die("no table"); string only = argc > 5 ? argv[5] : ""; long n = 0; while (getline(t, l)) { if (l.empty() || l[0] == '#') continue; if (!only.empty() && l.compare(0, l.find('\t'), only) != 0) continue; string name, x = fromLine(w, l, name), f = argv[4]; for (size_t a = 0;;) { size_t b = name.find('.', a); mkdir(f.c_str(), 0777); f += "/" + name.substr(a, b == string::npos ? b : b - a); if (b == string::npos) break; a = b + 1; } f += ".lean"; ofstream o(f, ios::binary); o << x; if (!o.flush()) die("cannot write " + f); n++; } if (!n) die("no such module in the table"); return 0; }
  if (mode == "sums") { ifstream t(argv[3]); istream &in = string(argv[3]) == "-" ? cin : t; if (!in) die("no table"); while (getline(in, l)) { if (l.empty() || l[0] == '#') continue; string name, x = fromLine(w, l, name); printf("%s\t%s\t%zu\n", name.c_str(), sha256(x).c_str(), x.size()); fflush(stdout); } return 0; }
  if (mode == "pipe") { while (getline(cin, l)) { size_t a = l.find('\t'); if (a == string::npos) die("frame"); string name = l.substr(0, a), t((size_t)atoll(l.c_str() + a + 1), 0), line, why; if (!cin.read(&t[0], t.size())) die("short frame"); Module m; bool ok = parse(t, name, m); if (!ok) why = "form"; else { ok = m.kind == 'P' ? encode<11>(w, m, line, why) : m.kind == 'T' ? encode<16>(w, m, line, why) : encode<6>(w, m, line, why); if (ok && text(m) != t) ok = false, why = "text differs"; } printf("%s\n", ok ? line.c_str() : ("BAD\t" + name + "\t" + why).c_str()); fflush(stdout); } return 0; }
  if (mode != "read" || argc < 6) return 2; ifstream li(argv[3]); FILE *o = fopen(argv[4], "w"), *e = fopen(argv[5], "w"); if (!li || !o || !e) die("files"); long good = 0, bad = 0;
  while (getline(li, l)) { size_t a = l.find('\t'); string name = l.substr(0, a), t = slurp(l.substr(a + 1)), line, why; Module m; bool ok = parse(t, name, m); if (!ok) why = "form"; else { ok = m.kind == 'P' ? encode<11>(w, m, line, why) : m.kind == 'T' ? encode<16>(w, m, line, why) : encode<6>(w, m, line, why); if (ok) { string x = text(m); if (x != t) { ok = false; size_t i = 0; while (i < x.size() && i < t.size() && x[i] == t[i]) i++; why = "text differs at " + to_string(i) + ": " + t.substr(i, 40) + " | " + x.substr(i, 40); for (auto &ch : why) if (ch == '\n' || ch == '\t') ch = ' '; } else if (getenv("RC_TWICE")) { string n2; if (fromLine(w, line, n2) != t) ok = false, why = "the line gives another text"; } } }
    if (ok) fprintf(o, "%s\n", line.c_str()), good++; else fprintf(e, "%s\t%s\n", name.c_str(), why.c_str()), bad++; fflush(o); fflush(e); }
  printf("modules in the table %ld, left out %ld\n", good, bad); return 0; }

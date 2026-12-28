// fold_certificates.cpp: Lean modules W0AB.T0K, W0AB.T0K5, W0AB.C0K, W0AB.K (certificates that a polynomial system in three parameters has a root, a pair
// of roots or a cluster of roots near given Taylor polynomials over a whole box) out of a short table.
//
//   fold_certificates write PROGDIR TABLE OUT [MODULE]     the Lean texts of all lines of TABLE (or of one MODULE) below the folder OUT
//   fold_certificates sums  PROGDIR TABLE                  module and SHA-256 of its text for every line (TABLE = - : standard input); nothing is written
//   fold_certificates read  PROGDIR LIST TABLE LEFT        the other way: LIST = module TAB file with its Lean text [TAB SHA-256]; a line is kept only when the
//                                                          text made out of it is equal to the given text byte for byte, else LEFT names it
//
// WHAT A TABLE LINE HOLDS.  The words of the file between its certificates, and for each certificate: the name of the polynomial system, the degrees, the box
// (as differences to the box in the comment line above it), ONE approximate root at its centre (nine digits, or nothing where the certificate before it
// leads to it), and the places where a stored number differs from the computed one.  From these: Newton's method in double precision, then integer Taylor
// arithmetic (all products floor(c / 2^64) at every kept monomial) for the polynomials X of the unknowns, rounded to 2^-44, and the approximate inverse Y,
// rounded to 2^-34; the radii from the row sums of the check itself.  Where a file uses another check its radii and hulls stand in the line as they are.
//
// The integer arithmetic is the one of the Lean library (namespace MixTM5), so the hulls printed here are those that the kernel computes.
// Compile:  g++ -O3 -march=x86-64-v3 -ffp-contract=off -std=c++17 -o fold_certificates fold_certificates.cpp      (no library)
#include <bits/stdc++.h>
#include <sys/stat.h>
#include <unistd.h>
using namespace std;
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
static const double S64 = 18446744073709551616.;
[[noreturn]] static void die(const string &s) { fprintf(stderr, "fold_certificates: %s\n", s.c_str()); exit(2); }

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

static const int WT[13][2] = {{2, 3}, {3, 5}, {9, 13}, {19, 25}, {22, 36}, {41, 57}, {51, 71}, {78, 100}, {92, 118}, {114, 162}, {166, 196}, {221, 255}, {221, 261}};
static int width(const vector<i128> &v) { u128 m = 0; for (i128 x : v) m = max(m, ab(x)); int b = 0; while (m) b++, m >>= 1; return b + 2; }
static string setS(const Set &s) { if (s == Set()) return "A"; Set b; b.var = 'B'; if (s == b) return "B"; char o[96]; snprintf(o, sizeof o, "%d,%d,%d,%d,%d,%d,%d,%c", s.W, s.gR, s.gM, s.cD, s.yD, s.sx, s.sy, s.var); return o; }
static Set setR(const string &t) { Set s; if (t == "A") return s; if (t == "B") { s.var = 'B'; return s; } if (sscanf(t.c_str(), "%d,%d,%d,%d,%d,%d,%d,%c", &s.W, &s.gR, &s.gM, &s.cD, &s.yD, &s.sx, &s.sy, &s.var) != 8) die("settings " + t); return s; }
static string difS(const Dif &d) { string o; int l = -1; for (auto &x : d) { if (x.first != l + 1) o += "," + to_string(x.first - l - 1); o += x.second < 0 ? '-' : '+'; if (ab(x.second) != 1) o += st(ab(x.second)); l = x.first; } return o; }          // [,numbers passed over] sign [size, when not 1]
static void difA(const string &t, vector<i128> &v) { const char *p = t.c_str(); size_t l = 0; while (*p) { if (*p == ',') { u64 g = 0; p++; while (*p >= '0' && *p <= '9') g = g * 10 + (*p++ - '0'); l += g; } bool n = *p == '-'; if (!n && *p != '+') die("difference"); p++; i128 m = 1; if (*p >= '0' && *p <= '9') m = rd(p); if (l >= v.size()) die("difference outside"); v[l++] += n ? -m : m; } }
static vector<double> guess(const Cert &a, const Cert &c, int NU) { int n = nm(a.s.cD); double q[3], pw[3][MD + 1]; for (int t = 0; t < 3; t++) { q[t] = (double)(c.pc[t] - a.pc[t]) / (double)max((i128)1, a.h[t]); pw[t][0] = 1; for (int d = 1; d <= MD; d++) pw[t][d] = pw[t][d - 1] * q[t]; } vector<double> y; double u = ldexp(1., a.s.sx - 64); for (int i = 0; i < 2 * NU; i++) { double s = 0; for (int k = 0; k < n; k++) s += (double)a.X[(size_t)i * n + k] * (pw[0][mon[k][0]] * pw[1][mon[k][1]] * pw[2][mon[k][2]]); y.push_back(s * u); } return y; }
template <int NU> static array<cx, NU> toY(const vector<double> &v) { array<cx, NU> y; for (int i = 0; i < NU; i++) y[i] = {v[2 * i], v[2 * i + 1]}; return y; }
static vector<string> split(const string &s, char c) { vector<string> o; size_t a = 0; for (;;) { size_t b = s.find(c, a); o.push_back(s.substr(a, b == string::npos ? b : b - a)); if (b == string::npos) return o; a = b + 1; } }
static vector<i128> nums(const string &s) { vector<i128> v; const char *p = s.c_str(); while (*p) { v.push_back(rd(p)); if (*p == ',') p++; } return v; }
// ------------------------------------------------------------------ modules: the certificates c0, c1, .. of a text, and everything between them word for word
struct Mod { string name; vector<string> sk; vector<Cert> cs; vector<string> pn; vector<char> kd; };                    // sk: pieces of text before, between and behind the certificates
static int nuOf(char k) { return k == 'P' || k == 'p' ? 11 : k == 'q' ? 26 : 6; }                                        // P, S: radii and hulls are computed; p, s, q (26 unknowns): they stay word for word
static bool plainRad(char k) { return k == 'p' || k == 's' || k == 'q'; }
static string block(int q, const Cert &c, int NU, bool pl) {                 // the lines  def c<q>_pc .. def c<q>_A2
  string o; o.reserve(1 << 19); auto A = [&](const string &s) { o += s; o += '\n'; }; string nmx = "c" + to_string(q); const Set &s = c.s; int nx = nm(s.cD), ny = nm(s.yD), bx = width(c.X), by = width(c.Y); string W = to_string(s.W);
  auto ints = [&](const i128 *v, int n) { string s = "["; for (int i = 0; i < n; i++) s += (i ? ", " : "") + lit(v[i]); return s + "]"; }; auto nats = [&](const u128 *v, int n) { string s = "["; for (int i = 0; i < n; i++) s += (i ? ", " : "") + st(v[i]); return s + "]"; };
  A("def " + nmx + "_pc : List Int := " + ints(c.pc, 3)); A("def " + nmx + "_h : List Int := " + ints(c.h, 3)); A("def " + nmx + "_rR : List Nat := " + nats(&c.rad[0], NU)); A("def " + nmx + "_rI : List Nat := " + nats(&c.rad[NU], NU));
  auto two = [&](const i128 *v, int n, int b) { return "(" + dec(packN(v, n, b)) + ", " + dec(packN(v + n, n, b)) + ")"; };
  o += "def " + nmx + "_Xn : List (Nat × Nat) := ["; for (int i = 0; i < NU; i++) { if (i) o += ",\n "; o += two(&c.X[(size_t)i * 2 * nx], nx, bx); } A("]");
  A("noncomputable def " + nmx + "_X : List MixTM5.CT := " + nmx + "_Xn.map (ctN (pos " + W + " " + to_string(s.cD) + " " + to_string(WT[s.cD][0]) + " " + to_string(WT[s.cD][1]) + ") " + to_string(bx) + " " + to_string(s.sx) + ")");
  o += "def " + nmx + "_Yn : List (List (Nat × Nat)) := ["; for (int i = 0; i < NU; i++) { if (i) o += ",\n "; o += "["; for (int j = 0; j < NU; j++) { if (j) o += ", "; o += two(&c.Y[(size_t)(i * NU + j) * 2 * ny], ny, by); } o += "]"; } A("]");
  A("noncomputable def " + nmx + "_Y : List (List MixTM5.CT) := " + nmx + "_Yn.map fun row => row.map (ctN (pos " + W + " " + to_string(s.yD) + " " + to_string(WT[s.yD][0]) + " " + to_string(WT[s.yD][1]) + ") " + to_string(by) + " " + to_string(s.sy) + ")");
  if (pl) return o;
  o += "def " + nmx + "_HC : List HD45.PHD.HullDL := ["; for (size_t i = 0; i < c.HC.size(); i++) { auto &x = c.HC[i]; o += (i ? ", (" : "(") + si(x[0]) + ", " + lit(x[1]) + ", " + lit(x[2]) + ", 64, " + si(x[3]) + ", " + si(x[4]) + ")"; } A("]");
  A("def " + nmx + "_A2 : ℤ × ℤ × ℕ × ℕ × ℕ := (" + lit(c.A2[0]) + ", " + lit(c.A2[1]) + ", 64, " + si(c.A2[2]) + ", " + si(c.A2[3]) + ")"); return o; }
static string text(const Mod &m) { string o; for (size_t q = 0; q < m.cs.size(); q++) o += m.sk[q] + block((int)q, m.cs[q], nuOf(m.kd[q]), plainRad(m.kd[q])); return o + m.sk.back(); }

static bool parse(const string &t, const string &name, Mod &m, string &why) {
  m.name = name; const char *z = t.c_str(); size_t p = 0; auto after = [&](const string &w, size_t from) -> const char * { size_t q = t.find(w, from); return q == string::npos ? nullptr : z + q + w.size(); };
  for (int q = 0;; q++) { string n = "c" + to_string(q); size_t b = t.find("def " + n + "_pc : List Int := ", p); if (b == string::npos) break; if (b && t[b - 1] != '\n') { why = "form: start of a line"; return false; } Cert c;
    size_t th = t.find("theorem " + n + "_ok : ", b); if (th == string::npos) { why = "form: no theorem"; return false; } string l = t.substr(th, t.find('\n', th) - th); istringstream ss(l); vector<string> w; string x; while (ss >> x) w.push_back(x); if (w.size() < 12) return false; const string &ck = w[3]; char kd = ck == "checkPB" || ck == "checkPairHD2" ? 'P' : ck == "checkB" || ck == "checkS1" ? 'S' : '?'; if (kd == '?') { const char *rr = after("def " + n + "_rR : List Nat := [", b); if (!rr) { why = "form: " + ck; return false; } int k = 1; for (const char *s = rr; *s && *s != ']'; s++) k += *s == ','; kd = k == 6 ? 's' : k == 11 ? 'p' : k == 26 ? 'q' : '?'; if (kd == '?') { why = "form: " + ck; return false; } }
    size_t a2 = t.find((plainRad(kd) ? "noncomputable def " + n + "_Y : " : "def " + n + "_A2 : "), b); if (a2 == string::npos || a2 > th) { why = "form: no end of the numbers"; return false; } size_t e = t.find('\n', a2); if (e == string::npos) return false; e++;
    auto kn = [](const string &k) { size_t e = k.rfind('K'); return e == string::npos ? -1 : atoi(k.c_str() + e + 1); }; c.s.gR = kn(w[4]); c.s.gM = kn(w[5]); string pn; for (size_t i = 4; i + 1 < w.size(); i++) if (w[i].find("_lok") != string::npos && w[i + 1].find("_lok") == string::npos) { pn = w[i + 1]; break; } if (pn.empty() || c.s.gR < 0 || c.s.gR > MD || c.s.gM < 0 || c.s.gM > MD) { why = "form: kits"; return false; }
    const int NU = nuOf(kd); auto list = [&](const char *s, vector<i128> &v) { if (!s || *s != '[') return false; s++; while (*s != ']') { bool pa = *s == '('; if (pa) s++; v.push_back(rd(s)); if (pa) { if (*s != ')') return false; s++; } if (*s == ',') s++; while (*s == ' ') s++; } return true; };
    vector<i128> pc, hh, rR, rI; if (!list(after("def " + n + "_pc : List Int := ", b), pc) || !list(after("def " + n + "_h : List Int := ", b), hh) || !list(after("def " + n + "_rR : List Nat := ", b), rR) || !list(after("def " + n + "_rI : List Nat := ", b), rI)) { why = "form: lists"; return false; } if (pc.size() != 3 || hh.size() != 3 || (int)rR.size() != NU || (int)rI.size() != NU) { why = "form: lengths"; return false; }
    for (int i = 0; i < 3; i++) c.pc[i] = pc[i], c.h[i] = hh[i]; for (i128 x : rR) c.rad.push_back((u128)x); for (i128 x : rI) c.rad.push_back((u128)x);
    const char *xm = after("noncomputable def " + n + "_X : List MixTM5.CT := " + n + "_Xn.map (ctN (pos ", b), *ym = after("noncomputable def " + n + "_Y : List (List MixTM5.CT) := " + n + "_Yn.map fun row => row.map (ctN (pos ", b); int bx, by, w2, w3; if (!xm || !ym) { why = "form: X, Y"; return false; } if (sscanf(xm, "%d %d %d %d) %d %d)", &c.s.W, &c.s.cD, &w2, &w3, &bx, &c.s.sx) != 6) return false; if (sscanf(ym, "%d %d %d %d) %d %d)", &c.s.W, &c.s.yD, &w2, &w3, &by, &c.s.sy) != 6) return false; if (c.s.cD > MD || c.s.yD > MD || bx > 126 || by > 126) return false;
    int nx = nm(c.s.cD), ny = nm(c.s.yD); c.X.resize((size_t)NU * 2 * nx); c.Y.resize((size_t)NU * NU * 2 * ny);
    auto pairs = [&](const char *s, int cnt, int nn, int bb, i128 *o) { if (!s) return false; for (int i = 0; i < cnt; i++) for (int k = 0; k < 2; k++) { while (*s && (*s < '0' || *s > '9')) s++; if (!*s) return false; Big a = undec(s); if (!unpackN(a, nn, bb, o + (size_t)(2 * i + k) * nn)) return false; } return true; };
    if (!pairs(after("def " + n + "_Xn : List (Nat × Nat) := [", b), NU, nx, bx, c.X.data()) || !pairs(after("def " + n + "_Yn : List (List (Nat × Nat)) := [", b), NU * NU, ny, by, c.Y.data())) { why = "form: numbers"; return false; }
    m.sk.push_back(t.substr(p, b - p)); m.cs.push_back(c); m.pn.push_back(pn); m.kd.push_back(kd); p = e; }
  m.sk.push_back(t.substr(p)); if (m.cs.empty()) { why = "form: no certificate"; return false; } return true; }

// box foretold from the comment line in front of a certificate:  .. box lo0 hi0 lo1 hi1 lo2 hi2  (scale 2^80)
static void fore(const string &sk, i128 *v) { for (int t = 0; t < 6; t++) v[t] = 0; size_t a = sk.rfind(" box "); if (a == string::npos) return; const char *p = sk.c_str() + a + 5; i128 b[6]; for (int t = 0; t < 6; t++) { while (*p == ' ') p++; if (*p != '-' && (*p < '0' || *p > '9')) return; b[t] = rd(p); } for (int t = 0; t < 3; t++) { v[t] = (b[2 * t] + b[2 * t + 1]) >> 17; v[3 + t] = (b[2 * t + 1] - b[2 * t] + 131071) >> 17; } }
static string esc(const string &s, const string &name) { string o; for (size_t i = 0; i < s.size(); i++) { if (s.compare(i, name.size(), name) == 0) { o += "\\N"; i += name.size() - 1; } else if (s[i] == '\\') o += "\\\\"; else if (s[i] == '\n') o += "\\n"; else if (s[i] == '\t') o += "\\t"; else o += s[i]; } return o; }
static string unesc(const string &s, const string &name) { string o; for (size_t i = 0; i < s.size(); i++) { if (s[i] != '\\') { o += s[i]; continue; } char c = s[++i]; if (c == 'N') o += name; else if (c == 'n') o += '\n'; else if (c == 't') o += '\t'; else o += c; } return o; }
struct World { string dir; map<string, Prog> P; const Prog &prog(const string &pn, char kd) { auto it = P.find(pn); if (it == P.end()) it = P.emplace(pn, rdprog(dir + "/prog_" + pn + ".txt", nuOf(kd))).first; return it->second; } };

template <int NU> static bool enc1(World &w, Mod &m, size_t q, string &line, string &why, char &v) {
  Engine<NU> E(w.prog(m.pn[q], m.kd[q]), m.kd[q]); char b[64]; Cert &c = m.cs[q]; string best; size_t bl = (size_t)-1, cost = 0; vector<double> truth; int n = nm(c.s.cD); for (int i = 0; i < 2 * NU; i++) truth.push_back(ldexp((double)c.X[(size_t)i * n], c.s.sx - 64)); i128 f[6]; fore(m.sk[q], f); string bx; bool eq = true; for (int t = 0; t < 6; t++) { i128 d = (t < 3 ? c.pc[t] : c.h[t - 3]) - f[t]; eq &= d == 0; bx += (t ? "," : "") + si(d); } if (eq) bx.clear();
  bool near = q > 0 && m.pn[q] == m.pn[q - 1] && m.cs[q - 1].s.cD == c.s.cD, given = !near; char used = v; static int tested = 0;
  auto attempt = [&](char var, bool given) { Cert d; d.s = c.s; d.s.var = var; for (int t = 0; t < 3; t++) d.pc[t] = c.pc[t], d.h[t] = c.h[t]; string sy; vector<double> y0; if (!given) y0 = guess(m.cs[q - 1], c, NU); else for (int i = 0; i < 2 * NU; i++) { snprintf(b, sizeof b, "%.9g", truth[i]); sy += (i ? "," : "") + string(b); y0.push_back(atof(b)); }
    auto y = toY<NU>(y0); if (!E.series(d, y)) return false; for (int i = 0; i < NU; i++) if (!(fabs(y[i].r - truth[2 * i]) + fabs(y[i].i - truth[2 * i + 1]) < 1e-6 * (1 + fabs(truth[2 * i]) + fabs(truth[2 * i + 1])))) return false; Dif dx, dy; for (size_t i = 0; i < c.X.size(); i++) if (c.X[i] != d.X[i]) dx.push_back({(int)i, c.X[i] - d.X[i]}); for (size_t i = 0; i < c.Y.size(); i++) if (c.Y[i] != d.Y[i]) dy.push_back({(int)i, c.Y[i] - d.Y[i]});
    string t = setS(d.s) + ";" + bx + ";" + sy + ";" + difS(dx) + ";" + difS(dy); if (t.size() < bl) { bl = t.size(); best = t; cost = difS(dx).size() + difS(dy).size(); used = var; } return true; };
  if (!attempt(v, given) && !given) given = true, attempt(v, true); if (bl == (size_t)-1 || (cost > 40 && tested < 6)) { tested++; char o = v == 'A' ? 'B' : 'A'; size_t c0 = cost; bool had = bl != (size_t)-1; attempt(o, given); if (used == o && (!had || cost * 10 < c0 * 9)) v = o; } if (bl == (size_t)-1) { why = "no start leads to certificate " + to_string(q); return false; }
  if (plainRad(m.kd[q])) { string ra = "!"; for (int i = 0; i < 2 * NU; i++) ra += (i ? "," : "") + st(c.rad[i]); line += "\t" + esc(m.sk[q], m.name) + "\t" + string(1, m.kd[q]) + m.pn[q] + ";" + best + ";" + ra; return true; }
  Cert d = c; bool ok = E.finish(d, true); string ra; if (!ok || d.rad != c.rad) { if (ok) { Dif r; for (int i = 0; i < 2 * NU; i++) if (c.rad[i] != d.rad[i]) r.push_back({i, (i128)c.rad[i] - (i128)d.rad[i]}); ra = difS(r); } else { ra = "!"; for (int i = 0; i < 2 * NU; i++) ra += (i ? "," : "") + st(c.rad[i]); } d.rad = c.rad; E.finish(d, false); } c.HC = d.HC; for (int i = 0; i < 4; i++) c.A2[i] = d.A2[i]; line += "\t" + esc(m.sk[q], m.name) + "\t" + string(1, m.kd[q]) + m.pn[q] + ";" + best + ";" + ra; return true; }
static bool encode(World &w, Mod &m, string &line, string &why) { static char v = 'A'; line = m.name; for (size_t q = 0; q < m.cs.size(); q++) if (!(nuOf(m.kd[q]) == 11 ? enc1<11>(w, m, q, line, why, v) : nuOf(m.kd[q]) == 26 ? enc1<26>(w, m, q, line, why, v) : enc1<6>(w, m, q, line, why, v))) return false; line += "\t" + esc(m.sk.back(), m.name); return true; }

template <int NU> static void dec1(World &w, Mod &m, const vector<string> &f) { size_t k = m.cs.size(); Engine<NU> E(w.prog(m.pn[k], m.kd[k]), m.kd[k]); Cert c; c.s = setR(f[1]); i128 g[6]; fore(m.sk[k], g); if (!f[2].empty()) { auto v = nums(f[2]); for (int t = 0; t < 6; t++) g[t] += v.at(t); } for (int t = 0; t < 3; t++) c.pc[t] = g[t], c.h[t] = g[3 + t];
  vector<double> y0; if (f[3].empty()) { if (!k) die("first start of " + m.name); y0 = guess(m.cs[k - 1], c, NU); } else for (auto &x : split(f[3], ',')) y0.push_back(atof(x.c_str())); auto y = toY<NU>(y0); if (!E.series(c, y)) die("Newton fails in " + m.name + " certificate " + to_string(k)); difA(f[4], c.X); difA(f[5], c.Y); bool gv = !f[6].empty() && f[6][0] == '!';
  if (gv) { for (i128 x : nums(f[6].substr(1))) c.rad.push_back((u128)x); if (!plainRad(m.kd[k]) && !E.finish(c, false)) die("hulls"); } else { if (!E.finish(c, true)) die("the check does not close in " + m.name + " certificate " + to_string(k)); if (!f[6].empty()) { vector<i128> v(2 * NU, 0); difA(f[6], v); for (int i = 0; i < 2 * NU; i++) c.rad[i] = (u128)((i128)c.rad[i] + v[i]); E.finish(c, false); } } m.cs.push_back(c); }
static string fromLine(World &w, const string &l, string &name) { vector<string> F = split(l, '\t'); if (F.size() < 4) die("table line"); Mod m; m.name = name = F[0]; for (size_t i = 1; i + 1 < F.size(); i += 2) { vector<string> f = split(F[i + 1], ';'); if (f.size() < 7) die("line of " + name); m.sk.push_back(unesc(F[i], name)); m.kd.push_back(f[0].at(0)); m.pn.push_back(f[0].substr(1)); if (nuOf(m.kd.back()) == 11) dec1<11>(w, m, f); else if (nuOf(m.kd.back()) == 26) dec1<26>(w, m, f); else dec1<6>(w, m, f); } m.sk.push_back(unesc(F.back(), name)); return text(m); }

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
  if (argc < 4) { fprintf(stderr, "write PROGDIR TABLE OUT [MODULE or @FILE_OF_NAMES]\nread PROGDIR LIST TABLE LEFT\nsums PROGDIR TABLE\n"); return 2; } init(); World w; w.dir = argv[2]; string mode = argv[1], l;
  if (mode == "write") { ifstream t(argv[3]); if (!t || argc < 5) die("no table"); string only = argc > 5 ? argv[5] : ""; set<string> some; if (only[0] == '@') { ifstream q(only.substr(1)); string s; while (getline(q, s)) some.insert(s); if (some.empty()) die("no names"); } long n = 0; while (getline(t, l)) { if (l.empty() || l[0] == '#') continue; if (!only.empty() && (only[0] != '@' ? l.compare(0, l.find('\t'), only) != 0 : !some.count(l.substr(0, l.find('\t'))))) continue; string name, x = fromLine(w, l, name), f = argv[4]; for (size_t a = 0;;) { size_t b = name.find('.', a); mkdir(f.c_str(), 0777); f += "/" + name.substr(a, b == string::npos ? b : b - a); if (b == string::npos) break; a = b + 1; } f += ".lean"; string part = f + ".part" + to_string((long)getpid()); { ofstream o(part, ios::binary); o << x; if (!o.flush()) die("cannot write " + part); } if (rename(part.c_str(), f.c_str())) die("cannot write " + f); n++; some.erase(name); } for (auto &s : some) fprintf(stderr, "no such module: %s\n", s.c_str()); if (!some.empty()) return 1; if (!n) die("no such module in the table"); return 0; }
  if (mode == "sums") { ifstream t(argv[3]); istream &in = string(argv[3]) == "-" ? cin : t; if (!in) die("no table"); while (getline(in, l)) { if (l.empty() || l[0] == '#') continue; string name, x = fromLine(w, l, name); printf("%s\t%s\n", name.c_str(), sha256(x).c_str()); fflush(stdout); } return 0; }
  if (mode != "read" || argc < 6) return 2; ifstream li(argv[3]); FILE *o = fopen(argv[4], "w"), *e = fopen(argv[5], "w"); if (!li || !o || !e) die("files"); long good = 0, bad = 0;
  while (getline(li, l)) { size_t a = l.find('\t'), a2 = l.find('\t', a + 1); string name = l.substr(0, a), t = slurp(l.substr(a + 1, a2 == string::npos ? a2 : a2 - a - 1)), sum = a2 == string::npos ? "" : l.substr(a2 + 1), line, why; Mod m; bool ok = sum.empty() || sha256(t) == sum; if (!ok) why = "the text has another sum than the list"; else { ok = parse(t, name, m, why); if (ok) ok = encode(w, m, line, why); if (ok && text(m) != t) { ok = false; string x = text(m); size_t i = 0; while (i < x.size() && i < t.size() && x[i] == t[i]) i++; why = "text differs at " + to_string(i) + ": " + t.substr(i, 40) + " | " + x.substr(i, 40); } if (ok && getenv("RC_TWICE")) { string n2; if (fromLine(w, line, n2) != t) ok = false, why = "the line gives another text"; } } for (auto &ch : why) if (ch == '\n' || ch == '\t') ch = ' ';
    if (ok) fprintf(o, "%s\n", line.c_str()), good++; else fprintf(e, "%s\t%s\n", name.c_str(), why.c_str()), bad++; fflush(o); fflush(e); }
  printf("modules in the table %ld, left out %ld\n", good, bad); return 0; }

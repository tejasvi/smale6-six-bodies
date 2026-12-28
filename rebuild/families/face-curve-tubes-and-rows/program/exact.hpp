// exact.hpp: the whole-number arithmetic of the Lean check, digit by digit: Taylor models in three letters, digits at scale 2^-64, an error e and a bound bd beside them.
// Same operations and roundings as the Lean functions (keep = floor by 2^64 of each kept digit of a product; four-product complex multiplication; error of the cut part from the sizes by degree).
#pragma once
struct U256 { u128 lo = 0, hi = 0; void add(u128 v) { u128 t = lo + v; if (t < lo) hi++; lo = t; } void mul(u128 x, u128 y) { u64 xl = (u64)x, xh = (u64)(x >> 64), yl = (u64)y, yh = (u64)(y >> 64); u128 a = (u128)xl * yl, b = (u128)xh * yl, c = (u128)xl * yh, d = (u128)xh * yh; add(a); u128 m = b << 64; add(m); m = c << 64; add(m); hi += (b >> 64) + (c >> 64) + d; }
  u128 ceil64() const { U256 t = *this; t.add((((u128)1) << 64) - 1); if (t.hi >> 64) throw Bad{"error too large"}; return (t.lo >> 64) | (t.hi << 64); } bool below(int bits) const { return bits > 128 ? (hi >> (bits - 128)) == 0 : hi == 0 && (bits == 128 || (lo >> bits) == 0); } };
struct Kit { int D, w, n; };
struct Tm { vector<i128> d; u128 e = 0, bd = 0; }; struct Ct { Tm r, i; };
static const int GX = 10; static vector<Mono> MX; static vector<Pr> PX[286]; static int NX[GX + 2]; static map<array<int,3>, int> IX; static vector<int> DG;
static void bigtables() { for (int d = 0; d <= GX; d++) { NX[d] = MX.size(); for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { IX[{a, b, d - a - b}] = MX.size(); MX.push_back({{a, b, d - a - b}}); DG.push_back(d); } } NX[GX + 1] = MX.size();
  for (size_t i = 0; i < MX.size(); i++) for (size_t j = 0; j < MX.size(); j++) if (DG[i] + DG[j] <= GX) PX[IX[{MX[i].a[0] + MX[j].a[0], MX[i].a[1] + MX[j].a[1], MX[i].a[2] + MX[j].a[2]}]].push_back({(short)i, (short)j}); }
static Kit kit(int D, int w) { return {D, w, NX[D + 1]}; }
static inline u128 ab(i128 v) { return v < 0 ? -(u128)v : (u128)v; }
static u128 l1(const Tm &x, int a, int b) { u128 s = 0; for (int k = a; k < b; k++) s += ab(x.d[k]); return s; }
static u128 mag(const Kit &K, const Tm &x) { return l1(x, 0, K.n) + x.e; }
static void guard(const Kit &K, u128 b) { if (K.w - 1 < 128 && (b >> (K.w - 1))) throw Bad{"guard"}; }
static inline i128 sm(i128 v) { if (v >= ((i128)1 << 125) || v <= -((i128)1 << 125)) throw Bad{"digit too large"}; return v; }
static Tm tzero(const Kit &K) { Tm z; z.d.assign(K.n, 0); return z; }
static Tm tadd(const Kit &K, const Tm &x, const Tm &y, int s) { Tm z; guard(K, x.bd + y.bd); z.d.resize(K.n); for (int k = 0; k < K.n; k++) z.d[k] = sm(s > 0 ? x.d[k] + y.d[k] : x.d[k] - y.d[k]); z.e = x.e + y.e; z.bd = x.bd + y.bd; return z; }
static Ct cadd(const Kit &K, const Ct &x, const Ct &y, int s = 1) { return {tadd(K, x.r, y.r, s), tadd(K, x.i, y.i, s)}; }
static Tm tconst(const Kit &K, i128 v) { Tm z = tzero(K); z.d[0] = v; z.bd = ab(v); guard(K, z.bd); return z; }
static Ct ccst(const Kit &K, i128 a, i128 b) { return {tconst(K, a << 64), tconst(K, b << 64)}; }
static Tm tdy(const Kit &K, i128 k, int e) { if (e <= 64) return tconst(K, k << (64 - e)); Tm z = tconst(K, (k << 64) >> e); z.e = 1; return z; }
static Ct cdy(const Kit &K, i128 a, i128 b, int e) { return {tdy(K, a, e), tdy(K, b, e)}; }
static Tm tlin(const Kit &K, i128 c, i128 h, int ax) { Tm z = tzero(K); z.d[0] = c; z.bd = ab(c) + ab(h); guard(K, z.bd); array<int,3> t = {ax == 0, ax == 1, ax == 2}; z.d[IX[t]] += h; return z; }
static Tm tneg(const Tm &x) { Tm z = x; for (i128 &v : z.d) v = -v; return z; }
static Tm tscale(const Kit &K, i128 v, const Tm &x) { Tm z; U256 g; g.mul(x.bd, ab(v)); if (!g.below(K.w - 1)) throw Bad{"guard"}; z.d.resize(K.n); for (int k = 0; k < K.n; k++) z.d[k] = sm(x.d[k] * v); z.e = x.e * ab(v); z.bd = x.bd * ab(v); return z; }
static Ct ckmul(const Kit &K, const Ct &x, i128 a, i128 b) { if (b == 0) return {tscale(K, a, x.r), tscale(K, a, x.i)}; if (a == 0) return {tneg(tscale(K, b, x.i)), tscale(K, b, x.r)}; return {tadd(K, tscale(K, a, x.r), tscale(K, b, x.i), -1), tadd(K, tscale(K, a, x.i), tscale(K, b, x.r), 1)}; }
// floor by 2^64 of the kept digits of x * y
static void keepmul(const Kit &K, const i128 *x, const i128 *y, i128 *o) { for (int t = 0; t < K.n; t++) { u128 a0 = 0, a1 = 0; i128 a2 = 0; for (const Pr &p : PX[t]) { i128 X = x[p.i], Y = y[p.j]; if (!X || !Y) continue; u64 xl = (u64)X, yl = (u64)Y; i64 xh = (i64)(X >> 64), yh = (i64)(Y >> 64); u128 ll = (u128)xl * yl; i128 c1 = (i128)xh * (i128)(u128)yl, c2 = (i128)yh * (i128)(u128)xl; a0 += (u64)ll; a1 += (u64)(ll >> 64); a1 += (u64)c1; a1 += (u64)c2; a2 += (c1 >> 64) + (c2 >> 64) + (i128)xh * yh; }
    a1 += a0 >> 64; i128 h = a2 + (i128)(a1 >> 64); if (h >= ((i128)1 << 60) || h <= -((i128)1 << 60)) throw Bad{"digit too large"}; o[t] = (h << 64) | (i128)(u128)(u64)a1; } }
static void sizes(const Kit &K, const Tm &x, u128 *s) { for (int d = 0; d <= K.D; d++) s[d] = l1(x, NX[d], NX[d + 1]); }
static Ct cmul(const Kit &K, const Ct &x, const Ct &y) {
  const Tm &a = x.r, &b = x.i, &c = y.r, &d = y.i; { U256 g; g.mul(2 * (a.bd + b.bd), c.bd + d.bd); if (!g.below(K.w - 1)) throw Bad{"guard"}; } int n = K.n; thread_local vector<i128> s, p, q, k1, k2, k3; s.resize(n); p.resize(n); q.resize(n); k1.resize(n); k2.resize(n); k3.resize(n);
  for (int k = 0; k < n; k++) { s[k] = a.d[k] + b.d[k]; p[k] = c.d[k] + d.d[k]; q[k] = d.d[k] - c.d[k]; } keepmul(K, c.d.data(), s.data(), k1.data()); keepmul(K, b.d.data(), p.data(), k2.data()); keepmul(K, a.d.data(), q.data(), k3.data());
  Ct o; o.r.d.resize(n); o.i.d.resize(n); for (int k = 0; k < n; k++) { o.r.d[k] = sm(k1[k] - k2[k]); o.i.d[k] = sm(k1[k] + k3[k]); } o.r.bd = l1(o.r, 0, n); o.i.bd = l1(o.i, 0, n);
  u128 A[GX + 2], B[GX + 2], C_[GX + 2], D_[GX + 2]; sizes(K, a, A); sizes(K, b, B); sizes(K, c, C_); sizes(K, d, D_); auto tot = [&](u128 *v) { u128 z = 0; for (int i = 0; i <= K.D; i++) z += v[i]; return z; }; u128 na = tot(A), nb = tot(B), nc = tot(C_), nd = tot(D_);
  auto cut = [&](U256 &z, u128 *u, u128 *v) { u128 tail = 0; for (int i = 0; i < K.D; i++) { tail += v[K.D - i]; z.mul(u[i + 1], tail); } }; u128 plus = 2 * (u128)n;
  { U256 z; z.mul(na, c.e); z.mul(nc, a.e); z.mul(nb, d.e); z.mul(nd, b.e); z.mul(a.e, c.e); z.mul(b.e, d.e); cut(z, A, C_); cut(z, B, D_); o.r.e = z.ceil64() + plus; } { U256 z; z.mul(na, d.e); z.mul(nd, a.e); z.mul(nb, c.e); z.mul(nc, b.e); z.mul(a.e, d.e); z.mul(b.e, c.e); cut(z, A, D_); cut(z, B, C_); o.i.e = z.ceil64() + plus; } return o; }
static Tm tcast(const Kit &S, const Kit &K, const Tm &x) { guard(K, x.bd); Tm z = tzero(K); int n = min(S.n, K.n); for (int k = 0; k < n; k++) z.d[k] = x.d[k]; z.e = x.e + l1(x, n, S.n); z.bd = x.bd; return z; }
static Ct ccast(const Kit &S, const Kit &K, const Ct &x) { return {tcast(S, K, x.r), tcast(S, K, x.i)}; }
static Tm tsan(const Kit &K, const Tm &x) { Tm z = x; for (i128 v : x.d) if (K.w - 11 < 127 && (ab(v) >> (K.w - 11))) throw Bad{"digit too large"}; z.e = 0; z.bd = l1(x, 0, K.n); return z; }
static Ct csan(const Kit &K, const Ct &x) { return {tsan(K, x.r), tsan(K, x.i)}; }
static Ct fromlist(const Kit &K, const i128 *r, const i128 *i) { Ct z{tzero(K), tzero(K)}; for (int k = 0; k < K.n; k++) { z.r.d[k] = r[k]; z.i.d[k] = i[k]; } return z; }
// ---- the check of a tube: magnitudes A (2 nu) and B (2 nu x 2 nu)
typedef vector<unique_ptr<Ct>> SL;                              // slopes, empty = zero
static unique_ptr<Ct> up(Ct &&x) { return make_unique<Ct>(move(x)); }
static void magnitudes(const Prog &P, const Tube &T, int gR, int gM, int W, const vector<i128> &rR, const vector<i128> &rI, vector<u128> &A, vector<vector<u128>> &B) {
  int nu = P.nu; Kit R = kit(gR, W), M = kit(gM, W), KC = kit(T.cd, W), KY = kit(T.yd, W); vector<Ct> XR, YR; for (int j = 0; j < nu; j++) XR.push_back(csan(R, ccast(KC, R, fromlist(KC, &T.X[2 * j * KC.n], &T.X[(2 * j + 1) * KC.n])))); for (int j = 0; j < nu * nu; j++) YR.push_back(csan(R, ccast(KY, R, fromlist(KY, &T.Y[2 * j * KY.n], &T.Y[(2 * j + 1) * KY.n]))));
  auto env = [&](const Kit &K, int i) { return i < 3 ? Ct{tlin(K, T.pc[i], T.h[i], i), tzero(K)} : Ct(); };
  { vector<Ct> V; for (const Ins &t : P.ins) { switch (t.o) { case 'v': V.push_back(t.a < 3 ? env(R, t.a) : XR[t.a - 3]); break; case 'c': V.push_back(ccst(R, t.n, t.m)); break; case 'd': V.push_back(cdy(R, t.n, t.m, t.e)); break; case 'a': V.push_back(cadd(R, V[t.a], V[t.b])); break; case 's': V.push_back(cadd(R, V[t.a], V[t.b], -1)); break; case 'm': V.push_back(cmul(R, V[t.a], V[t.b])); break; case 'n': V.push_back({tneg(V[t.a].r), tneg(V[t.a].i)}); break; case 'k': V.push_back(ckmul(R, V[t.a], t.n, t.m)); break; case 'p': { Ct q = V[t.a]; for (int z = 1; z < t.b; z++) q = cmul(R, q, V[t.a]); V.push_back(move(q)); break; } } }
    A.assign(2 * nu, 0); for (int a = 0; a < nu; a++) { Ct s{tzero(R), tzero(R)}; for (int j = 0; j < nu; j++) s = cadd(R, s, cmul(R, YR[a * nu + j], V[P.out[j]])); A[a] = mag(R, s.r); A[nu + a] = mag(R, s.i); } }
  vector<Ct> V; vector<SL> S; for (const Ins &t : P.ins) { SL s(nu); switch (t.o) {
      case 'v': if (t.a < 3) V.push_back(env(M, t.a)); else { Ct x = ccast(R, M, XR[t.a - 3]); x.r.e += (u128)rR[t.a - 3]; x.i.e += (u128)rI[t.a - 3]; V.push_back(move(x)); s[t.a - 3] = up(ccst(M, 1, 0)); } break;
      case 'c': V.push_back(ccst(M, t.n, t.m)); break; case 'd': V.push_back(cdy(M, t.n, t.m, t.e)); break;
      case 'a': case 's': { int g = t.o == 'a' ? 1 : -1; V.push_back(cadd(M, V[t.a], V[t.b], g)); for (int j = 0; j < nu; j++) { const auto &x = S[t.a][j], &y = S[t.b][j]; if (x && y) s[j] = up(cadd(M, *x, *y, g)); else if (x) s[j] = up(Ct(*x)); else if (y) s[j] = g > 0 ? up(Ct(*y)) : up(Ct{tneg(y->r), tneg(y->i)}); } break; }
      case 'm': { V.push_back(cmul(M, V[t.a], V[t.b])); for (int j = 0; j < nu; j++) { const auto &x = S[t.a][j], &y = S[t.b][j]; if (x && y) s[j] = up(cadd(M, cmul(M, V[t.a], *y), cmul(M, *x, V[t.b]))); else if (y) s[j] = up(cmul(M, V[t.a], *y)); else if (x) s[j] = up(cmul(M, *x, V[t.b])); } break; }
      case 'n': V.push_back({tneg(V[t.a].r), tneg(V[t.a].i)}); for (int j = 0; j < nu; j++) if (S[t.a][j]) s[j] = up(Ct{tneg(S[t.a][j]->r), tneg(S[t.a][j]->i)}); break;
      case 'k': V.push_back(ckmul(M, V[t.a], t.n, t.m)); for (int j = 0; j < nu; j++) if (S[t.a][j]) s[j] = up(ckmul(M, *S[t.a][j], t.n, t.m)); break;
      case 'p': { Ct q = V[t.a]; for (int z = 0; z < t.b - 2; z++) q = cmul(M, q, V[t.a]); Ct mq = ckmul(M, q, t.b, 0); V.push_back(cmul(M, q, V[t.a])); for (int j = 0; j < nu; j++) if (S[t.a][j]) s[j] = up(cmul(M, mq, *S[t.a][j])); break; } } S.push_back(move(s)); }
  vector<Ct> YM; for (const Ct &y : YR) YM.push_back(ccast(R, M, y)); vector<vector<u128>> m0(nu, vector<u128>(nu)), m1 = m0; for (int a = 0; a < nu; a++) for (int b = 0; b < nu; b++) { Ct s = ccst(M, a == b, 0); for (int j = 0; j < nu; j++) if (S[P.out[j]][b]) s = cadd(M, s, cmul(M, YM[a * nu + j], *S[P.out[j]][b]), -1); m0[a][b] = mag(M, s.r); m1[a][b] = mag(M, s.i); }
  B.clear(); for (int a = 0; a < nu; a++) { auto r = m0[a]; r.insert(r.end(), m1[a].begin(), m1[a].end()); B.push_back(r); } for (int a = 0; a < nu; a++) { auto r = m1[a]; r.insert(r.end(), m0[a].begin(), m0[a].end()); B.push_back(r); } }
// ---- narrow rows: the eleven models of a tube on a window (centre and half width of sigma, rho, u)
struct Dc { i128 n, m; int e; };
static Ct horner(const Kit &K, const Ct &S, const vector<Dc> &c) { Ct R{tzero(K), tzero(K)}; for (int k = (int)c.size() - 1; k >= 0; k--) R = cadd(K, cmul(K, R, S), cdy(K, c[k].n, c[k].m, c[k].e)); return R; }
static Tm layer(const Kit &K, const Tm &x, int ax, int l) { Tm z = tzero(K); for (int k = 0; k < K.n; k++) if (MX[k].a[ax] == l) { array<int,3> t = {MX[k].a[0], MX[k].a[1], MX[k].a[2]}; t[ax] = 0; z.d[IX[t]] = x.d[k]; } z.bd = l1(z, 0, K.n); return z; }
static Ct shear(const Kit &K, int ax, const Tm &P, const Ct &z) { Ct R{layer(K, z.r, ax, K.D), layer(K, z.i, ax, K.D)}, p{P, tzero(K)}; for (int m = K.D - 1; m >= 0; m--) R = cadd(K, cmul(K, R, p), Ct{layer(K, z.r, ax, m), layer(K, z.i, ax, m)}); R.r.e += z.r.e; R.i.e += z.i.e; return R; }
static vector<Ct> level1(const Tube &T, const vector<i128> &rR, const vector<i128> &rI, const vector<i128> &W, const vector<Dc> cv[3], int D2, int wd) {
  Kit K = kit(7, wd), K10 = kit(10, wd), KC = kit(T.cd, wd), K2 = kit(D2, wd); const int KE = 40; i128 one = (i128)1 << (64 + KE); i128 kn[3]; u128 e = 0; for (int t = 0; t < 3; t++) { kn[t] = (one + T.h[t] / 2) / T.h[t]; u128 r = ab(one - kn[t] * T.h[t]); r = (r + (((u128)1 << KE) - 1)) >> KE; e = max(e, r); }
  auto scaled = [&](const Tm &Y, i128 k) { Tm q = cmul(K, Ct{Y, tzero(K)}, cdy(K, k, 0, KE)).r; q.e += e; return q; }; Ct sg{tlin(K, W[0], W[1], 0), tzero(K)}; Tm P[3] = {scaled(tlin(K, W[0] - T.pc[0], W[1], 0), kn[0]), scaled(tadd(K, tlin(K, W[2] - T.pc[1], W[3], 1), horner(K, sg, cv[0]).r, -1), kn[1]), scaled(tadd(K, tlin(K, W[4] - T.pc[2], W[5], 2), horner(K, sg, cv[1]).r, -1), kn[2])};
  vector<Ct> z; for (int j = 0; j < 11; j++) { Ct w = csan(K10, ccast(KC, K10, fromlist(KC, &T.X[2 * j * KC.n], &T.X[(2 * j + 1) * KC.n]))); w = ccast(K10, K, w); w.r.e += (u128)rR[j]; w.i.e += (u128)rI[j]; for (int a = 0; a < 3; a++) w = shear(K, a, P[a], w); z.push_back(move(w)); }
  Ct H = cmul(K, z[0], cdy(K, 1, 0, 1)); vector<Ct> L; L.push_back(cadd(K, cmul(K, H, H), z[1], -1)); L.push_back(z[2]); for (int j = 3; j < 11; j += 2) { L.push_back(cadd(K, z[j], cmul(K, z[j + 1], H))); L.push_back(z[j + 1]); } L.push_back(cadd(K, horner(K, sg, cv[2]), H)); for (Ct &x : L) x = ccast(K, K2, x); return L; }

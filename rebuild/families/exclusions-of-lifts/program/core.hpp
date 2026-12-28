// core.hpp : exact whole-number arithmetic of the certificates: polynomials in three small parameters with coefficients k / 2^64, truncated by total degree,
// products rounded down coefficient by coefficient; the Newton step of a zero of six equations in six complex unknowns, and the same in plain double numbers for the start.
#pragma once
#include <cstdint>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <string>
#include <vector>
#include <array>
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t s64; using std::string; using std::vector;
static const int MAXD = 8, NM = 165;                                    // monomials of total degree <= 8
static int NMON[MAXD + 1];                                              // number of monomials of degree <= d
static int MDEG[NM], MEXP[NM][3], MIDX[MAXD + 1][MAXD + 1][MAXD + 1]; static uint8_t PRD[NM][NM];
static void init_monos() {
    static bool done = false; if (done) return; done = true; int n = 0;
    for (int d = 0; d <= MAXD; d++) { for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { MEXP[n][0] = d - i; MEXP[n][1] = i - j; MEXP[n][2] = j; MDEG[n] = d; MIDX[d - i][i - j][j] = n; n++; } NMON[d] = n; }
    for (int a = 0; a < NM; a++) for (int b = 0; b < NM; b++) if (MDEG[a] + MDEG[b] <= MAXD) PRD[a][b] = (uint8_t)MIDX[MEXP[a][0] + MEXP[b][0]][MEXP[a][1] + MEXP[b][1]][MEXP[a][2] + MEXP[b][2]];
}
static thread_local bool OVER = false;                                  // a number left the range in which this arithmetic is exact: the caller gives up
struct P { int dg = 0; u128 bd = 0; i128 c[NM]; P() { c[0] = 0; } };    // coefficients up to degree dg, the rest is zero; bd = the bound that goes with it
struct Z { P r, i; };
static inline i128 at(const P& x, int k) { return k < NMON[x.dg] ? x.c[k] : 0; }
static inline void trim(P& x, int D) { if (x.dg > D) x.dg = D; }
static inline P konst(i128 v) { P x; x.dg = 0; x.c[0] = v; x.bd = v < 0 ? -(u128)v : (u128)v; return x; }
static P addsub(const P& x, const P& y, bool sub) { P z; z.dg = x.dg > y.dg ? x.dg : y.dg; int n = NMON[z.dg], nx = NMON[x.dg], ny = NMON[y.dg]; for (int k = 0; k < n; k++) { i128 a = k < nx ? x.c[k] : 0, b = k < ny ? y.c[k] : 0; z.c[k] = sub ? a - b : a + b; } z.bd = x.bd + y.bd; if (z.bd >> 126) OVER = true; return z; }
static P neg(const P& x) { P z; z.dg = x.dg; z.bd = x.bd; for (int k = 0; k < NMON[x.dg]; k++) z.c[k] = -x.c[k]; return z; }
static P scale(const P& x, i128 m) { P z; z.dg = x.dg; for (int k = 0; k < NMON[x.dg]; k++) z.c[k] = x.c[k] * m; z.bd = x.bd * (u128)(m < 0 ? -m : m); if (z.bd >> 126) OVER = true; return z; }
static Z zadd(const Z& a, const Z& b) { return {addsub(a.r, b.r, false), addsub(a.i, b.i, false)}; }
static Z zsub(const Z& a, const Z& b) { return {addsub(a.r, b.r, true), addsub(a.i, b.i, true)}; }
static Z zneg(const Z& a) { return {neg(a.r), neg(a.i)}; }
static Z zcst(i128 kr, i128 ki) { return {konst(kr << 64), konst(ki << 64)}; }
static Z zkmul(const Z& x, i128 kr, i128 ki) {
    if (ki == 0) return {scale(x.r, kr), scale(x.i, kr)};
    if (kr == 0) return {neg(scale(x.i, ki)), scale(x.r, ki)};
    return {addsub(scale(x.r, kr), scale(x.i, ki), true), addsub(scale(x.i, kr), scale(x.r, ki), false)}; }
struct Acc { u128 l; u64 cy; u128 m, h; };                          // sums modulo 2^128: harmless, the result itself always fits
static void conv(const i128* a, int da, const i128* b, int db, int D, i128* out) {   // out[k] = floor(sum a_i b_j / 2^64)
    int n = NMON[D < da + db ? D : da + db]; Acc s[NM]; memset(s, 0, sizeof(Acc) * n); int na = NMON[da > D ? D : da];
    u64 b0[NM]; s64 b1[NM]; int nb = NMON[db > D ? D : db]; for (int j = 0; j < nb; j++) { b0[j] = (u64)b[j]; b1[j] = (s64)(b[j] >> 64); }
    for (int i = 0; i < na; i++) { if (!a[i]) continue; u64 a0 = (u64)a[i]; s64 a1 = (s64)(a[i] >> 64); int r = D - MDEG[i], m = r < db ? NMON[r] : nb; const uint8_t* p = PRD[i];
        for (int j = 0; j < m; j++) { Acc& q = s[p[j]]; u128 t = (u128)a0 * b0[j]; q.l += t; q.cy += q.l < t; q.m += (u128)(__int128)a1 * b0[j] + (u128)(__int128)b1[j] * a0; q.h += (u128)((i128)a1 * b1[j]); } }
    for (int k = 0; k < n; k++) out[k] = (i128)((s[k].h << 64) + s[k].m + (((u128)s[k].cy << 64) + (s[k].l >> 64)));
}
static u128 l1(const P& x) { u128 s = 0; for (int k = 0; k < NMON[x.dg]; k++) s += x.c[k] < 0 ? -(u128)x.c[k] : (u128)x.c[k]; return s; }
static thread_local int WID = 192;                                      // width of a field in the packed form (160 or 192 bits): products whose bounds do not fit are set to zero there, so here too
static int bits(u128 v) { int n = 0; while (v) { n++; v >>= 1; } return n; }
static bool fits(u128 a, u128 b) { int n = bits(a) + bits(b); if (n <= WID - 2) return true; if (n >= WID) return false; u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64); u128 l = (u128)a0 * b0, m = (u128)a1 * b0, k = (u128)a0 * b1, h = (u128)a1 * b1; u128 t = (l >> 64) + (u64)m + (u64)k; h += (m >> 64) + (k >> 64) + (t >> 64); return bits(h) + 128 <= WID - 2 || (!h && true); }
static Z zmul(const Z& x, const Z& y, int D) {
    const P &a = x.r, &b = x.i, &c = y.r, &d = y.i; P ab = addsub(a, b, false), cd = addsub(c, d, false), dc = addsub(d, c, true); if (!fits(a.bd + b.bd, c.bd + d.bd)) return {konst(0), konst(0)}; i128 k1[NM], t[NM], u[NM]; auto lo = [&](int p, int q) { return p + q > D ? D : p + q; };
    int d1 = lo(c.dg, ab.dg), d2 = lo(b.dg, cd.dg), d3 = lo(a.dg, dc.dg), dd = d1 > d2 ? d1 : d2; if (d3 > dd) dd = d3;
    conv(c.c, c.dg, ab.c, ab.dg, D, k1); conv(b.c, b.dg, cd.c, cd.dg, D, t); conv(a.c, a.dg, dc.c, dc.dg, D, u); Z z; z.r.dg = z.i.dg = dd;
    for (int k = 0; k < NMON[dd]; k++) { i128 p = k < NMON[d1] ? k1[k] : 0; z.r.c[k] = p - (k < NMON[d2] ? t[k] : 0); z.i.c[k] = p + (k < NMON[d3] ? u[k] : 0); }
    z.r.bd = l1(z.r); z.i.bd = l1(z.i); if ((z.r.bd | z.i.bd) >> 126) OVER = true; return z; }
static P lin(i128 c, i128 h, int t) { P x; x.dg = 1; for (int k = 0; k < 4; k++) x.c[k] = 0; x.c[0] = c; x.c[MIDX[t == 0][t == 1][t == 2]] = h; x.bd = (u128)(c < 0 ? -c : c) + (u128)(h < 0 ? -h : h); return x; }

// ---- straight-line programs of the six equations: v i | c a b | a i j | s i j | m i j | n i | k i a b | p i m
struct Ins { char t; int a, b, c; }; struct Prog { vector<Ins> ins; int out[6]; };
static Z powl(const Z& A, int m, int D) { Z r = A; for (int k = 0; k < m; k++) r = zmul(r, A, D); return r; }
static void values(const Prog& pr, const Z* env, int D, vector<Z>& R) {
    R.resize(pr.ins.size()); size_t n = 0;
    for (auto& q : pr.ins) { Z& z = R[n++]; switch (q.t) {
        case 'v': z = env[q.a]; break; case 'c': z = zcst(q.a, q.b); break; case 'a': z = zadd(R[q.a], R[q.b]); break; case 's': z = zsub(R[q.a], R[q.b]); break;
        case 'm': z = zmul(R[q.a], R[q.b], D); break; case 'n': z = zneg(R[q.a]); break; case 'k': z = zkmul(R[q.a], q.b, q.c); break;
        case 'p': z = zmul(powl(R[q.a], q.b >= 2 ? q.b - 2 : 0, D), R[q.a], D); break; default: OVER = true; } } }
struct SV { Z v; bool has[6]; Z d[6]; };
static void slopes(const Prog& pr, const Z* env, int D, vector<SV>& R) {
    R.resize(pr.ins.size()); size_t n = 0;
    for (auto& q : pr.ins) { SV& z = R[n++]; for (int k = 0; k < 6; k++) z.has[k] = false; switch (q.t) {
        case 'v': z.v = env[q.a]; if (q.a >= 3) { z.has[q.a - 3] = true; z.d[q.a - 3] = zcst(1, 0); } break; case 'c': z.v = zcst(q.a, q.b); break;
        case 'a': case 's': { const SV &x = R[q.a], &y = R[q.b]; bool ad = q.t == 'a'; z.v = ad ? zadd(x.v, y.v) : zsub(x.v, y.v); for (int k = 0; k < 6; k++) { z.has[k] = x.has[k] || y.has[k]; if (!z.has[k]) continue; if (!y.has[k]) z.d[k] = x.d[k]; else if (!x.has[k]) z.d[k] = ad ? y.d[k] : zneg(y.d[k]); else z.d[k] = ad ? zadd(x.d[k], y.d[k]) : zsub(x.d[k], y.d[k]); } break; }
        case 'm': { const SV &x = R[q.a], &y = R[q.b]; z.v = zmul(x.v, y.v, D); for (int k = 0; k < 6; k++) { z.has[k] = x.has[k] || y.has[k]; if (!z.has[k]) continue; if (!x.has[k]) z.d[k] = zmul(x.v, y.d[k], D); else if (!y.has[k]) z.d[k] = zmul(x.d[k], y.v, D); else z.d[k] = zadd(zmul(x.v, y.d[k], D), zmul(x.d[k], y.v, D)); } break; }
        case 'n': { const SV& x = R[q.a]; z.v = zneg(x.v); for (int k = 0; k < 6; k++) if ((z.has[k] = x.has[k])) z.d[k] = zneg(x.d[k]); break; }
        case 'k': { const SV& x = R[q.a]; z.v = zkmul(x.v, q.b, q.c); for (int k = 0; k < 6; k++) if ((z.has[k] = x.has[k])) z.d[k] = zkmul(x.d[k], q.b, q.c); break; }
        case 'p': { const SV& x = R[q.a]; Z pw = powl(x.v, q.b >= 2 ? q.b - 2 : 0, D), mp = zkmul(pw, q.b, 0); z.v = zmul(pw, x.v, D); for (int k = 0; k < 6; k++) if ((z.has[k] = x.has[k])) z.d[k] = zmul(mp, x.d[k], D); break; }
        default: OVER = true; } } }
static Z cut(const Z& x, int D) { Z z = x; trim(z.r, D); trim(z.i, D); return z; }      // the bound stays
struct Cert { i128 pc[3], h[3]; i128 x0[12], y0[72]; };
struct Res { Z X[6]; Z Y[6][6]; };
static void newton(const Prog& pr, const Cert& c, Res& o, bool wantY, int width) {
    init_monos(); WID = width; Z par[3], Y0[6][6]; for (int t = 0; t < 3; t++) par[t] = {lin(c.pc[t], c.h[t], t), konst(0)};
    for (int a = 0; a < 6; a++) { o.X[a] = {konst(c.x0[2 * a]), konst(c.x0[2 * a + 1])}; for (int b = 0; b < 6; b++) Y0[a][b] = {konst(c.y0[12 * a + 2 * b]), konst(c.y0[12 * a + 2 * b + 1])}; }
    static thread_local vector<Z> R; Z env[9]; for (int t = 0; t < 3; t++) env[t] = par[t];
    for (int d = 1; d <= 8; d++) { for (int a = 0; a < 6; a++) env[3 + a] = o.X[a]; values(pr, env, d, R); Z nx[6];
        for (int a = 0; a < 6; a++) { Z acc = {konst(0), konst(0)}; for (int j = 0; j < 6; j++) acc = zadd(acc, zmul(Y0[a][j], R[pr.out[j]], d)); nx[a] = zsub(o.X[a], acc); } for (int a = 0; a < 6; a++) o.X[a] = nx[a]; }
    if (!wantY) return; static thread_local vector<SV> S; for (int a = 0; a < 6; a++) env[3 + a] = cut(o.X[a], 4); slopes(pr, env, 4, S);
    static thread_local Z Y[6][6], N[6][6], J[6][6]; for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) Y[a][b] = Y0[a][b];
    for (int m : {1, 3, 4}) { const SV* q[6]; for (int a = 0; a < 6; a++) q[a] = &S[pr.out[a]];
        for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { Z acc = {konst(0), konst(0)}; for (int l = 0; l < 6; l++) if (q[a]->has[l]) acc = zadd(acc, zmul(cut(q[a]->d[l], m), Y[l][b], m)); J[a][b] = zsub(zcst(a == b ? 2 : 0, 0), acc); }
        for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { Z acc = {konst(0), konst(0)}; for (int l = 0; l < 6; l++) acc = zadd(acc, zmul(Y[a][l], J[l][b], m)); N[a][b] = acc; }
        for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) Y[a][b] = N[a][b]; }
    for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) o.Y[a][b] = Y[a][b];
}
// ---- the start in plain double numbers (+ - * / only, fixed order, compiled without fused operations: the same bits on every machine)
struct cd { double r, i; }; static inline cd operator+(cd a, cd b) { return {a.r + b.r, a.i + b.i}; } static inline cd operator-(cd a, cd b) { return {a.r - b.r, a.i - b.i}; }
static inline cd operator*(cd a, cd b) { double p = a.r * b.r, q = a.i * b.i, s = a.r * b.i, t = a.i * b.r; return {p - q, s + t}; }
static inline cd inv(cd a) { double n = a.r * a.r + a.i * a.i; return {a.r / n, -a.i / n}; }
static void evald(const Prog& pr, const cd* env, cd* F, cd J[6][6]) {
    static thread_local vector<cd> V; static thread_local vector<std::array<cd, 6>> G; size_t N = pr.ins.size(); V.resize(N); G.resize(N); size_t n = 0;
    for (auto& q : pr.ins) { cd& v = V[n]; auto& g = G[n]; n++; for (auto& e : g) e = {0, 0}; switch (q.t) {
        case 'v': v = env[q.a]; if (q.a >= 3) g[q.a - 3] = {1, 0}; break; case 'c': v = {(double)q.a, (double)q.b}; break;
        case 'a': v = V[q.a] + V[q.b]; for (int k = 0; k < 6; k++) g[k] = G[q.a][k] + G[q.b][k]; break; case 's': v = V[q.a] - V[q.b]; for (int k = 0; k < 6; k++) g[k] = G[q.a][k] - G[q.b][k]; break;
        case 'm': v = V[q.a] * V[q.b]; for (int k = 0; k < 6; k++) g[k] = V[q.a] * G[q.b][k] + G[q.a][k] * V[q.b]; break;
        case 'n': v = {-V[q.a].r, -V[q.a].i}; for (int k = 0; k < 6; k++) g[k] = {-G[q.a][k].r, -G[q.a][k].i}; break;
        case 'k': { cd m = {(double)q.b, (double)q.c}; v = V[q.a] * m; for (int k = 0; k < 6; k++) g[k] = G[q.a][k] * m; break; }
        case 'p': { cd p = V[q.a]; for (int k = 0; k < q.b - 2; k++) p = p * V[q.a]; cd m = {p.r * q.b, p.i * q.b}; v = p * V[q.a]; for (int k = 0; k < 6; k++) g[k] = m * G[q.a][k]; break; } } }
    for (int a = 0; a < 6; a++) { F[a] = V[pr.out[a]]; for (int b = 0; b < 6; b++) J[a][b] = G[pr.out[a]][b]; } }
static void invert(cd A[6][6], cd B[6][6]) { for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) B[i][j] = {i == j ? 1.0 : 0.0, 0};
    for (int c = 0; c < 6; c++) { int p = c; double m = -1; for (int r = c; r < 6; r++) { double t = std::fabs(A[r][c].r) + std::fabs(A[r][c].i); if (t > m) { m = t; p = r; } } if (p != c) for (int j = 0; j < 6; j++) { std::swap(A[p][j], A[c][j]); std::swap(B[p][j], B[c][j]); }
        cd q = inv(A[c][c]); for (int j = 0; j < 6; j++) { A[c][j] = A[c][j] * q; B[c][j] = B[c][j] * q; } for (int r = 0; r < 6; r++) if (r != c) { cd f = A[r][c]; for (int j = 0; j < 6; j++) { A[r][j] = A[r][j] - f * A[c][j]; B[r][j] = B[r][j] - f * B[c][j]; } } } }
static i128 fix(double x) { double y = x * 18446744073709551616.0; return (i128)std::nearbyint(y); }
static void start(const Prog& pr, Cert& c, const float* s) {              // s: the zero to 24 bits; fills x0, y0
    cd env[9], F[6], J[6][6], B[6][6]; for (int t = 0; t < 3; t++) env[t] = {(double)c.pc[t] / 18446744073709551616.0, 0}; for (int a = 0; a < 6; a++) env[3 + a] = {(double)s[2 * a], (double)s[2 * a + 1]};
    for (int k = 0; k < 6; k++) { evald(pr, env, F, J); invert(J, B); for (int a = 0; a < 6; a++) { cd z = {0, 0}; for (int b = 0; b < 6; b++) z = z + B[a][b] * F[b]; env[3 + a] = env[3 + a] - z; } }
    evald(pr, env, F, J); invert(J, B); for (int a = 0; a < 6; a++) { c.x0[2 * a] = fix(env[3 + a].r); c.x0[2 * a + 1] = fix(env[3 + a].i); for (int b = 0; b < 6; b++) { c.y0[12 * a + 2 * b] = fix(B[a][b].r); c.y0[12 * a + 2 * b + 1] = fix(B[a][b].i); } } }

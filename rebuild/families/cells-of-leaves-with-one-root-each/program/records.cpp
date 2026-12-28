// records.cpp: the records of the leaves of one cell.  A leaf is a small box in three parameters with a family (a straight-line program with one unknown).
// Input (standard input, numbers separated by blanks):
//   number of families; for each: m, kF, number of steps, number of keys, number of steps of its derivative program (0 = no hints are wanted), the steps (code and arguments) of both, the keys (key, register)
//   number of leaves; for each: family, c0 r0 c1 r1 c2 r2 (middles and radii of the three inputs, units 2^-32), 1 and a start (re im, units 2^-32) or 0 (start = the root of the leaf before), shift of rad, number of corrections, (place, correction)..
// Output, one line a leaf: 23 numbers of the quadratic model of the root (c0 c1 c2 c3 q11 .. of the real and imaginary part, rad, 1/derivative), then for every key four ends of the box of its register,
// and, if wanted, one hexadecimal number with all inverses and square roots of the three exact runs (first m steps at the centre, all steps, derivative program).
// Everything is done in plain double operations and whole numbers in a fixed order: the same digits on every machine.  Compile with  g++ -O2 -ffp-contract=off
// The division, the power and the square root of complex numbers (quo, inv, csq, step 8 of eval) follow the steps of CPython (Objects/complexobject.c, Modules/cmathmodule.c):
// Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include "hypot_from_glibc.h"
using namespace std;
typedef __int128 I; typedef unsigned __int128 U; typedef long long L;
struct C { double r, i; };
static inline C add(C a, C b) { return {a.r + b.r, a.i + b.i}; }
static inline C sub(C a, C b) { return {a.r - b.r, a.i - b.i}; }
static inline C mul(C a, C b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static C quo(C a, C b) {
    if (fabs(b.r) >= fabs(b.i)) { double t = b.i / b.r, d = b.r + b.i * t; return {(a.r + a.i * t) / d, (a.i - a.r * t) / d}; }
    double t = b.r / b.i, d = b.r * t + b.i; return {(a.r * t + a.i) / d, (a.i * t - a.r) / d};
}
static C inv(C b) {
    if (fabs(b.r) >= fabs(b.i)) { double t = b.i / b.r, d = b.r + b.i * t; return {1 / d, -t / d}; }
    double t = b.r / b.i, d = b.r * t + b.i; return {t / d, -1 / d};
}
static C csq(C z) {
    if (z.r == 0 && z.i == 0) return {0, z.i};
    double ax = fabs(z.r) / 8, ay = fabs(z.i), s = 2 * sqrt(ax + hyp(ax, ay / 8)), d = ay / (2 * s);
    return z.r >= 0 ? C{s, copysign(d, z.i)} : C{d, copysign(s, z.i)};
}
struct Op { int t; L a, b; int e; };
struct Fam { int m, kF; vector<Op> P, J; vector<pair<int, int>> keys; int last; };
static C regs[400];
static C eval(const Fam& F, C v, const C* p) {      // register kF of the first m steps
    regs[0] = v; regs[1] = p[0]; regs[2] = p[1]; regs[3] = p[2]; int n = 4;
    for (int k = 0; k < F.m; k++) {
        const Op& o = F.P[k]; C w;
        switch (o.t) {
            case 1: { double s = ldexp(1.0, o.e); w = {o.a * s, o.b * s}; break; }
            case 2: w = add(regs[o.a], regs[o.b]); break;
            case 3: w = sub(regs[o.a], regs[o.b]); break;
            case 4: w = mul(regs[o.a], regs[o.b]); break;
            case 5: w = {-regs[o.a].r, -regs[o.a].i}; break;
            case 6: w = {regs[o.a].r, -regs[o.a].i}; break;
            case 7: w = regs[o.a].r == 0 && regs[o.a].i == 0 ? C{0, 0} : inv(regs[o.a]); break;
            case 8: { C x = regs[o.a], q = x, r = x; L e = o.b - 1, mask = 1; while (e >= mask) { if (e & mask) r = mul(r, q); mask <<= 1; if (e >= mask) q = mul(q, q); } w = r; break; }
            case 9: { C x = regs[o.b]; if (o.a) { C s = csq({-x.r, -x.i}); w = mul({0, 1}, s); } else w = csq(x); break; }
            default: w = {0, 0};
        }
        regs[n++] = w;
    }
    return regs[F.kF];
}
static bool newton(const Fam& F, const C* p, C& v) {
    for (int it = 0; it < 60; it++) {
        C f = eval(F, v, p); double h = 1e-7 * fmax(1.0, hyp(v.r, v.i)); C a = eval(F, {v.r + h, v.i}, p), b = eval(F, {v.r - h, v.i}, p), d = sub(a, b); d = {d.r / (2 * h), d.i / (2 * h)};
        if (d.r == 0 && d.i == 0) return false;
        C dv = quo(f, d); v = sub(v, dv); if (!(isfinite(v.r) && isfinite(v.i))) return false;
        if (hyp(dv.r, dv.i) <= 1e-15 * fmax(1.0, hyp(v.r, v.i))) break;
    }
    return true;
}
// ---- quadratic models in five variables with whole coefficients (units 2^-32) and an error
static bool bad;
static inline I ab(I x) { return x < 0 ? -x : x; }
struct R { I c0, c[5], q[15], err, m; };
static const int PI[15] = {0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4}, PJ[15] = {0, 1, 2, 3, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 4};
static const I S = (I)1 << 32, H = (I)1 << 31;
static I lin(const R& a) { I s = 0; for (int i = 0; i < 5; i++) s += ab(a.c[i]); return s; }
static I quad(const R& a) { I s = 0; for (int i = 0; i < 15; i++) s += ab(a.q[i]); return s; }
static I rada(const R& a) { return lin(a) + quad(a) + a.err; }
static I maxa(const R& a) { return ab(a.c0) + rada(a); }
static I polya(const R& a) { return lin(a) + quad(a); }
static R con(I c) { R a = {}; a.c0 = c; a.m = ab(c); return a; }
static R addR(const R& a, const R& b) { R z; z.c0 = a.c0 + b.c0; for (int i = 0; i < 5; i++) z.c[i] = a.c[i] + b.c[i]; for (int i = 0; i < 15; i++) z.q[i] = a.q[i] + b.q[i]; z.err = a.err + b.err; z.m = a.m + b.m; return z; }
static R negR(const R& a) { R z = a; z.c0 = -a.c0; for (int i = 0; i < 5; i++) z.c[i] = -a.c[i]; for (int i = 0; i < 15; i++) z.q[i] = -a.q[i]; return z; }
static R subR(const R& a, const R& b) { return addR(a, negR(b)); }
static inline I up(I x) { return (x + S - 1) >> 32; }
static R mulR(const R& a, const R& b) {
    I la = lin(a), lb = lin(b), qa = quad(a), qb = quad(b), ma = maxa(a), mb = maxa(b), rem = 0; R z; if (ma >= (I)1 << 62 || mb >= (I)1 << 62) bad = true;
    auto rnd = [&](I n) { I t = n + H, r = t & (S - 1); rem += r >= H ? r - H : H - r; return t >> 32; };
    z.c0 = rnd(a.c0 * b.c0); for (int i = 0; i < 5; i++) z.c[i] = rnd(a.c0 * b.c[i] + a.c[i] * b.c0);
    for (int k = 0; k < 15; k++) { int i = PI[k], j = PJ[k]; I n = a.c0 * b.q[k] + a.q[k] * b.c0; n += i == j ? a.c[i] * b.c[i] : a.c[i] * b.c[j] + a.c[j] * b.c[i]; z.q[k] = rnd(n); }
    z.err = up(rem) + up(la * qb) + up(qa * lb) + up(qa * qb) + up(ma * b.err) + up(mb * a.err); z.m = 2 * up(ma * mb) + 40; return z;
}
struct Q { R re, im; };
static Q conQ(I a, I b) { return {con(a), con(b)}; }
static bool zeroQ(const Q& a) { return a.re.m == 0 && a.im.m == 0; }
static Q addQ(const Q& a, const Q& b) { return {addR(a.re, b.re), addR(a.im, b.im)}; }
static Q negQ(const Q& a) { return {negR(a.re), negR(a.im)}; }
static Q subQ(const Q& a, const Q& b) { return addQ(a, negQ(b)); }
static Q mulQ(const Q& a, const Q& b) { return {subR(mulR(a.re, b.re), mulR(a.im, b.im)), addR(mulR(a.re, b.im), mulR(a.im, b.re))}; }
static Q mulZ(const Q& a, const Q& b) { return zeroQ(a) || zeroQ(b) ? conQ(0, 0) : mulQ(a, b); }
static Q noerr(Q a) { a.re.err = a.im.err = 0; return a; }
static Q witherr(Q a, I e) { a.re.err = a.im.err = e; a.re.m = ab(a.re.c0) + polya(a.re) + e; a.im.m = ab(a.im.c0) + polya(a.im) + e; return a; }
static U isqrt(U n) { if (n == 0) return 0; int b = 0; for (U t = n; t; t >>= 1) b++; U x = (U)1 << ((b - 1) / 2 + 1); for (;;) { U y = (x + n / x) / 2; if (y + 1 <= x) x = y; else return x; } }
static U isqrtc(U n) { U s = isqrt(n); return s * s + 1 <= n ? s + 1 : s; }
static I divr(bool neg, U mag, U den) { I q = (I)((2 * mag + den) / (2 * den)); return neg ? -q : q; }
static I sub0(I a, I b) { return a >= b ? a - b : 0; }
static bool small(U x, int bits) { if (x >> bits) { bad = true; return false; } return true; }
static Q invQ(const Q& z) {
    bool an = z.re.c0 < 0, bn = z.im.c0 < 0; U a = ab(z.re.c0), b = ab(z.im.c0); if (!small(a, 60) || !small(b, 60)) return conQ(0, 0); U N = a * a + b * b; if (N == 0) { bad = true; return conQ(0, 0); }
    Q H0 = conQ(divr(an, a << 64, N), divr(!bn, b << 64, N)), H00 = mulQ(H0, H0), H1 = negQ(H00), H2 = mulQ(H00, H0), dz = subQ(noerr(z), conQ(z.re.c0, z.im.c0));
    Q hz = noerr(addQ(addQ(H0, mulQ(H1, dz)), mulQ(H2, mulQ(dz, dz)))), res = subQ(mulQ(z, hz), conQ(S, 0)); U x = maxa(res.re), y = maxa(res.im); if (!small(x, 31) || !small(y, 31)) return conQ(0, 0);
    U r = x * x + y * y, p = sub0(a, rada(z.re)), q = sub0(b, rada(z.im)), s = p * p + q * q; if (s == 0) { bad = true; return conQ(0, 0); }
    return witherr(hz, (I)isqrtc(((r << 64) + (s - 1)) / s));
}
static Q sqrtQ(bool f, const Q& z) {
    bool an = z.re.c0 < 0, bn = z.im.c0 < 0; U a = ab(z.re.c0), b = ab(z.im.c0); if (!small(a, 60) || !small(b, 60)) return conQ(0, 0); U M = isqrt(a * a + b * b), mp = an ? (U)sub0(M, a) : M + a, mm = an ? M + a : (U)sub0(M, a);
    U sr = isqrt((mp << 32) / 2), si = isqrt((mm << 32) / 2); bool n0 = bn && b != 0, ng = f ? n0 : false, rn = ng && sr != 0, in = (n0 != ng) && si != 0; if (sr == 0 && si == 0) { bad = true; return conQ(0, 0); }
    Q S0 = conQ(rn ? -(I)sr : (I)sr, in ? -(I)si : (I)si); U a2 = 2 * sr, b2 = 2 * si, N2 = a2 * a2 + b2 * b2;
    Q C1 = conQ(divr(rn, a2 << 64, N2), divr(!in, b2 << 64, N2)), C2 = negQ(mulQ(mulQ(C1, C1), C1)), dz = subQ(noerr(z), conQ(z.re.c0, z.im.c0));
    Q hz = noerr(addQ(addQ(S0, mulQ(C1, dz)), mulQ(C2, mulQ(dz, dz)))), res = subQ(mulQ(hz, hz), z); I slo = f ? sub0(hz.im.c0, polya(hz.im)) : sub0(hz.re.c0, polya(hz.re)); if (slo == 0) { bad = true; return conQ(0, 0); }
    I w = slo, w1 = sub0(ab(hz.re.c0), polya(hz.re)), w2 = sub0(ab(hz.im.c0), polya(hz.im)); if (w1 > w) w = w1; if (w2 > w) w = w2;
    U x = maxa(res.re), y = maxa(res.im); if (!small(x, 31) || !small(y, 31)) return conQ(0, 0);
    U T = isqrtc((x * x + y * y) << 64), ws = (U)w * (U)w; if (ws + 1 <= T) { bad = true; return conQ(0, 0); } I e = sub0(w, (I)isqrt((U)sub0(ws, T))); if (slo <= e) { bad = true; return conQ(0, 0); }
    return witherr(hz, e);
}
static Q powQ(Q a, L n) { Q acc = conQ(S, 0); while (n) { if (n % 2) acc = mulQ(acc, a); n /= 2; if (n) a = mulQ(a, a); } return acc; }
static void run(const vector<Op>& P, int n, int base, vector<Q>& G, vector<Q>* cap) {
    for (int k = 0; k < n; k++) {
        const Op& o = P[k]; Q& w = G[base + k];
        switch (o.t) {
            case 0: w = G[o.a]; break;
            case 1: if (o.e + 32 < 0) { bad = true; w = conQ(0, 0); } else w = conQ((I)o.a << (o.e + 32), (I)o.b << (o.e + 32)); break;
            case 2: w = addQ(G[o.a], G[o.b]); break;
            case 3: w = subQ(G[o.a], G[o.b]); break;
            case 4: w = mulZ(G[o.a], G[o.b]); break;
            case 5: w = negQ(G[o.a]); break;
            case 6: w = {G[o.a].re, negR(G[o.a].im)}; break;
            case 7: w = invQ(G[o.a]); if (cap) cap->push_back(w); break;
            case 8: w = powQ(G[o.a], o.b); break;
            case 9: w = sqrtQ(o.a, G[o.b]); if (cap) cap->push_back(w); break;
        }
    }
}
struct Bits { vector<uint8_t> d; int f = 0; void put(U v, int w) { for (int i = 0; i < w; ) { if (f == 0) d.push_back(0); int t = min(4 - f, w - i); d.back() |= (uint8_t)(((v >> i) & ((1 << t) - 1)) << f); f = (f + t) & 3; i += t; } }
    void print() { int k = d.size(); while (k > 1 && d[k - 1] == 0) k--; static vector<char> o; o.resize(k + 2); for (int i = 0; i < k; i++) o[i] = "0123456789abcdef"[d[k - 1 - i]]; o[k] = 0; printf(" %s", o.data()); } };
static int len(U v) { int b = 0; while (v) { b++; v >>= 1; } return b; }
static U zig(I v) { return v >= 0 ? (U)(2 * v) : (U)(-2 * v - 1); }
static void hint(Bits& B, const Q& h) {
    int w = 1; for (const R* q : {&h.re, &h.im}) { w = max(w, len(zig(q->c0))); for (int i = 0; i < 5; i++) w = max(w, len(zig(q->c[i]))); for (int i = 0; i < 15; i++) w = max(w, len(zig(q->q[i]))); w = max(w, max(len(q->err), len(q->m))); }
    B.put(w, 7); for (const R* q : {&h.re, &h.im}) { B.put(1, 1); B.put(zig(q->c0), w); for (int i = 0; i < 5; i++) B.put(zig(q->c[i]), w); for (int i = 0; i < 15; i++) B.put(zig(q->q[i]), w); B.put(q->err, w); B.put(q->m, w); }
}
static double PV[10][27];      // the least-squares fit of the ten terms 1 x y z xx xy xz yy yz zz on the 27 points -1, 0, 1 (exact fractions, rounded once)
static void fitmatrix() {
    static double A[27][10]; int k = 0; for (int a = -1; a <= 1; a++) for (int b = -1; b <= 1; b++) for (int c = -1; c <= 1; c++) { double t[10] = {1, (double)a, (double)b, (double)c, (double)(a * a), (double)(a * b), (double)(a * c), (double)(b * b), (double)(b * c), (double)(c * c)}; for (int j = 0; j < 10; j++) A[k][j] = t[j]; k++; }
    for (int p = 0; p < 27; p++) { double* t = A[p]; double x = t[4], y = t[7], z = t[9];      // orthogonal on this grid: closed form
        PV[0][p] = (7 - 3 * (x + y + z)) / 27; PV[1][p] = t[1] / 18; PV[2][p] = t[2] / 18; PV[3][p] = t[3] / 18; PV[4][p] = (3 * x - 2) / 18; PV[7][p] = (3 * y - 2) / 18; PV[9][p] = (3 * z - 2) / 18; PV[5][p] = t[5] / 12; PV[6][p] = t[6] / 12; PV[8][p] = t[8] / 12; }
}
static L rd() { L x; if (scanf("%lld", &x) != 1) exit(3); return x; }
static void put(I x) { printf(" %lld", (L)x); }
int main() {
    fitmatrix(); int nf = rd(); vector<Fam> F(nf);
    auto step = [](Op& o) { o.t = rd(); o.a = rd(); o.b = o.t == 1 || o.t == 2 || o.t == 3 || o.t == 4 || o.t == 8 || o.t == 9 ? rd() : 0; o.e = o.t == 1 ? rd() : 0; };
    for (auto& f : F) { f.m = rd(); f.kF = rd(); int n = rd(), k = rd(), j = rd(); f.P.resize(n); f.J.resize(j); for (auto& o : f.P) step(o); for (auto& o : f.J) step(o); f.keys.resize(k); f.last = 0; for (auto& q : f.keys) { q.first = rd(); q.second = rd(); if (q.second - 3 > f.last) f.last = q.second - 3; } }
    L n = rd(), pr = 0, pi = 0; vector<Q> G(1200), hc, hs, hj;
    for (L l = 0; l < n; l++) {
        const Fam& f = F[rd()]; L c[3], r[3]; for (int i = 0; i < 3; i++) { c[i] = rd(); r[i] = rd(); } if (rd()) { pr = rd(); pi = rd(); } double sr = pr * 0x1p-32, si = pi * 0x1p-32; int sh = rd(), nc = rd(); L pl[23], dl[23]; for (int i = 0; i < nc; i++) { pl[i] = rd(); dl[i] = rd(); }
        auto pt = [&](double x, double y, double z, C* p) { p[0] = {(c[0] + r[0] * x) * 0x1p-32, 0}; p[1] = {(c[1] + r[1] * y) * 0x1p-32, 0}; p[2] = {(c[2] + r[2] * z) * 0x1p-32, 0}; };
        C p[3], v0 = {sr, si}; pt(0, 0, 0, p); bool ok = newton(f, p, v0); static C V[5][5][5];
        for (int a = 0; a < 5 && ok; a++) for (int b = 0; b < 5 && ok; b++) for (int d = 0; d < 5 && ok; d++) { C v = v0; pt((a - 2) * .5, (b - 2) * .5, (d - 2) * .5, p); ok = newton(f, p, v); V[a][b][d] = v; }
        if (!ok) { puts("X"); continue; }
        double cr[10] = {}, ci[10] = {}; for (int j = 0; j < 10; j++) { int k = 0; for (int a = 0; a < 5; a += 2) for (int b = 0; b < 5; b += 2) for (int d = 0; d < 5; d += 2, k++) { cr[j] += PV[j][k] * V[a][b][d].r; ci[j] += PV[j][k] * V[a][b][d].i; } }
        double res = 0; for (int a = 0; a < 5; a++) for (int b = 0; b < 5; b++) for (int d = 0; d < 5; d++) { double x = (a - 2) * .5, y = (b - 2) * .5, z = (d - 2) * .5, t[10] = {1, x, y, z, x * x, x * y, x * z, y * y, y * z, z * z}, s = 0, u = 0; for (int j = 0; j < 10; j++) { s += cr[j] * t[j]; u += ci[j] * t[j]; } res = fmax(res, fmax(fabs(V[a][b][d].r - s), fabs(V[a][b][d].i - u))); }
        pt(0, 0, 0, p); double h = 1e-7 * fmax(1.0, hyp(v0.r, v0.i)); C d0 = sub(eval(f, {v0.r + h, v0.i}, p), eval(f, {v0.r - h, v0.i}, p)); d0 = {d0.r / (2 * h), d0.i / (2 * h)}; C y = inv(d0);
        L N[23]; auto rn = [](double x) { return (L)nearbyint(x * 0x1p32); }; N[0] = rn(cr[0]); N[1] = rn(ci[0]); for (int j = 1; j < 10; j++) { N[1 + j] = rn(cr[j]); N[10 + j] = rn(ci[j]); } N[20] = max(16.0, ceil(4 * res * 0x1p32) + 16); N[21] = rn(y.r); N[22] = rn(y.i);
        N[20] <<= sh; for (int i = 0; i < nc; i++) N[pl[i]] += dl[i]; pr = N[0]; pi = N[1];
        Q q = {}; q.re.c0 = N[0]; q.im.c0 = N[1]; static const int at[6] = {0, 1, 2, 5, 6, 9}; for (int i = 0; i < 3; i++) { q.re.c[i] = N[2 + i]; q.im.c[i] = N[11 + i]; } for (int i = 0; i < 6; i++) { q.re.q[at[i]] = N[5 + i]; q.im.q[at[i]] = N[14 + i]; } q.re.c[3] = q.im.c[4] = N[20]; q.re.m = maxa(q.re); q.im.m = maxa(q.im);
        G[0] = q; for (int i = 0; i < 3; i++) { G[1 + i] = conQ(c[i], 0); G[1 + i].re.c[i] = r[i]; G[1 + i].re.m = ab(c[i]) + ab(r[i]); } bad = false;
        bool hints = !f.J.empty(); hc.clear(); hs.clear(); hj.clear();
        if (hints) { Q t = G[0]; G[0].re.c[3] = G[0].im.c[4] = 0; G[0].re.m = maxa(G[0].re); G[0].im.m = maxa(G[0].im); run(f.P, f.m, 4, G, &hc); G[0] = t; G[4] = conQ(S, 0); G[5] = G[6] = G[7] = conQ(0, 0); run(f.J, f.J.size(), 8, G, &hj); }
        run(f.P, hints ? (int)f.P.size() : f.last, 4, G, hints ? &hs : nullptr);
        if (bad) printf("B"); else printf("R"); for (int i = 0; i < 23; i++) put(N[i]);
        for (auto& k : f.keys) { const Q& w = G[k.second]; I a = rada(w.re), b = rada(w.im); put(w.re.c0 - a - 1); put(w.re.c0 + a + 1); put(w.im.c0 - b - 1); put(w.im.c0 + b + 1); }
        if (hints) { Bits B; B.put(hc.size(), 8); B.put(hs.size(), 8); B.put(hj.size(), 8); for (auto* v : {&hc, &hs, &hj}) for (auto& h : *v) hint(B, h); B.print(); }
        puts("");
    }
}

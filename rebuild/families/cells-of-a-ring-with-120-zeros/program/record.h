// record.h: the numbers of one file. A file belongs to a box of three parameters and holds records; a record is one zero of the class system (five
// complex unknowns) over the box: its Taylor polynomial, the one of the inverse of the Jacobian, and radii, as whole numbers in units of 2^-60.
// The numbers were computed once in double precision on a torus of points around the box; so they are the exact coefficients plus rounding noise.
// Kept are a rough zero, the radii and the noise. Most of the noise comes from a few sources that all records of a file share (the errors of the two root
// values u2, u3 and of the expressions in the parameters alone); they are learned from record to record, so later records cost less.
#pragma once
#include "coder.h"
#include "system.h"
#include <algorithm>
struct cx { double r, i; };
static inline cx operator+(cx a, cx b) { return {a.r + b.r, a.i + b.i}; }
static inline cx operator-(cx a, cx b) { return {a.r - b.r, a.i - b.i}; }
static inline cx operator*(cx a, cx b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline cx operator*(double a, cx b) { return {a * b.r, a * b.i}; }
static inline cx conj(cx a) { return {a.r, -a.i}; }
static inline double sq(cx a) { return a.r * a.r + a.i * a.i; }
static inline double mag(cx a) { return std::sqrt(sq(a)); }
static inline cx lo(cd a) { return {a.r.h, a.i.h}; }
typedef std::vector<cx> VC; typedef std::vector<VC> MC;
static i128 unit(dd v) { double a = v.h * 1152921504606846976.0, b = v.l * 1152921504606846976.0, r = std::nearbyint(a), e = std::nearbyint((a - r) + b); return (i128)r + (i128)e; }
static dd exact(i128 a) { double p = (double)a; double q = (double)(a - (i128)p); return quick(p / 1152921504606846976.0, q / 1152921504606846976.0); }
struct Rec {                                                    // one record
    int re[5], ce[5], dY = 2; bool dbl = true; std::vector<i128> X[10], Y[50]; int64_t rad[5];
};
struct File { int d = 6; std::vector<i128> box; std::vector<Rec> rec; };   // box: centre and half width of the three parameters
struct Sizes { double mul, add, par, own, val, root, jac, inv, row1, row2, c0, c1, s0, s1, y0, y1, cen, ru, learn; };   // c0, c1, s0, s1, y0, y1: how much larger the noise of degree 0 and 1 is
static Sizes SIZES = {2.52, 2.75, 2, 0.778, 8.68, 5710, 4.86, 19.9, 2, 1.5, 10, 2, 10, 2, 6, 1.26, 60, 1, 0}, SIZES10 = {0.3, 0.3, 0.3, 1, 2, 2.97, 1.68, 3.54, 0.354, 0.177, 10, 2.38, 10, 2, 6, 1.26, 14.1, 1.24, 0};      // measured: for degree 6 and for degree 10

// a kept number was a double before it became an integer: from 2^53 units on it is a multiple of a power of two (odd = false, when that holds for the whole record)
static int grain(i128 p) { double a = (double)(p < 0 ? -p : p); if (a < 9007199254740992.0) return 0; int x; std::frexp(a, &x); return x - 53; }
static bool grains(const std::vector<i128>& v) { for (i128 a : v) { int g = grain(a); if (g && (a & (((i128)1 << g) - 1))) return false; } return true; }
static i128 near(Coder& c, i128 v, i128 p, double f, double s, bool dbl) {          // v close to p + f, spread s
    int g = dbl ? grain(p + (i128)f) : 0; if (!g) return p + c.gauss(c.wr ? (int64_t)(v - p) : 0, f, s);
    i128 a = p >> g; double r = (double)(int64_t)(p - (a << g)), q = std::ldexp(1.0, g); i128 w = c.wr ? v >> g : (i128)0; int64_t e = c.gauss(c.wr ? (int64_t)(w - a) : 0, (f + r) / q, s / q); return (a + e) << g;
}
static double LEAST = 1;                      // a source that moves no centre of the first record by this much is left out
struct Model {
    const Basis& B; int d, n, K; std::vector<S> pin; Prog P0; std::vector<char> own; std::vector<int> sh; std::vector<std::vector<int>> grp, back; std::vector<int> pat; std::vector<std::vector<int>> hs, hc; std::vector<MC> PP, PP0; MC mu; Sizes z; int lastq = 8; double fl, rootsize = 1;
    bool neg(int t, int q) const { return B.a0[t] < B.a0[q] || B.a1[t] < B.a1[q] || B.a2[t] < B.a2[q]; }
    static bool pow2(const Prog& P, int r) { const Node& t = P.p[r]; return t.o == 'm' && (P.p[t.a].o == 'c' || P.p[t.b].o == 'c'); }
    bool ok = true;
    Model(const Basis& b, const std::vector<i128>& box, cd u2, cd u3, double floor_) : B(b), d(b.d), n(b.n), grp(27), back(b.n, std::vector<int>(10, -1)), pat(b.n), z(b.d == 6 ? SIZES : SIZES10), fl(floor_) {
        pin.assign(5, S(n, cmk(0))); for (int i = 0; i < 3; i++) { pin[i][0] = {exact(box[2 * i]), mk(0)}; pin[i][1 + i] = {exact(box[2 * i + 1]), mk(0)}; }
        static const Prog R = root_system(); std::vector<S> u; std::vector<cd> A; ok = solve(R, B, d, {u2, u3}, pin, u, A); if (!ok) return; pin[3] = u[0]; pin[4] = u[1];
        int o[5] = {0, 0, 0, 0, 0}; P0 = class_system(o, o); int N = (int)P0.p.size(); own.assign(N, 0);
        for (int r = 0; r < N; r++) { const Node& t = P0.p[r]; own[r] = t.o == 'f' ? 1 : (t.o == 'p' || t.o == 'c') ? 0 : (own[t.a] | own[t.b]); }
        for (int r = 0; r < N; r++) { const Node& t = P0.p[r]; if (!own[r] && (((t.o == 'm' || t.o == 'a' || t.o == 's') && !pow2(P0, r)) || (t.o == 'p' && t.a < 3))) sh.push_back(r); }
        K = 20 + (int)sh.size(); mu.assign(K, VC(n, cx{0, 0}));
        for (int t = 0; t < n; t++) { pat[t] = std::min(B.a0[t], 2) + 3 * std::min(B.a1[t], 2) + 9 * std::min(B.a2[t], 2); grp[pat[t]].push_back(t); for (int q = 0; q < 10; q++) if (!neg(t, q)) for (int c = 0; c < n; c++) if (B.a0[c] == B.a0[t] - B.a0[q] && B.a1[c] == B.a1[t] - B.a1[q] && B.a2[c] == B.a2[t] - B.a2[q]) back[t][q] = c; }
        int m4 = B.cnt[4]; hs.assign(n, std::vector<int>(m4, -1)); hc = hs; for (int t = 0; t < n; t++) for (int q = 10; q < m4; q++) { int a = B.a0[t] - B.a0[q], b = B.a1[t] - B.a1[q], e = B.a2[t] - B.a2[q], p[3] = {std::max(a, 0), std::max(b, 0), std::max(e, 0)}, w[3] = {std::max(-a, 0), std::max(-b, 0), std::max(-e, 0)}; for (int c = 0; c < 10; c++) if (B.a0[c] == w[0] && B.a1[c] == w[1] && B.a2[c] == w[2]) hs[t][q] = c; for (int c = 0; c < n; c++) if (B.a0[c] == p[0] && B.a1[c] == p[1] && B.a2[c] == p[2]) hc[t][q] = c; if (hc[t][q] < 0) hs[t][q] = -1; }
    }
    struct One { Prog P; std::vector<S> x; std::vector<cd> A; MC SS, SH, Qs, E0; double Qd[5]; int gd = 2; bool ready = false; MC PS[27], Sh[27]; };        // what a record needs: slopes, own noise, noise found
    bool start(One& o, const Rec& r, const std::vector<cd>& x0) {
        o.P = class_system(r.re, r.ce); if (!solve(o.P, B, d, x0, pin, o.x, o.A)) return false; const Prog& P = o.P; int N = (int)P.p.size(); std::vector<S> V, y; run(P, B, 0, o.x, pin, V, nullptr); VC val(N); for (int i = 0; i < N; i++) val[i] = lo(V[i][0]);
        MC g(5, VC(N, cx{0, 0})), Z = g; cx A0[25]; for (int i = 0; i < 25; i++) A0[i] = lo(o.A[i]);
        for (int i = 0; i < 5; i++) { VC& h = g[i]; h[P.out[i]] = {1, 0}; for (int k = N - 1; k >= 0; k--) { const Node& t = P.p[k]; if (t.o == 'm') { h[t.a] = h[t.a] + h[k] * val[t.b]; h[t.b] = h[t.b] + h[k] * val[t.a]; } else if (t.o == 'a' || t.o == 's') { h[t.a] = h[t.a] + h[k]; h[t.b] = t.o == 'a' ? h[t.b] + h[k] : h[t.b] - h[k]; } } }
        for (int i = 0; i < 5; i++) for (int k = 0; k < N; k++) { cx e = {0, 0}; for (int j = 0; j < 5; j++) e = e - A0[i * 5 + j] * g[j][k]; Z[i][k] = e; }
        Prog Q = P; Q.nv = 7; for (auto& t : Q.p) if (t.o == 'p' && t.a >= 3) { t.o = 'f'; t.a += 2; } Q.out.push_back(0); Q.out.push_back(0); std::vector<S> xx = o.x, J2; xx.push_back(pin[3]); xx.push_back(pin[4]); int m2 = B.cnt[2]; o.SS.assign(5, VC(K, cx{0, 0}));
        auto slopes = [&](int g, MC& R, int from, int step) { run(Q, B, g, xx, pin, V, &J2); inverse_series(P, B, g, o.x, pin, o.A, y); int m = B.cnt[g]; for (int i = 0; i < 5; i++) for (int k = 0; k < 2; k++) { S e(m, cmk(0)); for (int j = 0; j < 5; j++) { S w = mul(B, g, y[i * 5 + j], J2[j * 7 + 5 + k]); for (int t = 0; t < m; t++) e[t] = e[t] - w[t]; } for (int t = from; t < m; t++) R[i][k * step + t - from] = lo(e[t]); } };
        slopes(2, o.SS, 0, 10); double big = 20000; for (int k = 0; k < 2; k++) for (auto& u : mu[10 * k]) big = std::max(big, mag(u)); double e3 = 0, e4 = 0;      // how much the third and fourth degree of the slopes can matter
        for (int i = 0; i < 5; i++) for (int k = 0; k < 2; k++) { double a = mag(o.SS[i][10 * k]), b = std::max(mag(o.SS[i][10 * k + 1]), std::max(mag(o.SS[i][10 * k + 2]), mag(o.SS[i][10 * k + 3]))); if (a > 0) { double q = b / a; if (q < 1) { e3 = std::max(e3, b * q * q * big); e4 = std::max(e4, b * q * q * q * big); } } }
        o.gd = e4 > 1 ? 4 : e3 > 1 ? 3 : 2; if (o.gd > 2) { o.SH.assign(5, VC(2 * (B.cnt[o.gd] - 10))); slopes(o.gd, o.SH, 10, B.cnt[o.gd] - 10); } (void)m2;
        for (int i = 0; i < 5; i++) for (size_t k = 0; k < sh.size(); k++) o.SS[i][20 + k] = Z[i][sh[k]];
        if (PP.empty()) { PP.assign(27, MC(K, VC(K, cx{0, 0}))); for (int w = 0; w < 27; w++) if (!grp[w].empty()) { int t = grp[w][0]; for (int k = 0; k < 20; k++) if (k % 10 == 0 || neg(t, k % 10)) PP[w][k][k] = {z.root * z.root * fl * fl * rootsize * rootsize, 0}; for (size_t k = 0; k < sh.size(); k++) { double s = fl * (P.p[sh[k]].o == 'm' ? z.mul : P.p[sh[k]].o == 'p' ? z.par : z.add) * mag(val[sh[k]]); double most = 0; for (int i = 0; i < 5; i++) most = std::max(most, mag(o.SS[i][20 + k])); if (most * s < LEAST) s = 0; double q = w == 0 ? z.s0 : w == 1 || w == 3 || w == 9 ? z.s1 : 1; PP[w][20 + k][20 + k] = {s * s * q * q, 0}; } } PP0 = PP; }
        o.Qs.assign(5, VC(5, cx{0, 0})); for (int k = 0; k < N; k++) if (own[k] && !pow2(P, k) && (P.p[k].o == 'm' || P.p[k].o == 'a' || P.p[k].o == 's')) { double s = fl * z.own * (P.p[k].o == 'm' ? z.mul : z.add) * mag(val[k]); s = s * s; for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) o.Qs[i][j] = o.Qs[i][j] + s * (Z[i][k] * conj(Z[j][k])); }
        for (int i = 0; i < 5; i++) { double s = fl * z.val * mag(lo(o.x[i][0])); o.Qd[i] = s * s; }
        return true;
    }
    static void factor(int m, const MC& C, MC& L, double least) { L.assign(m, VC(m, cx{0, 0})); for (int i = 0; i < m; i++) for (int j = 0; j <= i; j++) { cx e = C[i][j]; for (int k = 0; k < j; k++) e = e - L[i][k] * conj(L[j][k]); if (i == j) L[i][i] = {std::sqrt(e.r > least ? e.r : least), 0}; else L[i][j] = (1 / L[j][j].r) * e; } }
    // the noise of the five centres, all coefficients; g2: how much larger than usual the own noise is. learn = false: only the length is wanted
    void centres(Coder& c, One& o, Rec& r, double g2, const MC& link, bool code, bool learn) {
        MC mn; if (learn) mn = mu; const double h2 = std::sqrt(0.5); MC C(5, VC(5)), L, G;
        if (!o.ready) {                                 // what the common errors contribute to the spread of the five centres, for each of the 27 kinds of coefficients
            for (int w = 0; w < 27; w++) if (!grp[w].empty()) {
                const MC& P = PP[w]; int t0 = grp[w][0]; std::vector<int> a; for (int k = 0; k < K; k++) if (P[k][k].r > 0) a.push_back(k); int m = (int)a.size(); MC &PS = o.PS[w], &Sh = o.Sh[w]; PS.assign(m, VC(5, cx{0, 0})); Sh.assign(5, VC(5, cx{0, 0}));
                for (int x = 0; x < m; x++) for (int i = 0; i < 5; i++) { cx e = {0, 0}; for (int y = 0; y < m; y++) e = e + P[a[x]][a[y]] * conj(o.SS[i][a[y]]); PS[x][i] = e; }
                for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) for (int x = 0; x < m; x++) Sh[i][j] = Sh[i][j] + o.SS[i][a[x]] * PS[x][j];
                for (int q = 1; q < 10; q++) if (back[t0][q] >= 0) { const MC& Pb = PP[pat[back[t0][q]]]; for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) for (int k = 0; k < 2; k++) for (int h = 0; h < 2; h++) Sh[i][j] = Sh[i][j] + o.SS[i][10 * k + q] * Pb[10 * k][10 * h] * conj(o.SS[j][10 * h + q]); }
            }
            o.ready = true;
        }

        for (int w = 0; w < 27; w++) if (!grp[w].empty()) {
            const MC& P = PP[w]; std::vector<int> a; for (int k = 0; k < K; k++) if (P[k][k].r > 0) a.push_back(k); int m = (int)a.size(); const MC &PS = o.PS[w], &Sh = o.Sh[w];
            double q1 = w == 0 ? z.c0 : w == 1 || w == 3 || w == 9 ? z.c1 : 1, g3 = g2 * q1 * q1, g0 = (z.learn > 0 ? z.learn * z.learn : g2) * q1 * q1;
            for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) C[i][j] = Sh[i][j] + g3 * o.Qs[i][j]; for (int i = 0; i < 5; i++) C[i][i].r += g3 * o.Qd[i] + 0.17; factor(5, C, L, 1e-6); MC L0; if (learn) { for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) C[i][j] = Sh[i][j] + g0 * o.Qs[i][j]; for (int i = 0; i < 5; i++) C[i][i].r += g0 * o.Qd[i] + 0.17; factor(5, C, L0, 1e-6); G.assign(m, VC(5)); for (int x = 0; x < m; x++) for (int i = 0; i < 5; i++) { cx e = PS[x][i]; for (int k = 0; k < i; k++) e = e - G[x][k] * conj(L0[i][k]); G[x][i] = (1 / L0[i][i].r) * e; } }
            for (int t : grp[w]) { cx W[5], r0[5]; for (int i = 0; i < 5; i++) {
                    cx f = {0, 0}; for (int k = 0; k < 2; k++) for (int q = 1; q < 10; q++) if (back[t][q] >= 0) f = f + o.SS[i][10 * k + q] * link[10 * k][back[t][q]]; if (o.gd > 2) { int h = B.cnt[o.gd] - 10; for (int q = 0; q < h; q++) if (hs[t][q + 10] >= 0) for (int k = 0; k < 2; k++) f = f + o.SH[i][k * h + q] * link[10 * k + hs[t][q + 10]][hc[t][q + 10]]; } for (int x = 0; x < m; x++) f = f + o.SS[i][a[x]] * mu[a[x]][t]; r0[i] = f; for (int k = 0; k < i; k++) f = f + L[i][k] * W[k];
                    double s = L[i][i].r * h2; if (code) { i128 pr = unit(o.x[i][t].r), pi = unit(o.x[i][t].i); i128 vr = near(c, r.X[2 * i][t], pr, f.r, s, r.dbl), vi = near(c, r.X[2 * i + 1][t], pi, f.i, s, r.dbl); if (!c.dry) { r.X[2 * i][t] = vr; r.X[2 * i + 1][t] = vi; o.E0[i][t] = {(double)(int64_t)(vr - pr), (double)(int64_t)(vi - pi)}; } }
                    cx e = (c.dry ? cx{(double)(int64_t)(r.X[2 * i][t] - unit(o.x[i][t].r)), (double)(int64_t)(r.X[2 * i + 1][t] - unit(o.x[i][t].i))} : o.E0[i][t]) - f; W[i] = (1 / L[i][i].r) * e; }
                if (learn) { for (int i = 0; i < 5; i++) { cx e = o.E0[i][t] - r0[i]; for (int k = 0; k < i; k++) e = e - L0[i][k] * W[k]; W[i] = (1 / L0[i][i].r) * e; } for (int x = 0; x < m; x++) for (int i = 0; i < 5; i++) mn[a[x]][t] = mn[a[x]][t] + G[x][i] * W[i]; } }
            if (learn) { MC& Q = PP[w]; for (int x = 0; x < m; x++) for (int y = 0; y < m; y++) { cx e = Q[a[x]][a[y]]; for (int i = 0; i < 5; i++) e = e - G[x][i] * conj(G[y][i]); Q[a[x]][a[y]] = e; } }
        }
        if (learn) { mu = mn; o.ready = false; }
    }
    // the inverse: along the centres as they are kept, with the learned errors of u2, u3; the 25 entries together
    bool inverses(Coder& c, One& o, Rec& r) {
        const Prog& P = o.P; int m = B.cnt[r.dY]; std::vector<S> xs(5, S(n, cmk(0))), pn = pin, y, V, J; for (int i = 0; i < 5; i++) for (int t = 0; t < n; t++) xs[i][t] = {exact(r.X[2 * i][t]), exact(r.X[2 * i + 1][t])};
        const double u60 = 1 / 1152921504606846976.0; for (int k = 0; k < 2; k++) for (int t = 0; t < n; t++) pn[3 + k][t] = pn[3 + k][t] + cmk(mu[10 * k][t].r * u60, mu[10 * k][t].i * u60);
        std::vector<cd> M(25), A2, A3; run(P, B, 0, xs, pn, V, &J); for (int i = 0; i < 25; i++) M[i] = J[i][0]; if (!inverse(5, M, A2)) return false; inverse_series(P, B, r.dY, xs, pn, A2, y);
        MC ex(25, VC(m, cx{0, 0})), DU(2, VC(25)), DZ(5, VC(25)); int g = std::max(std::min(2, r.dY), o.gd > 2 ? o.gd : 0); std::vector<S> yg = y; if (g > r.dY) inverse_series(P, B, g, xs, pn, A2, yg); const double h = std::ldexp(1.0, -36); std::vector<cd> M3(25); std::vector<S> y3;
        for (int k = 0; k < 2; k++) { std::vector<S> p2 = pn; p2[3 + k][0] = p2[3 + k][0] + cmk(h); run(P, B, 0, xs, p2, V, &J); for (int i = 0; i < 25; i++) M3[i] = J[i][0]; if (!inverse(5, M3, A3)) return false; inverse_series(P, B, g, xs, p2, A3, y3); for (int e = 0; e < 25; e++) DU[k][e] = (1 / h) * lo(y3[e][0] - y[e][0]); for (int e = 0; e < 25; e++) for (int q = 1; q < B.cnt[g]; q++) { cx sl = (1 / h) * lo(y3[e][q] - yg[e][q]); for (int t = 0; t < m; t++) if (neg(t, q)) { if (q < 10) ex[e][t] = ex[e][t] + sl * mu[10 * k + q][t]; else if (hs[t][q] >= 0) ex[e][t] = ex[e][t] + sl * mu[10 * k + hs[t][q]][hc[t][q]]; } } }
        for (int k = 0; k < 5; k++) { std::vector<S> x2(5); for (int i = 0; i < 5; i++) x2[i].assign(1, xs[i][0]); x2[k][0] = x2[k][0] + cmk(h); run(P, B, 0, x2, pn, V, &J); for (int i = 0; i < 25; i++) M3[i] = J[i][0]; if (!inverse(5, M3, A3)) return false; for (int e = 0; e < 25; e++) DZ[k][e] = (1 / h) * lo(A3[e] - A2[e]); }
        cx Y0[25], J0[25]; double rm[5]; for (int i = 0; i < 25; i++) Y0[i] = lo(A2[i]), J0[i] = lo(M[i]); for (int i = 0; i < 5; i++) { rm[i] = 0; for (int j = 0; j < 5; j++) rm[i] = std::max(rm[i], mag(J0[i * 5 + j])); }
        MC C(25, VC(25, cx{0, 0})), D = C, L; for (int a = 0; a < 5; a++) for (int b = 0; b < 5; b++) { double q = mag(J0[a * 5 + b]), s = fl * (z.jac * q + (q > 0 ? z.row1 * rm[a] : 0) + z.row2 * rm[a]); s = s * s; cx f[25]; for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) f[i * 5 + j] = Y0[i * 5 + a] * Y0[b * 5 + j]; for (int i = 0; i < 25; i++) for (int j = 0; j <= i; j++) C[i][j] = C[i][j] + s * (f[i] * conj(f[j])); }
        for (int k = 0; k < 5; k++) { double s = fl * z.cen * mag(lo(xs[k][0])); s = s * s; for (int i = 0; i < 25; i++) for (int j = 0; j <= i; j++) C[i][j] = C[i][j] + s * (DZ[k][i] * conj(DZ[k][j])); } const MC& Pu = PP[13]; for (int k = 0; k < 2; k++) for (int q = 0; q < 2; q++) for (int i = 0; i < 25; i++) for (int j = 0; j <= i; j++) C[i][j] = C[i][j] + z.ru * (DU[k][i] * Pu[10 * k][10 * q] * conj(DU[q][j]));
        for (int i = 0; i < 25; i++) for (int j = i + 1; j < 25; j++) C[i][j] = conj(C[j][i]); for (int i = 0; i < 25; i++) { double s = fl * z.inv * mag(Y0[i]); C[i][i].r += s * s; }
        std::vector<int> od(25); for (int i = 0; i < 25; i++) od[i] = i; std::stable_sort(od.begin(), od.end(), [&](int p, int q) { return C[p][p].r > C[q][q].r; }); for (int i = 0; i < 25; i++) for (int j = 0; j < 25; j++) D[i][j] = C[od[i]][od[j]]; factor(25, D, L, 1e-3);
        const double h2 = std::sqrt(0.5); auto go = [&](Coder& k, double q) { MC W(25, VC(m)); for (int t = 0; t < m; t++) for (int i = 0; i < 25; i++) { int e = od[i]; cx f = ex[e][t]; for (int a = 0; a < i; a++) f = f + L[i][a] * W[a][t]; double q1 = t == 0 ? z.y0 : t < 4 ? z.y1 : 1, s = std::sqrt(q * q * q1 * q1 * L[i][i].r * L[i][i].r * 0.5 + 0.09); i128 pr = unit(y[e][t].r), pi = unit(y[e][t].i); i128 vr = near(k, r.Y[2 * e][t], pr, f.r, s, r.dbl), vi = near(k, r.Y[2 * e + 1][t], pi, f.i, s, r.dbl); int64_t er = (int64_t)(vr - pr), ei = (int64_t)(vi - pi); if (!k.dry) r.Y[2 * e][t] = vr, r.Y[2 * e + 1][t] = vi; W[i][t] = (1 / L[i][i].r) * (cx{(double)er, (double)ei} - f); } }; (void)h2;
        int best = 0; if (c.wr) { auto cost = [&](int q) { Coder t(true); t.dry = true; go(t, scale(q)); return t.cost; }; best = lastq; double w = cost(best); for (int s = -1; s <= 1; s += 2) { bool mv = false; while (best + s >= 0 && best + s < 32) { double u = cost(best + s); if (u >= w) break; w = u; best += s; mv = true; } if (mv) break; } lastq = best; } best = (int)c.raw((uint64_t)best, 5); go(c, scale(best)); return true;
    }
    static double scale(int q) { static const double s[2] = {1, 1.4142135623730951}; return std::ldexp(s[q & 1], q / 2 - 4); }          // 1/16 .. 2896
};

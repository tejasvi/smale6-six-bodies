// series.h: power series in three variables with double-double complex coefficients, straight-line programs over them, and the solution of a
// square system as a power series (Newton's method at the centre, then one more degree in every step). Only + - * / of doubles in a fixed order:
// compile with -ffp-contract=off and never with -ffast-math; then every machine gives the same bits.
#pragma once
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
struct dd { double h, l; };
static inline dd mk(double a) { return {a, 0.0}; }
static inline dd two_sum(double a, double b) { double s = a + b, t = s - a; return {s, (a - (s - t)) + (b - t)}; }
static inline dd quick(double a, double b) { double s = a + b; return {s, b - (s - a)}; }
static inline dd two_prod(double a, double b) {
    double p = a * b, c = 134217729.0 * a, ah = c - (c - a), al = a - ah, d = 134217729.0 * b, bh = d - (d - b), bl = b - bh;
    return {p, ((ah * bh - p) + ah * bl + al * bh) + al * bl};
}
static inline dd operator+(dd a, dd b) { dd s = two_sum(a.h, b.h); s.l += a.l + b.l; return quick(s.h, s.l); }
static inline dd operator-(dd a) { return {-a.h, -a.l}; }
static inline dd operator-(dd a, dd b) { return a + (-b); }
static inline dd operator*(dd a, dd b) { dd p = two_prod(a.h, b.h); p.l += a.h * b.l + a.l * b.h; return quick(p.h, p.l); }
static inline dd operator/(dd a, dd b) { double q = a.h / b.h; dd r = a - b * mk(q); double q2 = r.h / b.h; r = r - b * mk(q2); double q3 = r.h / b.h; return quick(q, q2) + mk(q3); }
struct cd { dd r, i; };
static inline cd operator+(cd a, cd b) { return {a.r + b.r, a.i + b.i}; }
static inline cd operator-(cd a, cd b) { return {a.r - b.r, a.i - b.i}; }
static inline cd operator*(cd a, cd b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline cd inv(cd a) { dd n = a.r * a.r + a.i * a.i; return {a.r / n, (-a.i) / n}; }
static inline cd cmk(double r, double i = 0) { return {mk(r), mk(i)}; }

// ---- monomials b0^a0 b1^a1 b2^a2, by degree, then a2, a1; a series is cut to degree g by keeping the first cnt[g] of them
struct Basis {
    int d; std::vector<int> a0, a1, a2, deg, cnt; std::vector<uint16_t> T; int n;
    Basis(int D) : d(D) {
        std::vector<int> ix(1 << 15, -1);
        for (int g = 0; g <= d; g++) { for (int c = 0; c <= g; c++) for (int b = 0; b <= g - c; b++) { ix[(g - c - b) + 32 * b + 1024 * c] = (int)a0.size(); a0.push_back(g - c - b); a1.push_back(b); a2.push_back(c); deg.push_back(g); } cnt.push_back((int)a0.size()); }
        n = (int)a0.size(); T.assign((size_t)n * n, 0);
        for (int i = 0; i < n; i++) for (int j = 0; j < cnt[d - deg[i]]; j++) T[(size_t)i * n + j] = (uint16_t)ix[(a0[i] + a0[j]) + 32 * (a1[i] + a1[j]) + 1024 * (a2[i] + a2[j])];
    }
};
typedef std::vector<cd> S;
// product, cut to degree g. The coefficients fall quickly with the degree, so only the products with a constant term and those of first with first degree are
// taken in double-double; the others are added up in doubles.
static S mul(const Basis& B, int g, const S& x, const S& y) {
    int n = B.cnt[g]; S z(n, cmk(0)); double r[286], i[286]; if (g > 2) for (int t = 0; t < n; t++) r[t] = i[t] = 0;
    for (int a = 0; a < n; a++) {
        const cd p = x[a]; if (p.r.h == 0 && p.i.h == 0) continue; const uint16_t* T = &B.T[(size_t)a * B.n]; int m = B.cnt[g - B.deg[a]], k = a == 0 ? m : a < 4 && m > 4 ? 4 : a < 4 ? m : 1;
        for (int j = 0; j < k; j++) { cd& t = z[T[j]]; t = t + p * y[j]; }
        const double u = p.r.h, v = p.i.h; for (int j = k; j < m; j++) { const double c = y[j].r.h, d = y[j].i.h; r[T[j]] = r[T[j]] + (u * c - v * d); i[T[j]] = i[T[j]] + (u * d + v * c); }
    }
    if (g > 2) for (int t = 0; t < n; t++) z[t] = z[t] + cd{mk(r[t]), mk(i[t])}; return z;
}
static S scal(int n, const S& x, cd c) { S z(n); for (int i = 0; i < n; i++) z[i] = x[i] * c; return z; }

// ---- straight-line programs: f = unknown, p = parameter, c = constant, a s m = sum, difference, product of two earlier nodes
struct Node { char o; int a, b; cd c; };
struct Prog { std::vector<Node> p; std::vector<int> out; int nv; };
static void run(const Prog& P, const Basis& B, int g, const std::vector<S>& x, const std::vector<S>& pin, std::vector<S>& V, std::vector<S>* J) {
    int N = (int)P.p.size(), n = B.cnt[g], q = P.nv; V.assign(N, S()); std::vector<S> D(J ? N * q : 0); std::vector<char> k(N, 0);
    for (int r = 0; r < N; r++) {
        const Node& t = P.p[r];
        if (t.o == 'f') { V[r].assign(x[t.a].begin(), x[t.a].begin() + n); if (J) { S e(n, cmk(0)); e[0] = cmk(1); D[r * q + t.a] = e; } }
        else if (t.o == 'p') V[r].assign(pin[t.a].begin(), pin[t.a].begin() + n);
        else if (t.o == 'c') { V[r].assign(n, cmk(0)); V[r][0] = t.c; k[r] = 1; }
        else if (t.o == 'm') {
            const S &a = V[t.a], &b = V[t.b]; V[r] = k[t.a] ? scal(n, b, a[0]) : k[t.b] ? scal(n, a, b[0]) : mul(B, g, a, b);
            if (J) for (int j = 0; j < q; j++) {
                const S &da = D[t.a * q + j], &db = D[t.b * q + j]; if (da.empty() && db.empty()) continue; S e;
                if (!db.empty()) e = k[t.a] ? scal(n, db, a[0]) : mul(B, g, a, db);
                if (!da.empty()) { S f = k[t.b] ? scal(n, da, b[0]) : mul(B, g, b, da); if (e.empty()) e = f; else for (int i = 0; i < n; i++) e[i] = e[i] + f[i]; }
                D[r * q + j] = e;
            }
        } else {
            const S &a = V[t.a], &b = V[t.b]; V[r].resize(n); for (int i = 0; i < n; i++) V[r][i] = t.o == 'a' ? a[i] + b[i] : a[i] - b[i];
            if (J) for (int j = 0; j < q; j++) {
                const S &da = D[t.a * q + j], &db = D[t.b * q + j]; if (da.empty() && db.empty()) continue; S e = da.empty() ? S(n, cmk(0)) : da;
                if (!db.empty()) for (int i = 0; i < n; i++) e[i] = t.o == 'a' ? e[i] + db[i] : e[i] - db[i]; D[r * q + j] = e;
            }
        }
    }
    if (J) { J->assign(q * q, S(n, cmk(0))); for (int i = 0; i < q; i++) for (int j = 0; j < q; j++) if (!D[P.out[i] * q + j].empty()) (*J)[i * q + j] = D[P.out[i] * q + j]; }
}
// ---- inverse of a small complex matrix (pivot: largest |re| + |im| in the column)
static bool inverse(int q, std::vector<cd> M, std::vector<cd>& Y) {
    Y.assign(q * q, cmk(0)); for (int i = 0; i < q; i++) Y[i * q + i] = cmk(1);
    for (int c = 0; c < q; c++) {
        int p = c; double best = -1; for (int i = c; i < q; i++) { double v = std::fabs(M[i * q + c].r.h) + std::fabs(M[i * q + c].i.h); if (v > best) best = v, p = i; }
        if (!(best > 0)) return false;
        if (p != c) for (int j = 0; j < q; j++) { std::swap(M[p * q + j], M[c * q + j]); std::swap(Y[p * q + j], Y[c * q + j]); }
        cd s = inv(M[c * q + c]); for (int j = 0; j < q; j++) { M[c * q + j] = M[c * q + j] * s; Y[c * q + j] = Y[c * q + j] * s; }
        for (int i = 0; i < q; i++) if (i != c) { cd f = M[i * q + c]; if (f.r.h == 0 && f.i.h == 0) continue; for (int j = 0; j < q; j++) { M[i * q + j] = M[i * q + j] - f * M[c * q + j]; Y[i * q + j] = Y[i * q + j] - f * Y[c * q + j]; } }
    }
    return true;
}
// ---- the solution through x0 as a power series of degree d; A = inverse of the Jacobian at the centre
static bool solve(const Prog& P, const Basis& B, int d, const std::vector<cd>& x0, const std::vector<S>& pin, std::vector<S>& x, std::vector<cd>& A, int steps = 5) {
    int q = P.nv; x.assign(q, S(B.cnt[d], cmk(0))); for (int i = 0; i < q; i++) x[i][0] = x0[i]; std::vector<S> V, J; std::vector<cd> M(q * q);
    for (int s = 0; s <= steps; s++) {
        run(P, B, 0, x, pin, V, &J); for (int i = 0; i < q * q; i++) M[i] = J[i][0]; if (!inverse(q, M, A)) return false; if (s == steps) break;
        for (int i = 0; i < q; i++) { cd e = cmk(0); for (int j = 0; j < q; j++) e = e + A[i * q + j] * V[P.out[j]][0]; x[i][0] = x[i][0] - e; }
    }
    for (int g = 1; g <= d; g++) {
        run(P, B, g, x, pin, V, nullptr); int n0 = B.cnt[g - 1], n1 = B.cnt[g];
        for (int t = n0; t < n1; t++) for (int i = 0; i < q; i++) { cd e = cmk(0); for (int j = 0; j < q; j++) e = e + A[i * q + j] * V[P.out[j]][t]; x[i][t] = x[i][t] - e; }
    }
    return true;
}
// ---- the inverse of the Jacobian along the solution as series of degree g
static void inverse_series(const Prog& P, const Basis& B, int g, const std::vector<S>& x, const std::vector<S>& pin, const std::vector<cd>& A, std::vector<S>& Y) {
    int q = P.nv, n = B.cnt[g]; std::vector<S> V, J; run(P, B, g, x, pin, V, &J); Y.assign(q * q, S(n, cmk(0))); for (int i = 0; i < q * q; i++) Y[i][0] = A[i];
    std::vector<S> E(q * q, S(n, cmk(0)));                                   // E = A J, its constant part is one
    for (int i = 0; i < q; i++) for (int j = 0; j < q; j++) for (int t = 1; t < n; t++) { cd e = cmk(0); for (int k = 0; k < q; k++) e = e + A[i * q + k] * J[k * q + j][t]; E[i * q + j][t] = e; }
    for (int h = 1; h <= g; h++) for (int i = 0; i < q; i++) for (int j = 0; j < q; j++) for (int k = 0; k < q; k++)      // Y_h = - sum E_(h - m) Y_m
        for (int a = 1; a < B.cnt[h]; a++) { const cd e = E[i * q + k][a]; int m = h - B.deg[a]; for (int b = m ? B.cnt[m - 1] : 0; b < B.cnt[m]; b++) { cd& t = Y[i * q + j][B.T[(size_t)a * B.n + b]]; t = t - e * Y[k * q + j][b]; } }
}
static inline int64_t unit60(dd v) { double f = 1152921504606846976.0; double a = v.h * f, b = v.l * f; double r = std::nearbyint(a); double e = (a - r) + b; double r2 = std::nearbyint(e); return (int64_t)r + (int64_t)r2; }

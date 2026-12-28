// Exact helpers for packed Taylor models (taylor.py, halving.py): the same whole numbers as the Python code, only faster.
// A model is a list of nin = D w3 + 1 slots of W = 64 L bits, slot = digit + 2^(W-1) (little endian), monomial t = (t0, t1, t2) at slot t0 + w2 t1 + w3 t2.
//   pm_cmul   (a + i b)(c + i d) as cmulC does it: k1 = floor(c (a + b) / 2^S), re = k1 - floor(b (c + d) / 2^S), im = k1 + floor(a (d - c) / 2^S) digit by digit on the kept monomials;
//             norms = sum of |digit| per degree for a, b, c, d; bd = sums of |digit| of re and im
//   pm_halve  presT without the error part: Horner over the layers of axis ax with floor(d / 2) per digit
//   pm_norm   sums of |digit| per degree
#include <cmath>
#include <cstdint>
#include <cstring>
#include <vector>
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef uint8_t u8;

struct Mon { int n, D, w2, w3, nin; std::vector<int> deg, slot, t0, t1, t2, cnt, tgt; };
static int nm(int d) { return (d + 1) * (d + 2) * (d + 3) / 6; }
static int idx(int a, int b, int c) { int d = a + b + c, i = d - a; return (d ? nm(d - 1) : 0) + i * (i + 1) / 2 + c; }
static const Mon &tab(int D, int w2, int w3) {
    static Mon T[16];
    Mon &M = T[D];
    if (M.n && M.w2 == w2 && M.w3 == w3) return M;
    M = Mon();
    M.D = D; M.w2 = w2; M.w3 = w3; M.nin = D * w3 + 1;
    for (int d = 0; d <= D; d++) for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) {
        int a = d - i, b = i - j, c = j;
        M.t0.push_back(a); M.t1.push_back(b); M.t2.push_back(c); M.deg.push_back(d); M.slot.push_back(a + w2 * b + w3 * c);
    }
    int n = (int)M.deg.size();
    for (int d = 0; d <= D; d++) M.cnt.push_back(nm(d));
    M.tgt.assign((size_t)n * n, -1);
    for (int i = 0; i < n; i++) for (int j = 0; j < n && M.deg[i] + M.deg[j] <= D; j++) M.tgt[(size_t)i * n + j] = idx(M.t0[i] + M.t0[j], M.t1[i] + M.t1[j], M.t2[i] + M.t2[j]);
    M.n = n;
    return M;
}

template <int L> struct Raw { u64 w[L]; };
template <int L> struct Co { u64 m[L]; int l, s; };

template <int L> static inline void neg(u64 *w) { u64 c = 1; for (int k = 0; k < L; k++) { u64 v = ~w[k] + c; c = (c && v == 0); w[k] = v; } }
template <int L> static inline void add(u64 *r, const u64 *a, const u64 *b) { u64 c = 0; for (int k = 0; k < L; k++) { u128 v = (u128)a[k] + b[k] + c; r[k] = (u64)v; c = (u64)(v >> 64); } }
template <int L> static inline void sub(u64 *r, const u64 *a, const u64 *b) { u64 c = 0; for (int k = 0; k < L; k++) { u128 v = (u128)a[k] - b[k] - c; r[k] = (u64)v; c = (u64)(v >> 64) & 1; } }
template <int L> static void load(const Mon &M, const u8 *p, Raw<L> *r) { for (int k = 0; k < M.n; k++) { memcpy(r[k].w, p + (size_t)M.slot[k] * L * 8, L * 8); r[k].w[L - 1] ^= 1ull << 63; } }
template <int L> static void blank(const Mon &M, u8 *p) { memset(p, 0, (size_t)M.nin * L * 8); for (int s = 0; s < M.nin; s++) p[(size_t)s * L * 8 + L * 8 - 1] = 0x80; }
template <int L> static void store(const Mon &M, const Raw<L> *r, u8 *p) { blank<L>(M, p); for (int k = 0; k < M.n; k++) { u64 w[L]; memcpy(w, r[k].w, L * 8); w[L - 1] ^= 1ull << 63; memcpy(p + (size_t)M.slot[k] * L * 8, w, L * 8); } }
template <int L> static inline void absr(const Raw<L> &r, u64 *m) { memcpy(m, r.w, L * 8); if (m[L - 1] >> 63) neg<L>(m); }
template <int L> static void cofs(const Mon &M, const Raw<L> *r, Co<L> *c) {
    for (int k = 0; k < M.n; k++) {
        c[k].s = (r[k].w[L - 1] >> 63) ? -1 : 1;
        absr<L>(r[k], c[k].m);
        int l = L;
        while (l && !c[k].m[l - 1]) l--;
        c[k].l = l;
    }
}
template <int L> static void degnorm(const Mon &M, const Raw<L> *r, u8 *out) {
    std::vector<u64> s((size_t)(M.D + 1) * L, 0);
    for (int k = 0; k < M.n; k++) { u64 m[L]; absr<L>(r[k], m); u64 *q = &s[(size_t)M.deg[k] * L]; add<L>(q, q, m); }
    memcpy(out, s.data(), s.size() * 8);
}
template <int L> static void sumabs(const Mon &M, const Raw<L> *r, u8 *out) { u64 s[L] = {0}; for (int k = 0; k < M.n; k++) { u64 m[L]; absr<L>(r[k], m); add<L>(s, s, m); } memcpy(out, s, L * 8); }

// V = x y on the kept monomials, then floor(V / 2^S)
template <int L> static void pmul(const Mon &M, const Co<L> *x, const Co<L> *y, int S, Raw<L> *r) {
    std::vector<u64> buf((size_t)M.n * L * 2, 0);
    u64 *P = buf.data(), *N = P + (size_t)M.n * L;
    for (int i = 0; i < M.n; i++) {
        const int la = x[i].l;
        if (!la) continue;
        const int top = M.cnt[M.D - M.deg[i]];
        const int *tg = &M.tgt[(size_t)i * M.n];
        for (int j = 0; j < top; j++) {
            const int lb = y[j].l;
            if (!lb) continue;
            u64 p[2 * L];
            for (int k = 0; k < la + lb; k++) p[k] = 0;
            for (int a = 0; a < la; a++) {
                u64 c = 0;
                const u64 xa = x[i].m[a];
                for (int b = 0; b < lb; b++) { u128 v = (u128)xa * y[j].m[b] + p[a + b] + c; p[a + b] = (u64)v; c = (u64)(v >> 64); }
                p[a + lb] = c;
            }
            u64 *q = (x[i].s == y[j].s ? P : N) + (size_t)tg[j] * L;
            const int m = la + lb < L ? la + lb : L;
            u64 c = 0;
            int k = 0;
            for (; k < m; k++) { u128 v = (u128)q[k] + p[k] + c; q[k] = (u64)v; c = (u64)(v >> 64); }
            for (; c && k < L; k++) { q[k] += c; c = (q[k] == 0); }
        }
    }
    const int sl = S / 64, sb = S % 64;
    for (int t = 0; t < M.n; t++) {
        u64 v[L];
        sub<L>(v, P + (size_t)t * L, N + (size_t)t * L);
        const u64 fill = (v[L - 1] >> 63) ? ~0ull : 0ull;
        for (int k = 0; k < L; k++) {
            u64 lo = k + sl < L ? v[k + sl] : fill, hi = k + sl + 1 < L ? v[k + sl + 1] : fill;
            r[t].w[k] = sb ? (lo >> sb) | (hi << (64 - sb)) : lo;
        }
    }
}

template <int L> static void cmul(const Mon &M, int S, const u8 *a, const u8 *b, const u8 *c, const u8 *d, u8 *re, u8 *im, u8 *norms, u8 *bd) {
    const int n = M.n;
    std::vector<Raw<L>> A(n), B(n), C(n), D(n), X(n), k1(n), k2(n), k3(n);
    std::vector<Co<L>> U(n), V(n);
    load<L>(M, a, A.data()); load<L>(M, b, B.data()); load<L>(M, c, C.data()); load<L>(M, d, D.data());
    const size_t nb = (size_t)(M.D + 1) * L * 8;
    degnorm<L>(M, A.data(), norms); degnorm<L>(M, B.data(), norms + nb); degnorm<L>(M, C.data(), norms + 2 * nb); degnorm<L>(M, D.data(), norms + 3 * nb);
    for (int k = 0; k < n; k++) add<L>(X[k].w, A[k].w, B[k].w);
    cofs<L>(M, C.data(), U.data()); cofs<L>(M, X.data(), V.data()); pmul<L>(M, U.data(), V.data(), S, k1.data());
    for (int k = 0; k < n; k++) add<L>(X[k].w, C[k].w, D[k].w);
    cofs<L>(M, B.data(), U.data()); cofs<L>(M, X.data(), V.data()); pmul<L>(M, U.data(), V.data(), S, k2.data());
    for (int k = 0; k < n; k++) sub<L>(X[k].w, D[k].w, C[k].w);
    cofs<L>(M, A.data(), U.data()); cofs<L>(M, X.data(), V.data()); pmul<L>(M, U.data(), V.data(), S, k3.data());
    for (int k = 0; k < n; k++) { sub<L>(k2[k].w, k1[k].w, k2[k].w); add<L>(k3[k].w, k1[k].w, k3[k].w); }
    store<L>(M, k2.data(), re); store<L>(M, k3.data(), im);
    sumabs<L>(M, k2.data(), bd); sumabs<L>(M, k3.data(), bd + L * 8);
}

template <int L> static void halve(const Mon &M, int ax, int hi, const u8 *x, u8 *out, u8 *bd) {
    const int n = M.n, D = M.D;
    std::vector<Raw<L>> X(n), R(n), Q(n);
    load<L>(M, x, X.data());
    memset(R.data(), 0, sizeof(Raw<L>) * n);
    const int e0 = ax == 0, e1 = ax == 1, e2 = ax == 2;
    R[0] = X[idx(D * e0, D * e1, D * e2)];
    for (int m = D - 1; m >= 0; m--) {
        const int top = M.cnt[D - m];
        for (int k = 0; k < top; k++) {
            const int a = M.t0[k], b = M.t1[k], c = M.t2[k], ta = e0 ? a : e1 ? b : c;
            u64 v[L];
            if (ta) memcpy(v, R[idx(a - e0, b - e1, c - e2)].w, L * 8); else memset(v, 0, L * 8);
            if (hi) add<L>(v, v, R[k].w); else sub<L>(v, v, R[k].w);
            const u64 s = v[L - 1] & (1ull << 63);
            for (int q = 0; q < L - 1; q++) v[q] = (v[q] >> 1) | (v[q + 1] << 63);
            v[L - 1] = (v[L - 1] >> 1) | s;
            if (!ta) add<L>(v, v, X[idx(a + m * e0, b + m * e1, c + m * e2)].w);
            memcpy(Q[k].w, v, L * 8);
        }
        memcpy(R.data(), Q.data(), sizeof(Raw<L>) * top);
    }
    store<L>(M, R.data(), out);
    sumabs<L>(M, R.data(), bd);
}

template <int L> static void norm(const Mon &M, const u8 *x, u8 *out) { std::vector<Raw<L>> X(M.n); load<L>(M, x, X.data()); degnorm<L>(M, X.data(), out); }

extern "C" {
int pm_cmul(int D, int w2, int w3, int L, int S, const u8 *a, const u8 *b, const u8 *c, const u8 *d, u8 *re, u8 *im, u8 *norms, u8 *bd) {
    const Mon &M = tab(D, w2, w3);
    if (L == 8) cmul<8>(M, S, a, b, c, d, re, im, norms, bd); else if (L == 3) cmul<3>(M, S, a, b, c, d, re, im, norms, bd); else return 1;
    return 0;
}
int pm_halve(int D, int w2, int w3, int L, int ax, int hi, const u8 *x, u8 *out, u8 *bd) {
    const Mon &M = tab(D, w2, w3);
    if (L == 8) halve<8>(M, ax, hi, x, out, bd); else if (L == 3) halve<3>(M, ax, hi, x, out, bd); else return 1;
    return 0;
}
int pm_norm(int D, int w2, int w3, int L, const u8 *x, u8 *out) {
    const Mon &M = tab(D, w2, w3);
    if (L == 8) norm<8>(M, x, out); else if (L == 3) norm<3>(M, x, out); else return 1;
    return 0;
}
}

// ---------- the loop of leaf.rng, operation for operation as in Python.  Sum = the built-in sum() of Python 3.12 and later (with a correction term).
// The order of the steps of Sum is that of sum() in CPython, Python/bltinmodule.c (the method of A. Neumaier, 1974):
// Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
struct Sum {
    double hi = 0, lo = 0;
    void add(double x) { const double t = hi + x; lo += std::fabs(hi) >= std::fabs(x) ? (hi - t) + x : (x - t) + hi; hi = t; }
    double value() const { return lo != 0 && std::isfinite(lo) ? hi + lo : hi; }
};
// n pairs a (digits of N^2), b (digits of lam) as re, im; c = centre of N^2, centre of lam, errors of N^2, errors of lam; cs = cos, sin of the 180 directions
// out = lower bound, its direction (-1: none), upper bound, its direction
extern "C" void best_range(int n, const double *a, const double *b, const double *c, const double *cs, double *out) {
    out[1] = out[3] = -1;
    for (int i = 0; i < 180; i++) {
        const double tr = cs[2 * i], ti = cs[2 * i + 1], lc = tr * c[2] - ti * c[3], el = std::fabs(tr) * c[6] + std::fabs(ti) * c[7], e2 = std::fabs(tr) * c[4] + std::fabs(ti) * c[5], r2 = tr * c[0] - ti * c[1];
        Sum s; for (int k = 0; k < n; k++) s.add(std::fabs(tr * b[2 * k] - ti * b[2 * k + 1]));
        const double ls = s.value() + el; if (lc <= ls * 1.02) continue;
        auto w = [&](double m) { Sum q; for (int k = 0; k < n; k++) q.add(std::fabs(tr * (a[2 * k] - m * b[2 * k]) - ti * (a[2 * k + 1] - m * b[2 * k + 1]))); return q.value() + e2 + std::fabs(m) * el; };
        auto f = [&](double m) { return r2 - m * lc; };
        const double m0 = r2 / lc, far = 4 * (std::fabs(m0) + w(m0) / (lc - ls)); double lo = m0 - far - 1e-9, hi = m0;
        for (int k = 0; k < 50; k++) { const double m = (lo + hi) / 2; if (f(m) > w(m)) lo = m; else hi = m; }
        const double L = lo; lo = m0; hi = m0 + far + 1e-9;
        for (int k = 0; k < 50; k++) { const double m = (lo + hi) / 2; if (-f(m) > w(m)) hi = m; else lo = m; }
        if (out[1] < 0 || L > out[0]) { out[0] = L; out[1] = i; }
        if (out[3] < 0 || hi < out[2]) { out[2] = hi; out[3] = i; }
    }
}

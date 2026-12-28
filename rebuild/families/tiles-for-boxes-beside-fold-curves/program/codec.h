/* The range coder in this file writes its bytes in the steps of RangeEnc_ShiftLow of the LZMA SDK by Igor Pavlov, which is in the public domain (7-zip.org/sdk.html). */
// codec.h: rows of tile certificates as a short stream of bits. Writing and reading run through the SAME function row<..>(): the writer hands it the row, the reader gets the row out of it.
// A row = box, kill number, form, root, the few last-place corrections of the other numbers, scales, radii. What the reader can compute is not in the stream.
#pragma once
#include <vector>
#include "whole.h"

// ---------- range coder with adaptive bits (as in LZMA)
struct Prob { uint16_t p = 2048; uint8_t n = 0; void see(int b) { const int r = n < 5 ? ++n : 5; if (b) p -= (p - 31) >> r; else p += (4096 - 31 - p) >> r; } };      // p = chance of a 0 in 1/4096
struct Writer {
    static const bool writes = true; std::vector<uint8_t> out; u64 low = 0, held = 1; uint32_t range = 0xFFFFFFFFu; uint8_t cache = 0;
    void shift() { if ((uint32_t)low < 0xFF000000u || (low >> 32)) { uint8_t c = cache; do { out.push_back((uint8_t)(c + (uint8_t)(low >> 32))); c = 0xFF; } while (--held); cache = (uint8_t)(low >> 24); } held++; low = (low & 0x00FFFFFF) << 8; }
    int bit(Prob& q, int b) { const uint32_t m = (range >> 12) * q.p; if (b) { low += m; range -= m; } else range = m; q.see(b); while (range < (1u << 24)) range <<= 8, shift(); return b; }
    u64 plain(int n, u64 v) { while (n > 0) { const int k = n > 16 ? 16 : n; n -= k; range >>= k; low += (u64)range * ((v >> n) & ((1u << k) - 1)); while (range < (1u << 24)) range <<= 8, shift(); } return v; }
    void end() { for (int i = 0; i < 5; i++) shift(); }
};
struct Reader {
    static const bool writes = false; const uint8_t *at, *stop; uint32_t range = 0xFFFFFFFFu, code = 0; Reader(const uint8_t* a, const uint8_t* b) : at(a), stop(b) { for (int i = 0; i < 4; i++) code = code << 8 | next(); }
    uint8_t next() { return at < stop ? *at++ : 0; }
    int bit(Prob& q, int) { const uint32_t m = (range >> 12) * q.p; int b; if (code < m) { range = m; b = 0; } else { code -= m; range -= m; b = 1; } q.see(b); while (range < (1u << 24)) range <<= 8, code = code << 8 | next(); return b; }
    u64 plain(int n, u64) { u64 v = 0; while (n > 0) { const int k = n > 16 ? 16 : n; n -= k; range >>= k; const uint32_t d = code / range; code -= d * range; v = v << k | d; while (range < (1u << 24)) range <<= 8, code = code << 8 | next(); } return v; }
};
// a whole number: zero or not, sign, length in bits, its two highest bits below the first one, the rest plain
struct Number {
    Prob zero, sign, len[130], top[130][3];
    template <class X> i128 code(X& x, i128 v) {
        if (!x.bit(zero, v != 0)) return 0; const int neg = x.bit(sign, v < 0); u128 m = v < 0 ? -(u128)v : (u128)v; int n = 0; if (X::writes) while (n < 127 && (m >> n) > 1) n++;
        int k = 0; while (k < 127 && x.bit(len[k], k < n)) k++; n = k; u128 r = 1; int left = n; int t = 0; for (int j = 0; j < 2 && left > 0; j++) { left--; const int b = x.bit(top[n][t], (int)((m >> left) & 1)); r = r << 1 | b; t = 1 + b; }
        while (left > 0) { const int q = left > 48 ? 48 : left; left -= q; r = r << q | x.plain(q, (u64)(m >> left) & (((u64)1 << q) - 1)); }
        return neg ? -(i128)r : (i128)r;
    }
};

// ---------- numbers of two doubles, for the root itself
struct D2 { double h, l; };
static inline D2 sum2(double a, double b) { const double s = a + b, t = s - a; return {s, (a - (s - t)) + (b - t)}; }
static inline D2 quick(double a, double b) { const double s = a + b; return {s, b - (s - a)}; }
static inline D2 operator+(D2 p, D2 q) { D2 s = sum2(p.h, q.h), t = sum2(p.l, q.l); s = quick(s.h, s.l + t.h); return quick(s.h, s.l + t.l); }
static inline D2 operator-(D2 p) { return {-p.h, -p.l}; }
static inline D2 operator-(D2 p, D2 q) { return p + -q; }
static inline D2 operator*(D2 p, D2 q) { const double a = p.h * q.h, e = fma_(p.h, q.h, -a); return quick(a, e + (p.h * q.l + p.l * q.h)); }
typedef K<D2> Z2;
static inline Z2 real_times(D2 s, Z2 p) { return {s * p.a, s * p.b}; }
static void residual2(const Z2 z[7], double x2_, double x3_, C F[7]) {
    const D2 x2 = {x2_, 0}, x3 = {x3_, 0}, O = {0, 0}, I = {1, 0}, half = {0.5, 0}; const Z2 &W2 = z[0], &W3 = z[1], &v02 = z[2], &v12 = z[3], &v03 = z[4], &v13 = z[5], &v23 = z[6];
    const Z2 L02 = Z2{-x2, I} * Z2{O - W2.a, I - W2.b}, L12 = Z2{-x2, -I} * Z2{O - W2.a, -I - W2.b}, L03 = Z2{-x3, I} * Z2{O - W3.a, I - W3.b}, L13 = Z2{-x3, -I} * Z2{O - W3.a, -I - W3.b}, L23 = real_times(x2 - x3, W2 - W3);
    const Z2 q02 = v02 * v02, q12 = v12 * v12, q03 = v03 * v03, q13 = v13 * v13, q23 = v23 * v23, a = q02 * v02, b = q12 * v12, c = q03 * v03, d = q13 * v13, e = q23 * v23; Z2 A = W2 - W3; A.a = A.a - x2 + x3;
    const Z2 iB = turn(real_times(x3, W2) - real_times(x2, W3)), d0 = real_times(half, A - iB), d1 = real_times(half, A + iB), N = d1 * a - d0 * b; Z2 S = a + d - e; S.a = S.a - I;
    Z2 f[7] = {q02 * L02, q12 * L12, q03 * L03, q13 * L13, q23 * L23, d1 * (a - c) - d0 * (b - d), iB * (a * d - e) - N * S}; for (int i = 0; i < 5; i++) f[i].a = f[i].a + D2{4, 0}; for (int i = 0; i < 7; i++) F[i] = {f[i].a.h, f[i].b.h};
}
// the root near the start value: Newton steps in double, then corrections with a residual in two doubles; Y = the inverse of the Jacobian there. false = no root found
static bool polish(C z[7], double x2, double x3, Z2 r[7], C Y[7][7]) {
    C F[7], J[7][7]; double last = 1e300;
    for (int it = 0; it < 40; it++) {
        system<double>(z, x2, x3, F, J); inverse<true>(J, Y); double m = 0, s = 1; C w[7]; apply<true>(Y, F, w);
        for (int i = 0; i < 7; i++) { z[i] = z[i] - w[i]; m = std::max(m, std::fabs(w[i].a) + std::fabs(w[i].b)); s = std::max(s, std::fabs(z[i].a) + std::fabs(z[i].b)); }
        if (!(m < 1e6 * s)) return false;
        if (m < 1e-9 * s && m >= .25 * last) break;
        last = m; if (it == 39) return false;
    }
    system<double>(z, x2, x3, F, J); inverse<true>(J, Y); for (int i = 0; i < 7; i++) r[i] = {{z[i].a, 0}, {z[i].b, 0}}; last = 1e300;
    for (int it = 0; it < 12; it++) {
        residual2(r, x2, x3, F); C w[7]; apply<true>(Y, F, w); double m = 0; for (int i = 0; i < 7; i++) { r[i].a = r[i].a - D2{w[i].a, 0}; r[i].b = r[i].b - D2{w[i].b, 0}; m = std::max(m, std::fabs(w[i].a) + std::fabs(w[i].b)); }
        if (m < 1e-27 || m >= .5 * last) break;
        last = m;
    }
    return true;
}
// how far the saved root may lie from the exact one: the lower triangle of the covariance of its 14 numbers, from the rounding of the seven equations (size "noise") and of the numbers themselves
static void spread(const C z[7], const C Y[7][7], double x2, double x3, double noise, const double unit[14], double L[14][14]) {
    const auto n1 = [](C p) { return std::fabs(p.a) + std::fabs(p.b); }; double q[5], c[5]; for (int k = 0; k < 5; k++) q[k] = n1(z[2 + k] * z[2 + k]), c[k] = q[k] * n1(z[2 + k]);
    const double w2 = n1(z[0]), w3 = n1(z[1]), B = std::fabs(x3) * w2 + std::fabs(x2) * w3, D = w2 + w3 + std::fabs(x2) + std::fabs(x3) + B, t5 = D * (c[0] + c[1] + c[2] + c[3]), t6 = B * (c[0] * c[3] + c[4]) + D * (c[0] + c[1]) * (c[0] + c[3] + c[4] + 1);
    const double t[7] = {8, 8, 8, 8, 8, t5, t6}; double G[14][14];
    for (int a = 0; a < 7; a++) for (int b = 0; b <= a; b++) { double re = 0, im = 0; for (int j = 0; j < 7; j++) { const double s = noise * t[j], v = s * s; const C p = Y[a][j], r = Y[b][j]; re += v * (p.a * r.a + p.b * r.b); im += v * (p.b * r.a - p.a * r.b); }
        G[2 * a][2 * b] = re / (unit[2 * a] * unit[2 * b]); G[2 * a + 1][2 * b + 1] = re / (unit[2 * a + 1] * unit[2 * b + 1]); G[2 * a + 1][2 * b] = im / (unit[2 * a + 1] * unit[2 * b]); G[2 * a][2 * b + 1] = -im / (unit[2 * a] * unit[2 * b + 1]); }
    for (int a = 0; a < 14; a++) for (int b = 0; b <= a; b++) { double s = G[a][b] + (a == b ? 1.0 / 12 : 0); for (int k = 0; k < b; k++) s -= L[a][k] * L[b][k]; L[a][b] = a == b ? std::sqrt(std::max(s, 1.0 / 16)) : s / L[b][b]; }
    bool fine = true; for (int a = 0; a < 14; a++) for (int b = 0; b <= a; b++) if (!(std::fabs(L[a][b]) < 0x1p60)) fine = false;
    if (!fine) for (int a = 0; a < 14; a++) for (int b = 0; b <= a; b++) L[a][b] = a == b ? 1024 : 0;      // no estimate: a wide one for each number
}
// |z| rounded to the nearest double
static double modulus(C z) { const double p = std::fabs(z.a), q = std::fabs(z.b); double h = std::sqrt(p * p + q * q); if (h == 0) return 0; const D2 e = D2{p, 0} * D2{p, 0} + D2{q, 0} * D2{q, 0} - D2{h, 0} * D2{h, 0}; return h + (e.h + e.l) / (2 * h); }
// the positive eigenvector of a positive matrix, largest entry 1
static void perron(const double M[7][7], double v[7]) {
    double A[7][7]; memcpy(A, M, sizeof A);
    for (int it = 0; it < 7; it++) { double P[7][7], m = 0; for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) { double s = 0; for (int k = 0; k < 7; k++) s += A[i][k] * A[k][j]; P[i][j] = s; m = std::max(m, s); } int e; std::frexp(m, &e); for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) A[i][j] = std::ldexp(P[i][j], -e); }
    for (int i = 0; i < 7; i++) { v[i] = 0; for (int j = 0; j < 7; j++) v[i] += A[i][j]; }
    for (int it = 0; it < 3; it++) { double m = 0, w[7]; for (int i = 0; i < 7; i++) { w[i] = 0; for (int j = 0; j < 7; j++) w[i] += M[i][j] * v[j]; m = std::max(m, w[i]); } for (int i = 0; i < 7; i++) v[i] = w[i] / m; }
}
static double middle(const double v[7]) { double w[7]; memcpy(w, v, sizeof w); std::sort(w, w + 7); return w[3]; }

// ---------- one file of rows
struct Old { double x2, x3, h2, h3; C z[7][10]; };
struct State {
    bool sym; int shift; std::vector<Old> old; i128 box[4] = {0, 0, 0, 0}; int kill = 0, form = 0, stage = 0, pos = 0; long part[8] = {0};
    Prob same, size[2], kills[8][8], forms[4][4], prev[16], start, rare, stage0[3], stage1[3], longer_[2], asit, unit80[2], clean[2]; Number corner[4], sizes[2], raw[4], noise[16][8], scale[6], radius[2], fixes[3][10];
};
static inline double unit_of(double r) { if (std::fabs(r) < 0x1p-27) return 0x1p-80; int e; std::frexp(r, &e); return std::ldexp(1.0, e - 53); }
template <class X> static bool row(X& x, State& s, i128 f[455]) {
    const bool W = X::writes; const auto bits = [&]() { if constexpr (X::writes) return (long)(8 * (x.out.size() + x.held)) - (long)std::ilogb((double)x.range); else return 0L; }; long b0 = bits(); const auto lap = [&](int k) { const long b = bits(); s.part[k] += b - b0; b0 = b; };
    // box: both rows of a pair have the same one; else sizes and the lower left corner against the box before
    const bool second = !s.sym && (s.pos & 1); int same = W && f[0] == s.box[0] && f[1] == s.box[1] && f[2] == s.box[2] && f[3] == s.box[3];
    if (!(second && x.bit(s.same, same))) {
        i128 q[4]; for (int k = 0; k < 4; k++) q[k] = W ? f[k] >> s.shift : 0; i128 o[4]; for (int k = 0; k < 4; k++) o[k] = s.box[k] >> s.shift;
        for (int k = 0; k < 2; k++) { const int c = 2 * k + 1; if (x.bit(s.size[k], W && q[c] != o[c])) q[c] = o[c] + s.sizes[k].code(x, q[c] - o[c]); else q[c] = o[c]; }
        for (int k = 0; k < 2; k++) { const i128 h = q[2 * k + 1], a = o[2 * k] - o[2 * k + 1], v = s.corner[k].code(x, W ? q[2 * k] - h - a : 0); q[2 * k] = a + v + h; }
        for (int k = 0; k < 4; k++) s.box[k] = q[k] << s.shift;
    }
    for (int k = 0; k < 4; k++) f[k] = s.box[k];
    const double x2 = from80(f[0]), h2 = from80(f[1]), x3 = from80(f[2]), h3 = from80(f[3]); lap(0);
    // kill number (0 .. 7), form (0 .. 3)
    { int v = W ? (int)f[454] : 0, t = 1; for (int k = 2; k >= 0; k--) t = 2 * t + x.bit(s.kills[s.kill][t], v >> k & 1); s.kill = t - 8; f[454] = s.kill; }
    C root[7]; if (W) for (int i = 0; i < 7; i++) root[i] = {from80(f[4 + 21 * i]), from80(f[5 + 21 * i])};
    int form = s.form; long wrong = 0;
    if (W) { long best = -1; for (int k = 0; k < 4; k++) { const int g = (s.form + k) & 3; long bad = 0; Tile t; certificate(g, root, x2, x3, h2, h3, t, [&](double& v, int p) { bad += to80(v) != f[p]; }); if (best < 0 || bad < best) best = wrong = bad, form = g; if (best < 40) break; } }
    { int t = 1; for (int k = 1; k >= 0; k--) t = 2 * t + x.bit(s.forms[s.form][t], form >> k & 1); s.form = form = t - 4; } lap(1);
    // root: a start value out of the polynomials of an earlier row, or written out; then the exact root, then the difference in units of the last place
    C z[7], Y[7][7]; Z2 r[7]; double unit[14], L[14][14]; int from_row = 0; const int have = (int)s.old.size(), usual = s.sym ? 1 : 2; bool good = false;
    const auto guess = [&](int back) { const Old& o = s.old[have - back]; const double u = (x2 - o.x2) / o.h2, v = (x3 - o.x3) / o.h3, u2 = u * u, uv = u * v, v2 = v * v, m[10] = {1, u, v, u2, uv, v2, u2 * u, u2 * v, u * v2, v2 * v}; for (int i = 0; i < 7; i++) { z[i] = {0, 0}; for (int k = 9; k >= 0; k--) z[i] = z[i] + times(m[k], o.z[i][k]); } return polish(z, x2, x3, r, Y); };
    const auto near_ = [&]() { double e = 0, m = 1; for (int i = 0; i < 7; i++) e = std::max(e, std::fabs(root[i].a - r[i].a.h) + std::fabs(root[i].b - r[i].b.h)), m = std::max(m, std::fabs(root[i].a) + std::fabs(root[i].b)); return e < 1e-10 * m; };
    if (W) { for (int k = 0; k < 15 && !good; k++) { const int back = k == 0 ? usual : k <= usual - 1 ? k : k + (k >= usual); if (back > have || back < 1) continue; if (guess(back) && near_()) good = true, from_row = back; } }
    if (!x.bit(s.start, good)) {
        for (int i = 0; i < 14; i++) { double& v = i & 1 ? z[i / 2].b : z[i / 2].a; const float g = W ? (float)(i & 1 ? root[i / 2].b : root[i / 2].a) : 0; uint32_t w; memcpy(&w, &g, 4); w = (uint32_t)x.plain(32, w); float h; memcpy(&h, &w, 4); v = h; }
        good = polish(z, x2, x3, r, Y) && (!W || near_()); good = x.bit(s.rare, !good) == 0;
    } else { int k = 1; while (k < have && x.bit(s.prev[std::min(k, 15)], k == from_row ? 0 : 1)) k++; if (!W) good = guess(k); }
    if (!good) for (int i = 0; i < 7; i++) f[4 + 21 * i] = s.raw[0].code(x, f[4 + 21 * i]), f[5 + 21 * i] = s.raw[0].code(x, f[5 + 21 * i]);
    else {
        bool fine = false; for (int k = 0; k < 14; k++) { unit[k] = unit_of(k & 1 ? r[k / 2].b.h : r[k / 2].a.h); if (W && f[4 + 21 * (k / 2) + (k & 1)] % to80(unit[k])) fine = true; }
        if (x.bit(s.unit80[0], fine)) for (double& u : unit) u = 0x1p-80;
        C zr[7]; for (int i = 0; i < 7; i++) zr[i] = {r[i].a.h, r[i].b.h}; spread(zr, Y, x2, x3, form < 2 ? 0x1p-54 : 0x1p-65, unit, L); double y[14];
        for (int k = 0; k < 14; k++) {
            const D2 e = k & 1 ? r[k / 2].b : r[k / 2].a; double m = e.l / unit[k]; for (int j = 0; j < k; j++) m += L[k][j] * y[j]; if (!(std::fabs(m) < 0x1p62)) m = 0; const i128 base = to80(e.h), u = to80(unit[k]); const double near = std::nearbyint(m), rest = m - near, sd = L[k][k];
            i128& g = f[4 + 21 * (k / 2) + (k & 1)]; i128 d = W ? (g - base) / u - (i128)near : 0; const int l2 = std::max(0, std::ilogb(sd) - 1), c = sd < 1.5 ? (sd < .4 ? 0 : sd < .6 ? 1 : sd < .9 ? 2 : 3) : 4 + std::min(3, (int)(4 * (sd / std::ldexp(1.0, std::ilogb(sd)) - 1))) + (l2 ? 4 : 0), way = rest < 0 ? -1 : 1, w = c < 4 ? std::min(7, (int)(16 * std::fabs(rest))) : 0;
            i128 hi = way * (d >> l2) , lo = 0; if (l2) { hi = d >> l2; lo = d - (hi << l2); hi = s.noise[c][0].code(x, hi); lo = (i128)x.plain(l2, (u64)lo); d = (hi << l2) + lo; } else d = way * s.noise[c][w].code(x, way * d);
            y[k] = ((double)d + near - m) / sd; g = base + (d + (i128)near) * u;
        }
    }
    for (int i = 0; i < 7; i++) root[i] = {from80(f[4 + 21 * i]), from80(f[5 + 21 * i])}, f[24 + 21 * i] = 0; lap(2);
    // the other numbers, each corrected as it comes
    Tile t; const bool any = x.bit(s.clean[s.kill == 3], wrong != 0); certificate(form, root, x2, x3, h2, h3, t, [&](double& v, int p) {
        const i128 n = to80(v); if (!any) { f[p] = n; return; } const int g = p >= 151 ? ((p - 151) % 6 < 2 ? 0 : 2) : 1; int c = 9, way = 1; if (v != 0 && std::fabs(v) < 0x1p-27) { const double y = std::ldexp(v, 80), fr = y - std::floor(y); way = fr < .5 ? 1 : -1; c = std::min(7, (int)(16 * std::fabs(fr - .5))); if (std::fabs(y) < 64) c = 8; }
        const i128 d = way * s.fixes[g][c].code(x, W ? way * (f[p] - n) : 0); if (d) v += std::ldexp((double)d, -80); f[p] = n + d; }); lap(3);
    // scales and radii
    Checked k; k.x2c = f[0]; k.h2 = f[1]; k.x3c = f[2]; k.h3 = f[3]; for (int i = 0; i < 7; i++) { k.z[i].n = N3; k.z[i].e = 0; for (int j = 0; j < 10; j++) k.z[i].r[j] = f[4 + 21 * i + 2 * j], k.z[i].i[j] = f[5 + 21 * i + 2 * j]; for (int j = 0; j < 7; j++) for (int m = 0; m < 3; m++) k.Y[i][j].r[m] = f[151 + 42 * i + 6 * j + 2 * m], k.Y[i][j].i[m] = f[152 + 42 * i + 6 * j + 2 * m]; }
    residual_bounds(k); double base[7], M[7][7]; i128 sc[7], rC = 0, rT = 0; for (int i = 0; i < 7; i++) base[i] = std::max(modulus(root[i]), 0.1), sc[i] = to80(base[i]);
    static const int MULT[6] = {23, 50, 120, 300, 800, 2000}; const bool passes = attempt(k, sc, 23, rC, rT, M) == 0; bool eq = W; if (W) for (int i = 0; i < 7; i++) { const i128 e = sc[i] - f[447 + i]; if (e > ((i128)1 << 40) || e < -((i128)1 << 40)) eq = false; }
    int stage = 0; double v[7], p[7]; const auto scaled_to = [&](int st) { if (st == 1) { perron(M, v); double m = 0; for (double q : v) m = std::max(m, q); for (double& q : v) q = std::max(q / m, 1e-6); const double g = middle(base) / middle(v); for (int i = 0; i < 7; i++) p[i] = std::min(std::max(v[i] * g, 0.35 * base[i]), 2.8 * base[i]); for (int i = 0; i < 7; i++) sc[i] = to80(p[i]); }
        else { attempt(k, sc, 23, rC, rT, M); perron(M, v); double m = 0, b = 1; for (double q : v) m = std::max(m, q); for (double q : base) b = std::max(b, q); for (int i = 0; i < 7; i++) p[i] = std::max(v[i] / m, 1e-6) * b, sc[i] = std::max((i128)1 << 36, to80(p[i])); } };
    if (x.bit(s.stage0[passes ? 0 : 1 + (s.stage > 1)], W && !eq)) {
        stage = 1; scaled_to(1); bool far = false; if (W) { for (int i = 0; i < 7; i++) { const double e = from80(f[447 + i]); if (std::fabs(p[i] - e) > 1e-7 * e) far = true; } }
        if (x.bit(s.stage1[s.stage], far)) { stage = 2; scaled_to(2); }
    }
    s.stage = stage; bool changed = false;
    { int odd = 0; if (W) for (int i = 0; i < 7; i++) if ((f[447 + i] - sc[i]) % to80(unit_of(from80(sc[i])))) odd = 1; odd = x.bit(s.unit80[1], odd); for (int i = 0; i < 7; i++) { const i128 u = odd ? 1 : to80(unit_of(from80(sc[i]))); const bool cut = stage == 1 && (p[i] == 0.35 * base[i] || p[i] == 2.8 * base[i]); const i128 d = s.scale[stage == 0 ? 0 : cut ? 1 : v[i] == 1 ? 2 : 2 + stage].code(x, W ? (f[447 + i] - sc[i]) / u : 0); if (d) changed = true; f[447 + i] = sc[i] = sc[i] + d * u; } } lap(4);
    int best = radii(k, sc, MULT, stage == 0 && passes && !changed ? 1 : 0, 3, rC, rT, M); if (best == 2) { int more = 0; i128 c = rC, u = rT; if (W) more = !(rC == f[445] && rT == f[446]); if (x.bit(s.longer_[0], more)) best = radii(k, sc, MULT, 3, 6, c, u, M), rC = c, rT = u; }
    if (x.bit(s.asit, W && !(rC == f[445] && rT == f[446]))) { rC += s.radius[0].code(x, f[445] - rC); rT += s.radius[1].code(x, f[446] - rT); } f[445] = rC; f[446] = rT; lap(5);
    Old o; o.x2 = x2; o.x3 = x3; o.h2 = h2; o.h3 = h3; memcpy(o.z, t.z, sizeof o.z); for (int i = 0; i < 7; i++) o.z[i][0] = root[i]; s.old.push_back(o); if (s.old.size() > 64) s.old.erase(s.old.begin(), s.old.begin() + 32); s.pos++; return true;
}

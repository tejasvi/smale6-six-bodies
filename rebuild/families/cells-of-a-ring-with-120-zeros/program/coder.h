/* The range coder in this file writes its bytes in the steps of RangeEnc_ShiftLow of the LZMA SDK by Igor Pavlov, which is in the public domain (7-zip.org/sdk.html). */
// coder.h: an arithmetic coder for whole numbers of which mean and spread are known. One object writes or reads; the calls are the same.
// The bell curve is computed here from + - * / alone, so that every machine has the same table.
#pragma once
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef __int128 i128;
struct Bell {                                     // F(z), 0 <= z < 16, in steps of 1/64, scaled to 65280: nine parts of spread 1, one part of spread 3
    int F[1025];
    static double ex(double x) { double y = x / 1024, s = 1, t = 1; for (int k = 1; k < 9; k++) { t = t * y / k; s = s + t; } for (int k = 0; k < 10; k++) s = s * s; return s; }   // e^x for -130 < x <= 0
    Bell() { std::vector<double> c(1025, 0.0); double s = 0; const double h = 1.0 / 256; auto f = [](double z) { return 0.9 * ex(-z * z / 2) + 0.1 / 3 * ex(-z * z / 18); };
        for (int i = 0; i < 1024; i++) { double z = i / 64.0; s = s + h / 3 * (f(z) + 4 * f(z + h) + 2 * f(z + 2 * h) + 4 * f(z + 3 * h) + f(z + 4 * h)); c[i + 1] = s; }
        for (int i = 0; i <= 1024; i++) F[i] = (int)(32640.0 * c[i] / s + 0.5); }
    int at(double z) const { bool neg = z < 0; if (neg) z = -z; int v; if (z >= 16) v = 32640; else { double u = z * 64; int i = (int)u; v = F[i] + (int)((F[i + 1] - F[i]) * (u - i)); } return neg ? 32640 - v : 32640 + v; }
};
static const Bell BELL;
struct Coder {
    bool wr; std::vector<uint8_t> b; const uint8_t *p = nullptr, *e = nullptr; uint64_t low = 0; uint32_t rng = 0xFFFFFFFFu, code = 0; uint8_t cache = 0; uint64_t pend = 1; double cost = 0; bool dry = false;
    explicit Coder(bool w) : wr(w) {}
    Coder(const uint8_t* q, size_t n) : wr(false), p(q), e(q + n) { for (int i = 0; i < 5; i++) code = code << 8 | next(); }
    uint8_t next() { return p < e ? *p++ : 0; }
    void shift() { if ((uint32_t)low < 0xFF000000u || (low >> 32)) { uint8_t c = (uint8_t)(low >> 32); uint8_t t = cache; do { b.push_back((uint8_t)(t + c)); t = 0xFF; } while (--pend); cache = (uint8_t)(low >> 24); } pend++; low = (low & 0x00FFFFFFu) << 8; }
    void put(uint32_t lo, uint32_t fr, int bits) { uint32_t r = rng >> bits; low += (uint64_t)r * lo; rng = r * fr; while (rng < (1u << 24)) { rng <<= 8; shift(); } }
    uint32_t get(int bits) { uint32_t r = rng >> bits, v = code / r; uint32_t m = (1u << bits) - 1; return v > m ? m : v; }
    void take(uint32_t lo, uint32_t fr, int bits) { uint32_t r = rng >> bits; code -= r * lo; rng = r * fr; while (rng < (1u << 24)) { rng <<= 8; code = code << 8 | next(); } }
    void end() { for (int i = 0; i < 5; i++) shift(); while (b.size() > 1 && b.back() == 0) b.pop_back(); }
    uint64_t raw(uint64_t v, int n) {              // n equal bits, highest first
        uint64_t r = 0; if (dry) { cost += n; return v; }
        while (n > 0) { int k = n > 12 ? 12 : n; n -= k; if (wr) { put((uint32_t)(v >> n & ((1u << k) - 1)), 1, k); } else { uint32_t t = get(k); take(t, 1, k); r = r << k | t; } }
        return wr ? v : r;
    }
    int64_t gauss(int64_t v, double m, double s) { // a whole number near m, spread s
        if (!(s > 0.25)) s = 0.25; if (!(s < 1e17)) s = 1e17; int x; std::frexp(s, &x); int sh = x > 5 ? x - 5 : 0; double f = std::ldexp(1.0, sh), c = std::floor(m / f); int64_t ci = (int64_t)c; double q = f / s, r = (m / f - c) * q;   // cells of width f; window -127 .. 127 around c
        auto C = [&](int k) { return BELL.at((k - 0.5 / f) * q - r) + (k + 127); };          // probability below cell k, k = -127 .. 128
        if (wr) {
            int64_t h = (v >> sh) - ci; if (h < -127 || h > 127) { if (dry) { int64_t a = v - (ci << sh); if (a < 0) a = -a; int k = 0; while (k < 63 && a >> k) k++; cost += 16 + 7 + k; return v; } put(65535, 1, 16); int64_t a = v - (ci * ((int64_t)1 << sh)); uint64_t z = a < 0 ? ((uint64_t)(-(a + 1)) << 1 | 1) : (uint64_t)a << 1; int k = 0; while (k < 64 && z >> k) k++; raw(k, 7); raw(z, k); return v; }
            int lo = C((int)h), hi = C((int)h + 1); if (dry) { cost += 16 - std::log2((double)(hi - lo)) + sh; return v; } put(lo, hi - lo, 16); if (sh) raw((uint64_t)v & (((uint64_t)1 << sh) - 1), sh); return v;
        }
        uint32_t t = get(16); if (t == 65535) { take(65535, 1, 16); int k = (int)raw(0, 7); uint64_t z = raw(0, k); int64_t a = z & 1 ? -(int64_t)(z >> 1) - 1 : (int64_t)(z >> 1); return a + ci * ((int64_t)1 << sh); }
        int a = -127, z = 128; while (z - a > 1) { int k = (a + z) >> 1; if ((uint32_t)C(k) <= t) a = k; else z = k; } int lo = C(a), hi = C(a + 1); take(lo, hi - lo, 16); int64_t h = (int64_t)a + ci; uint64_t w = sh ? raw(0, sh) : 0; return h * ((int64_t)1 << sh) + (int64_t)w;
    }
};

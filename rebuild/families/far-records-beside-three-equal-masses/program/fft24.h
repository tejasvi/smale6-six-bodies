// fft24.h: the discrete Fourier transform of 24 numbers, forward, with the steps and constants of pocketfft (the transform inside numpy): one pass of 8, one of 3.
// Copyright (C) 2010-2024 Max-Planck-Society, author Martin Reinecke; licence BSD-3-Clause, see POCKETFFT_LICENSE.txt beside this file.
#pragma once
#include "linear.h"
// the factors of the pass of 8 for the numbers 1 and 2 of every block, as pocketfft computes them: cos and sin of 2 pi j i / 24
static const C TWIST[2][7] = {
    {{0x1.ee8dd4748bf15p-1, 0x1.0907dc1930691p-2}, {0x1.bb67ae8584caap-1, 0x1.0000000000000p-1}, {0x1.6a09e667f3bcdp-1, 0x1.6a09e667f3bccp-1}, {0x1.0000000000000p-1, 0x1.bb67ae8584caap-1},
     {0x1.0907dc1930690p-2, 0x1.ee8dd4748bf14p-1}, {0x0.0p+0, 0x1.fffffffffffffp-1}, {-0x1.0907dc193068fp-2, 0x1.ee8dd4748bf15p-1}},
    {{0x1.bb67ae8584caap-1, 0x1.0000000000000p-1}, {0x1.0000000000000p-1, 0x1.bb67ae8584caap-1}, {0x0.0p+0, 0x1.fffffffffffffp-1}, {-0x1.0000000000000p-1, 0x1.bb67ae8584caap-1},
     {-0x1.bb67ae8584caap-1, 0x1.ffffffffffffep-2}, {-0x1.0000000000000p+0, -0x0.0p+0}, {-0x1.bb67ae8584caap-1, -0x1.ffffffffffffep-2}}};
static inline C plus(C a, C b) { return {a.r + b.r, a.i + b.i}; }
static inline C minus(C a, C b) { return {a.r - b.r, a.i - b.i}; }
static inline void both(C& a, C& b) { C t = a; a = plus(a, b); b = minus(t, b); }
static inline C turn90(C a) { return {a.i, -a.r}; }
static inline C twisted(C v, C w) { return {v.r * w.r + v.i * w.i, v.i * w.r - v.r * w.i}; }
static void fft24(C* x) {
  const double H = 0.707106781186547524400844362104849L, S3 = -0.8660254037844386467637231707529362L;
  C y[24];
  for (int i = 0; i < 3; i++) {
    const C* c = x + i;
    C a1 = plus(c[3], c[15]), a5 = minus(c[3], c[15]), a3 = plus(c[9], c[21]), a7 = minus(c[9], c[21]);
    a7 = turn90(a7); both(a1, a3); a3 = turn90(a3); both(a5, a7);
    a5 = {H * (a5.r + a5.i), H * (a5.i - a5.r)}; a7 = {H * (a7.i - a7.r), H * (-a7.r - a7.i)};
    C a0 = plus(c[0], c[12]), a4 = minus(c[0], c[12]), a2 = plus(c[6], c[18]), a6 = turn90(minus(c[6], c[18]));
    both(a0, a2); both(a4, a6);
    C o[8] = {plus(a0, a1), plus(a4, a5), plus(a2, a3), plus(a6, a7), minus(a0, a1), minus(a4, a5), minus(a2, a3), minus(a6, a7)};
    y[i] = o[0];
    for (int j = 1; j < 8; j++) y[i + 3 * j] = i ? twisted(o[j], TWIST[i - 1][j - 1]) : o[j];
  }
  for (int k = 0; k < 8; k++) {
    C t0 = y[3 * k], t1 = plus(y[3 * k + 1], y[3 * k + 2]), t2 = minus(y[3 * k + 1], y[3 * k + 2]);
    x[k] = plus(t0, t1);
    C ca = {t0.r + t1.r * -0.5, t0.i + t1.i * -0.5}, cb = {-t2.i * S3, t2.r * S3};
    x[k + 8] = plus(ca, cb); x[k + 16] = minus(ca, cb);
  }
}

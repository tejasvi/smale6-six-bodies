"""Double precision with the same last digit on every machine: each step is one +, -, *, / or square root of two double numbers, rounded once, or one a * b + c, rounded once (fma).

The functions sin, cos, atan2, power and size below, with the numbers in double_tables.txt, are a translation into Python of parts of the GNU C Library, version 2.41
(https://ftp.gnu.org/gnu/glibc/glibc-2.41.tar.xz, folder sysdeps/ieee754/dbl-64), as they run on a processor with fused multiply-add:
  sin, cos   s_sin.c, sincostab.c            IBM Accurate Mathematical Library, written by International Business Machines Corp., Copyright (C) 2001-2025 Free Software Foundation, Inc.
  atan2      e_atan2.c, atnat2.h, uatan.tbl  IBM Accurate Mathematical Library, written by International Business Machines Corp., Copyright (C) 2001-2025 Free Software Foundation, Inc.
  power      e_pow.c, e_pow_log_data.c, e_exp_data.c                            Copyright (C) 2018-2025 Free Software Foundation, Inc.
  size       e_hypot.c, after C. F. Borges, arXiv 1904.09481                    Copyright (C) 2021-2025 Free Software Foundation, Inc.
SPDX-License-Identifier: LGPL-2.1-or-later
This file is free software; you can redistribute it and/or modify it under the terms of the GNU Lesser General Public License as published by the Free Software Foundation; either version 2.1 of the
License, or (at your option) any later version. It is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A
PARTICULAR PURPOSE. The text of the licence is in LICENSE_LGPL.txt.
What was changed: written in Python in place of C; only the branches that this folder needs are here (sine and cosine for small arguments, power for results of ordinary size, no error numbers, rounding to
nearest); the tables were rewritten as hexadecimal words. All other functions of this file (the complex numbers Z and the fit of a solution) were written for this folder and are under the same licence.

Z is a complex number whose products and quotients (R. L. Smith's formula) are made of such single steps, in the order in which
Python 3.14 makes them, down to the sign of a zero."""
import math, os, struct
import mpmath as mp
import common as E
import quantities as G
K = G.K
# a * b + c rounded once. Python before 3.13 has no such function, and one C library (glibc 2.43 on a processor without the instruction) rounds some ties to the wrong side: then whole numbers do it.
TIES = ("-0x1.286cp+14 -0x1.4ce5fe1p+28 0x1.bc92bfcf01ad9p+53 0x1.bcc2ee9adae36p+53", "0x1.c3496p+19 -0x1.ab0742p+23 0x1.5495b7d8b3799p+53 0x1.54379ed2e4284p+53",
        "0x1.17ep+11 0x1.aada7aeep+31 -0x1.4811abf9adf3cp+53 -0x1.47d756c649558p+53", "0x1.9c9c5ap+23 0x1.d40f2p+19 -0x1.2ba8d0c10205ap+53 -0x1.2b4a83fa596b8p+53")
try:
    from math import fma
    if any(fma(*[float.fromhex(w) for w in t.split()[:3]]) != float.fromhex(t.split()[3]) for t in TIES): raise ImportError
except ImportError:
    def fma(a, b, c):
        "a * b + c, rounded once"
        (p, q), (r, s), (t, u) = a.as_integer_ratio(), b.as_integer_ratio(), c.as_integer_ratio()
        d = q * s; n = p * r * u + t * d; return n / (d * u) if n else a * b + c
_h = float.fromhex
bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]; real = lambda n: struct.unpack("<d", struct.pack("<Q", n & 0xffffffffffffffff))[0]
_T = [[int(w, 16) for w in p.split("\n", 1)[1].split()] for p in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "double_tables.txt")).read().split("\n# ")[1:]]
SC = [real(w) for w in _T[0]]; CIJ = [[real(w) for w in _T[1][7 * i:7 * i + 7]] for i in range(241)]; PL = [[real(w) for w in _T[2][3 * i:3 * i + 3]] for i in range(128)]; EX = [(real(_T[3][2 * i]), _T[3][2 * i + 1]) for i in range(128)]
S1, S2, S3, S4, S5 = map(_h, "-0x1.5555555555555p-3 0x1.1111111110ECEp-7 -0x1.A01A019DB08B8p-13 0x1.71DE27B9A7ED9p-19 -0x1.ADDFFC2FCDF59p-26".split())
SN3, SN5, CS2, CS4, CS6 = -1.66666666666664880952546298448555E-01, 8.33333214285722277379541354343671E-03, 4.99999999999999999999950396842453E-01, -4.16666666666664434524222570944589E-02, 1.38888874007937613028114285595617E-03
BIG = _h("0x1.8p45"); TINY, TWO52, UP, DOWN = map(_h, "0x1p-54 0x1p52 0x1p500 0x1p-500".split()); HP0, HP1 = _h("0x1.921FB54442D18p0"), _h("0x1.1A62633145C07p-54")
def _cos_part(x, dx):
    if x < 0.0: dx = -dx
    a = abs(x); w = BIG + a; k = 4 * int((w - BIG) * 128.0); x = a - (w - BIG) + dx; xx = x * x
    s = fma(x * xx, fma(xx, SN5, SN3), x); c = xx * fma(xx, fma(xx, CS6, CS4), CS2)
    sn, ssn, cs, ccs = SC[k:k + 4]; return cs + fma(-sn, s, fma(-cs, c, fma(-s, ssn, ccs)))
def _sin_part(x, dx):
    a = abs(x)
    if a < 0.126:
        xx = x * x; p = fma(fma(fma(fma(S5, xx, S4), xx, S3), xx, S2), xx, S1)
        return x + fma(fma(p, x, -0.5 * dx), xx, dx) if dx != 0.0 else x + (p * x) * xx
    d = -dx if x <= 0.0 else dx
    w = BIG + a; k = 4 * int((w - BIG) * 128.0); y = a - (w - BIG); xx = y * y
    s = y + fma(y * xx, fma(xx, SN5, SN3), d); c = fma(y, d, xx * fma(xx, fma(xx, CS6, CS4), CS2))
    sn, ssn, cs, ccs = SC[k:k + 4]; r = sn + fma(cs, s, fma(-sn, c, fma(s, ccs, ssn))); return -r if x < 0.0 else r
def sin(x):
    a = abs(x)
    if a < _h("0x1p-26"): return x
    if a < 0.85546875: return _sin_part(x, 0.0)
    r = _cos_part(HP0 - a, HP1); return -r if x < 0.0 else r
def cos(x):
    a = abs(x)
    if a < _h("0x1p-27"): return 1.0
    if a < 0.85546875: return _cos_part(x, 0.0)
    y = HP0 - a; b = y + HP1; return _sin_part(b, (y - b) + HP1)
D3, D5, D7, D9, D11, D13 = (real(int(x, 16)) for x in "bfd5555555555555 3fc99999999997fd bfc24924923f7603 3fbc71c6e5129a3b bfb7458022b13c25 3fb375f08b31cbce".split())
OPI, OPI1, HPI, HPI1 = (real(int(x, 16)) for x in "400921fb54442d18 3ca1a62633145c07 3ff921fb54442d18 3c91a62633145c07".split())
def atan2(y, x):
    ax, ay = abs(x), abs(y)
    if ay == 0.0: return math.copysign(0.0 if math.copysign(1.0, x) > 0 else OPI, y)
    if ax == 0.0: return math.copysign(HPI, y)
    e = (bits(ay) >> 52) - (bits(ax) >> 52)
    if e >= 57: return math.copysign(HPI, y)
    if e <= -57: return math.copysign(ay / ax if x > 0.0 else OPI, y)
    if ax < DOWN or ay < DOWN: ax *= UP; ay *= UP
    if ax > UP or ay > UP: ax *= DOWN; ay *= DOWN
    lo, hi = (ay, ax) if ay < ax else (ax, ay)
    u = lo / hi; v = hi * u; du = ((lo - v) - fma(hi, u, -v)) / hi
    if u < 0.0625:
        v = u * u; p = fma(v, fma(v, fma(v, fma(v, fma(v, D13, D11), D9), D7), D5), D3); w = u * v
        if x > 0.0 and ay < ax: return math.copysign(u + fma(w, p, du), y)
        q = w * p      # in the three other cases this product is rounded by itself
        if x > 0.0: t = HPI - u; z = t + (((HPI1 + ((HPI - t) - u)) - du) - q)
        elif ax < ay: t = HPI + u; z = t + (((HPI1 + ((HPI - t) + u)) + du) + q)
        else: t = OPI - u; z = t + (((OPI1 + ((OPI - t) - u)) - du) - q)
        return math.copysign(z, y)
    i = int((TWO52 + 256.0 * u) - TWO52) - 16; c0, c1, c2, c3, c4, c5, c6 = CIJ[i]
    if x > 0.0 and ay < ax:
        t = u - c0; v = t + du; dv = (t - v) + du if abs(t) > abs(du) else (du - v) + t
        q = fma(v, fma(v, fma(v, c6, c5), c4), c3); z = c1 + fma(v, c2, fma(dv, c2, v * v * q))
    else:
        v = (u - c0) + du; p = fma(v, fma(v, fma(v, fma(v, c6, c5), c4), c3), c2)
        if x > 0.0: z = (HPI - c1) + fma(-v, p, HPI1)
        elif ax < ay: z = (HPI + c1) + fma(v, p, HPI1)
        else: z = (OPI - c1) + fma(-v, p, OPI1)
    return math.copysign(z, y)
LN2HI, LN2LO = _h("0x1.62e42fefa3800p-1"), _h("0x1.ef35793c76730p-45")
A1, A2, A3, A4, A5, A6 = _h("0x1.555555555556p-2") * -2, _h("-0x1.0000000000006p-2") * -2, _h("0x1.999999959554ep-3") * 4, _h("-0x1.555555529a47ap-3") * 4, _h("0x1.2495b9b4845e9p-3") * -8, _h("-0x1.0002b8b263fc3p-3") * -8
INVLN2N = _h("0x1.71547652b82fep0") * 128; NL2H, NL2L, SHIFT = _h("-0x1.62e42fefa0000p-8"), _h("-0x1.cf79abc9e3b3ap-47"), _h("0x1.8p52")
C2, C3, C4, C5 = map(_h, "0x1.ffffffffffdbdp-2 0x1.555555555543cp-3 0x1.55555cf172b91p-5 0x1.1111167a4d017p-7".split()); OFF = 0x3fe6955500000000
def power(x, y):
    "x ** y for x > 0 of ordinary size, or x < 0 and whole y; |result| of ordinary size"
    if y == 0.0 or x == 1.0: return 1.0
    if x == 0.0: return 0.0 if y > 0 else math.inf
    ix = bits(abs(x)); t = ix - OFF; i = (t >> 45) & 127; k = t >> 52; z = real(ix - (k << 52)); kd = float(k); invc, logc, tail = PL[i]
    r = fma(z, invc, -1.0); t1 = fma(kd, LN2HI, logc); t2 = t1 + r; l1 = fma(kd, LN2LO, tail); l2 = t1 - t2 + r
    ar = -0.5 * r; ar2 = r * ar; ar3 = r * ar2; hi = t2 + ar2; l3 = fma(ar, r, -ar2); l4 = t2 - hi + ar2
    p = fma(ar2, fma(ar2, fma(r, A6, A5), fma(r, A4, A3)), fma(r, A2, A1)); lo = fma(ar3, p, l1 + l2 + l3 + l4); h = hi + lo; l = hi - h + lo
    e = y * h; el = fma(y, l, fma(y, h, -e))
    if abs(e) < TINY: s = 1.0 + e
    else:
        kd = fma(INVLN2N, e, SHIFT); ki = bits(kd); kd -= SHIFT; n = int(kd); r = fma(kd, NL2L, fma(kd, NL2H, e)); r += el
        tl, sb = EX[n & 127]; r2 = r * r; tm = fma(r2 * r2, fma(r, C5, C4), fma(r2, fma(r, C3, C2), tl + r)); sc = real(sb + (n << 45)); s = fma(sc, tm, sc)
    return -s if x < 0.0 and y % 2.0 == 1.0 else s
def cube(x): return power(x, 3.0)
class Z:
    __slots__ = ("real", "imag")
    def __init__(s, a, b=0.0): s.real = a; s.imag = b
    def __add__(s, o): return Z(s.real + o.real, s.imag + o.imag) if o.__class__ is Z else Z(s.real + o, s.imag)
    __radd__ = __add__
    def __sub__(s, o): return Z(s.real - o.real, s.imag - o.imag) if o.__class__ is Z else Z(s.real - o, s.imag)
    def __rsub__(s, o): return Z(o - s.real, -s.imag)
    def __neg__(s): return Z(-s.real, -s.imag)
    def __mul__(s, o):
        if o.__class__ is not Z: return Z(s.real * o, s.imag * o)
        a, b, c, d = s.real, s.imag, o.real, o.imag; return Z(a * c - b * d, a * d + b * c)
    def __rmul__(s, o): return Z(o * s.real, o * s.imag)
    def __truediv__(s, o):
        if o.__class__ is not Z: return Z(s.real / o, s.imag / o)
        a, b, c, d = s.real, s.imag, o.real, o.imag
        if abs(c) >= abs(d): r = d / c; n = c + d * r; return Z((a + b * r) / n, (b - a * r) / n)
        r = c / d; n = c * r + d; return Z((a * r + b) / n, (b * r - a) / n)
    def __rtruediv__(s, o):      # o has no imaginary part, not one that is 0: the sign of a zero in the result hangs on it, and with it the side from which an angle comes to pi
        c, d = s.real, s.imag
        if abs(c) >= abs(d): r = d / c; n = c + d * r; return Z(o / n, (-o * r) / n)
        r = c / d; n = c * r + d; return Z((o * r) / n, -o / n)
    def cube(s): return Z(1.0 * s.real - 0.0 * s.imag, 1.0 * s.imag + 0.0 * s.real) * (s * s)      # as Python takes z ** 3: 1 * z first
def z_of(w): return Z(float(w.real), float(w.imag))
PINV_F = [[float(G.PINV[i, j]) for j in range(len(G.GRID))] for i in range(len(G.MONO))]
GRID_F = [(float(u), float(v)) for (u, v) in G.GRID]
NEAREST = [0] + [min(range(g), key=lambda j: power(GRID_F[j][0] - GRID_F[g][0], 2.0) + power(GRID_F[j][1] - GRID_F[g][1], 2.0)) for g in range(1, len(GRID_F))]
W1_F = Z(-0.5, math.sqrt(3.0) / 2.0)
def size(z):
    a, b = abs(z.real), abs(z.imag)
    if a < b: a, b = b, a
    if b <= a * TINY: return a + b
    h = math.sqrt(a * a + b * b)
    if h <= 2.0 * b: d = h - b; p = a * (2.0 * d - a); q = (d - 2.0 * (a - b)) * d
    else: d = h - a; p = 2.0 * d * (a - 2.0 * b); q = (4.0 * d - b) * b + d * d
    return h - (p + q) / (2.0 * h)
def _cbrt_f(z):
    r = size(z)
    if r == 0.0: return Z(0.0)
    ang = atan2(z.imag, z.real)
    return power(r, 1.0 / 3.0) * Z(cos(ang / 3.0), sin(ang / 3.0))
def _sqrt_f(z):
    r = size(z)
    if r == 0.0: return Z(0.0)
    ang = atan2(z.imag, z.real)
    return math.sqrt(r) * Z(cos(ang * 0.5), sin(ang * 0.5))
def _base_f_c1(chart, c1, c2):
    x = float(c1)
    if chart == "XY":
        y = float(c2); t = 1.0 / y
        A2 = -x * x; A3 = -y * y; den = cube(y) - cube(x)
        mu2 = -x * (1.0 + cube(y)) / den; mu3 = y * (1.0 + cube(x)) / den; mu3h = mu3 / (t * t)
    else:
        t = float(c2); y = (1.0 / t) if t != 0.0 else 0.0
        A2 = -x * x; A3 = (-1.0 / (t * t)) if t != 0.0 else 0.0; den = 1.0 - cube(x) * cube(t)
        mu2 = -x * (1.0 + cube(t)) / den; mu3h = (1.0 + cube(x)) / den
    return (x, y, t, A2, A3, mu2, mu3h)
def _polish_root_f(chart, bf, s, v, u12, u13, u23, steps=6):
    x, y, t, A2, A3, mu2, mu3h = bf
    x3, x4 = cube(x), power(x, 4.0)
    if chart == "XY":
        y3, y4 = cube(y), power(y, 4.0)
        c12 = -(1.0 - A2); c13 = -(1.0 - A3); c23 = (A2 - A3)
    else:
        t2, t3, t4 = t*t, cube(t), power(t, 4.0)
        c12 = -(1.0 - A2); c13a = 1.0 + t2; c23a = 1.0 + A2 * t2; A2t2 = A2 * t2
    for _ in range(steps):
        rho = mu3h - mu2 * A2 * s.cube()
        vc = _cbrt_f(rho)
        v1, v2, v3 = vc, W1_F * vc, (W1_F * W1_F) * vc
        d1, d2, d3 = size(v1 - v), size(v2 - v), size(v3 - v)
        v = v1 if (d1 <= d2 and d1 <= d3) else (v2 if d2 <= d3 else v3)
        s2, s3 = s*s, s.cube()
        vv2, vv3 = v*v, v.cube()
        if chart == "XY":
            T12 = c12 * (A2 * s2 - vv2)
            T13 = c13 * (A3 - vv2)
            T23 = c23 * (A3 - A2 * s2)
        else:
            T12 = c12 * (A2 * s2 - vv2)
            T13 = c13a * (1.0 + t2 * vv2)
            T23 = -(c23a * (1.0 + A2t2 * s2))
        r12 = 1.0 / _sqrt_f(T12); u12 = r12 if size(r12 - u12) <= size(-r12 - u12) else -r12
        r13 = 1.0 / _sqrt_f(T13); u13 = r13 if size(r13 - u13) <= size(-r13 - u13) else -r13
        r23 = 1.0 / _sqrt_f(T23); u23 = r23 if size(r23 - u23) <= size(-r23 - u23) else -r23
        u12_2, u13_2, u23_2 = u12*u12, u13*u13, u23*u23
        u12_3, u13_3, u23_3 = u12*u12_2, u13*u13_2, u23*u23_2
        dv = -(mu2 * A2 * s2) / vv2
        if chart == "XY":
            P1 = vv3 * u12_3 - y3 * u23_3; Q1 = x4 * s2 - vv2
            P2 = vv3 * u13_3 - x3 * s3 * u23_3; Q2 = y4 - vv2
            f = y * s * P1 * Q1 - x * P2 * Q2
            dT12 = c12 * (2.0 * A2 * s - 2.0 * v * dv)
            dT13 = -c13 * (2.0 * v * dv)
            dT23 = -c23 * (2.0 * A2 * s)
            du12 = -0.5 * u12_3 * dT12; du13 = -0.5 * u13_3 * dT13; du23 = -0.5 * u23_3 * dT23
            dP1 = 3.0 * vv2 * dv * u12_3 + 3.0 * vv3 * u12_2 * du12 - 3.0 * y3 * u23_2 * du23
            dQ1 = 2.0 * x4 * s - 2.0 * v * dv
            dP2 = 3.0 * vv2 * dv * u13_3 + 3.0 * vv3 * u13_2 * du13 - x3 * (3.0 * s2 * u23_3 + 3.0 * s3 * u23_2 * du23)
            dQ2 = -2.0 * v * dv
            df = y * (P1 * Q1 + s * (dP1 * Q1 + P1 * dQ1)) - x * (dP2 * Q2 + P2 * dQ2)
        else:
            P1 = vv3 * u12_3 - t3 * u23_3; Q1 = x4 * s2 - vv2
            P2 = vv3 * u13_3 - x3 * s3 * u23_3; Q2 = 1.0 - t4 * vv2
            f = s * P1 * Q1 - x * t3 * P2 * Q2
            dT12 = c12 * (2.0 * A2 * s - 2.0 * v * dv)
            dT13 = c13a * t2 * (2.0 * v * dv)
            dT23 = -c23a * A2t2 * (2.0 * s)
            du12 = -0.5 * u12_3 * dT12; du13 = -0.5 * u13_3 * dT13; du23 = -0.5 * u23_3 * dT23
            dP1 = 3.0 * vv2 * dv * u12_3 + 3.0 * vv3 * u12_2 * du12 - 3.0 * t3 * u23_2 * du23
            dQ1 = 2.0 * x4 * s - 2.0 * v * dv
            dP2 = 3.0 * vv2 * dv * u13_3 + 3.0 * vv3 * u13_2 * du13 - x3 * (3.0 * s2 * u23_3 + 3.0 * s3 * u23_2 * du23)
            dQ2 = -2.0 * t4 * v * dv
            df = (P1 * Q1 + s * (dP1 * Q1 + P1 * dQ1)) - x * t3 * (dP2 * Q2 + P2 * dQ2)
        if df.real == 0.0 and df.imag == 0.0: break
        ds = f / df
        cap = 0.05 * (1.0 + size(s))
        if size(ds) > cap:
            ds = ds * (cap / size(ds))
        s = s - ds
        if size(ds) < 1e-14 * (1.0 + size(s)):
            break
    return (s, v, u12, u13, u23)
def fit_sC_c1(chart, c1, c2, r1, r2, rt, bf_grid):

    n_pts = len(GRID_F)
    per = [None] * n_pts
    per[0] = tuple(z_of(q) for q in rt)
    c1_f, c2_f, r1_f, r2_f = float(c1), float(c2), float(r1), float(r2)
    for gi in range(1, n_pts):
        gu, gv = GRID_F[gi]
        jn = NEAREST[gi]
        ju, jv = GRID_F[jn]
        cur = per[jn]

        for frac in (0.5, 1.0):
            bf_m = bf_grid[gi] if frac == 1.0 else _base_f_c1(chart, c1_f + (ju + frac*(gu - ju))*r1_f, c2_f + (jv + frac*(gv - jv))*r2_f)
            cur = _polish_root_f(chart, bf_m, cur[0], cur[1], cur[2], cur[3], cur[4], steps=8)
        per[gi] = cur
    vals = [p[0] for p in per]
    co = []
    idx = 0
    for d in range(K + 1):
        row = []
        for j in range(d + 1):
            i = d - j
            if d == 0:
                row.append(E.pt_of_mpc(rt[0]))
            else:
                prow = PINV_F[idx]
                c_val = Z(0.0)
                for k in range(n_pts): c_val = c_val + prow[k] * vals[k]
                c_val = c_val / (power(r1_f, float(i)) * power(r2_f, float(j)))
                row.append(E.pt_of_mpc(mp.mpc(c_val.real, c_val.imag)))
            idx += 1
        co.append(row)
    return (co, [], 0)

"""Double precision with the same last digit on every machine: each step is one +, -, *, / or square root of two double numbers, rounded once, or one a * b + c, rounded once (fma).

The functions below, with the numbers in steps_tables.txt, are a translation into Python of parts of the GNU C Library, version 2.41 (https://ftp.gnu.org/gnu/glibc/glibc-2.41.tar.xz,
folder sysdeps/ieee754/dbl-64), as they run on a processor with fused multiply-add:
  sin, cos     s_sin.c, sincostab.c            IBM Accurate Mathematical Library, written by International Business Machines Corp., Copyright (C) 2001-2025 Free Software Foundation, Inc.
  atan2        e_atan2.c, atnat2.h, uatan.tbl  IBM Accurate Mathematical Library, written by International Business Machines Corp., Copyright (C) 2001-2025 Free Software Foundation, Inc.
  power        e_pow.c, e_pow_log_data.c, e_exp_data.c                          Copyright (C) 2018-2025 Free Software Foundation, Inc.
  exp, log     e_exp.c, e_exp_data.c, e_log.c, e_log_data.c                     Copyright (C) 2018-2025 Free Software Foundation, Inc.
  length_..    e_hypot.c, after C. F. Borges, arXiv 1904.09481                  Copyright (C) 2021-2025 Free Software Foundation, Inc.
  log1p        s_log1p.c, which carries this notice: Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved. Developed at SunPro, a Sun Microsystems, Inc. business. Permission to use,
               copy, modify, and distribute this software is freely granted, provided that this notice is preserved.
SPDX-License-Identifier: LGPL-2.1-or-later
This file is free software; you can redistribute it and/or modify it under the terms of the GNU Lesser General Public License as published by the Free Software Foundation; either version 2.1 of the
License, or (at your option) any later version. It is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A
PARTICULAR PURPOSE. The text of the licence is in LICENSE.LGPL-2.1.
What was changed: written in Python in place of C; only the branches that this folder needs are here (sine and cosine for angles below a hundred million, results of ordinary size, no error numbers, rounding to
nearest); the tables were rewritten as hexadecimal words."""
import math, os, struct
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
_T = [[int(w, 16) for w in p.split("\n", 1)[1].split()] for p in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "steps_tables.txt")).read().split("\n# ")[1:]]
SC = [real(w) for w in _T[0]]; CIJ = [[real(w) for w in _T[1][7 * i:7 * i + 7]] for i in range(241)]; PL = [[real(w) for w in _T[2][3 * i:3 * i + 3]] for i in range(128)]; EX = [(real(_T[3][2 * i]), _T[3][2 * i + 1]) for i in range(128)]; LT = [(real(_T[4][2 * i]), real(_T[4][2 * i + 1])) for i in range(128)]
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
FAR = real(0x400368fd00000000); INVPIO2, BIG2, MP1, MP2, PP3, PP4 = (real(int(w, 16)) for w in "3fe45f306dc9c883 4338000000000000 3ff921fb58000000 be4dde973c000000 bc8cb3b398000000 bacd747f23e32ed7".split())
def _turned(x, n):
    """sine of x + n pi / 2 for a larger angle x: first a whole multiple of pi / 2 is taken off"""
    q = (x * INVPIO2 + BIG2) - BIG2; y = (x - q * MP1) - q * MP2; t = q * PP3; z = y - t; d = (y - z) - t; t = q * PP4; b = z - t; d += (z - b) - t; n += int(q)
    r = _cos_part(b, d) if n & 1 else _sin_part(b, d); return -r if n & 2 else r
def sin(x):
    a = abs(x)
    if a >= FAR: return _turned(x, 0)
    if a < _h("0x1p-26"): return x
    if a < 0.85546875: return _sin_part(x, 0.0)
    r = _cos_part(HP0 - a, HP1); return -r if x < 0.0 else r
def cos(x):
    a = abs(x)
    if a >= FAR: return _turned(x, 1)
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
B = [_h(x) for x in '-0x1p-1 0x1.5555555555577p-2 -0x1.ffffffffffdcbp-3 0x1.999999995dd0cp-3 -0x1.55555556745a7p-3 0x1.24924a344de3p-3 -0x1.fffffa4423d65p-4 0x1.c7184282ad6cap-4 -0x1.999eb43b068ffp-4 0x1.78182f7afd085p-4 -0x1.5521375d145cdp-4'.split()]
A = [_h(x) for x in '-0x1.0000000000001p-1 0x1.555555551305bp-2 -0x1.fffffffeb459p-3 0x1.999b324f10111p-3 -0x1.55575e506c89fp-3'.split()]
def log(x):
    """for x > 0 of ordinary size"""
    ix = bits(x)
    if 0x3fee000000000000 <= ix < 0x3ff1090000000000:
        if x == 1.0: return 0.0
        r = x - 1.0; r2 = r * r; r3 = r * r2
        p = fma(r3, fma(r3, fma(r3, B[10], fma(r2, B[9], fma(r, B[8], B[7]))), fma(r2, B[6], fma(r, B[5], B[4]))), fma(r2, B[3], fma(r, B[2], B[1])))
        w = r * 134217728.0; a = r + w - w; b = r - a; w = a * a * B[0]; hi = r + w; lo = fma(B[0] * b, a + r, r - hi + w); return fma(r3, p, lo) + hi
    t = ix - 0x3fe6000000000000; i = (t >> 45) & 127; k = t >> 52; z = real(ix - (k << 52)); invc, logc = LT[i]; r = fma(z, invc, -1.0); kd = float(k)
    w = fma(kd, LN2HI, logc); hi = w + r; lo = fma(kd, LN2LO, w - hi + r); r2 = r * r
    return fma(r * r2, fma(r2, fma(r, A[4], A[3]), fma(r, A[2], A[1])), fma(r2, A[0], lo)) + hi
def exp(x):
    """for |x| < 512"""
    if abs(x) < 5.5511151231257827e-17: return 1.0 + x
    kd = fma(INVLN2N, x, SHIFT); ki = bits(kd); kd -= SHIFT; n = int(kd); r = fma(kd, NL2L, fma(kd, NL2H, x)); tl, sb = EX[n & 127]; r2 = r * r
    t = fma(r2 * r2, fma(r, C5, C4), fma(r2, fma(r, C3, C2), tl + r)); s = real(sb + (n << 45)); return fma(s, t, s)
L2H, L2L = 6.93147180369123816490e-01, 1.90821492927058770002e-10
LP = [0.0, 6.666666666666735130e-01, 3.999999999940941908e-01, 2.857142874366239149e-01, 2.222219843214978396e-01, 1.818357216161805012e-01, 1.531383769920937332e-01, 1.479819860511658591e-01]
def log1p(x):
    """for -1 < x < 2^52"""
    h = bits(x) >> 32; hx = h - (1 << 32) if h >> 31 else h; ax = h & 0x7fffffff; k = 1
    if hx < 0x3FDA827A:
        if ax < 0x3e200000: return x if ax < 0x3c900000 else x - x * x * 0.5
        if hx > 0 or hx <= 0xbfd2bec3 - (1 << 32): k = 0; f = x; hu = 1
    if k:
        u = 1.0 + x; hu = bits(u) >> 32; k = (hu >> 20) - 1023; c = 1.0 - (u - x) if k > 0 else x - (u - 1.0); c /= u; hu &= 0xfffff; low = bits(u) & 0xffffffff
        if hu < 0x6a09e: u = real((hu | 0x3ff00000) << 32 | low)
        else: k += 1; u = real((hu | 0x3fe00000) << 32 | low); hu = (0x100000 - hu) >> 2
        f = u - 1.0
    q = 0.5 * f * f
    if hu == 0:
        if f == 0.0: return 0.0 if k == 0 else fma(k, L2H, fma(k, L2L, c))
        R = q * fma(-0.66666666666666666, f, 1.0)
        return f - R if k == 0 else fma(k, L2H, -((R - fma(k, L2L, c)) - f))
    s = f / (2.0 + f); z = s * s; z2 = z * z; z4 = z2 * z2; z6 = z4 * z2; R2 = fma(z, LP[3], LP[2]); R3 = fma(z, LP[5], LP[4]); R4 = fma(z, LP[7], LP[6])
    R = fma(z6, R4, fma(z4, R3, fma(z, LP[1], z2 * R2)))
    p = s * (q + R); return f - (q - p) if k == 0 else fma(k, L2H, -((q - (p + fma(k, L2L, c))) - f))
def length_plain(a, b):
    """the length of a + ib, a and b not negative, as a C library without fused multiply-add computes it"""
    if a < b: a, b = b, a
    if b <= a * 2.0 ** -54: return a + b
    h = math.sqrt(a * a + b * b)
    if h <= 2.0 * b: d = h - b; p = a * (2.0 * d - a); q = (d - 2.0 * (a - b)) * d
    else: d = h - a; p = 2.0 * d * (a - 2.0 * b); q = (4.0 * d - b) * b + d * d
    return h - (p + q) / (2.0 * h)
def length_fused(a, b):
    """the same with a fused multiply-add"""
    if a < b: a, b = b, a
    if b <= a * 2.0 ** -54: return a + b
    t = b + b; u = a - b; return math.sqrt(fma(t, a, u * u)) if t >= a else math.sqrt(fma(a, a, b * b))

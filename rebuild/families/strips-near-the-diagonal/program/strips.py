"""strips.py TABLE MODULE OUT : writes the Lean texts of one strip.
A strip is a parallelogram  x in [x0, x1], t in [t0, t1]  (x = x2, t = x3 - x2), its four numbers are whole multiples of 2^-80. For each of up to seven end types (t8a t8b dp7 e5 e1 e2 e3)
the strip is cut into a tree of boxes; on every box the program finds witnesses (inverses, square and cube roots, for e3 the five roots of a quintic, each as a polynomial of degree 2 or 3 in the
two variables with whole-number coefficients and an error bound), with which Lean checks that a certain sum is never 0. Files:  HRPar_<strip>_<type>_s<k>  (leaves), HRPar_<strip>_Band or
_Band6 (the join). TABLE: data/strips.tsv (see README.md). All files of the strip that MODULE belongs to are written below OUT.
The last digits depend on numpy (2.5.3) and on hypot of the C library (glibc 2.43; same_digits.c gives its digits under every other one); make.sh takes care of the second."""
import cmath
import json
import math
import os
import pathlib
import re
from fractions import Fraction as Fr
import numpy as np

os.environ["OPENBLAS_NUM_THREADS"] = "1"

SC = 1 << 80
HALF_SC = SC >> 1
SQRT3_HALF_FL = math.isqrt(3 << 158)
assert SQRT3_HALF_FL == 1046960471077192669696698


def fl(a: int, b: int) -> int:
    return a // b


def ce(a: int, b: int) -> int:
    return -((-a) // b)


def frac_to_i80(val) -> int:
    if isinstance(val, int):
        return val
    f = val if isinstance(val, Fr) else Fr(str(val))
    num = f.numerator * SC
    assert num % f.denominator == 0, f"Non-dyadic fraction: {f}"
    return num // f.denominator


def c_to_c80(z: complex):
    return (int(round(z.real * SC)), int(round(z.imag * SC)))


def c80_to_c(c) -> complex:
    return complex(c[0] / SC, c[1] / SC)


C80_ZERO = (0, 0)
C80_ONE = (SC, 0)
C80_I = (0, SC)
C80_NEGI = (0, -SC)


def c80_add(a, b): return (a[0] + b[0], a[1] + b[1])
def c80_sub(a, b): return (a[0] - b[0], a[1] - b[1])
def c80_neg(a): return (-a[0], -a[1])
def c80_scale(k, a): return (k * a[0], k * a[1])
def c80_mulI(a): return (-a[1], a[0])
def c80_norm1(a): return abs(a[0]) + abs(a[1])


def _mRe(x, y): return x[0] * y[0] - x[1] * y[1]
def _mIm(x, y): return x[0] * y[1] + x[1] * y[0]
def _mk(r, im): return (fl(r, SC), fl(im, SC))


# ==============================================================================
# Exact `HpureTM3Proto_v3.TM2` (6 coeffs + e) mirror
# ==============================================================================

def tm2_ofC(c, e=0): return (c, C80_ZERO, C80_ZERO, C80_ZERO, C80_ZERO, C80_ZERO, e)
TM2_ONE = tm2_ofC(C80_ONE, 0)
TM2_CI = tm2_ofC(C80_I, 0)
TM2_CNEGI = tm2_ofC(C80_NEGI, 0)
TM2_OMEGA1 = tm2_ofC((-HALF_SC, SQRT3_HALF_FL), 1)
TM2_OMEGA2 = tm2_ofC((-HALF_SC, -SQRT3_HALF_FL), 1)


def tm2_varU(c, hw): return ((c, 0), (hw, 0), C80_ZERO, C80_ZERO, C80_ZERO, C80_ZERO, 0)
def tm2_varV(c, hw): return ((c, 0), C80_ZERO, (hw, 0), C80_ZERO, C80_ZERO, C80_ZERO, 0)
def tm2_noErr(p): return (p[0], p[1], p[2], p[3], p[4], p[5], 0)
def tm2_rad1(p): return c80_norm1(p[1]) + c80_norm1(p[2])
def tm2_rad2(p): return c80_norm1(p[3]) + c80_norm1(p[4]) + c80_norm1(p[5])
def tm2_absUb(p): return c80_norm1(p[0]) + tm2_rad1(p) + tm2_rad2(p) + p[6]
def tm2_absLb(p): return max(abs(p[0][0]), abs(p[0][1])) - (tm2_rad1(p) + tm2_rad2(p) + p[6])
def tm2_add(p, q): return tuple(c80_add(p[i], q[i]) for i in range(6)) + (p[6] + q[6],)
def tm2_sub(p, q): return tuple(c80_sub(p[i], q[i]) for i in range(6)) + (p[6] + q[6],)
def tm2_neg(p): return tuple(c80_neg(p[i]) for i in range(6)) + (p[6],)
def tm2_mulI(p): return tuple(c80_mulI(p[i]) for i in range(6)) + (p[6],)
def tm2_scaleInt(k, p): return tuple(c80_scale(k, p[i]) for i in range(6)) + (abs(k) * p[6],)


def tm2_mul(p, q):
    c0 = _mk(_mRe(p[0], q[0]), _mIm(p[0], q[0]))
    c1 = _mk(_mRe(p[0], q[1]) + _mRe(p[1], q[0]), _mIm(p[0], q[1]) + _mIm(p[1], q[0]))
    c2 = _mk(_mRe(p[0], q[2]) + _mRe(p[2], q[0]), _mIm(p[0], q[2]) + _mIm(p[2], q[0]))
    c3 = _mk(_mRe(p[0], q[3]) + _mRe(p[3], q[0]) + _mRe(p[1], q[1]),
             _mIm(p[0], q[3]) + _mIm(p[3], q[0]) + _mIm(p[1], q[1]))
    c4 = _mk(_mRe(p[0], q[4]) + _mRe(p[4], q[0]) + _mRe(p[1], q[2]) + _mRe(p[2], q[1]),
             _mIm(p[0], q[4]) + _mIm(p[4], q[0]) + _mIm(p[1], q[2]) + _mIm(p[2], q[1]))
    c5 = _mk(_mRe(p[0], q[5]) + _mRe(p[5], q[0]) + _mRe(p[2], q[2]),
             _mIm(p[0], q[5]) + _mIm(p[5], q[0]) + _mIm(p[2], q[2]))
    r1p = tm2_rad1(p); r2p = tm2_rad2(p)
    r1q = tm2_rad1(q); r2q = tm2_rad2(q)
    rap = c80_norm1(p[0]) + r1p + r2p
    raq = c80_norm1(q[0]) + r1q + r2q
    errNum = r1p * r2q + r2p * (r1q + r2q) + rap * q[6] + raq * p[6] + p[6] * q[6]
    return (c0, c1, c2, c3, c4, c5, ce(errNum, SC) + 12)


def tm2_sq(p): return tm2_mul(p, p)
def tm2_cb(p): return tm2_mul(tm2_mul(p, p), p)
def tm2_checkNz(p): return tm2_absLb(p) > 0


def tm2_checkInv(x, y):
    lb = tm2_absLb(x)
    return y[6] >= 0 and lb > 0 and tm2_absUb(tm2_sub(TM2_ONE, tm2_mul(x, tm2_noErr(y)))) * SC <= y[6] * lb


def tm2_checkSqrt(x, s):
    s0 = tm2_noErr(s)
    lb = tm2_absLb(s0)
    return s[6] >= 0 and s[6] < lb and tm2_absUb(tm2_sub(x, tm2_sq(s0))) * SC <= s[6] * (2 * lb - s[6])


def tm2_checkCubeRoot(t, z):
    z0 = tm2_noErr(z)
    lb = tm2_absLb(z0)
    return z[6] >= 0 and lb > 0 and 4 * tm2_absUb(tm2_sub(t, tm2_cb(z0))) * SC * SC <= 3 * z[6] * lb * lb


def mk_inv2(x):
    lb = tm2_absLb(x)
    if lb <= 0: return None
    a = [c80_to_c(x[i]) for i in range(6)]
    if abs(a[0]) == 0.0: return None
    y0 = 1.0 / a[0]
    y1 = -y0 * y0 * a[1]; y2 = -y0 * y0 * a[2]
    y3 = -y0 * y0 * a[3] + y0**3 * a[1] * a[1]
    y4 = -y0 * y0 * a[4] + 2.0 * y0**3 * a[1] * a[2]
    y5 = -y0 * y0 * a[5] + y0**3 * a[2] * a[2]
    y_no = tuple(c_to_c80(v) for v in (y0, y1, y2, y3, y4, y5)) + (0,)
    res = tm2_absUb(tm2_sub(TM2_ONE, tm2_mul(x, y_no)))
    ye = ce(res * SC, lb) + 4
    y = y_no[:6] + (ye,)
    return y if tm2_checkInv(x, y) else None


def mk_sqrt2(x):
    a = [c80_to_c(x[i]) for i in range(6)]
    if abs(a[0]) == 0.0: return None
    s0 = cmath.sqrt(a[0])
    s1 = a[1] / (2.0 * s0); s2 = a[2] / (2.0 * s0)
    s3 = (a[3] - s1 * s1) / (2.0 * s0)
    s4 = (a[4] - 2.0 * s1 * s2) / (2.0 * s0)
    s5 = (a[5] - s2 * s2) / (2.0 * s0)
    s_no = tuple(c_to_c80(v) for v in (s0, s1, s2, s3, s4, s5)) + (0,)
    lb = tm2_absLb(s_no)
    if lb <= 0: return None
    res = tm2_absUb(tm2_sub(x, tm2_sq(s_no)))
    disc = lb * lb - res * SC
    if disc <= 0: return None
    se = lb - math.isqrt(disc) + 4
    if se >= lb: return None
    s = s_no[:6] + (se,)
    return s if tm2_checkSqrt(x, s) else None


def mk_cbrt2(t):
    a = [c80_to_c(t[i]) for i in range(6)]
    if abs(a[0]) == 0.0: return None
    r0 = abs(a[0]) ** (1.0 / 3.0)
    th = cmath.phase(a[0]) / 3.0
    z0 = cmath.rect(r0, th)
    z1 = a[1] / (3.0 * z0 * z0); z2 = a[2] / (3.0 * z0 * z0)
    z3 = (a[3] - 3.0 * z0 * z1 * z1) / (3.0 * z0 * z0)
    z4 = (a[4] - 6.0 * z0 * z1 * z2) / (3.0 * z0 * z0)
    z5 = (a[5] - 3.0 * z0 * z2 * z2) / (3.0 * z0 * z0)
    z_no = tuple(c_to_c80(v) for v in (z0, z1, z2, z3, z4, z5)) + (0,)
    lb = tm2_absLb(z_no)
    if lb <= 0: return None
    res = tm2_absUb(tm2_sub(t, tm2_cb(z_no)))
    ze = ce(4 * res * SC * SC, 3 * lb * lb) + 4
    z = z_no[:6] + (ze,)
    return z if tm2_checkCubeRoot(t, z) else None


# ==============================================================================
# Exact `HpureTM3Proto_v3.TM3` (10 coeffs + e) mirror
# ==============================================================================

def tm3_ofC(c, e=0): return (c,) + (C80_ZERO,) * 9 + (e,)
TM3_ONE = tm3_ofC(C80_ONE, 0)
TM3_CI = tm3_ofC(C80_I, 0)
TM3_NEGHALF = tm3_ofC((-HALF_SC, 0), 0)


def tm3_varU(c, hw): return ((c, 0), (hw, 0)) + (C80_ZERO,) * 8 + (0,)
def tm3_varV(c, hw): return ((c, 0), C80_ZERO, (hw, 0)) + (C80_ZERO,) * 7 + (0,)
def tm3_noErr(p): return p[:10] + (0,)
def tm3_inflate(p, rad): return p[:10] + (p[10] + rad,)
def tm3_rad1(p): return c80_norm1(p[1]) + c80_norm1(p[2])
def tm3_rad2(p): return c80_norm1(p[3]) + c80_norm1(p[4]) + c80_norm1(p[5])
def tm3_rad3(p): return c80_norm1(p[6]) + c80_norm1(p[7]) + c80_norm1(p[8]) + c80_norm1(p[9])
def tm3_absUb(p): return c80_norm1(p[0]) + tm3_rad1(p) + tm3_rad2(p) + tm3_rad3(p) + p[10]
def tm3_absLb(p): return max(abs(p[0][0]), abs(p[0][1])) - (tm3_rad1(p) + tm3_rad2(p) + tm3_rad3(p) + p[10])
def tm3_add(p, q): return tuple(c80_add(p[i], q[i]) for i in range(10)) + (p[10] + q[10],)
def tm3_sub(p, q): return tuple(c80_sub(p[i], q[i]) for i in range(10)) + (p[10] + q[10],)
def tm3_neg(p): return tuple(c80_neg(p[i]) for i in range(10)) + (p[10],)
def tm3_scaleInt(k, p): return tuple(c80_scale(k, p[i]) for i in range(10)) + (abs(k) * p[10],)


def tm3_mul(p, q):
    c0 = _mk(_mRe(p[0], q[0]), _mIm(p[0], q[0]))
    c1 = _mk(_mRe(p[0], q[1]) + _mRe(p[1], q[0]), _mIm(p[0], q[1]) + _mIm(p[1], q[0]))
    c2 = _mk(_mRe(p[0], q[2]) + _mRe(p[2], q[0]), _mIm(p[0], q[2]) + _mIm(p[2], q[0]))
    c3 = _mk(_mRe(p[0], q[3]) + _mRe(p[3], q[0]) + _mRe(p[1], q[1]),
             _mIm(p[0], q[3]) + _mIm(p[3], q[0]) + _mIm(p[1], q[1]))
    c4 = _mk(_mRe(p[0], q[4]) + _mRe(p[4], q[0]) + _mRe(p[1], q[2]) + _mRe(p[2], q[1]),
             _mIm(p[0], q[4]) + _mIm(p[4], q[0]) + _mIm(p[1], q[2]) + _mIm(p[2], q[1]))
    c5 = _mk(_mRe(p[0], q[5]) + _mRe(p[5], q[0]) + _mRe(p[2], q[2]),
             _mIm(p[0], q[5]) + _mIm(p[5], q[0]) + _mIm(p[2], q[2]))
    c6 = _mk(_mRe(p[0], q[6]) + _mRe(p[6], q[0]) + _mRe(p[1], q[3]) + _mRe(p[3], q[1]),
             _mIm(p[0], q[6]) + _mIm(p[6], q[0]) + _mIm(p[1], q[3]) + _mIm(p[3], q[1]))
    c7 = _mk(_mRe(p[0], q[7]) + _mRe(p[7], q[0]) + _mRe(p[1], q[4]) + _mRe(p[4], q[1]) + _mRe(p[2], q[3]) + _mRe(p[3], q[2]),
             _mIm(p[0], q[7]) + _mIm(p[7], q[0]) + _mIm(p[1], q[4]) + _mIm(p[4], q[1]) + _mIm(p[2], q[3]) + _mIm(p[3], q[2]))
    c8 = _mk(_mRe(p[0], q[8]) + _mRe(p[8], q[0]) + _mRe(p[1], q[5]) + _mRe(p[5], q[1]) + _mRe(p[2], q[4]) + _mRe(p[4], q[2]),
             _mIm(p[0], q[8]) + _mIm(p[8], q[0]) + _mIm(p[1], q[5]) + _mIm(p[5], q[1]) + _mIm(p[2], q[4]) + _mIm(p[4], q[2]))
    c9 = _mk(_mRe(p[0], q[9]) + _mRe(p[9], q[0]) + _mRe(p[2], q[5]) + _mRe(p[5], q[2]),
             _mIm(p[0], q[9]) + _mIm(p[9], q[0]) + _mIm(p[2], q[5]) + _mIm(p[5], q[2]))
    r1p = tm3_rad1(p); r2p = tm3_rad2(p); r3p = tm3_rad3(p)
    r1q = tm3_rad1(q); r2q = tm3_rad2(q); r3q = tm3_rad3(q)
    rap = c80_norm1(p[0]) + r1p + r2p + r3p
    raq = c80_norm1(q[0]) + r1q + r2q + r3q
    errNum = r1p * r3q + r2p * (r2q + r3q) + r3p * (r1q + r2q + r3q) + rap * q[10] + raq * p[10] + p[10] * q[10]
    return (c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ce(errNum, SC) + 20)


def tm3_sq(p): return tm3_mul(p, p)
def tm3_cb(p): return tm3_mul(tm3_sq(p), p)
def tm3_checkNz(p): return tm3_absLb(p) > 0


def tm3_checkInv(x, y):
    lb = tm3_absLb(x)
    return y[10] >= 0 and lb > 0 and tm3_absUb(tm3_sub(TM3_ONE, tm3_mul(x, tm3_noErr(y)))) * SC <= y[10] * lb


def tm3_checkSqrt(x, s):
    s0 = tm3_noErr(s)
    lb = tm3_absLb(s0)
    return s[10] >= 0 and s[10] < lb and tm3_absUb(tm3_sub(x, tm3_sq(s0))) * SC <= s[10] * (2 * lb - s[10])


# Fast float degree-3 poly multiply for building crisp degree-3 witnesses
def _f3_mul(a, b):
    return (
        a[0]*b[0],
        a[0]*b[1] + a[1]*b[0],
        a[0]*b[2] + a[2]*b[0],
        a[0]*b[3] + a[3]*b[0] + a[1]*b[1],
        a[0]*b[4] + a[4]*b[0] + a[1]*b[2] + a[2]*b[1],
        a[0]*b[5] + a[5]*b[0] + a[2]*b[2],
        a[0]*b[6] + a[6]*b[0] + a[1]*b[3] + a[3]*b[1],
        a[0]*b[7] + a[7]*b[0] + a[1]*b[4] + a[4]*b[1] + a[2]*b[3] + a[3]*b[2],
        a[0]*b[8] + a[8]*b[0] + a[1]*b[5] + a[5]*b[1] + a[2]*b[4] + a[4]*b[2],
        a[0]*b[9] + a[9]*b[0] + a[2]*b[5] + a[5]*b[2],
    )


def mk_inv3(x):
    lb = tm3_absLb(x)
    if lb <= 0: return None
    a = tuple(c80_to_c(x[i]) for i in range(10))
    if abs(a[0]) == 0.0: return None
    y = (1.0 / a[0],) + (0j,) * 9
    for _ in range(3):
        xy = _f3_mul(a, y)
        twom = (2.0 - xy[0],) + tuple(-xy[i] for i in range(1, 10))
        y = _f3_mul(y, twom)
    y_no = tuple(c_to_c80(v) for v in y) + (0,)
    res = tm3_absUb(tm3_sub(TM3_ONE, tm3_mul(x, y_no)))
    ye = ce(res * SC, lb) + 8
    yy = y_no[:10] + (ye,)
    return yy if tm3_checkInv(x, yy) else None


def mk_sqrt3(x):
    a = tuple(c80_to_c(x[i]) for i in range(10))
    if abs(a[0]) == 0.0: return None
    s = (cmath.sqrt(a[0]),) + (0j,) * 9
    invs = (1.0 / s[0],) + (0j,) * 9
    for _ in range(3):
        si = _f3_mul(s, invs)
        invs = _f3_mul(invs, (2.0 - si[0],) + tuple(-si[i] for i in range(1, 10)))
        ai = _f3_mul(a, invs)
        s = tuple(0.5 * (s[i] + ai[i]) for i in range(10))
    s_no = tuple(c_to_c80(v) for v in s) + (0,)
    lb = tm3_absLb(s_no)
    if lb <= 0: return None
    res = tm3_absUb(tm3_sub(x, tm3_sq(s_no)))
    disc = lb * lb - res * SC
    if disc <= 0: return None
    se = lb - math.isqrt(disc) + 8
    if se >= lb: return None
    ss = s_no[:10] + (se,)
    return ss if tm3_checkSqrt(x, ss) else None


# ==============================================================================
# The witnesses of one leaf for the seven end types: six with polynomials of degree 2, the last (e3) with degree 3
# ==============================================================================

def try_T8B_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    invIx2 = mk_inv2(tm2_sub(TM2_CI, x2)); invIx3 = mk_inv2(tm2_sub(TM2_CI, x3))
    if invIx2 is None or invIx3 is None: return None
    al2 = tm2_scaleInt(4, invIx2); al3 = tm2_scaleInt(4, invIx3); ga = tm2_neg(t)
    for g in (TM2_ONE, TM2_OMEGA1, TM2_OMEGA2):
        g2 = tm2_sq(g); term = tm2_sub(tm2_mul(al2, g2), al3); c4g2 = tm2_scaleInt(4, g2)
        for et in (TM2_ONE, TM2_OMEGA1, TM2_OMEGA2):
            if not tm2_checkNz(tm2_add(tm2_mul(tm2_mul(ga, tm2_sq(et)), term), c4g2)):
                return None
    return dict(invIx2=invIx2, invIx3=invIx3)


def try_DP7_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    invMIx2 = mk_inv2(tm2_sub(TM2_CNEGI, x2)); invIx3 = mk_inv2(tm2_sub(TM2_CI, x3)); invGa = mk_inv2(tm2_neg(t))
    if None in (invMIx2, invIx3, invGa): return None
    bs = mk_sqrt2(tm2_scaleInt(-2, tm2_mulI(invMIx2)))
    cs = mk_sqrt2(tm2_scaleInt(2, tm2_mulI(invIx3)))
    es = mk_sqrt2(tm2_scaleInt(2, tm2_mulI(invGa)))
    if None in (bs, cs, es): return None
    B0 = tm2_cb(bs); C0 = tm2_cb(cs); E0 = tm2_cb(es)
    for sb in (1, -1):
        B = tm2_scaleInt(sb, B0)
        for sc in (1, -1):
            C = tm2_scaleInt(sc, C0)
            for se in (1, -1):
                if not tm2_checkNz(tm2_sub(tm2_sub(tm2_add(B, C), tm2_scaleInt(se, E0)), TM2_ONE)):
                    return None
    return dict(invMIx2=invMIx2, invIx3=invIx3, invGa=invGa, bs=bs, cs=cs, es=es)


def try_T8A_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    ix2 = tm2_sub(TM2_CI, x2); ix3 = tm2_sub(TM2_CI, x3)
    invIx2 = mk_inv2(ix2); invIx3 = mk_inv2(ix3)
    invMIx2 = mk_inv2(tm2_sub(TM2_CNEGI, x2)); invMIx3 = mk_inv2(tm2_sub(TM2_CNEGI, x3))
    if None in (invIx2, invIx3, invMIx2, invMIx3): return None
    al2 = tm2_scaleInt(4, invIx2); al3 = tm2_scaleInt(4, invIx3)
    rIx = tm2_mul(ix2, invIx3); g2 = tm2_sq(rIx); g3_0 = tm2_mul(rIx, g2)
    bs = mk_sqrt2(tm2_scaleInt(-2, tm2_mulI(invMIx2)))
    ds = mk_sqrt2(tm2_scaleInt(-2, tm2_mulI(invMIx3)))
    invDenE = mk_inv2(tm2_mul(tm2_neg(t), tm2_sub(tm2_mul(al2, g2), al3)))
    if None in (bs, ds, invDenE): return None
    es = mk_sqrt2(tm2_mul(tm2_scaleInt(-4, g2), invDenE))
    if es is None: return None
    B0 = tm2_cb(bs); D0 = tm2_cb(ds); E0 = tm2_cb(es)
    for sg in (1, -1):
        g3 = tm2_scaleInt(sg, g3_0); omG3 = tm2_sub(TM2_ONE, g3)
        if not tm2_checkNz(omG3): return None
        for sb in (1, -1):
            B = tm2_scaleInt(sb, B0); Bm1 = tm2_sub(B, TM2_ONE)
            for sd in (1, -1):
                BmD = tm2_sub(B, tm2_scaleInt(sd, D0))
                for se in (1, -1):
                    E = tm2_scaleInt(se, E0)
                    if not tm2_checkNz(tm2_sub(tm2_mul(BmD, tm2_sub(E, g3)), tm2_mul(tm2_mul(Bm1, E), omG3))):
                        return None
    return dict(invIx2=invIx2, invIx3=invIx3, invMIx2=invMIx2, invMIx3=invMIx3, bs=bs, ds=ds, invDenE=invDenE, es=es)


def try_E5_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); x3 = tm2_add(x2, tm2_varV(tc, hwt))
    ix2 = tm2_sub(TM2_CI, x2); mIx2 = tm2_sub(TM2_CNEGI, x2)
    ix3 = tm2_sub(TM2_CI, x3); mIx3 = tm2_sub(TM2_CNEGI, x3)
    invIx2 = mk_inv2(ix2); invMIx2 = mk_inv2(mIx2); invIx3 = mk_inv2(ix3); invMIx3 = mk_inv2(mIx3)
    if None in (invIx2, invMIx2, invIx3, invMIx3): return None
    ra = mk_sqrt2(tm2_mul(ix3, invIx2)); rb = mk_sqrt2(tm2_mul(mIx3, invMIx2))
    if None in (ra, rb): return None
    ka0 = tm2_cb(ra); kb0 = tm2_cb(rb)
    rho = tm2_cb(tm2_mul(ix3, invMIx3)); al3c = tm2_cb(tm2_scaleInt(4, invIx3))
    invKa1P = mk_inv2(tm2_sub(tm2_scaleInt(1, ka0), TM2_ONE))
    invKa1N = mk_inv2(tm2_sub(tm2_scaleInt(-1, ka0), TM2_ONE))
    if None in (invKa1P, invKa1N): return None
    for s1, invKa1 in ((1, invKa1P), (-1, invKa1N)):
        ka = tm2_scaleInt(s1, ka0); ka1 = tm2_sub(ka, TM2_ONE)
        if not (tm2_checkNz(ka1) and tm2_checkInv(ka1, invKa1)): return None
        for s2 in (1, -1):
            kb = tm2_scaleInt(s2, kb0); kb1 = tm2_sub(kb, TM2_ONE)
            if not tm2_checkNz(kb1): return None
            Q = tm2_mul(tm2_sq(tm2_mul(kb1, invKa1)), rho)
            t1 = tm2_scaleInt(-8, tm2_mulI(tm2_mul(tm2_sq(tm2_add(TM2_ONE, Q)), tm2_sq(kb1))))
            t2 = tm2_mul(tm2_mul(al3c, tm2_sq(tm2_sub(kb, ka))), tm2_cb(tm2_sub(Q, TM2_ONE)))
            if not tm2_checkNz(tm2_sub(t1, t2)): return None
    return dict(invIx2=invIx2, invMIx2=invMIx2, invIx3=invIx3, invMIx3=invMIx3,
                ra=ra, rb=rb, invKa1P=invKa1P, invKa1N=invKa1N)


def _try_E12_branch(Z, kA, kk, alX, beX, Bt0, Et0, is_E1):
    zm1 = tm2_sub(Z, TM2_ONE)
    if not tm2_checkNz(zm1): return None
    invZm1 = mk_inv2(zm1)
    if invZm1 is None: return None
    wX = tm2_mul(tm2_mulI(tm2_add(Z, TM2_ONE)), invZm1)
    invWmI = mk_inv2(tm2_sub(wX, TM2_CI)); invWpI = mk_inv2(tm2_add(wX, TM2_CI))
    if None in (invWmI, invWpI): return None
    cs = mk_sqrt2(tm2_mul(alX, invWmI)); ds = mk_sqrt2(tm2_mul(beX, invWpI))
    if None in (cs, ds): return None
    C0 = tm2_cb(cs); D0 = tm2_cb(ds)
    for sc in (1, -1):
        C = tm2_scaleInt(sc, C0)
        for sd in (1, -1):
            D = tm2_scaleInt(sd, D0)
            if tm2_checkNz(tm2_sub(tm2_mul(kA, C), tm2_mul(kk, D))):
                continue
            for sb in (1, -1):
                Bt = tm2_scaleInt(sb, Bt0)
                for se in (1, -1):
                    Et = tm2_scaleInt(se, Et0)
                    if is_E1:
                        lhs = tm2_mul(kA, tm2_sub(tm2_sub(TM2_ONE, C), Et))
                        rhs = tm2_mul(kk, tm2_sub(tm2_mul(Bt, tm2_sub(TM2_ONE, D)), Et))
                    else:
                        lhs = tm2_mul(tm2_mul(kA, tm2_sub(C, TM2_ONE)), tm2_sub(Et, TM2_ONE))
                        rhs = tm2_mul(tm2_mul(kk, tm2_sub(D, TM2_ONE)), tm2_sub(Et, Bt))
                    if not tm2_checkNz(tm2_sub(lhs, rhs)):
                        return None
    return dict(invZm1=invZm1, invWmI=invWmI, invWpI=invWpI, cs=cs, ds=ds)


def try_E1_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    ix2 = tm2_sub(TM2_CI, x2); mIx2 = tm2_sub(TM2_CNEGI, x2)
    ix3 = tm2_sub(TM2_CI, x3); mIx3 = tm2_sub(TM2_CNEGI, x3)
    x3pI = tm2_add(x3, TM2_CI)
    invIx2 = mk_inv2(ix2); invMIx2 = mk_inv2(mIx2); invIx3 = mk_inv2(ix3); invMIx3 = mk_inv2(mIx3)
    invGa = mk_inv2(tm2_neg(t)); invX3pI = mk_inv2(x3pI)
    if None in (invIx2, invMIx2, invIx3, invMIx3, invGa, invX3pI): return None
    zRoot = mk_cbrt2(tm2_mul(tm2_sub(x3, TM2_CI), invX3pI))
    bt = mk_sqrt2(tm2_mul(ix2, invMIx2))
    et = mk_sqrt2(tm2_neg(tm2_mul(ix2, invGa)))
    if None in (zRoot, bt, et): return None
    k1 = tm2_scaleInt(-2, tm2_mulI(tm2_mul(ix3, invIx2)))
    kk = tm2_scaleInt(-2, tm2_mulI(tm2_mul(x3pI, invIx2)))
    Bt0 = tm2_cb(bt); Et0 = tm2_cb(et)
    al3 = tm2_scaleInt(4, invIx3); be3 = tm2_scaleInt(4, invMIx3)
    b0 = _try_E12_branch(zRoot, k1, kk, al3, be3, Bt0, Et0, True)
    if b0 is None: return None
    b1 = _try_E12_branch(tm2_mul(TM2_OMEGA1, zRoot), k1, kk, al3, be3, Bt0, Et0, True)
    if b1 is None: return None
    b2 = _try_E12_branch(tm2_mul(TM2_OMEGA2, zRoot), k1, kk, al3, be3, Bt0, Et0, True)
    if b2 is None: return None
    return dict(invIx2=invIx2, invMIx2=invMIx2, invIx3=invIx3, invMIx3=invMIx3,
                invGa=invGa, invX3pI=invX3pI, zRoot=zRoot, bt=bt, et=et, b0=b0, b1=b1, b2=b2)


def try_E2_par(x2c, hw2, tc, hwt):
    x2 = tm2_varU(x2c, hw2); t = tm2_varV(tc, hwt); x3 = tm2_add(x2, t)
    ix2 = tm2_sub(TM2_CI, x2); mIx2 = tm2_sub(TM2_CNEGI, x2)
    ix3 = tm2_sub(TM2_CI, x3); mIx3 = tm2_sub(TM2_CNEGI, x3)
    x2pI = tm2_add(x2, TM2_CI)
    invIx2 = mk_inv2(ix2); invMIx2 = mk_inv2(mIx2); invIx3 = mk_inv2(ix3); invMIx3 = mk_inv2(mIx3)
    invGa = mk_inv2(tm2_neg(t)); invX2pI = mk_inv2(x2pI)
    if None in (invIx2, invMIx2, invIx3, invMIx3, invGa, invX2pI): return None
    zRoot = mk_cbrt2(tm2_mul(tm2_sub(x2, TM2_CI), invX2pI))
    dt = mk_sqrt2(tm2_mul(ix3, invMIx3))
    et = mk_sqrt2(tm2_mul(ix3, invGa))
    if None in (zRoot, dt, et): return None
    k2 = tm2_scaleInt(2, tm2_mulI(tm2_mul(ix2, invIx3)))
    kk = tm2_scaleInt(2, tm2_mulI(tm2_mul(x2pI, invIx3)))
    Dt0 = tm2_cb(dt); Et0 = tm2_cb(et)
    al2 = tm2_scaleInt(4, invIx2); be2 = tm2_scaleInt(4, invMIx2)
    b0 = _try_E12_branch(zRoot, k2, kk, al2, be2, Dt0, Et0, False)
    if b0 is None: return None
    b1 = _try_E12_branch(tm2_mul(TM2_OMEGA1, zRoot), k2, kk, al2, be2, Dt0, Et0, False)
    if b1 is None: return None
    b2 = _try_E12_branch(tm2_mul(TM2_OMEGA2, zRoot), k2, kk, al2, be2, Dt0, Et0, False)
    if b2 is None: return None
    return dict(invIx2=invIx2, invMIx2=invMIx2, invIx3=invIx3, invMIx3=invMIx3,
                invGa=invGa, invX2pI=invX2pI, zRoot=zRoot, dt=dt, et=et, b0=b0, b1=b1, b2=b2)


# 4x4 Chebyshev grid pseudoinverse for fitting exact TM3 root predictor r(u, v)
_G4 = np.array([-0.8, -0.3, 0.3, 0.8])
_PTS4 = [(float(u), float(v)) for u in _G4 for v in _G4]
# The pseudo-inverse (10 x 16) of the matrix of the monomials 1, u, v, u^2, u v, v^2, u^3, u^2 v, u v^2, v^3 at these points: np.linalg.pinv of numpy 2.5.3. Its last digits hang on the processor; the
# strips were made on two kinds, H (AVX2) and S (AVX-512), so both forms stand here and the table says which one a strip wants. Everything else comes out the same on both kinds.
_FIT = {"H": """
    -0x1.a7904a7904a95p-4 0x1.ffffffffffffep-5 0x1.0000000000003p-4 -0x1.a7904a7904a76p-4
    0x1.fffffffffffffp-5 0x1.d3c8253c8253ep-3 0x1.d3c8253c82540p-3 0x1.0000000000005p-4
    0x1.0000000000001p-4 0x1.d3c8253c8253fp-3 0x1.d3c8253c82540p-3 0x1.0000000000005p-4
    -0x1.a7904a7904a7ep-4 0x1.0000000000003p-4 0x1.0000000000003p-4 -0x1.a7904a7904a71p-4
    0x1.a8ba2e8ba2e93p-3 -0x1.4000000000003p-3 -0x1.400000000000cp-3 0x1.a8ba2e8ba2e93p-3
    -0x1.aaaaaaaaaaab3p-2 -0x1.1b26c9b26c9b3p-1 -0x1.1b26c9b26c9afp-1 -0x1.aaaaaaaaaaaaap-2
    0x1.aaaaaaaaaaaa4p-2 0x1.1b26c9b26c9b0p-1 0x1.1b26c9b26c9bap-1 0x1.aaaaaaaaaaaabp-2
    -0x1.a8ba2e8ba2e87p-3 0x1.4000000000000p-3 0x1.4000000000003p-3 -0x1.a8ba2e8ba2e94p-3
    0x1.a8ba2e8ba2e97p-3 -0x1.aaaaaaaaaaaa6p-2 0x1.aaaaaaaaaaaa4p-2 -0x1.a8ba2e8ba2e92p-3
    -0x1.3fffffffffffbp-3 -0x1.1b26c9b26c9b4p-1 0x1.1b26c9b26c9b5p-1 0x1.3fffffffffffbp-3
    -0x1.4000000000019p-3 -0x1.1b26c9b26c9b1p-1 0x1.1b26c9b26c9b3p-1 0x1.4000000000001p-3
    0x1.a8ba2e8ba2e8bp-3 -0x1.aaaaaaaaaaaa5p-2 0x1.aaaaaaaaaaaacp-2 -0x1.a8ba2e8ba2e95p-3
    0x1.d1745d1745d29p-3 0x1.d1745d1745d19p-3 0x1.d1745d1745d10p-3 0x1.d1745d1745d11p-3
    -0x1.d1745d1745d13p-3 -0x1.d1745d1745d10p-3 -0x1.d1745d1745d10p-3 -0x1.d1745d1745d1ap-3
    -0x1.d1745d1745d1dp-3 -0x1.d1745d1745d15p-3 -0x1.d1745d1745d14p-3 -0x1.d1745d1745d1bp-3
    0x1.d1745d1745d17p-3 0x1.d1745d1745d1ap-3 0x1.d1745d1745d1ap-3 0x1.d1745d1745d0ap-3
    0x1.337326497fedbp-2 0x1.cd2cb96e3fe4bp-4 -0x1.cd2cb96e3fe3bp-4 -0x1.337326497feddp-2
    0x1.cd2cb96e3fe35p-4 0x1.59e18b12afe9ep-5 -0x1.59e18b12afeb5p-5 -0x1.cd2cb96e3fe52p-4
    -0x1.cd2cb96e3fe40p-4 -0x1.59e18b12afeaap-5 0x1.59e18b12afee1p-5 0x1.cd2cb96e3fe57p-4
    -0x1.337326497feddp-2 -0x1.cd2cb96e3fe49p-4 0x1.cd2cb96e3fe43p-4 0x1.337326497fedbp-2
    0x1.d1745d1745d1fp-3 -0x1.d1745d1745d14p-3 -0x1.d1745d1745d12p-3 0x1.d1745d1745d13p-3
    0x1.d1745d1745d13p-3 -0x1.d1745d1745d16p-3 -0x1.d1745d1745d1dp-3 0x1.d1745d1745d11p-3
    0x1.d1745d1745d21p-3 -0x1.d1745d1745d0bp-3 -0x1.d1745d1745d13p-3 0x1.d1745d1745d1ap-3
    0x1.d1745d1745d12p-3 -0x1.d1745d1745d19p-3 -0x1.d1745d1745d1cp-3 0x1.d1745d1745d11p-3
    -0x1.22e8ba2e8ba2fp-2 -0x1.22e8ba2e8ba2ep-2 -0x1.22e8ba2e8ba28p-2 -0x1.22e8ba2e8ba34p-2
    0x1.83e0f83e0f840p-1 0x1.83e0f83e0f83cp-1 0x1.83e0f83e0f837p-1 0x1.83e0f83e0f83ep-1
    -0x1.83e0f83e0f83bp-1 -0x1.83e0f83e0f83bp-1 -0x1.83e0f83e0f844p-1 -0x1.83e0f83e0f83ap-1
    0x1.22e8ba2e8ba2cp-2 0x1.22e8ba2e8ba2ep-2 0x1.22e8ba2e8ba31p-2 0x1.22e8ba2e8ba2dp-2
    -0x1.fe1650f9f1559p-2 -0x1.7e90bcbb7501ap-3 0x1.7e90bcbb7500bp-3 0x1.fe1650f9f155bp-2
    0x1.fe1650f9f1565p-2 0x1.7e90bcbb7500ap-3 -0x1.7e90bcbb75007p-3 -0x1.fe1650f9f155fp-2
    0x1.fe1650f9f156dp-2 0x1.7e90bcbb74ff2p-3 -0x1.7e90bcbb75013p-3 -0x1.fe1650f9f1562p-2
    -0x1.fe1650f9f155dp-2 -0x1.7e90bcbb75010p-3 0x1.7e90bcbb75005p-3 0x1.fe1650f9f1561p-2
    -0x1.fe1650f9f155bp-2 0x1.fe1650f9f1564p-2 0x1.fe1650f9f1564p-2 -0x1.fe1650f9f1563p-2
    -0x1.7e90bcbb74ff9p-3 0x1.7e90bcbb75004p-3 0x1.7e90bcbb74ff9p-3 -0x1.7e90bcbb7500dp-3
    0x1.7e90bcbb75010p-3 -0x1.7e90bcbb75000p-3 -0x1.7e90bcbb7501bp-3 0x1.7e90bcbb75004p-3
    0x1.fe1650f9f155dp-2 -0x1.fe1650f9f1560p-2 -0x1.fe1650f9f1567p-2 0x1.fe1650f9f1564p-2
    -0x1.22e8ba2e8ba32p-2 0x1.83e0f83e0f83dp-1 -0x1.83e0f83e0f83bp-1 0x1.22e8ba2e8ba35p-2
    -0x1.22e8ba2e8ba36p-2 0x1.83e0f83e0f83fp-1 -0x1.83e0f83e0f843p-1 0x1.22e8ba2e8ba30p-2
    -0x1.22e8ba2e8ba22p-2 0x1.83e0f83e0f83dp-1 -0x1.83e0f83e0f83ep-1 0x1.22e8ba2e8ba2dp-2
    -0x1.22e8ba2e8ba2cp-2 0x1.83e0f83e0f83cp-1 -0x1.83e0f83e0f83fp-1 0x1.22e8ba2e8ba2ep-2
""", "S": """
    -0x1.a7904a7904a93p-4 0x1.0000000000005p-4 0x1.0000000000004p-4 -0x1.a7904a7904a6ep-4
    0x1.fffffffffffffp-5 0x1.d3c8253c82539p-3 0x1.d3c8253c8253bp-3 0x1.0000000000004p-4
    0x1.0000000000002p-4 0x1.d3c8253c8253bp-3 0x1.d3c8253c8253bp-3 0x1.0000000000002p-4
    -0x1.a7904a7904a72p-4 0x1.0000000000000p-4 0x1.0000000000000p-4 -0x1.a7904a7904a72p-4
    0x1.a8ba2e8ba2e7dp-3 -0x1.3fffffffffffcp-3 -0x1.3fffffffffff6p-3 0x1.a8ba2e8ba2e7dp-3
    -0x1.aaaaaaaaaaaabp-2 -0x1.1b26c9b26c9b2p-1 -0x1.1b26c9b26c9aep-1 -0x1.aaaaaaaaaaaa3p-2
    0x1.aaaaaaaaaaaadp-2 0x1.1b26c9b26c9afp-1 0x1.1b26c9b26c9aep-1 0x1.aaaaaaaaaaaacp-2
    -0x1.a8ba2e8ba2e93p-3 0x1.4000000000015p-3 0x1.3fffffffffff3p-3 -0x1.a8ba2e8ba2e82p-3
    0x1.a8ba2e8ba2e84p-3 -0x1.aaaaaaaaaaaaep-2 0x1.aaaaaaaaaaaa8p-2 -0x1.a8ba2e8ba2e8ap-3
    -0x1.3ffffffffffeep-3 -0x1.1b26c9b26c9b1p-1 0x1.1b26c9b26c9b5p-1 0x1.400000000000ep-3
    -0x1.400000000000fp-3 -0x1.1b26c9b26c9b0p-1 0x1.1b26c9b26c9b0p-1 0x1.3fffffffffff5p-3
    0x1.a8ba2e8ba2e86p-3 -0x1.aaaaaaaaaaaa3p-2 0x1.aaaaaaaaaaaaap-2 -0x1.a8ba2e8ba2e90p-3
    0x1.d1745d1745d24p-3 0x1.d1745d1745d1ap-3 0x1.d1745d1745d1ep-3 0x1.d1745d1745d0dp-3
    -0x1.d1745d1745d1ap-3 -0x1.d1745d1745d0fp-3 -0x1.d1745d1745d12p-3 -0x1.d1745d1745d23p-3
    -0x1.d1745d1745d16p-3 -0x1.d1745d1745d0dp-3 -0x1.d1745d1745d0fp-3 -0x1.d1745d1745d1cp-3
    0x1.d1745d1745d0bp-3 0x1.d1745d1745d19p-3 0x1.d1745d1745d1ap-3 0x1.d1745d1745d13p-3
    0x1.337326497fed4p-2 0x1.cd2cb96e3fe45p-4 -0x1.cd2cb96e3fe44p-4 -0x1.337326497fed5p-2
    0x1.cd2cb96e3fe3cp-4 0x1.59e18b12afec6p-5 -0x1.59e18b12afea6p-5 -0x1.cd2cb96e3fe3ep-4
    -0x1.cd2cb96e3fe3ap-4 -0x1.59e18b12afe91p-5 0x1.59e18b12afeb9p-5 0x1.cd2cb96e3fe44p-4
    -0x1.337326497fed7p-2 -0x1.cd2cb96e3fe42p-4 0x1.cd2cb96e3fe36p-4 0x1.337326497fed6p-2
    0x1.d1745d1745d28p-3 -0x1.d1745d1745d21p-3 -0x1.d1745d1745d20p-3 0x1.d1745d1745d0cp-3
    0x1.d1745d1745d1ep-3 -0x1.d1745d1745d0bp-3 -0x1.d1745d1745d0ap-3 0x1.d1745d1745d21p-3
    0x1.d1745d1745d17p-3 -0x1.d1745d1745d15p-3 -0x1.d1745d1745d10p-3 0x1.d1745d1745d1bp-3
    0x1.d1745d1745d15p-3 -0x1.d1745d1745d1cp-3 -0x1.d1745d1745d1bp-3 0x1.d1745d1745d0dp-3
    -0x1.22e8ba2e8ba29p-2 -0x1.22e8ba2e8ba30p-2 -0x1.22e8ba2e8ba30p-2 -0x1.22e8ba2e8ba2ap-2
    0x1.83e0f83e0f83bp-1 0x1.83e0f83e0f83fp-1 0x1.83e0f83e0f83fp-1 0x1.83e0f83e0f83ap-1
    -0x1.83e0f83e0f841p-1 -0x1.83e0f83e0f83ep-1 -0x1.83e0f83e0f837p-1 -0x1.83e0f83e0f83ep-1
    0x1.22e8ba2e8ba40p-2 0x1.22e8ba2e8ba17p-2 0x1.22e8ba2e8ba34p-2 0x1.22e8ba2e8ba28p-2
    -0x1.fe1650f9f1558p-2 -0x1.7e90bcbb74ff0p-3 0x1.7e90bcbb7500ap-3 0x1.fe1650f9f1558p-2
    0x1.fe1650f9f1550p-2 0x1.7e90bcbb74ffep-3 -0x1.7e90bcbb7500fp-3 -0x1.fe1650f9f155ep-2
    0x1.fe1650f9f155ap-2 0x1.7e90bcbb7500ap-3 -0x1.7e90bcbb75006p-3 -0x1.fe1650f9f1554p-2
    -0x1.fe1650f9f1551p-2 -0x1.7e90bcbb7500fp-3 0x1.7e90bcbb74ff0p-3 0x1.fe1650f9f155dp-2
    -0x1.fe1650f9f1557p-2 0x1.fe1650f9f155cp-2 0x1.fe1650f9f1559p-2 -0x1.fe1650f9f1550p-2
    -0x1.7e90bcbb74ffep-3 0x1.7e90bcbb74ff4p-3 0x1.7e90bcbb74fdcp-3 -0x1.7e90bcbb75018p-3
    0x1.7e90bcbb7500cp-3 -0x1.7e90bcbb74ff1p-3 -0x1.7e90bcbb75007p-3 0x1.7e90bcbb74ffep-3
    0x1.fe1650f9f1555p-2 -0x1.fe1650f9f1557p-2 -0x1.fe1650f9f1556p-2 0x1.fe1650f9f1559p-2
    -0x1.22e8ba2e8ba2cp-2 0x1.83e0f83e0f83cp-1 -0x1.83e0f83e0f83bp-1 0x1.22e8ba2e8ba34p-2
    -0x1.22e8ba2e8ba37p-2 0x1.83e0f83e0f83ap-1 -0x1.83e0f83e0f843p-1 0x1.22e8ba2e8ba22p-2
    -0x1.22e8ba2e8ba1dp-2 0x1.83e0f83e0f83ap-1 -0x1.83e0f83e0f838p-1 0x1.22e8ba2e8ba32p-2
    -0x1.22e8ba2e8ba30p-2 0x1.83e0f83e0f839p-1 -0x1.83e0f83e0f83bp-1 0x1.22e8ba2e8ba30p-2
"""}
_FIT = {k: np.array([float.fromhex(x) for x in v.split()]).reshape(10, 16) for k, v in _FIT.items()}
_PINV4 = _FIT["H"]


def _eval_c3(cs, u, v):
    return (cs[0] + cs[1]*u + cs[2]*v + cs[3]*u*u + cs[4]*u*v + cs[5]*v*v +
            cs[6]*u**3 + cs[7]*u*u*v + cs[8]*u*v*v + cs[9]*v**3)


def try_e3bu(u, tVar, x2mI, lam, lam3, w2, w3, R3c):
    if not tm3_checkNz(u): return None
    u2 = tm3_sq(u); u3 = tm3_mul(u2, u)
    a1 = tm3_sub(TM3_ONE, u2); b1 = tm3_sub(tm3_mul(w3, u2), w2)
    ba = tm3_sub(tm3_mul(tm3_add(w3, TM3_ONE), u2), tm3_add(w2, TM3_ONE))
    g3 = tm3_mul(lam3, u3)
    rem = tm3_mul(tm3_sub(a1, tm3_mul(b1, R3c)), g3)
    numU = tm3_mul(tm3_mul(x2mI, lam), u2)
    denU = tm3_mul(tVar, tm3_sub(TM3_ONE, tm3_mul(lam, u2)))
    baLb = tm3_absLb(ba); numLb = tm3_absLb(numU); remUb = tm3_absUb(rem); denUb = tm3_absUb(denU)
    if baLb > 0 and numLb > 0 and remUb * remUb * denUb**3 < baLb * baLb * numLb**3:
        return dict(kind="denSafe")
    invDen = mk_inv3(denU)
    if invDen is None: return None
    es = mk_sqrt3(tm3_mul(numU, invDen))
    if es is None: return None
    E0 = tm3_cb(es)
    if tm3_checkNz(tm3_add(tm3_mul(ba, E0), rem)) and tm3_checkNz(tm3_add(tm3_mul(ba, tm3_neg(E0)), rem)):
        return dict(kind="regular", invDen=invDen, es=es)
    return None


def check_kraw1du_exact(c5, c3, c2, c0, r0, Y0, rad):
    if r0[10] != 0 or Y0[10] != 0 or rad <= 0: return False
    r2 = tm3_sq(r0); r3 = tm3_mul(r2, r0); r5 = tm3_mul(r3, r2)
    Pr = tm3_add(tm3_add(tm3_add(tm3_mul(c5, r5), tm3_mul(c3, r3)), tm3_mul(c2, r2)), c0)
    alpha = tm3_absUb(tm3_mul(Y0, Pr))
    U = tm3_inflate(r0, rad); U2 = tm3_sq(U); U4 = tm3_sq(U2)
    dPU = tm3_add(tm3_add(tm3_mul(tm3_scaleInt(5, c5), U4), tm3_mul(tm3_scaleInt(3, c3), U2)),
                  tm3_mul(tm3_scaleInt(2, c2), U))
    rho = tm3_absUb(tm3_sub(TM3_ONE, tm3_mul(Y0, dPU)))
    return rho < SC and alpha * SC + rho * rad < rad * SC


def disjoint_kraw1du(k1, k2):
    return (k1["rad"] + k2["rad"]) < tm3_absLb(tm3_sub(k1["r"], k2["r"]))


def build_kraw1du_root(rv, max_r_f, c5, c3, c2, c0, c5c, c3c, c2c, c0c, tVar, x2mI, lam, lam3, w2, w3, R3c):
    vals = []
    for a, b in _PTS4:
        r = rv
        p5, p3, p2, p0 = _eval_c3(c5c, a, b), _eval_c3(c3c, a, b), _eval_c3(c2c, a, b), _eval_c3(c0c, a, b)
        for _ in range(12):
            f = p5*r**5 + p3*r**3 + p2*r**2 + p0
            df = 5*p5*r**4 + 3*p3*r**2 + 2*p2*r
            if abs(df) < 1e-14: return None
            dr = -f / df; r += dr
            if abs(dr) < 1e-14: break
        if abs(r - rv) > max_r_f * 1.35: return None
        vals.append(r)
    rc = _PINV4 @ np.array(vals, dtype=np.complex128)
    r0 = tuple(c_to_c80(complex(x)) for x in rc) + (0,)
    r2 = tm3_sq(r0); r3 = tm3_mul(r2, r0); r5 = tm3_mul(r3, r2)
    dP0 = tm3_add(tm3_add(tm3_mul(tm3_scaleInt(5, c5), tm3_sq(r2)), tm3_mul(tm3_scaleInt(3, c3), r2)),
                  tm3_mul(tm3_scaleInt(2, c2), r0))
    Y_w = mk_inv3(dP0)
    if Y_w is None: return None
    Y0 = tm3_noErr(Y_w)
    Pr = tm3_add(tm3_add(tm3_add(tm3_mul(c5, r5), tm3_mul(c3, r3)), tm3_mul(c2, r2)), c0)
    alpha = tm3_absUb(tm3_mul(Y0, Pr))
    max_rad_i = max(32, int(max_r_f * SC))
    rad = max(3 * alpha + 128, 1 << 20)
    ok_rad = None
    for _ in range(12):
        ru = min(rad, max_rad_i)
        U = tm3_inflate(r0, ru); U2 = tm3_sq(U); U4 = tm3_sq(U2)
        dPU = tm3_add(tm3_add(tm3_mul(tm3_scaleInt(5, c5), U4), tm3_mul(tm3_scaleInt(3, c3), U2)),
                      tm3_mul(tm3_scaleInt(2, c2), U))
        rho = tm3_absUb(tm3_sub(TM3_ONE, tm3_mul(Y0, dPU)))
        if rho < (85 * SC) // 100 and alpha * SC + rho * ru < ru * SC:
            rt = ce(alpha * SC, SC - rho) + 128
            ru_use = min(ru, max(rt, 32))
            if check_kraw1du_exact(c5, c3, c2, c0, r0, Y0, ru_use):
                ok_rad = ru_use; break
            elif check_kraw1du_exact(c5, c3, c2, c0, r0, Y0, ru):
                ok_rad = ru; break
        if ru >= max_rad_i: break
        rad *= 4
    if ok_rad is None: return None
    e3b = try_e3bu(tm3_inflate(r0, ok_rad), tVar, x2mI, lam, lam3, w2, w3, R3c)
    if e3b is None: return None
    return dict(r=r0, Y=Y0, rad=ok_rad, e3b=e3b)


def syn_div5u(b3, b2, b0, r):
    q3 = r; q2 = tm3_add(tm3_mul(q3, r), b3); q1 = tm3_add(tm3_mul(q2, r), b2); q0 = tm3_mul(q1, r)
    return q3, q2, q1, q0


def syn_div4u(a3, a2, a1, a0, r):
    q2 = tm3_add(r, a3); q1 = tm3_add(tm3_mul(q2, r), a2); q0 = tm3_add(tm3_mul(q1, r), a1)
    return q2, q1, q0


def syn_div3u(a2, a1, a0, r):
    q1 = tm3_add(r, a2); q0 = tm3_add(tm3_mul(q1, r), a1)
    return q1, q0


def try_E3U_par(x2c, hw2, tc, hwt):
    x2 = tm3_varU(x2c, hw2); tVar = tm3_varV(tc, hwt); x3 = tm3_add(x2, tVar)
    q2 = tm3_sq(x2); q3 = tm3_sq(x3)
    x2mI = tm3_sub(x2, TM3_CI); x3mI = tm3_sub(x3, TM3_CI)
    s2 = mk_sqrt3(tm3_add(TM3_ONE, q2)); s3 = mk_sqrt3(tm3_add(TM3_ONE, q3))
    if None in (s2, s3): return None
    invS2 = mk_inv3(s2); invS3 = mk_inv3(s3)
    invX2mI = mk_inv3(x2mI); invX3mI = mk_inv3(x3mI)
    if None in (invS2, invS3, invX2mI, invX3mI): return None
    lam = tm3_mul(x2mI, invX3mI); lam3 = tm3_cb(lam)
    w2 = tm3_mul(tm3_add(x2, TM3_CI), invX2mI); w3 = tm3_mul(tm3_add(x3, TM3_CI), invX3mI)
    r2 = tm3_mul(x2mI, invS2); r3 = tm3_mul(x3mI, invS3)
    r2c = tm3_cb(r2); r3c = tm3_cb(r3)
    branches = {}
    for key, (sb, sd) in (("bPP", (1, 1)), ("bPN", (1, -1)), ("bNP", (-1, 1)), ("bNN", (-1, -1))):
        R2 = tm3_scaleInt(sb, r2); R3 = tm3_scaleInt(sd, r3)
        R2c = tm3_scaleInt(sb, r2c); R3c = tm3_scaleInt(sd, r3c)
        c5 = tm3_mul(lam3, tm3_add(TM3_ONE, R3))
        c3 = tm3_neg(tm3_mul(lam3, tm3_add(TM3_ONE, tm3_mul(w2, R3c))))
        c2 = tm3_neg(tm3_add(TM3_ONE, tm3_mul(w3, R2c)))
        c0 = tm3_add(TM3_ONE, R2)
        if not tm3_checkNz(c5): return None
        c5c = [c80_to_c(c5[k]) for k in range(10)]
        c3c = [c80_to_c(c3[k]) for k in range(10)]
        c2c = [c80_to_c(c2[k]) for k in range(10)]
        c0c = [c80_to_c(c0[k]) for k in range(10)]
        if abs(c5c[0]) == 0.0: return None
        fr = list(np.roots([c5c[0], 0j, c3c[0], c2c[0], 0j, c0c[0]]))
        if len(fr) != 5: return None
        dmin = [min(abs(fr[i] - fr[j]) for j in range(5) if j != i) for i in range(5)]
        krs = [build_kraw1du_root(fr[i], max(dmin[i] / 2.8, 1e-12), c5, c3, c2, c0,
                                  c5c, c3c, c2c, c0c, tVar, x2mI, lam, lam3, w2, w3, R3c)
               for i in range(5)]
        br_ok = None
        if all(k is not None for k in krs):
            if all(disjoint_kraw1du(krs[i], krs[j]) for i in range(5) for j in range(i + 1, 5)):
                br_ok = dict(mode="simple5", roots=krs)
        if br_ok is None:
            invC5 = mk_inv3(c5)
            if invC5 is not None:
                _, pi, qi = min((abs(fr[i] - fr[j]), i, j) for i in range(5) for j in range(i + 1, 5))
                other = [i for i in range(5) if i not in (pi, qi)]
                if all(krs[i] is not None for i in other):
                    r3l = [krs[i] for i in other]
                    if all(disjoint_kraw1du(r3l[i], r3l[j]) for i in range(3) for j in range(i + 1, 3)):
                        b3 = tm3_mul(c3, invC5); b2 = tm3_mul(c2, invC5); b0 = tm3_mul(c0, invC5)
                        q4 = syn_div5u(b3, b2, b0, tm3_inflate(r3l[0]["r"], r3l[0]["rad"]))
                        q3p = syn_div4u(*q4, tm3_inflate(r3l[1]["r"], r3l[1]["rad"]))
                        qb, qc = syn_div3u(*q3p, tm3_inflate(r3l[2]["r"], r3l[2]["rad"]))
                        center = tm3_mul(TM3_NEGHALF, qb)
                        disc = tm3_sub(tm3_sq(center), qc)
                        radPair = math.isqrt(max(0, tm3_absUb(disc) * SC)) + 32
                        if tm3_absUb(disc) * SC <= radPair * radPair:
                            e3bPair = try_e3bu(tm3_inflate(center, radPair), tVar, x2mI, lam, lam3, w2, w3, R3c)
                            if e3bPair is not None:
                                br_ok = dict(mode="split32", roots=r3l, invC5=invC5, radPair=radPair, e3bPair=e3bPair)
        if br_ok is None: return None
        branches[key] = br_ok
    return dict(s2=s2, invS2=invS2, s3=s3, invS3=invS3, invX2mI=invX2mI, invX3mI=invX3mI, **branches)


CONES = [
    ("t8a", try_T8A_par, "T8AParLeaf", "checkT8APar", 25),
    ("t8b", try_T8B_par, "T8BParLeaf", "checkT8BPar", 40),
    ("dp7", try_DP7_par, "DP7ParLeaf", "checkDP7Par", 40),
    ("e5",  try_E5_par,  "E5ParLeaf",  "checkE5Par",  25),
    ("e1",  try_E1_par,  "E1ParLeaf",  "checkE1Par",  16),
    ("e2",  try_E2_par,  "E2ParLeaf",  "checkE2Par",  16),
    ("e3",  try_E3U_par, "E3UParLeaf", "checkE3UPar",  6),
]


DEPTH, BUDGET = 14, 1200
RULE = 1        # how a box that touches x2 = 0 is cut: 0 like every other box, 1 by the widths, 2 by the widths with every third cut the other way


def solve_par_tree(cname, fn, xLo, xHi, tLo, tHi, max_depth=14, budget=1000):
    rem = [budget]
    def rec(x0, x1, t0, t1, d):
        if rem[0] <= 0: return None, 0
        x2c = (x0 + x1) // 2; hw2 = (x1 - x0) // 2
        tc = (t0 + t1) // 2; hwt = (t1 - t0) // 2
        assert x2c - hw2 == x0 and x2c + hw2 == x1 and tc - hwt == t0 and tc + hwt == t1
        w = fn(x2c, hw2, tc, hwt)
        if w is not None:
            return dict(type="leaf", x2c=x2c, hw2=hw2, tc=tc, hwt=hwt, w=w), 1
        if d >= max_depth:
            return None, 1
        rem[0] -= 1
        # Smart split: split t first if hwt/tc > 0.35 (needed for 1/t); for e3 bias x2 since TM3 error ~ hw2^4
        if hwt * 100 > tc * 35:
            split_x = False
        elif x0 == 0 and RULE == 1:
            split_x = (hw2 > hwt)                      # a box that touches x2 = 0: compare the widths
        elif x0 == 0 and RULE == 2:
            split_x = (hw2 >= hwt) if (d % 3 != 2) else (not (hw2 >= hwt))
        elif cname == "e3":
            split_x = (hw2 * tc * 4 > hwt * x2c) if (hw2 * 4 > hwt) else (d % 2 == 0)
        else:
            split_x = (hw2 * tc > hwt * x2c)
        if split_x:
            L, nL = rec(x0, x2c, t0, t1, d + 1)
            if L is None: return None, nL
            R, nR = rec(x2c, x1, t0, t1, d + 1)
            if R is None: return None, nL + nR
            return dict(type="splitX", xMid=x2c, left=L, right=R), nL + nR
        else:
            B, nB = rec(x0, x1, t0, tc, d + 1)
            if B is None: return None, nB
            U, nU = rec(x0, x1, tc, t1, d + 1)
            if U is None: return None, nB + nU
            return dict(type="splitT", tMid=tc, bot=B, top=U), nB + nU
    return rec(xLo, xHi, tLo, tHi, 0)


# ==============================================================================
# The Lean texts
# ==============================================================================

def fmt_c80(c): return f"{{ re := {c[0]}, im := {c[1]} }}"
def fmt_tm2(p):
    return (f"{{ a0 := {fmt_c80(p[0])}, a1 := {fmt_c80(p[1])}, a2 := {fmt_c80(p[2])}, "
            f"a3 := {fmt_c80(p[3])}, a4 := {fmt_c80(p[4])}, a5 := {fmt_c80(p[5])}, e := {p[6]} }}")
def fmt_tm3(p):
    return (f"{{ a0 := {fmt_c80(p[0])}, a1 := {fmt_c80(p[1])}, a2 := {fmt_c80(p[2])}, "
            f"a3 := {fmt_c80(p[3])}, a4 := {fmt_c80(p[4])}, a5 := {fmt_c80(p[5])}, "
            f"a6 := {fmt_c80(p[6])}, a7 := {fmt_c80(p[7])}, a8 := {fmt_c80(p[8])}, "
            f"a9 := {fmt_c80(p[9])}, e := {p[10]} }}")
def fmt_e12br(b):
    return (f"{{ invZm1 := {fmt_tm2(b['invZm1'])}, invWmI := {fmt_tm2(b['invWmI'])}, "
            f"invWpI := {fmt_tm2(b['invWpI'])}, cs := {fmt_tm2(b['cs'])}, ds := {fmt_tm2(b['ds'])} }}")
def fmt_e3bu(e):
    if e["kind"] == "denSafe": return "E3BUWit.denSafe"
    return f"(E3BUWit.regular {fmt_tm3(e['invDen'])} {fmt_tm3(e['es'])})"
def fmt_kraw1du(k):
    return f"{{ r := {fmt_tm3(k['r'])}, Y := {fmt_tm3(k['Y'])}, rad := {k['rad']}, e3b := {fmt_e3bu(k['e3b'])} }}"
def fmt_e3ubr(b):
    if b["mode"] == "simple5":
        rs = " ".join(f"({fmt_kraw1du(k)})" for k in b["roots"])
        return f"(E3UBranch.simple5 {rs})"
    rs = " ".join(f"({fmt_kraw1du(k)})" for k in b["roots"])
    return f"(E3UBranch.split32 {rs} ({fmt_tm3(b['invC5'])}) ({b['radPair']}) {fmt_e3bu(b['e3bPair'])})"


def fmt_leaf(cone, w):
    if cone == "t8b":
        return f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invIx3 := {fmt_tm2(w['invIx3'])} }}"
    if cone == "dp7":
        return (f"{{ invMIx2 := {fmt_tm2(w['invMIx2'])}, invIx3 := {fmt_tm2(w['invIx3'])}, invGa := {fmt_tm2(w['invGa'])}, "
                f"bs := {fmt_tm2(w['bs'])}, cs := {fmt_tm2(w['cs'])}, es := {fmt_tm2(w['es'])} }}")
    if cone == "t8a":
        return (f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invIx3 := {fmt_tm2(w['invIx3'])}, "
                f"invMIx2 := {fmt_tm2(w['invMIx2'])}, invMIx3 := {fmt_tm2(w['invMIx3'])}, "
                f"bs := {fmt_tm2(w['bs'])}, ds := {fmt_tm2(w['ds'])}, invDenE := {fmt_tm2(w['invDenE'])}, es := {fmt_tm2(w['es'])} }}")
    if cone == "e5":
        return (f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invMIx2 := {fmt_tm2(w['invMIx2'])}, "
                f"invIx3 := {fmt_tm2(w['invIx3'])}, invMIx3 := {fmt_tm2(w['invMIx3'])}, "
                f"ra := {fmt_tm2(w['ra'])}, rb := {fmt_tm2(w['rb'])}, invKa1P := {fmt_tm2(w['invKa1P'])}, invKa1N := {fmt_tm2(w['invKa1N'])} }}")
    if cone == "e1":
        return (f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invMIx2 := {fmt_tm2(w['invMIx2'])}, "
                f"invIx3 := {fmt_tm2(w['invIx3'])}, invMIx3 := {fmt_tm2(w['invMIx3'])}, "
                f"invGa := {fmt_tm2(w['invGa'])}, invX3pI := {fmt_tm2(w['invX3pI'])}, "
                f"zRoot := {fmt_tm2(w['zRoot'])}, bt := {fmt_tm2(w['bt'])}, et := {fmt_tm2(w['et'])}, "
                f"b0 := {fmt_e12br(w['b0'])}, b1 := {fmt_e12br(w['b1'])}, b2 := {fmt_e12br(w['b2'])} }}")
    if cone == "e2":
        return (f"{{ invIx2 := {fmt_tm2(w['invIx2'])}, invMIx2 := {fmt_tm2(w['invMIx2'])}, "
                f"invIx3 := {fmt_tm2(w['invIx3'])}, invMIx3 := {fmt_tm2(w['invMIx3'])}, "
                f"invGa := {fmt_tm2(w['invGa'])}, invX2pI := {fmt_tm2(w['invX2pI'])}, "
                f"zRoot := {fmt_tm2(w['zRoot'])}, dt := {fmt_tm2(w['dt'])}, et := {fmt_tm2(w['et'])}, "
                f"b0 := {fmt_e12br(w['b0'])}, b1 := {fmt_e12br(w['b1'])}, b2 := {fmt_e12br(w['b2'])} }}")
    raise ValueError(cone)


def count_leaves(node):
    if node["type"] == "leaf": return 1
    if node["type"] == "splitX": return count_leaves(node["left"]) + count_leaves(node["right"])
    return count_leaves(node["bot"]) + count_leaves(node["top"])


def split_subtrees(node, xLo, xHi, tLo, tHi, cap, out_subs):
    n = count_leaves(node)
    if n <= cap or node["type"] == "leaf":
        sid = len(out_subs)
        out_subs.append((node, xLo, xHi, tLo, tHi, n))
        return dict(type="sub", sid=sid, xLo=xLo, xHi=xHi, tLo=tLo, tHi=tHi)
    if node["type"] == "splitX":
        xm = node["xMid"]
        return dict(type="splitX", xMid=xm, xLo=xLo, xHi=xHi, tLo=tLo, tHi=tHi,
                    left=split_subtrees(node["left"], xLo, xm, tLo, tHi, cap, out_subs),
                    right=split_subtrees(node["right"], xm, xHi, tLo, tHi, cap, out_subs))
    tm = node["tMid"]
    return dict(type="splitT", tMid=tm, xLo=xLo, xHi=xHi, tLo=tLo, tHi=tHi,
                bot=split_subtrees(node["bot"], xLo, xHi, tLo, tm, cap, out_subs),
                top=split_subtrees(node["top"], xLo, xHi, tm, tHi, cap, out_subs))


def emit_flat_tree(lines, prefix, cone, ty, node, counter):
    if node["type"] == "leaf":
        idx = counter[0]; counter[0] += 1
        lname = f"{prefix}_l{idx}"
        if cone == "e3":
            w = node["w"]
            for bk in ("bPP", "bPN", "bNP", "bNN"):
                lines.append(f"def {lname}_{bk} : E3UBranch := {fmt_e3ubr(w[bk])}")
            lines.append(
                f"def {lname} : E3UParLeaf := {{ s2 := {fmt_tm3(w['s2'])}, invS2 := {fmt_tm3(w['invS2'])}, "
                f"s3 := {fmt_tm3(w['s3'])}, invS3 := {fmt_tm3(w['invS3'])}, "
                f"invX2mI := {fmt_tm3(w['invX2mI'])}, invX3mI := {fmt_tm3(w['invX3mI'])}, "
                f"bPP := {lname}_bPP, bPN := {lname}_bPN, bNP := {lname}_bNP, bNN := {lname}_bNN }}"
            )
        else:
            lines.append(f"def {lname} : {ty} := {fmt_leaf(cone, node['w'])}")
        return f"(HRParTree.leaf ({node['x2c']}) ({node['hw2']}) ({node['tc']}) ({node['hwt']}) {lname})"
    if node["type"] == "splitX":
        L = emit_flat_tree(lines, prefix, cone, ty, node["left"], counter)
        R = emit_flat_tree(lines, prefix, cone, ty, node["right"], counter)
        return f"(HRParTree.splitX ({node['xMid']}) {L} {R})"
    B = emit_flat_tree(lines, prefix, cone, ty, node["bot"], counter)
    U = emit_flat_tree(lines, prefix, cone, ty, node["top"], counter)
    return f"(HRParTree.splitT ({node['tMid']}) {B} {U})"


def emit_band_shards(band_tag: str, xa: Fr, xb: Fr, ta: Fr, tb: Fr, out_dir: pathlib.Path):
    """the trees of one strip [xa, xb] x [ta, tb] and their files: one or more files of leaves for each tree, one file that joins them"""
    out_dir.mkdir(parents=True, exist_ok=True)
    xLo, xHi = frac_to_i80(xa), frac_to_i80(xb)
    tLo, tHi = frac_to_i80(ta), frac_to_i80(tb)
    cone_trees = {}
    counts = {}
    for cname, fn, ty, chk, cap in CONES:
        tr, cnt = solve_par_tree(cname, fn, xLo, xHi, tLo, tHi, max_depth=DEPTH, budget=BUDGET)
        if tr is None:
            raise RuntimeError(f"Band {band_tag} cone {cname} FAILED!")
        cone_trees[cname] = (tr, ty, chk, cap)
        counts[cname] = cnt

    # Emit sharded L0 pure-Init modules + L1 band aggregator!
    l0_mods = []
    cone_skels = {}
    cone_sub_refs = {}  # (cname, sid) -> (mod_name, def_name, thm_name)
    for cname, (tr, ty, chk, cap) in cone_trees.items():
        subs = []
        skel = split_subtrees(tr, xLo, xHi, tLo, tHi, cap, subs)
        cone_skels[cname] = skel
        # Pack small subtrees of this cone into L0 shards of <= cap leaves each
        shard_idx = 0
        cur_batch = []
        cur_n = 0
        def flush_batch():
            nonlocal shard_idx, cur_batch, cur_n
            if not cur_batch: return
            mname = f"HRPar_{band_tag}_{cname}_s{shard_idx:03d}"
            shard_idx += 1
            l0_mods.append(mname)
            lines = [
                "import HpureHRParDefs_v1",
                "",
                "set_option Elab.async false",
                "",
                f"namespace {mname}",
                "open L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1",
                "",
            ]
            for sid, sub_node, sx0, sx1, st0, st1, sn in cur_batch:
                tdef = f"tr_{sid}"
                tt = f"tr_{sid}_ok"
                expr = emit_flat_tree(lines, f"s{sid}", cname, ty, sub_node, [0])
                lines.append(f"def {tdef} : HRParTree {ty} := {expr}")
                lines.append(f"theorem {tt} : {tdef}.checkCover {chk} ({sx0}) ({sx1}) ({st0}) ({st1}) = true := by decide +kernel")
                lines.append("")
                cone_sub_refs[(cname, sid)] = (mname, f"{mname}.{tdef}", f"{mname}.{tt}")
            lines.append(f"end {mname}")
            (out_dir / f"{mname}.lean").write_text("\n".join(lines) + "\n", encoding="ascii")
            cur_batch = []; cur_n = 0

        for sid, (sub_node, sx0, sx1, st0, st1, sn) in enumerate(subs):
            if cur_batch and cur_n + sn > cap:
                flush_batch()
            cur_batch.append((sid, sub_node, sx0, sx1, st0, st1, sn))
            cur_n += sn
        flush_batch()

    # Emit Layer-1 band aggregator `HRPar_{band_tag}_Band.lean`!
    agg = f"HRPar_{band_tag}_Band"
    lines = ["import HpureHRParDefs_v1"]
    for m in l0_mods:
        lines.append(f"import {m}")
    lines += [
        "",
        "set_option Elab.async false",
        "",
        f"namespace {agg}",
        "open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1",
        "",
    ]

    def stitch(cname, sk):
        if sk["type"] == "sub":
            _, dref, tref = cone_sub_refs[(cname, sk["sid"])]
            return dref, tref
        if sk["type"] == "splitX":
            dL, pL = stitch(cname, sk["left"])
            dR, pR = stitch(cname, sk["right"])
            xm = sk["xMid"]
            return (f"(HRParTree.splitX ({xm}) {dL} {dR})",
                    f"(hrParCover_splitX (by decide) (by decide) {pL} {pR})")
        dB, pB = stitch(cname, sk["bot"])
        dU, pU = stitch(cname, sk["top"])
        tm = sk["tMid"]
        return (f"(HRParTree.splitT ({tm}) {dB} {dU})",
                f"(hrParCover_splitT (by decide) (by decide) {pB} {pU})")

    for cname, (_, ty, chk, _) in cone_trees.items():
        d_expr, p_expr = stitch(cname, cone_skels[cname])
        lines.append(f"def {cname}_tree : HRParTree {ty} := {d_expr}")
        lines.append(f"theorem {cname}_ok : {cname}_tree.checkCover {chk} ({xLo}) ({xHi}) ({tLo}) ({tHi}) = true :=")
        lines.append(f"  {p_expr}")
        lines.append("")

    lines += [
        "def cert : ParBandHRCert :=",
        f"  {{ xLo := {xLo}, xHi := {xHi}, tLo := {tLo}, tHi := {tHi},",
        "    t8a := t8a_tree, t8b := t8b_tree, dp7 := dp7_tree, e5 := e5_tree,",
        "    e1 := e1_tree, e2 := e2_tree, e3 := e3_tree }",
        "",
        "theorem cert_ok : checkParBandHR cert = true :=",
        "  parBandHR_of_parts cert (by decide) t8a_ok t8b_ok dp7_ok e5_ok e1_ok e2_ok e3_ok",
        "",
        f"end {agg}",
    ]
    (out_dir / f"{agg}.lean").write_text("\n".join(lines) + "\n", encoding="ascii")
    return dict(band=band_tag, xa=str(xa), xb=str(xb), ta=str(ta), tb=str(tb),
                counts=counts, total_leaves=sum(counts.values()),
                l0_mods=l0_mods, agg_mod=agg)



FORMS = {"A": "seven trees and the certificate", "N": "as A, with noncomputable def", "M": "as A, with noncomputable def for the trees, def for their leaves", "C": "as A, at most four leaves of e3 in one file", "S": "the trees alone, no certificate", "T": "as S, with one more empty line", "B": "six trees without e5 and the certificate for six"}


def texts(strip, x0, x1, t0, t1, kinds, form, rule, depth, budget, folder):
    """all files of a strip into folder"""
    global CONES, RULE, DEPTH, BUDGET
    keep = CONES
    CONES = [(*c[:4], 4) if form == "C" and c[0] == "e3" else c for c in keep if c[0] in kinds]; RULE, DEPTH, BUDGET = rule, depth, budget
    try:
        emit_band_shards(strip, Fr(x0, SC), Fr(x1, SC), Fr(t0, SC), Fr(t1, SC), folder)
    finally:
        CONES = keep
    p = folder / f"HRPar_{strip}_Band.lean"
    if form in "STB":         # the lines of the certificate for seven go away
        out, skip = [], False
        for l in p.read_text().split("\n"):
            if l.startswith("def cert : ParBandHRCert"): skip = True
            if skip and l.startswith("end "): skip = False
            if not skip: out.append(l)
        t = "\n".join(out)
        if form == "T": e = t.index(f"end HRPar_{strip}_Band"); t = t[:e] + "\n" + t[e:]
        if form == "B":
            t = t.replace("import HpureHRParDefs_v1\n", "import ZSHR6V1\n", 1).replace(f"HRPar_{strip}_Band", f"HRPar_{strip}_Band6").replace("HpureTM3ProtoV3 HpureHRParDefsV1\n", "HpureTM3ProtoV3 HpureHRParDefsV1 ZSHR6V1\n", 1)
            c = ("def cert : ParBandHR6Cert :=\n" + f"  {{ xLo := {x0}, xHi := {x1}, tLo := {t0}, tHi := {t1},\n"
                 + "    " + ", ".join(f"{k} := {k}_tree" for k in kinds) + " }\n\ntheorem cert_ok : checkParBandHR6 cert = true :=\n  parBandHR6_of_parts cert (by decide) " + " ".join(f"{k}_ok" for k in kinds) + "\n\n")
            e = t.index(f"end HRPar_{strip}_Band6"); t = t[:e] + c + t[e:]
            p.unlink(); p = folder / f"HRPar_{strip}_Band6.lean"
        p.write_text(t)
    if form in "NM":
        for q in folder.glob(f"HRPar_{strip}_*.lean"):
            q.write_text("\n".join("noncomputable " + l if l.startswith("def ") and not (form == "M" and re.match(r"def s\d+_l\d+", l)) else l for l in q.read_text().split("\n")))


def row(table, module):
    """the line of the table for a module name"""
    m = re.fullmatch(r"HRPar_(.*?)_(?:Band6?|(?:t8a|t8b|dp7|e5|e1|e2|e3)_s\d+)", module)
    if not m: raise SystemExit("not a module of this family: " + module)
    for l in open(table):
        f = l.rstrip("\n").split("\t")
        if f[0] == m.group(1): return f
    raise SystemExit("no strip of this name: " + m.group(1))


def one(a):
    global _PINV4
    f, out = a; folder = pathlib.Path(out); _PINV4 = _FIT[f[10]]; texts(f[0], *map(int, f[1:5]), f[5].split(","), f[6], int(f[7]), int(f[8]), int(f[9]), folder); return 1


if __name__ == "__main__":
    import sys
    if sys.argv[1] == "--all":          # --all TABLE OUT LANES : every strip of the table
        import multiprocessing as mp
        J = [(l.rstrip("\n").split("\t"), sys.argv[3]) for l in open(sys.argv[2])]; pathlib.Path(sys.argv[3]).mkdir(parents=True, exist_ok=True)
        with mp.get_context("spawn").Pool(int(sys.argv[4])) as P: print("strips written", sum(P.imap_unordered(one, J, chunksize=16)))
    else:
        f = row(sys.argv[1], sys.argv[2]); out = pathlib.Path(sys.argv[3]); out.mkdir(parents=True, exist_ok=True); one((f, str(out)))

"""Exact twin of the Lean arithmetic HpureTM3Proto_v3 and its seam test, in integers at scale 2^80."""
#!/usr/bin/env python3
import math
from flint import acb, arb

SC = 1 << 80


def fl(a: int, b: int) -> int:
    return a // b


def ce(a: int, b: int) -> int:
    return -((-a) // b)


def arb_to_i80_round(a: arb) -> int:
    s = a * arb(SC)
    hi = int(math.floor(float((s / arb(1 << 45)).mid())))
    rem = s - arb(hi) * arb(1 << 45)
    lo = int(round(float(rem.mid())))
    return (hi << 45) + lo


def arb_to_i80_ceil(a: arb) -> int:
    v = arb_to_i80_round(a.upper())
    while bool(arb(v) / arb(SC) < a.upper()):
        v += 1
    return v


def c80(z: acb):
    return (arb_to_i80_round(z.real), arb_to_i80_round(z.imag))


# C80 represented as (re, im) tuple of Python ints
C_ZERO = (0, 0)
C_I = (0, SC)
C_NEGI = (0, -SC)
C_ONE = (SC, 0)
C_M1 = (-SC, 0)
C_FOUR = (4 * SC, 0)


def c_add(a, b): return (a[0] + b[0], a[1] + b[1])
def c_sub(a, b): return (a[0] - b[0], a[1] - b[1])
def c_neg(a): return (-a[0], -a[1])
def c_conj(a): return (a[0], -a[1])
def c_muli(a): return (-a[1], a[0])
def c_sc(k, a): return (k * a[0], k * a[1])
def c_n1(a): return abs(a[0]) + abs(a[1])
def c_half(a): return (a[0] // 2, a[1] // 2)


# TM2 represented as ([a0..a5], e)
def tm2_varU(c, hw): return ([(c, 0), (hw, 0), C_ZERO, C_ZERO, C_ZERO, C_ZERO], 0)
def tm2_varV(c, hw): return ([(c, 0), C_ZERO, (hw, 0), C_ZERO, C_ZERO, C_ZERO], 0)
def tm2_rad1(p): return c_n1(p[0][1]) + c_n1(p[0][2])
def tm2_rad2(p): return c_n1(p[0][3]) + c_n1(p[0][4]) + c_n1(p[0][5])
def tm2_absUb(p): return c_n1(p[0][0]) + tm2_rad1(p) + tm2_rad2(p) + p[1]
def tm2_absLb(p): return max(abs(p[0][0][0]), abs(p[0][0][1])) - (tm2_rad1(p) + tm2_rad2(p) + p[1])
def tm2_encRe(p):
    a = p[0]; r = sum(abs(a[k][0]) for k in range(1, 6)) + p[1]
    return (a[0][0] - r, a[0][0] + r)
def tm2_encIm(p):
    a = p[0]; r = sum(abs(a[k][1]) for k in range(1, 6)) + p[1]
    return (a[0][1] - r, a[0][1] + r)
def tm2_add(p, q): return ([c_add(p[0][k], q[0][k]) for k in range(6)], p[1] + q[1])
def tm2_sub(p, q): return ([c_sub(p[0][k], q[0][k]) for k in range(6)], p[1] + q[1])
def tm2_neg(p): return ([c_neg(p[0][k]) for k in range(6)], p[1])
def tm2_conj(p): return ([c_conj(p[0][k]) for k in range(6)], p[1])
def tm2_muli(p): return ([c_muli(p[0][k]) for k in range(6)], p[1])
def tm2_sc(k, p): return ([c_sc(k, p[0][i]) for i in range(6)], abs(k) * p[1])
def tm2_half(p): return ([c_half(p[0][k]) for k in range(6)], ce(p[1], 2) + 6)
def tm2_addC(p, c):
    a = list(p[0]); a[0] = c_add(a[0], c); return (a, p[1])
def tm2_subFromC(c, p):
    a = [c_neg(p[0][k]) for k in range(6)]; a[0] = c_sub(c, p[0][0]); return (a, p[1])


def tm2_mul(p, q):
    pa, pe = p; qa, qe = q
    def mR(x, y): return x[0] * y[0] - x[1] * y[1]
    def mI(x, y): return x[0] * y[1] + x[1] * y[0]
    def mk(r, im): return (r >> 80, im >> 80)
    c0 = mk(mR(pa[0], qa[0]), mI(pa[0], qa[0]))
    c1 = mk(mR(pa[0], qa[1]) + mR(pa[1], qa[0]), mI(pa[0], qa[1]) + mI(pa[1], qa[0]))
    c2 = mk(mR(pa[0], qa[2]) + mR(pa[2], qa[0]), mI(pa[0], qa[2]) + mI(pa[2], qa[0]))
    c3 = mk(mR(pa[0], qa[3]) + mR(pa[3], qa[0]) + mR(pa[1], qa[1]),
            mI(pa[0], qa[3]) + mI(pa[3], qa[0]) + mI(pa[1], qa[1]))
    c4 = mk(mR(pa[0], qa[4]) + mR(pa[4], qa[0]) + mR(pa[1], qa[2]) + mR(pa[2], qa[1]),
            mI(pa[0], qa[4]) + mI(pa[4], qa[0]) + mI(pa[1], qa[2]) + mI(pa[2], qa[1]))
    c5 = mk(mR(pa[0], qa[5]) + mR(pa[5], qa[0]) + mR(pa[2], qa[2]),
            mI(pa[0], qa[5]) + mI(pa[5], qa[0]) + mI(pa[2], qa[2]))
    r1p = tm2_rad1(p); r2p = tm2_rad2(p)
    r1q = tm2_rad1(q); r2q = tm2_rad2(q)
    rap = c_n1(pa[0]) + r1p + r2p
    raq = c_n1(qa[0]) + r1q + r2q
    err = r1p * r2q + r2p * (r1q + r2q) + rap * qe + raq * pe + pe * qe
    return ([c0, c1, c2, c3, c4, c5], ce(err, SC) + 12)


def tm2_mulLin(p, q):
    pa0, pa1, pa2 = p; qa, qe = q
    def mR(x, y): return x[0] * y[0] - x[1] * y[1]
    def mI(x, y): return x[0] * y[1] + x[1] * y[0]
    def mk(r, im): return (r >> 80, im >> 80)
    c0 = mk(mR(pa0, qa[0]), mI(pa0, qa[0]))
    c1 = mk(mR(pa0, qa[1]) + mR(pa1, qa[0]), mI(pa0, qa[1]) + mI(pa1, qa[0]))
    c2 = mk(mR(pa0, qa[2]) + mR(pa2, qa[0]), mI(pa0, qa[2]) + mI(pa2, qa[0]))
    c3 = mk(mR(pa0, qa[3]) + mR(pa1, qa[1]), mI(pa0, qa[3]) + mI(pa1, qa[1]))
    c4 = mk(mR(pa0, qa[4]) + mR(pa1, qa[2]) + mR(pa2, qa[1]),
            mI(pa0, qa[4]) + mI(pa1, qa[2]) + mI(pa2, qa[1]))
    c5 = mk(mR(pa0, qa[5]) + mR(pa2, qa[2]), mI(pa0, qa[5]) + mI(pa2, qa[2]))
    r1p = c_n1(pa1) + c_n1(pa2)
    rap = c_n1(pa0) + r1p
    err = r1p * tm2_rad2(q) + rap * qe
    return ([c0, c1, c2, c3, c4, c5], ce(err, SC) + 12)


# TM3 represented as ([a0..a9], e)
def tm3_varU(c, hw): return ([(c, 0), (hw, 0)] + [C_ZERO] * 8, 0)
def tm3_varV(c, hw): return ([(c, 0), C_ZERO, (hw, 0)] + [C_ZERO] * 7, 0)
def tm3_rad1(p): return c_n1(p[0][1]) + c_n1(p[0][2])
def tm3_rad2(p): return c_n1(p[0][3]) + c_n1(p[0][4]) + c_n1(p[0][5])
def tm3_rad3(p): return c_n1(p[0][6]) + c_n1(p[0][7]) + c_n1(p[0][8]) + c_n1(p[0][9])
def tm3_absUb(p): return c_n1(p[0][0]) + tm3_rad1(p) + tm3_rad2(p) + tm3_rad3(p) + p[1]
def tm3_toTM2(p, extra=0): return (p[0][:6], tm3_rad3(p) + p[1] + extra)
def tm3_add(p, q): return ([c_add(p[0][k], q[0][k]) for k in range(10)], p[1] + q[1])
def tm3_sub(p, q): return ([c_sub(p[0][k], q[0][k]) for k in range(10)], p[1] + q[1])
def tm3_neg(p): return ([c_neg(p[0][k]) for k in range(10)], p[1])
def tm3_conj(p): return ([c_conj(p[0][k]) for k in range(10)], p[1])
def tm3_muli(p): return ([c_muli(p[0][k]) for k in range(10)], p[1])
def tm3_half(p): return ([c_half(p[0][k]) for k in range(10)], ce(p[1], 2) + 10)
def tm3_addC(p, c):
    a = list(p[0]); a[0] = c_add(a[0], c); return (a, p[1])
def tm3_subFromC(c, p):
    a = [c_neg(p[0][k]) for k in range(10)]; a[0] = c_sub(c, p[0][0]); return (a, p[1])


def tm3_mul(p, q):
    pa, pe = p; qa, qe = q
    def mR(x, y): return x[0] * y[0] - x[1] * y[1]
    def mI(x, y): return x[0] * y[1] + x[1] * y[0]
    def mk(r, im): return (r >> 80, im >> 80)
    c0 = mk(mR(pa[0], qa[0]), mI(pa[0], qa[0]))
    c1 = mk(mR(pa[0], qa[1]) + mR(pa[1], qa[0]), mI(pa[0], qa[1]) + mI(pa[1], qa[0]))
    c2 = mk(mR(pa[0], qa[2]) + mR(pa[2], qa[0]), mI(pa[0], qa[2]) + mI(pa[2], qa[0]))
    c3 = mk(mR(pa[0], qa[3]) + mR(pa[3], qa[0]) + mR(pa[1], qa[1]),
            mI(pa[0], qa[3]) + mI(pa[3], qa[0]) + mI(pa[1], qa[1]))
    c4 = mk(mR(pa[0], qa[4]) + mR(pa[4], qa[0]) + mR(pa[1], qa[2]) + mR(pa[2], qa[1]),
            mI(pa[0], qa[4]) + mI(pa[4], qa[0]) + mI(pa[1], qa[2]) + mI(pa[2], qa[1]))
    c5 = mk(mR(pa[0], qa[5]) + mR(pa[5], qa[0]) + mR(pa[2], qa[2]),
            mI(pa[0], qa[5]) + mI(pa[5], qa[0]) + mI(pa[2], qa[2]))
    c6 = mk(mR(pa[0], qa[6]) + mR(pa[6], qa[0]) + mR(pa[1], qa[3]) + mR(pa[3], qa[1]),
            mI(pa[0], qa[6]) + mI(pa[6], qa[0]) + mI(pa[1], qa[3]) + mI(pa[3], qa[1]))
    c7 = mk(mR(pa[0], qa[7]) + mR(pa[7], qa[0]) + mR(pa[1], qa[4]) + mR(pa[4], qa[1]) + mR(pa[2], qa[3]) + mR(pa[3], qa[2]),
            mI(pa[0], qa[7]) + mI(pa[7], qa[0]) + mI(pa[1], qa[4]) + mI(pa[4], qa[1]) + mI(pa[2], qa[3]) + mI(pa[3], qa[2]))
    c8 = mk(mR(pa[0], qa[8]) + mR(pa[8], qa[0]) + mR(pa[1], qa[5]) + mR(pa[5], qa[1]) + mR(pa[2], qa[4]) + mR(pa[4], qa[2]),
            mI(pa[0], qa[8]) + mI(pa[8], qa[0]) + mI(pa[1], qa[5]) + mI(pa[5], qa[1]) + mI(pa[2], qa[4]) + mI(pa[4], qa[2]))
    c9 = mk(mR(pa[0], qa[9]) + mR(pa[9], qa[0]) + mR(pa[2], qa[5]) + mR(pa[5], qa[2]),
            mI(pa[0], qa[9]) + mI(pa[9], qa[0]) + mI(pa[2], qa[5]) + mI(pa[5], qa[2]))
    r1p = tm3_rad1(p); r2p = tm3_rad2(p); r3p = tm3_rad3(p)
    r1q = tm3_rad1(q); r2q = tm3_rad2(q); r3q = tm3_rad3(q)
    rap = c_n1(pa[0]) + r1p + r2p + r3p
    raq = c_n1(qa[0]) + r1q + r2q + r3q
    err = r1p * r3q + r2p * (r2q + r3q) + r3p * (r1q + r2q + r3q) + rap * qe + raq * pe + pe * qe
    return ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], ce(err, SC) + 20)


def tm3_mulLin(p, q):
    pa0, pa1, pa2 = p; qa, qe = q
    def mR(x, y): return x[0] * y[0] - x[1] * y[1]
    def mI(x, y): return x[0] * y[1] + x[1] * y[0]
    def mk(r, im): return (r >> 80, im >> 80)
    c0 = mk(mR(pa0, qa[0]), mI(pa0, qa[0]))
    c1 = mk(mR(pa0, qa[1]) + mR(pa1, qa[0]), mI(pa0, qa[1]) + mI(pa1, qa[0]))
    c2 = mk(mR(pa0, qa[2]) + mR(pa2, qa[0]), mI(pa0, qa[2]) + mI(pa2, qa[0]))
    c3 = mk(mR(pa0, qa[3]) + mR(pa1, qa[1]), mI(pa0, qa[3]) + mI(pa1, qa[1]))
    c4 = mk(mR(pa0, qa[4]) + mR(pa1, qa[2]) + mR(pa2, qa[1]),
            mI(pa0, qa[4]) + mI(pa1, qa[2]) + mI(pa2, qa[1]))
    c5 = mk(mR(pa0, qa[5]) + mR(pa2, qa[2]), mI(pa0, qa[5]) + mI(pa2, qa[2]))
    c6 = mk(mR(pa0, qa[6]) + mR(pa1, qa[3]), mI(pa0, qa[6]) + mI(pa1, qa[3]))
    c7 = mk(mR(pa0, qa[7]) + mR(pa1, qa[4]) + mR(pa2, qa[3]),
            mI(pa0, qa[7]) + mI(pa1, qa[4]) + mI(pa2, qa[3]))
    c8 = mk(mR(pa0, qa[8]) + mR(pa1, qa[5]) + mR(pa2, qa[4]),
            mI(pa0, qa[8]) + mI(pa1, qa[5]) + mI(pa2, qa[4]))
    c9 = mk(mR(pa0, qa[9]) + mR(pa2, qa[5]), mI(pa0, qa[9]) + mI(pa2, qa[5]))
    r1p = c_n1(pa1) + c_n1(pa2)
    rap = c_n1(pa0) + r1p
    err = r1p * tm3_rad3(q) + rap * qe
    return ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], ce(err, SC) + 20)


def evalF7_TM3(z, x2, x3):
    W2, W3, v02, v12, v03, v13, v23 = z
    L02 = tm3_mul(tm3_subFromC(C_I, x2), tm3_subFromC(C_I, W2))
    L12 = tm3_mul(tm3_subFromC(C_NEGI, x2), tm3_subFromC(C_NEGI, W2))
    L03 = tm3_mul(tm3_subFromC(C_I, x3), tm3_subFromC(C_I, W3))
    L13 = tm3_mul(tm3_subFromC(C_NEGI, x3), tm3_subFromC(C_NEGI, W3))
    L23 = tm3_mul(tm3_sub(x2, x3), tm3_sub(W2, W3))
    v02_2 = tm3_mul(v02, v02); v12_2 = tm3_mul(v12, v12)
    v03_2 = tm3_mul(v03, v03); v13_2 = tm3_mul(v13, v13); v23_2 = tm3_mul(v23, v23)
    a = tm3_mul(v02_2, v02); b = tm3_mul(v12_2, v12)
    c = tm3_mul(v03_2, v03); d = tm3_mul(v13_2, v13); e = tm3_mul(v23_2, v23)
    A = tm3_add(tm3_sub(tm3_sub(W2, W3), x2), x3)
    B = tm3_sub(tm3_mul(x3, W2), tm3_mul(x2, W3))
    iB = tm3_muli(B)
    d0 = tm3_half(tm3_sub(A, iB)); d1 = tm3_half(tm3_add(A, iB))
    N = tm3_sub(tm3_mul(d1, a), tm3_mul(d0, b))
    S = tm3_addC(tm3_sub(tm3_add(a, d), e), C_M1)
    return [
        tm3_addC(tm3_mul(v02_2, L02), C_FOUR),
        tm3_addC(tm3_mul(v12_2, L12), C_FOUR),
        tm3_addC(tm3_mul(v03_2, L03), C_FOUR),
        tm3_addC(tm3_mul(v13_2, L13), C_FOUR),
        tm3_addC(tm3_mul(v23_2, L23), C_FOUR),
        tm3_sub(tm3_mul(d1, tm3_sub(a, c)), tm3_mul(d0, tm3_sub(b, d))),
        tm3_sub(tm3_mul(iB, tm3_sub(tm3_mul(a, d), e)), tm3_mul(N, S)),
    ]


def evalJ7Sparse_TM2(z, x2, x3):
    W2, W3, v02, v12, v03, v13, v23 = z
    Ix2 = tm2_subFromC(C_I, x2); mIx2 = tm2_subFromC(C_NEGI, x2)
    Ix3 = tm2_subFromC(C_I, x3); mIx3 = tm2_subFromC(C_NEGI, x3)
    x23 = tm2_sub(x2, x3)
    L02 = tm2_mul(Ix2, tm2_subFromC(C_I, W2))
    L12 = tm2_mul(mIx2, tm2_subFromC(C_NEGI, W2))
    L03 = tm2_mul(Ix3, tm2_subFromC(C_I, W3))
    L13 = tm2_mul(mIx3, tm2_subFromC(C_NEGI, W3))
    L23 = tm2_mul(x23, tm2_sub(W2, W3))
    v02_2 = tm2_mul(v02, v02); v12_2 = tm2_mul(v12, v12)
    v03_2 = tm2_mul(v03, v03); v13_2 = tm2_mul(v13, v13); v23_2 = tm2_mul(v23, v23)
    a = tm2_mul(v02_2, v02); b = tm2_mul(v12_2, v12)
    c = tm2_mul(v03_2, v03); d = tm2_mul(v13_2, v13); e = tm2_mul(v23_2, v23)
    A = tm2_add(tm2_sub(tm2_sub(W2, W3), x2), x3)
    B = tm2_sub(tm2_mul(x3, W2), tm2_mul(x2, W3))
    iB = tm2_muli(B)
    d0 = tm2_half(tm2_sub(A, iB)); d1 = tm2_half(tm2_add(A, iB))
    N = tm2_sub(tm2_mul(d1, a), tm2_mul(d0, b))
    S = tm2_addC(tm2_sub(tm2_add(a, d), e), C_M1)
    dd02 = tm2_half(tm2_subFromC(C_ONE, tm2_muli(x3)))
    dd03 = tm2_half(tm2_addC(tm2_muli(x2), C_M1))
    dd12 = tm2_half(tm2_addC(tm2_muli(x3), C_ONE))
    dd13 = tm2_half(tm2_subFromC(C_M1, tm2_muli(x2)))
    dd102 = tm2_muli(x3); dd103 = tm2_neg(tm2_muli(x2))
    dN2 = tm2_sub(tm2_mul(dd12, a), tm2_mul(dd02, b))
    dN3 = tm2_sub(tm2_mul(dd13, a), tm2_mul(dd03, b))
    adme = tm2_sub(tm2_mul(a, d), e)
    t02 = tm2_sc(3, v02_2); t12 = tm2_sc(3, v12_2)
    t03 = tm2_sc(3, v03_2); t13 = tm2_sc(3, v13_2); t23 = tm2_sc(3, v23_2)
    j40 = tm2_mul(v23_2, x23)
    return {
        (0, 0): tm2_neg(tm2_mul(v02_2, Ix2)), (0, 2): tm2_mul(tm2_sc(2, v02), L02),
        (1, 0): tm2_neg(tm2_mul(v12_2, mIx2)), (1, 3): tm2_mul(tm2_sc(2, v12), L12),
        (2, 1): tm2_neg(tm2_mul(v03_2, Ix3)), (2, 4): tm2_mul(tm2_sc(2, v03), L03),
        (3, 1): tm2_neg(tm2_mul(v13_2, mIx3)), (3, 5): tm2_mul(tm2_sc(2, v13), L13),
        (4, 0): j40, (4, 1): tm2_neg(j40), (4, 6): tm2_mul(tm2_sc(2, v23), L23),
        (5, 0): tm2_sub(tm2_mul(dd12, tm2_sub(a, c)), tm2_mul(dd02, tm2_sub(b, d))),
        (5, 1): tm2_sub(tm2_mul(dd13, tm2_sub(a, c)), tm2_mul(dd03, tm2_sub(b, d))),
        (5, 2): tm2_mul(d1, t02), (5, 3): tm2_neg(tm2_mul(d0, t12)),
        (5, 4): tm2_neg(tm2_mul(d1, t03)), (5, 5): tm2_mul(d0, t13),
        (6, 0): tm2_sub(tm2_mul(dd102, adme), tm2_mul(dN2, S)),
        (6, 1): tm2_sub(tm2_mul(dd103, adme), tm2_mul(dN3, S)),
        (6, 2): tm2_mul(tm2_sub(tm2_sub(tm2_mul(iB, d), tm2_mul(d1, S)), N), t02),
        (6, 3): tm2_mul(tm2_mul(d0, S), t12),
        (6, 5): tm2_mul(tm2_mul(tm2_sub(tm2_mul(iB, a), N), t13) if False else tm2_sub(tm2_mul(iB, a), N), t13),
        (6, 6): tm2_mul(tm2_sub(N, iB), t23),
    }


COL_ROWS = {0: (0, 1, 4, 5, 6), 1: (2, 3, 4, 5, 6), 2: (0, 5, 6), 3: (1, 5, 6), 4: (2, 5), 5: (3, 5, 6), 6: (4, 6)}


def exact_lean_check_and_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, sc_i, kill_kind, need_sigma):
    """Exact bit-for-bit Lean `HpureTM3Proto_v3` check + optimal `(rCert_i, rTube_i)` tuning!
    Returns `(True, rCert_i, rTube_i, max_rho_float)` or `(False, 0, 0, reason_str)`."""
    if not (hw2_i > 0 and hw3_i > 0 and all(s > 0 for s in sc_i) and all(p[1] >= 0 for p in z_cub_i)):
        return False, 0, 0, "pos"
    x2_3, x3_3 = tm3_varU(x2c_i, hw2_i), tm3_varV(x3c_i, hw3_i)
    x2_2, x3_2 = tm2_varU(x2c_i, hw2_i), tm2_varV(x3c_i, hw3_i)
    F = evalF7_TM3(z_cub_i, x2_3, x3_3)
    yf_ubs = []
    for i in range(7):
        r = Y_lin_i[i]
        s = tm3_add(tm3_add(tm3_mulLin(r[0], F[0]), tm3_mulLin(r[1], F[1])),
            tm3_add(tm3_add(tm3_mulLin(r[2], F[2]), tm3_mulLin(r[3], F[3])),
            tm3_add(tm3_mulLin(r[4], F[4]), tm3_add(tm3_mulLin(r[5], F[5]), tm3_mulLin(r[6], F[6])))))
        yf_ubs.append(tm3_absUb(s))
    # Exact alpha in SC units: max_i (yf_ubs[i] * SC / sc_i[i])
    alpha_i = max(ce(yf_ubs[i] * SC, sc_i[i]) for i in range(7))
    r_tube_i = max(alpha_i * 12, 1 << 30)  # generous 12x exact Lean alpha, >= 2^-50
    uTube = [tm3_toTM2(z_cub_i[i], fl(r_tube_i * sc_i[i], SC)) for i in range(7)]
    J = evalJ7Sparse_TM2(uTube, x2_2, x3_2)
    rho_nums = []
    for i in range(7):
        r = Y_lin_i[i]
        rho_n = 0
        for c in range(7):
            ms = COL_ROWS[c]
            acc = tm2_mulLin(r[ms[0]], J[(ms[0], c)])
            for m in ms[1:]:
                acc = tm2_add(acc, tm2_mulLin(r[m], J[(m, c)]))
            q = tm2_subFromC(C_ONE, acc) if c == i else acc
            rho_n += ce(tm2_absUb(q) * sc_i[c], sc_i[i])
        if 100 * rho_n >= 60 * SC:
            return False, 0, 0, f"lean_rho={rho_n/SC:.3f}"
        rho_nums.append(rho_n)
    # Compute exact minimal `rCert_i` satisfying `yfUb + ce(rhoNum * rcLoI, SC) < rcLoI` for all 7 rows!
    r_cert_req = 1 << 24
    for i in range(7):
        denom = SC - rho_nums[i]
        # Need rcLoI > (yf_ubs[i] + 1) * SC / denom -> rCert_i > (rcLoI + 1) * SC / sc_i[i]
        rc_lo_need = ce((yf_ubs[i] + 2) * SC, denom) + 4
        r_cert_req = max(r_cert_req, ce((rc_lo_need + 2) * SC, sc_i[i]))
    # Give a 1.15x cushion on r_cert_req and ensure 100 * rcI < 70 * rtI and 100*(yf+rho*rt) < 85*rt
    r_cert_i = max(r_cert_req + r_cert_req // 6, 1 << 25)
    if 100 * r_cert_i >= 68 * r_tube_i:
        r_tube_i = max(r_tube_i, (r_cert_i * 100) // 45 + 100)
        # Re-evaluate J at enlarged r_tube_i!
        uTube = [tm3_toTM2(z_cub_i[i], fl(r_tube_i * sc_i[i], SC)) for i in range(7)]
        J = evalJ7Sparse_TM2(uTube, x2_2, x3_2)
        rho_nums = []
        for i in range(7):
            r = Y_lin_i[i]; rho_n = 0
            for c in range(7):
                ms = COL_ROWS[c]
                acc = tm2_mulLin(r[ms[0]], J[(ms[0], c)])
                for m in ms[1:]: acc = tm2_add(acc, tm2_mulLin(r[m], J[(m, c)]))
                q = tm2_subFromC(C_ONE, acc) if c == i else acc
                rho_n += ce(tm2_absUb(q) * sc_i[c], sc_i[i])
            if 100 * rho_n >= 60 * SC:
                return False, 0, 0, f"lean_rho2={rho_n/SC:.3f}"
            rho_nums.append(rho_n)
    # Exact checkKrawRow verification on all 7 rows!
    for i in range(7):
        rtI = fl(r_tube_i * sc_i[i], SC)
        rcLoI = fl(r_cert_i * sc_i[i], SC)
        rcI = ce(r_cert_i * sc_i[i], SC)
        if not (10 < rtI and 0 < rcLoI and 100 * rcI < 70 * rtI and
                100 * rho_nums[i] < 60 * SC and
                100 * (yf_ubs[i] + ce(rho_nums[i] * rtI, SC)) < 85 * rtI and
                yf_ubs[i] + ce(rho_nums[i] * rcLoI, SC) < rcLoI):
            return False, 0, 0, f"kraw_row_{i}"
    # Check checkD0D1Nz if need_sigma or kill_kind == 3
    if need_sigma or kill_kind == 3:
        A = tm2_add(tm2_sub(tm2_sub(uTube[0], uTube[1]), x2_2), x3_2)
        iB = tm2_muli(tm2_sub(tm2_mul(x3_2, uTube[0]), tm2_mul(x2_2, uTube[1])))
        d0 = tm2_half(tm2_sub(A, iB)); d1 = tm2_half(tm2_add(A, iB))
        if not (0 < tm2_absLb(d0) and 0 < tm2_absLb(d1)):
            return False, 0, 0, "d0d1_nz"
    # Check kill_kind exactly as in HpureTM3Proto_v3.lean
    if kill_kind == 0:
        uCert = [tm3_toTM2(z_cub_i[i], ce(r_cert_i * sc_i[i], SC)) for i in range(7)]
        W2, W3 = uCert[0], uCert[1]
        a = tm2_mul(tm2_mul(uCert[2], uCert[2]), uCert[2])
        b = tm2_mul(tm2_mul(uCert[3], uCert[3]), uCert[3])
        c = tm2_mul(tm2_mul(uCert[4], uCert[4]), uCert[4])
        A = tm2_add(tm2_sub(tm2_sub(W2, W3), x2_2), x3_2)
        iB = tm2_muli(tm2_sub(tm2_mul(x3_2, W2), tm2_mul(x2_2, W3)))
        d0 = tm2_half(tm2_sub(A, iB)); d1 = tm2_half(tm2_add(A, iB))
        N = tm2_sub(tm2_mul(d1, a), tm2_mul(d0, b))
        d10mN = tm2_sub(iB, N)
        n2 = tm2_mul(tm2_sub(W3, x3_2), d10mN)
        den2 = tm2_mul(d1, tm2_sub(tm2_mul(iB, a), N))
        n3 = tm2_mul(tm2_sub(x2_2, W2), d10mN)
        den3 = tm2_mul(d1, tm2_sub(tm2_mul(iB, c), N))
        P2t = tm2_mul(n2, tm2_conj(den2)); P3t = tm2_mul(n3, tm2_conj(den3))
        p2im, p3im = tm2_encIm(P2t), tm2_encIm(P3t)
        p2re, p3re = tm2_encRe(P2t), tm2_encRe(P3t)
        den3Sq = tm2_mul(den3, tm2_conj(den3))
        gap = tm2_encRe(tm2_sub(tm2_mul(P3t, tm2_sub(x3_2, x2_2)), tm2_sc(2, tm2_mul(x2_2, den3Sq))))
        if not (0 < p2im[0] or p2im[1] < 0 or 0 < p3im[0] or p3im[1] < 0 or p2re[1] < 0 or p3re[1] < 0 or 0 < gap[0]):
            return False, 0, 0, "mass_kill"
    elif kill_kind == 1:
        rts = [fl(85 * fl(r_tube_i * sc_i[i], SC), 100) for i in range(7)]
        Ls = [tm3_mul(tm3_subFromC(C_I, x2_3), tm3_subFromC(C_I, x2_3)),
              tm3_mul(tm3_subFromC(C_NEGI, x2_3), tm3_subFromC(C_NEGI, x2_3)),
              tm3_mul(tm3_subFromC(C_I, x3_3), tm3_subFromC(C_I, x3_3)),
              tm3_mul(tm3_subFromC(C_NEGI, x3_3), tm3_subFromC(C_NEGI, x3_3)),
              tm3_mul(tm3_sub(x2_3, x3_3), tm3_sub(x2_3, x3_3))]
        if not (tm3_absUb(tm3_sub(z_cub_i[0], x2_3)) < rts[0] and tm3_absUb(tm3_sub(z_cub_i[1], x3_3)) < rts[1]):
            return False, 0, 0, "col_W"
        for idx, L in enumerate(Ls):
            v0 = z_cub_i[2 + idx]; R = rts[2 + idx]
            fUb = tm3_absUb(tm3_addC(tm3_mul(tm3_mul(v0, v0), L), C_FOUR))
            v0_2, l_2 = tm3_toTM2(v0), tm3_toTM2(L)
            lUb = tm2_absUb(l_2); lb = tm2_absLb(tm2_sc(2, tm2_mul(v0_2, l_2)))
            if not (0 < R and R < tm2_absLb(v0_2) and 0 < lb and fUb * SC + ce(lUb * R, SC) * R < lb * R):
                return False, 0, 0, f"col_v{idx}"
    elif kill_kind == 2:
        rts = [fl(85 * fl(r_tube_i * sc_i[i], SC), 100) for i in range(7)]
        r2s = min(rts[2], rts[3] - tm3_absUb(tm3_sub(z_cub_i[2], z_cub_i[3])))
        r3s = min(rts[4], rts[5] - tm3_absUb(tm3_sub(z_cub_i[4], z_cub_i[5])))
        L02 = tm3_neg(tm3_addC(tm3_mul(x2_3, x2_3), C_ONE))
        L03 = tm3_neg(tm3_addC(tm3_mul(x3_3, x3_3), C_ONE))
        L23 = tm3_neg(tm3_mul(tm3_sub(x2_3, x3_3), tm3_sub(x2_3, x3_3)))
        if not (tm3_absUb(tm3_add(z_cub_i[0], x2_3)) < rts[0] and tm3_absUb(tm3_add(z_cub_i[1], x3_3)) < rts[1]):
            return False, 0, 0, "rk_W"
        for v0, L, R in [(z_cub_i[2], L02, r2s), (z_cub_i[4], L03, r3s), (z_cub_i[6], L23, rts[6])]:
            fUb = tm3_absUb(tm3_addC(tm3_mul(tm3_mul(v0, v0), L), C_FOUR))
            v0_2, l_2 = tm3_toTM2(v0), tm3_toTM2(L)
            lUb = tm2_absUb(l_2); lb = tm2_absLb(tm2_sc(2, tm2_mul(v0_2, l_2)))
            if not (0 < R and R < tm2_absLb(v0_2) and 0 < lb and fUb * SC + ce(lUb * R, SC) * R < lb * R):
                return False, 0, 0, "rk_v"
    elif kill_kind == 3:
        for i, j in [(0, 0), (1, 1), (3, 2), (2, 3), (5, 4), (4, 5), (6, 6)]:
            if tm3_absUb(tm3_sub(tm3_conj(z_cub_i[i]), z_cub_i[j])) + ce(r_cert_i * sc_i[i], SC) >= fl(r_tube_i * sc_i[j], SC):
                return False, 0, 0, f"sig_sub_{i}_{j}"
    return True, r_cert_i, r_tube_i, max(rn / SC for rn in rho_nums)

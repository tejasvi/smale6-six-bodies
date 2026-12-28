"""Affine and quadratic models in four variables (x, s, Re q, Im q on [-1, 1]) with whole numbers at scale 2^80 and an error, the equations and their derivatives
in them, and the test of a box: Krawczyk test, then the test that the point is no solution (two forms) - the same steps as the Lean functions."""
from typing import List
from typing import Tuple
from dataclasses import dataclass
SC = 1 << 80


def fl(a: int, b: int) -> int:
    return a // b


def ce(a: int, b: int) -> int:
    return -(-a // b)


def to_sc_round(x: float) -> int:
    return int(round(float(x) * SC))


def c80_norm1(c: Tuple[int, int]) -> int:
    return abs(c[0]) + abs(c[1])


def c80_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def c80_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def c80_neg(a):
    return (-a[0], -a[1])


def c80_conj(a):
    return (a[0], -a[1])


def c80_mulI(a):
    return (-a[1], a[0])


def c80_scale(k: int, a):
    return (k * a[0], k * a[1])


def c80_halfFl(a):
    return (fl(a[0], 2), fl(a[1], 2))


def c80_ofInt(k: int):
    return (k * SC, 0)
C80_ZERO = (0, 0)
C80_I = (0, SC)
C80_NEGI = (0, -SC)


def _mRe(x, y):
    return x[0] * y[0] - x[1] * y[1]


def _mIm(x, y):
    return x[0] * y[1] + x[1] * y[0]


@dataclass
class IAff4:
    c: Tuple[Tuple[int, int], ...]
    e: int

    @staticmethod
    def zero():
        return IAff4((C80_ZERO,) * 5, 0)

    @staticmethod
    def const(c0):
        return IAff4((c0, C80_ZERO, C80_ZERO, C80_ZERO, C80_ZERO), 0)

    @staticmethod
    def varU(mid: int, hw: int):
        return IAff4(((mid, 0), (hw, 0), C80_ZERO, C80_ZERO, C80_ZERO), 0)

    @staticmethod
    def varV(mid: int, hw: int):
        return IAff4(((mid, 0), C80_ZERO, (hw, 0), C80_ZERO, C80_ZERO), 0)

    @staticmethod
    def cvarAB(rm: int, rh: int, im: int, ih: int):
        return IAff4(((rm, im), C80_ZERO, C80_ZERO, (rh, 0), (0, ih)), 0)

    def rad1(self) -> int:
        return sum((c80_norm1(self.c[i]) for i in range(1, 5)))

    def absUb(self) -> int:
        return c80_norm1(self.c[0]) + self.rad1() + self.e

    def absLb(self) -> int:
        return max(abs(self.c[0][0]), abs(self.c[0][1])) - (self.rad1() + self.e)

    def encRe(self) -> Tuple[int, int]:
        r = sum((abs(self.c[i][0]) for i in range(1, 5))) + self.e
        return (self.c[0][0] - r, self.c[0][0] + r)

    def encIm(self) -> Tuple[int, int]:
        r = sum((abs(self.c[i][1]) for i in range(1, 5))) + self.e
        return (self.c[0][1] - r, self.c[0][1] + r)

    def nonZero(self) -> bool:
        pr = self.encRe()
        pi = self.encIm()
        return 0 < pr[0] or pr[1] < 0 or 0 < pi[0] or (pi[1] < 0)


def aff_add(p: IAff4, q: IAff4) -> IAff4:
    return IAff4(tuple((c80_add(p.c[i], q.c[i]) for i in range(5))), p.e + q.e)


def aff_sub(p: IAff4, q: IAff4) -> IAff4:
    return IAff4(tuple((c80_sub(p.c[i], q.c[i]) for i in range(5))), p.e + q.e)


def aff_neg(p: IAff4) -> IAff4:
    return IAff4(tuple((c80_neg(p.c[i]) for i in range(5))), p.e)


def aff_conj(p: IAff4) -> IAff4:
    return IAff4(tuple((c80_conj(p.c[i]) for i in range(5))), p.e)


def aff_mulI(p: IAff4) -> IAff4:
    return IAff4(tuple((c80_mulI(p.c[i]) for i in range(5))), p.e)


def aff_scaleInt(k: int, p: IAff4) -> IAff4:
    return IAff4(tuple((c80_scale(k, p.c[i]) for i in range(5))), abs(k) * p.e)


def aff_half(p: IAff4) -> IAff4:
    return IAff4(tuple((c80_halfFl(p.c[i]) for i in range(5))), ce(p.e, 2) + 5)


def aff_addC(p: IAff4, c) -> IAff4:
    return IAff4((c80_add(p.c[0], c),) + p.c[1:], p.e)


def aff_subFromC(c, p: IAff4) -> IAff4:
    n = aff_neg(p)
    return IAff4((c80_sub(c, p.c[0]),) + n.c[1:], n.e)


def aff_scaleC80(a, p: IAff4) -> IAff4:
    cs = tuple(((fl(_mRe(a, p.c[i]), SC), fl(_mIm(a, p.c[i]), SC)) for i in range(5)))
    return IAff4(cs, ce(c80_norm1(a) * p.e, SC) + 10)


def aff_mul(p: IAff4, q: IAff4) -> IAff4:
    pc, qc = (p.c, q.c)
    c0 = (fl(_mRe(pc[0], qc[0]), SC), fl(_mIm(pc[0], qc[0]), SC))
    cs = [c0]
    for k in range(1, 5):
        re = _mRe(pc[0], qc[k]) + _mRe(pc[k], qc[0])
        im = _mIm(pc[0], qc[k]) + _mIm(pc[k], qc[0])
        cs.append((fl(re, SC), fl(im, SC)))
    r1p = p.rad1()
    r1q = q.rad1()
    rap = c80_norm1(pc[0]) + r1p
    raq = c80_norm1(qc[0]) + r1q
    errNum = r1p * r1q + rap * q.e + raq * p.e + p.e * q.e
    return IAff4(tuple(cs), ce(errNum, SC) + 10)


def aff_sq(p: IAff4) -> IAff4:
    return aff_mul(p, p)


def aff_cb(p: IAff4) -> IAff4:
    return aff_mul(aff_mul(p, p), p)


@dataclass
class IQuad4:
    c: Tuple[Tuple[int, int], ...]
    e: int

    @staticmethod
    def zero():
        return IQuad4((C80_ZERO,) * 15, 0)

    @staticmethod
    def const(c0):
        return IQuad4((c0,) + (C80_ZERO,) * 14, 0)

    @staticmethod
    def varU(mid: int, hw: int):
        cs = [C80_ZERO] * 15
        cs[0] = (mid, 0)
        cs[1] = (hw, 0)
        return IQuad4(tuple(cs), 0)

    @staticmethod
    def varV(mid: int, hw: int):
        cs = [C80_ZERO] * 15
        cs[0] = (mid, 0)
        cs[2] = (hw, 0)
        return IQuad4(tuple(cs), 0)

    @staticmethod
    def cvarAB(rm: int, rh: int, im: int, ih: int):
        cs = [C80_ZERO] * 15
        cs[0] = (rm, im)
        cs[3] = (rh, 0)
        cs[4] = (0, ih)
        return IQuad4(tuple(cs), 0)

    def rad1(self) -> int:
        return sum((c80_norm1(self.c[i]) for i in range(1, 5)))

    def rad2(self) -> int:
        return sum((c80_norm1(self.c[i]) for i in range(5, 15)))

    def absUb(self) -> int:
        return c80_norm1(self.c[0]) + self.rad1() + self.rad2() + self.e

    def encRe(self) -> Tuple[int, int]:
        r = sum((abs(self.c[i][0]) for i in range(1, 15))) + self.e
        return (self.c[0][0] - r, self.c[0][0] + r)

    def encIm(self) -> Tuple[int, int]:
        r = sum((abs(self.c[i][1]) for i in range(1, 15))) + self.e
        return (self.c[0][1] - r, self.c[0][1] + r)

    def nonZero(self) -> bool:
        pr = self.encRe()
        pi = self.encIm()
        return 0 < pr[0] or pr[1] < 0 or 0 < pi[0] or (pi[1] < 0)

    def toAff4(self, extraErr: int=0) -> IAff4:
        return IAff4(self.c[:5], self.rad2() + self.e + extraErr)

    def withErr(self, eNew: int) -> 'IQuad4':
        return IQuad4(self.c, eNew)


def q4_add(p: IQuad4, q: IQuad4) -> IQuad4:
    return IQuad4(tuple((c80_add(p.c[i], q.c[i]) for i in range(15))), p.e + q.e)


def q4_sub(p: IQuad4, q: IQuad4) -> IQuad4:
    return IQuad4(tuple((c80_sub(p.c[i], q.c[i]) for i in range(15))), p.e + q.e)


def q4_neg(p: IQuad4) -> IQuad4:
    return IQuad4(tuple((c80_neg(p.c[i]) for i in range(15))), p.e)


def q4_conj(p: IQuad4) -> IQuad4:
    return IQuad4(tuple((c80_conj(p.c[i]) for i in range(15))), p.e)


def q4_conjFlipB(p: IQuad4) -> IQuad4:
    b_odd = {4, 8, 11, 13}
    return IQuad4(tuple((c80_neg(c80_conj(p.c[i])) if i in b_odd else c80_conj(p.c[i]) for i in range(15))), p.e)


def q4_mulI(p: IQuad4) -> IQuad4:
    return IQuad4(tuple((c80_mulI(p.c[i]) for i in range(15))), p.e)


def q4_scaleInt(k: int, p: IQuad4) -> IQuad4:
    return IQuad4(tuple((c80_scale(k, p.c[i]) for i in range(15))), abs(k) * p.e)


def q4_half(p: IQuad4) -> IQuad4:
    return IQuad4(tuple((c80_halfFl(p.c[i]) for i in range(15))), ce(p.e, 2) + 15)


def q4_addC(p: IQuad4, c) -> IQuad4:
    return IQuad4((c80_add(p.c[0], c),) + p.c[1:], p.e)


def q4_subFromC(c, p: IQuad4) -> IQuad4:
    n = q4_neg(p)
    return IQuad4((c80_sub(c, p.c[0]),) + n.c[1:], n.e)


def q4_scaleC80(a, p: IQuad4) -> IQuad4:
    cs = tuple(((fl(_mRe(a, p.c[i]), SC), fl(_mIm(a, p.c[i]), SC)) for i in range(15)))
    return IQuad4(cs, ce(c80_norm1(a) * p.e, SC) + 30)
_Q4_PAIRS = [[(0, 0)], [(0, 1), (1, 0)], [(0, 2), (2, 0)], [(0, 3), (3, 0)], [(0, 4), (4, 0)], [(0, 5), (5, 0), (1, 1)], [(0, 6), (6, 0), (1, 2), (2, 1)], [(0, 7), (7, 0), (1, 3), (3, 1)], [(0, 8), (8, 0), (1, 4), (4, 1)], [(0, 9), (9, 0), (2, 2)], [(0, 10), (10, 0), (2, 3), (3, 2)], [(0, 11), (11, 0), (2, 4), (4, 2)], [(0, 12), (12, 0), (3, 3)], [(0, 13), (13, 0), (3, 4), (4, 3)], [(0, 14), (14, 0), (4, 4)]]


def q4_mul(p: IQuad4, q: IQuad4) -> IQuad4:
    pc, qc = (p.c, q.c)
    cs = []
    for pairs in _Q4_PAIRS:
        re = sum((_mRe(pc[i], qc[j]) for i, j in pairs))
        im = sum((_mIm(pc[i], qc[j]) for i, j in pairs))
        cs.append((fl(re, SC), fl(im, SC)))
    r1p = p.rad1()
    r2p = p.rad2()
    r1q = q.rad1()
    r2q = q.rad2()
    rap = c80_norm1(pc[0]) + r1p + r2p
    raq = c80_norm1(qc[0]) + r1q + r2q
    errNum = r1p * r2q + r2p * (r1q + r2q) + rap * q.e + raq * p.e + p.e * q.e
    return IQuad4(tuple(cs), ce(errNum, SC) + 30)


def q4_sq(p: IQuad4) -> IQuad4:
    return q4_mul(p, p)


def q4_cb(p: IQuad4) -> IQuad4:
    return q4_mul(q4_mul(p, p), p)


def evalR_Q4(z, x2, tau):
    W2, W3, a1, b1, c1, d1, r1 = z
    t2 = q4_sq(tau)
    x3 = q4_add(x2, t2)
    f0 = q4_addC(q4_mul(q4_sq(a1), q4_mul(q4_subFromC(C80_I, x2), q4_subFromC(C80_I, W2))), c80_ofInt(4))
    f1 = q4_addC(q4_mul(q4_sq(b1), q4_mul(q4_subFromC(C80_NEGI, x2), q4_subFromC(C80_NEGI, W2))), c80_ofInt(4))
    f2 = q4_addC(q4_mul(q4_sq(c1), q4_mul(q4_subFromC(C80_I, x3), q4_subFromC(C80_I, W3))), c80_ofInt(4))
    f3 = q4_addC(q4_mul(q4_sq(d1), q4_mul(q4_subFromC(C80_NEGI, x3), q4_subFromC(C80_NEGI, W3))), c80_ofInt(4))
    f4 = q4_sub(q4_sq(r1), q4_sub(W2, W3))
    A2, B2, A3, B3 = (q4_cb(a1), q4_cb(b1), q4_cb(c1), q4_cb(d1))
    R3, tau3 = (q4_cb(r1), q4_cb(tau))
    e3 = q4_mul(tau3, R3)
    A = q4_add(q4_sub(W2, W3), t2)
    iB = q4_mulI(q4_sub(q4_mul(x3, W2), q4_mul(x2, W3)))
    D0 = q4_half(q4_sub(A, iB))
    D1 = q4_half(q4_add(A, iB))
    N = q4_sub(q4_mul(D1, A2), q4_mul(D0, B2))
    f5 = q4_sub(q4_mul(D1, q4_sub(A2, A3)), q4_mul(D0, q4_sub(B2, B3)))
    X = q4_addC(q4_mul(e3, q4_mul(A2, B3)), c80_ofInt(-8))
    Y = q4_addC(q4_mul(e3, q4_addC(q4_add(A2, B3), c80_ofInt(-1))), c80_ofInt(-8))
    f6 = q4_sub(q4_mul(iB, X), q4_mul(N, Y))
    return [f0, f1, f2, f3, f4, f5, f6]


def evalC_Q4(s0, s1, useGa, isSat, z, x2, t):
    W2, lam, a1, b1, al, be, rho = z
    x3 = q4_add(x2, t)
    W3 = q4_sub(W2, q4_mul(lam, t))
    ix2, mix2 = (q4_subFromC(C80_I, x2), q4_subFromC(C80_NEGI, x2))
    iW2, miW2 = (q4_subFromC(C80_I, W2), q4_subFromC(C80_NEGI, W2))
    ix3, mix3 = (q4_subFromC(C80_I, x3), q4_subFromC(C80_NEGI, x3))
    iW3, miW3 = (q4_subFromC(C80_I, W3), q4_subFromC(C80_NEGI, W3))
    aSq, bSq = (q4_sq(a1), q4_sq(b1))
    f0 = q4_addC(q4_mul(aSq, q4_mul(ix2, iW2)), c80_ofInt(4))
    f1 = q4_addC(q4_mul(bSq, q4_mul(mix2, miW2)), c80_ofInt(4))
    tLam = q4_mul(t, lam)
    pA = q4_add(q4_scaleInt(2 * s0, q4_mul(a1, al)), q4_mul(t, q4_sq(al)))
    pB = q4_add(q4_scaleInt(2 * s1, q4_mul(b1, be)), q4_mul(t, q4_sq(be)))
    f2 = q4_add(q4_mul(aSq, q4_sub(q4_sub(q4_mul(lam, ix2), iW2), tLam)), q4_mul(pA, q4_mul(ix3, iW3)))
    f3 = q4_add(q4_mul(bSq, q4_sub(q4_sub(q4_mul(lam, mix2), miW2), tLam)), q4_mul(pB, q4_mul(mix3, miW3)))
    f4 = q4_sub(q4_sq(rho), lam)
    c1 = q4_add(q4_scaleInt(s0, a1), q4_mul(t, al))
    d1 = q4_add(q4_scaleInt(s1, b1), q4_mul(t, be))
    A2, B2, A3, B3 = (q4_cb(a1), q4_cb(b1), q4_cb(c1), q4_cb(d1))
    R3, t3 = (q4_cb(rho), q4_cb(t))
    e3 = q4_mul(t3, R3)
    lamP1 = q4_addC(lam, c80_ofInt(1))
    d10p = q4_mulI(q4_add(q4_mul(x2, lam), W2))
    d0p = q4_half(q4_sub(lamP1, d10p))
    d1p = q4_half(q4_add(lamP1, d10p))
    X = q4_addC(q4_mul(e3, q4_mul(A2, B3)), c80_ofInt(-8))
    Y = q4_addC(q4_mul(e3, q4_addC(q4_add(A2, B3), c80_ofInt(-1))), c80_ofInt(-8))
    tal, tbe = (q4_mul(t, al), q4_mul(t, be))
    ga3 = q4_add(q4_scaleInt(3, aSq), q4_add(q4_scaleInt(3, q4_mul(a1, tal)), q4_sq(tal)))
    gb3 = q4_add(q4_scaleInt(3, bSq), q4_add(q4_scaleInt(3, q4_mul(b1, tbe)), q4_sq(tbe)))
    ga = q4_neg(q4_mul(al, ga3))
    gb = q4_neg(q4_mul(be, gb3))
    f5 = q4_sub(q4_mul(d1p, ga), q4_mul(d0p, gb)) if useGa else q4_sub(q4_mul(d1p, q4_sub(A2, A3)), q4_mul(d0p, q4_sub(B2, B3)))
    if isSat:
        f6 = q4_sub(q4_mul(ga, q4_sub(X, q4_mul(B2, Y))), q4_mul(gb, q4_sub(X, q4_mul(A2, Y))))
    else:
        npr = q4_sub(q4_mul(d1p, A2), q4_mul(d0p, B2))
        f6 = q4_sub(q4_mul(d10p, X), q4_mul(npr, Y))
    return [f0, f1, f2, f3, f4, f5, f6]


def evalDiagF_Q4(ch: str, z, x2, s):
    if ch == 'R':
        return evalR_Q4(z, x2, s)
    if ch == 'Cpm':
        return evalC_Q4(1, -1, False, False, z, x2, s)
    if ch == 'Cmm':
        return evalC_Q4(-1, -1, False, False, z, x2, s)
    if ch == 'Cpp':
        return evalC_Q4(1, 1, True, False, z, x2, s)
    if ch == 'CppS':
        return evalC_Q4(1, 1, True, True, z, x2, s)
    raise ValueError(ch)


def evalJR_Aff4(z, x2, tau):
    W2, W3, a1, b1, c1, d1, r1 = z
    t2 = aff_sq(tau)
    tau3 = aff_mul(t2, tau)
    x3 = aff_add(x2, t2)
    ix2, mix2 = (aff_subFromC(C80_I, x2), aff_subFromC(C80_NEGI, x2))
    ix3, mix3 = (aff_subFromC(C80_I, x3), aff_subFromC(C80_NEGI, x3))
    aSq, bSq, cSq, dSq, rSq = (aff_sq(a1), aff_sq(b1), aff_sq(c1), aff_sq(d1), aff_sq(r1))
    A2, B2, A3, B3, R3 = (aff_mul(aSq, a1), aff_mul(bSq, b1), aff_mul(cSq, c1), aff_mul(dSq, d1), aff_mul(rSq, r1))
    e3 = aff_mul(tau3, R3)
    A = aff_add(aff_sub(W2, W3), t2)
    iB = aff_mulI(aff_sub(aff_mul(x3, W2), aff_mul(x2, W3)))
    D0, D1 = (aff_half(aff_sub(A, iB)), aff_half(aff_add(A, iB)))
    N = aff_sub(aff_mul(D1, A2), aff_mul(D0, B2))
    X = aff_addC(aff_mul(e3, aff_mul(A2, B3)), c80_ofInt(-8))
    Y = aff_addC(aff_mul(e3, aff_addC(aff_add(A2, B3), c80_ofInt(-1))), c80_ofInt(-8))
    dd0W2 = aff_half(aff_subFromC(c80_ofInt(1), aff_mulI(x3)))
    dd0W3 = aff_half(aff_addC(aff_mulI(x2), c80_ofInt(-1)))
    dd1W2 = aff_half(aff_addC(aff_mulI(x3), c80_ofInt(1)))
    dd1W3 = aff_half(aff_subFromC(c80_ofInt(-1), aff_mulI(x2)))
    dd10W2, dd10W3 = (aff_mulI(x3), aff_neg(aff_mulI(x2)))
    dNW2 = aff_sub(aff_mul(dd1W2, A2), aff_mul(dd0W2, B2))
    dNW3 = aff_sub(aff_mul(dd1W3, A2), aff_mul(dd0W3, B2))
    a3c, b3d = (aff_sub(A2, A3), aff_sub(B2, B3))
    J = [[None] * 7 for _ in range(7)]
    J[0][0] = aff_neg(aff_mul(aSq, ix2))
    J[0][2] = aff_scaleInt(2, aff_mul(a1, aff_mul(ix2, aff_subFromC(C80_I, W2))))
    J[1][0] = aff_neg(aff_mul(bSq, mix2))
    J[1][3] = aff_scaleInt(2, aff_mul(b1, aff_mul(mix2, aff_subFromC(C80_NEGI, W2))))
    J[2][1] = aff_neg(aff_mul(cSq, ix3))
    J[2][4] = aff_scaleInt(2, aff_mul(c1, aff_mul(ix3, aff_subFromC(C80_I, W3))))
    J[3][1] = aff_neg(aff_mul(dSq, mix3))
    J[3][5] = aff_scaleInt(2, aff_mul(d1, aff_mul(mix3, aff_subFromC(C80_NEGI, W3))))
    J[4][0] = IAff4.const(c80_ofInt(-1))
    J[4][1] = IAff4.const(c80_ofInt(1))
    J[4][6] = aff_scaleInt(2, r1)
    J[5][0] = aff_sub(aff_mul(dd1W2, a3c), aff_mul(dd0W2, b3d))
    J[5][1] = aff_sub(aff_mul(dd1W3, a3c), aff_mul(dd0W3, b3d))
    J[5][2] = aff_scaleInt(3, aff_mul(aSq, D1))
    J[5][3] = aff_scaleInt(-3, aff_mul(bSq, D0))
    J[5][4] = aff_scaleInt(-3, aff_mul(cSq, D1))
    J[5][5] = aff_scaleInt(3, aff_mul(dSq, D0))
    J[6][0] = aff_sub(aff_mul(dd10W2, X), aff_mul(dNW2, Y))
    J[6][1] = aff_sub(aff_mul(dd10W3, X), aff_mul(dNW3, Y))
    J[6][2] = aff_scaleInt(3, aff_mul(aSq, aff_sub(aff_sub(aff_mul(iB, aff_mul(e3, B3)), aff_mul(D1, Y)), aff_mul(N, e3))))
    J[6][3] = aff_scaleInt(3, aff_mul(bSq, aff_mul(D0, Y)))
    J[6][5] = aff_scaleInt(3, aff_mul(dSq, aff_sub(aff_mul(iB, aff_mul(e3, A2)), aff_mul(N, e3))))
    J[6][6] = aff_scaleInt(3, aff_mul(aff_mul(tau3, rSq), aff_sub(aff_mul(iB, aff_mul(A2, B3)), aff_mul(N, aff_addC(aff_add(A2, B3), c80_ofInt(-1))))))
    return J


def evalJC_Aff4(s0, s1, useGa, isSat, z, x2, t):
    W2, lam, a1, b1, al, be, rho = z
    x3 = aff_add(x2, t)
    W3 = aff_sub(W2, aff_mul(lam, t))
    ix2, mix2 = (aff_subFromC(C80_I, x2), aff_subFromC(C80_NEGI, x2))
    iW2, miW2 = (aff_subFromC(C80_I, W2), aff_subFromC(C80_NEGI, W2))
    ix3, mix3 = (aff_subFromC(C80_I, x3), aff_subFromC(C80_NEGI, x3))
    iW3, miW3 = (aff_subFromC(C80_I, W3), aff_subFromC(C80_NEGI, W3))
    qI, qM = (aff_mul(ix3, iW3), aff_mul(mix3, miW3))
    aSq, bSq = (aff_sq(a1), aff_sq(b1))
    c1 = aff_add(aff_scaleInt(s0, a1), aff_mul(t, al))
    d1 = aff_add(aff_scaleInt(s1, b1), aff_mul(t, be))
    cSq, dSq, rSq = (aff_sq(c1), aff_sq(d1), aff_sq(rho))
    A2, B2, A3, B3 = (aff_mul(aSq, a1), aff_mul(bSq, b1), aff_mul(cSq, c1), aff_mul(dSq, d1))
    t3 = aff_cb(t)
    R3 = aff_mul(rSq, rho)
    e3 = aff_mul(t3, R3)
    tLam = aff_mul(t, lam)
    pA = aff_add(aff_scaleInt(2 * s0, aff_mul(a1, al)), aff_mul(t, aff_sq(al)))
    pB = aff_add(aff_scaleInt(2 * s1, aff_mul(b1, be)), aff_mul(t, aff_sq(be)))
    lamP1 = aff_addC(lam, c80_ofInt(1))
    d10p = aff_mulI(aff_add(aff_mul(x2, lam), W2))
    d0p, d1p = (aff_half(aff_sub(lamP1, d10p)), aff_half(aff_add(lamP1, d10p)))
    dd0W2 = IAff4.const(c80_halfFl(C80_NEGI))
    dd1W2 = IAff4.const(c80_halfFl(C80_I))
    dd0Lam = aff_half(aff_subFromC(c80_ofInt(1), aff_mulI(x2)))
    dd1Lam = aff_half(aff_addC(aff_mulI(x2), c80_ofInt(1)))
    dd10W2, dd10Lam = (IAff4.const(C80_I), aff_mulI(x2))
    X = aff_addC(aff_mul(e3, aff_mul(A2, B3)), c80_ofInt(-8))
    Y = aff_addC(aff_mul(e3, aff_addC(aff_add(A2, B3), c80_ofInt(-1))), c80_ofInt(-8))
    J = [[None] * 7 for _ in range(7)]
    J[0][0] = aff_neg(aff_mul(aSq, ix2))
    J[0][2] = aff_scaleInt(2, aff_mul(a1, aff_mul(ix2, iW2)))
    J[1][0] = aff_neg(aff_mul(bSq, mix2))
    J[1][3] = aff_scaleInt(2, aff_mul(b1, aff_mul(mix2, miW2)))
    J[2][0] = aff_sub(aSq, aff_mul(pA, ix3))
    J[2][1] = aff_mul(aff_add(aSq, aff_mul(pA, t)), ix3)
    J[2][2] = aff_add(aff_scaleInt(2, aff_mul(a1, aff_sub(aff_sub(aff_mul(lam, ix2), iW2), tLam))), aff_scaleInt(2 * s0, aff_mul(al, qI)))
    J[2][4] = aff_scaleInt(2, aff_mul(c1, qI))
    J[3][0] = aff_sub(bSq, aff_mul(pB, mix3))
    J[3][1] = aff_mul(aff_add(bSq, aff_mul(pB, t)), mix3)
    J[3][3] = aff_add(aff_scaleInt(2, aff_mul(b1, aff_sub(aff_sub(aff_mul(lam, mix2), miW2), tLam))), aff_scaleInt(2 * s1, aff_mul(be, qM)))
    J[3][5] = aff_scaleInt(2, aff_mul(d1, qM))
    J[4][1] = IAff4.const(c80_ofInt(-1))
    J[4][6] = aff_scaleInt(2, rho)
    tal, tbe = (aff_mul(t, al), aff_mul(t, be))
    ga = aff_neg(aff_mul(al, aff_add(aff_scaleInt(3, aSq), aff_add(aff_scaleInt(3, aff_mul(a1, tal)), aff_sq(tal)))))
    gb = aff_neg(aff_mul(be, aff_add(aff_scaleInt(3, bSq), aff_add(aff_scaleInt(3, aff_mul(b1, tbe)), aff_sq(tbe)))))
    dgaA = aff_scaleInt(-3, aff_mul(al, aff_add(aff_scaleInt(2, a1), tal)))
    dgaAl = aff_scaleInt(-3, cSq)
    dgbB = aff_scaleInt(-3, aff_mul(be, aff_add(aff_scaleInt(2, b1), tbe)))
    dgbBe = aff_scaleInt(-3, dSq)
    if useGa:
        J[5][0] = aff_sub(aff_mul(dd1W2, ga), aff_mul(dd0W2, gb))
        J[5][1] = aff_sub(aff_mul(dd1Lam, ga), aff_mul(dd0Lam, gb))
        J[5][2] = aff_mul(d1p, dgaA)
        J[5][3] = aff_neg(aff_mul(d0p, dgbB))
        J[5][4] = aff_mul(d1p, dgaAl)
        J[5][5] = aff_neg(aff_mul(d0p, dgbBe))
    else:
        a3c, b3d = (aff_sub(A2, A3), aff_sub(B2, B3))
        J[5][0] = aff_sub(aff_mul(dd1W2, a3c), aff_mul(dd0W2, b3d))
        J[5][1] = aff_sub(aff_mul(dd1Lam, a3c), aff_mul(dd0Lam, b3d))
        J[5][2] = aff_scaleInt(3, aff_mul(d1p, aff_sub(aSq, aff_scaleInt(s0, cSq))))
        J[5][3] = aff_scaleInt(-3, aff_mul(d0p, aff_sub(bSq, aff_scaleInt(s1, dSq))))
        J[5][4] = aff_scaleInt(-3, aff_mul(d1p, aff_mul(t, cSq)))
        J[5][5] = aff_scaleInt(3, aff_mul(d0p, aff_mul(t, dSq)))
    if isSat:
        Pa, Pb = (aff_sub(X, aff_mul(B2, Y)), aff_sub(X, aff_mul(A2, Y)))
        dXa, dYa = (aff_scaleInt(3, aff_mul(aSq, aff_mul(e3, B3))), aff_scaleInt(3, aff_mul(aSq, e3)))
        dXb, dYb = (aff_scaleInt(3, aff_mul(dSq, aff_mul(e3, A2))), aff_scaleInt(3, aff_mul(dSq, e3)))
        dXbe, dYbe = (aff_mul(t, dXb), aff_mul(t, dYb))
        t3r2 = aff_scaleInt(3, aff_mul(t3, rSq))
        dXrho, dYrho = (aff_mul(t3r2, aff_mul(A2, B3)), aff_mul(t3r2, aff_addC(aff_add(A2, B3), c80_ofInt(-1))))
        J[6][2] = aff_sub(aff_add(aff_mul(dgaA, Pa), aff_mul(ga, aff_sub(dXa, aff_mul(B2, dYa)))), aff_mul(gb, aff_sub(aff_sub(dXa, aff_scaleInt(3, aff_mul(aSq, Y))), aff_mul(A2, dYa))))
        J[6][3] = aff_sub(aff_sub(aff_mul(ga, aff_sub(aff_sub(dXb, aff_scaleInt(3, aff_mul(bSq, Y))), aff_mul(B2, dYb))), aff_mul(dgbB, Pb)), aff_mul(gb, aff_sub(dXb, aff_mul(A2, dYb))))
        J[6][4] = aff_mul(dgaAl, Pa)
        J[6][5] = aff_sub(aff_sub(aff_mul(ga, aff_sub(dXbe, aff_mul(B2, dYbe))), aff_mul(dgbBe, Pb)), aff_mul(gb, aff_sub(dXbe, aff_mul(A2, dYbe))))
        J[6][6] = aff_sub(aff_mul(ga, aff_sub(dXrho, aff_mul(B2, dYrho))), aff_mul(gb, aff_sub(dXrho, aff_mul(A2, dYrho))))
    else:
        npr = aff_sub(aff_mul(d1p, A2), aff_mul(d0p, B2))
        dnW2 = aff_sub(aff_mul(dd1W2, A2), aff_mul(dd0W2, B2))
        dnLam = aff_sub(aff_mul(dd1Lam, A2), aff_mul(dd0Lam, B2))
        dTerm = aff_sub(aff_mul(d10p, aff_mul(e3, A2)), aff_mul(npr, e3))
        J[6][0] = aff_sub(aff_mul(dd10W2, X), aff_mul(dnW2, Y))
        J[6][1] = aff_sub(aff_mul(dd10Lam, X), aff_mul(dnLam, Y))
        J[6][2] = aff_scaleInt(3, aff_mul(aSq, aff_sub(aff_sub(aff_mul(d10p, aff_mul(e3, B3)), aff_mul(d1p, Y)), aff_mul(npr, e3))))
        J[6][3] = aff_add(aff_scaleInt(3, aff_mul(bSq, aff_mul(d0p, Y))), aff_scaleInt(3 * s1, aff_mul(dSq, dTerm)))
        J[6][5] = aff_scaleInt(3, aff_mul(aff_mul(t, dSq), dTerm))
        J[6][6] = aff_scaleInt(3, aff_mul(aff_mul(t3, rSq), aff_sub(aff_mul(d10p, aff_mul(A2, B3)), aff_mul(npr, aff_addC(aff_add(A2, B3), c80_ofInt(-1))))))
    return J


def evalDiagJ_Aff4(ch: str, z, x2, s):
    if ch == 'R':
        return evalJR_Aff4(z, x2, s)
    if ch == 'Cpm':
        return evalJC_Aff4(1, -1, False, False, z, x2, s)
    if ch == 'Cmm':
        return evalJC_Aff4(-1, -1, False, False, z, x2, s)
    if ch == 'Cpp':
        return evalJC_Aff4(1, 1, True, False, z, x2, s)
    if ch == 'CppS':
        return evalJC_Aff4(1, 1, True, True, z, x2, s)
    raise ValueError(ch)


def offPosRealQ4(num: IQuad4, den: IQuad4) -> bool:
    P_ = q4_mul(num, q4_conj(den))
    pr, pi = (P_.encRe(), P_.encIm())
    return pr[1] < 0 or 0 < pi[0] or pi[1] < 0


def checkKillII_Q4(W2, W3, x2, x3, A2, B2, A3, B3) -> bool:
    rW = q4_mul(q4_sub(W3, x3), q4_conj(q4_sub(W2, x2))).encRe()
    rB = q4_mul(q4_sub(B3, A3), q4_conj(q4_sub(B2, A2))).encRe()
    return 0 < rW[0] and 0 < rB[0]


def checkObsKillDiag_Q4(ch: str, u, x2, s) -> bool:
    if ch == 'R':
        W2, W3, a1, b1, c1, d1, r1 = u
        A2, B2, A3, B3, R3 = (q4_cb(a1), q4_cb(b1), q4_cb(c1), q4_cb(d1), q4_cb(r1))
        t2 = q4_sq(s)
        x3 = q4_add(x2, t2)
        e3 = q4_mul(q4_mul(t2, s), R3)
        W3mx3, x2mW2, B3mA3, B2mA2 = (q4_sub(W3, x3), q4_sub(x2, W2), q4_sub(B3, A3), q4_sub(B2, A2))
        if offPosRealQ4(q4_mul(W3mx3, B3mA3), q4_mul(x2mW2, B2mA2)):
            return True
        if checkKillII_Q4(W2, W3, x2, x3, A2, B2, A3, B3):
            return True
        A = q4_add(q4_sub(W2, W3), t2)
        iB = q4_mulI(q4_sub(q4_mul(x3, W2), q4_mul(x2, W3)))
        D0, D1 = (q4_half(q4_sub(A, iB)), q4_half(q4_add(A, iB)))
        N = q4_sub(q4_mul(D1, A2), q4_mul(D0, B2))
        o12 = q4_sub(q4_scaleInt(8, iB), q4_mul(e3, N))
        return offPosRealQ4(q4_mul(R3, q4_mul(W3mx3, q4_addC(B3, c80_ofInt(-1)))), q4_mul(D1, q4_subFromC(c80_ofInt(8), q4_mul(A2, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(W3mx3, q4_addC(A3, c80_ofInt(-1)))), q4_mul(D0, q4_subFromC(c80_ofInt(8), q4_mul(B2, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(q4_sub(W2, x2), q4_subFromC(c80_ofInt(1), B2))), q4_mul(D1, q4_subFromC(c80_ofInt(8), q4_mul(A3, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(q4_sub(W2, x2), q4_subFromC(c80_ofInt(1), A2))), q4_mul(D0, q4_subFromC(c80_ofInt(8), q4_mul(B3, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(W3mx3, B3mA3)), o12) or offPosRealQ4(q4_mul(R3, q4_mul(x2mW2, B2mA2)), o12)
    s0, s1, isSat = {'Cpm': (1, -1, False), 'Cmm': (-1, -1, False), 'Cpp': (1, 1, True), 'CppS': (1, 1, True)}[ch]
    W2, lam, a1, b1, al, be, rho = u
    x3 = q4_add(x2, s)
    W3 = q4_sub(W2, q4_mul(lam, s))
    c1 = q4_add(q4_scaleInt(s0, a1), q4_mul(s, al))
    d1 = q4_add(q4_scaleInt(s1, b1), q4_mul(s, be))
    A2, B2, A3, B3 = (q4_cb(a1), q4_cb(b1), q4_cb(c1), q4_cb(d1))
    R3 = q4_cb(rho)
    e3 = q4_mul(q4_cb(s), R3)
    W3mx3, x2mW2, B3mA3, B2mA2 = (q4_sub(W3, x3), q4_sub(x2, W2), q4_sub(B3, A3), q4_sub(B2, A2))
    if offPosRealQ4(q4_mul(W3mx3, B3mA3), q4_mul(x2mW2, B2mA2)):
        return True
    if checkKillII_Q4(W2, W3, x2, x3, A2, B2, A3, B3):
        return True
    lamP1 = q4_addC(lam, c80_ofInt(1))
    d10p = q4_mulI(q4_add(q4_mul(x2, lam), W2))
    d0p, d1p = (q4_half(q4_sub(lamP1, d10p)), q4_half(q4_add(lamP1, d10p)))
    npr = q4_sub(q4_mul(d1p, A2), q4_mul(d0p, B2))
    o12 = q4_sub(q4_scaleInt(8, d10p), q4_mul(e3, npr))
    if offPosRealQ4(q4_mul(R3, q4_mul(W3mx3, q4_addC(B3, c80_ofInt(-1)))), q4_mul(d1p, q4_subFromC(c80_ofInt(8), q4_mul(A2, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(W3mx3, q4_addC(A3, c80_ofInt(-1)))), q4_mul(d0p, q4_subFromC(c80_ofInt(8), q4_mul(B2, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(q4_sub(W2, x2), q4_subFromC(c80_ofInt(1), B2))), q4_mul(d1p, q4_subFromC(c80_ofInt(8), q4_mul(A3, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(q4_sub(W2, x2), q4_subFromC(c80_ofInt(1), A2))), q4_mul(d0p, q4_subFromC(c80_ofInt(8), q4_mul(B3, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(W3mx3, B3mA3)), o12) or offPosRealQ4(q4_mul(R3, q4_mul(x2mW2, B2mA2)), o12):
        return True
    if isSat:
        tal, tbe = (q4_mul(s, al), q4_mul(s, be))
        ga = q4_neg(q4_mul(al, q4_add(q4_scaleInt(3, q4_sq(a1)), q4_add(q4_scaleInt(3, q4_mul(a1, tal)), q4_sq(tal)))))
        gb = q4_neg(q4_mul(be, q4_add(q4_scaleInt(3, q4_sq(b1)), q4_add(q4_scaleInt(3, q4_mul(b1, tbe)), q4_sq(tbe)))))
        x3Comb = q4_add(q4_mul(q4_addC(x3, C80_I), gb), q4_mul(q4_addC(x3, C80_NEGI), ga))
        x2Comb = q4_add(q4_mul(q4_addC(x2, C80_I), gb), q4_mul(q4_addC(x2, C80_NEGI), ga))
        return offPosRealQ4(q4_neg(q4_mul(R3, q4_mul(x3Comb, q4_addC(B3, c80_ofInt(-1))))), q4_mul(gb, q4_subFromC(c80_ofInt(8), q4_mul(A2, e3)))) or offPosRealQ4(q4_neg(q4_mul(R3, q4_mul(x3Comb, q4_addC(A3, c80_ofInt(-1))))), q4_mul(ga, q4_subFromC(c80_ofInt(8), q4_mul(B2, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(x2Comb, q4_addC(B2, c80_ofInt(-1)))), q4_mul(gb, q4_subFromC(c80_ofInt(8), q4_mul(A3, e3)))) or offPosRealQ4(q4_mul(R3, q4_mul(x2Comb, q4_addC(A2, c80_ofInt(-1)))), q4_mul(ga, q4_subFromC(c80_ofInt(8), q4_mul(B3, e3))))
    return False


def keepIdx(d: int, i: int) -> int:
    return i if i < d else i + 1


def insertAt7(dc: int, q, v6):
    res = list(v6)
    res.insert(dc, q)
    return res


def dropAt7(dr: int, v7):
    return [v7[i] for i in range(7) if i != dr]


@dataclass
class FoldBox:
    ch: str
    dr: int
    dc: int
    xMid: int
    xHw: int
    sMid: int
    sHw: int
    qReMid: int
    qReHw: int
    qImMid: int
    qImHw: int
    zPred: List[IQuad4]
    Y6: List[List[Tuple[int, int]]]
    rc: int
    rt: int
    sc: List[int]
    killKind: int
    needNZ: bool


def check_fold_box_exact(B: FoldBox) -> Tuple[bool, str, dict]:
    if not (0 <= B.dr < 7 and 0 <= B.dc < 7 and (B.xHw >= 0) and (B.sHw >= 0) and (B.qReHw >= 0) and (B.qImHw >= 0)):
        return (False, 'pos_geom', {})
    if any((p.e < 0 for p in B.zPred)) or B.rc <= 0 or B.rt <= 0 or any((s <= 0 for s in B.sc)) or (not B.rc * 10 < B.rt * 7):
        return (False, 'pos_rad', {})
    x2q = IQuad4.varU(B.xMid, B.xHw)
    sq = IQuad4.varV(B.sMid, B.sHw)
    zPred7 = insertAt7(B.dc, IQuad4.cvarAB(B.qReMid, B.qReHw, B.qImMid, B.qImHw), B.zPred)
    Fq = evalDiagF_Q4(B.ch, zPred7, x2q, sq)
    F6 = dropAt7(B.dr, Fq)
    alphas = []
    for i in range(6):
        rowY = B.Y6[i]
        t = [q4_scaleC80(rowY[m], F6[m]) for m in range(6)]
        acc = q4_add(q4_add(q4_add(t[0], t[1]), q4_add(t[2], t[3])), q4_add(t[4], t[5]))
        alphas.append(ce(acc.absUb() * SC, B.sc[i]))
    alpha = max(alphas)
    x2a = IAff4.varU(B.xMid, B.xHw)
    sa = IAff4.varV(B.sMid, B.sHw)
    zTube7 = insertAt7(B.dc, IAff4.cvarAB(B.qReMid, B.qReHw, B.qImMid, B.qImHw), [B.zPred[i].toAff4(ce(B.rt * B.sc[i], SC)) for i in range(6)])
    Ja = evalDiagJ_Aff4(B.ch, zTube7, x2a, sa)
    rhos = []
    for i in range(6):
        rowY = B.Y6[i]
        s_acc = 0
        for j in range(6):
            colC = keepIdx(B.dc, j)
            terms = []
            for m in range(6):
                jmk = Ja[keepIdx(B.dr, m)][colC]
                terms.append(IAff4.zero() if jmk is None else aff_scaleC80(rowY[m], jmk))
            yj = aff_add(aff_add(aff_add(terms[0], terms[1]), aff_add(terms[2], terms[3])), aff_add(terms[4], terms[5]))
            eij = aff_subFromC(c80_ofInt(1), yj) if i == j else yj
            s_acc += eij.absUb() * B.sc[j]
        rhos.append(ce(s_acc, B.sc[i]))
    rho = max(rhos)
    info = dict(alpha=alpha / SC, rho=rho / SC, rc=B.rc / SC, rt=B.rt / SC)
    if B.ch == 'CppS':
        okSat = aff_addC(zTube7[1], c80_ofInt(1)).nonZero() or aff_add(aff_mul(x2a, zTube7[1]), zTube7[0]).nonZero()
        if not okSat:
            return (False, 'okSat', info)
    if not rho * 10 < 6 * SC:
        return (False, 'rho', info)
    if not (alpha + ce(rho * B.rt, SC)) * 10 < 8 * B.rt:
        return (False, 'kraw_rt', info)
    if not (alpha + ce(rho * B.rc, SC)) * 20 < 19 * B.rc:
        return (False, 'kraw_rc', info)
    zCert7 = insertAt7(B.dc, IQuad4.cvarAB(B.qReMid, B.qReHw, B.qImMid, B.qImHw), [B.zPred[i].withErr(B.zPred[i].e + ce(B.rc * B.sc[i], SC)) for i in range(6)])
    if B.needNZ:
        Fc = evalDiagF_Q4(B.ch, zCert7, x2q, sq)
        if not Fc[B.dr].nonZero():
            return (False, 'needNZ', info)
    if B.killKind == 0:
        if not checkObsKillDiag_Q4(B.ch, zCert7, x2q, sq):
            return (False, 'obsKill', info)
    elif B.killKind == 1:
        if not (B.ch == 'R' and B.qImMid == 0 and (B.dc in (0, 1))):
            return (False, 'o2_hdr', info)
        perm = [0, 1, 3, 2, 5, 4, 6]
        sz = [q4_conjFlipB(zPred7[perm[k]]) for k in range(7)]
        for i in range(6):
            k = keepIdx(B.dc, i)
            diff = q4_sub(sz[k], zPred7[k]).absUb()
            kSrc = perm[k]
            scSrc = 0 if kSrc == B.dc else B.sc[kSrc if kSrc < B.dc else kSrc - 1]
            if not diff * SC + B.rc * scSrc < B.rt * B.sc[i]:
                return (False, 'o2_sigma', info)
        vs = []
        for i in range(6):
            rowY = B.Y6[i]
            terms = []
            for m in range(6):
                jmk = Ja[keepIdx(B.dr, m)][B.dc]
                terms.append(IAff4.zero() if jmk is None else aff_scaleC80(rowY[m], jmk))
            vs.append(aff_neg(aff_add(aff_add(aff_add(terms[0], terms[1]), aff_add(terms[2], terms[3])), aff_add(terms[4], terms[5]))))
        mDc = max((ce(vs[i].absUb() * SC, B.sc[i]) for i in range(6)))
        rDc = max((ce((vs[i].rad1() + vs[i].e) * SC, B.sc[i]) for i in range(6)))
        W2, W3, a1, b1, c1, d1 = zTube7[:6]
        x3 = aff_add(x2a, aff_sq(sa))
        W3mx3, x2mW2 = (aff_sub(W3, x3), aff_sub(x2a, W2))
        A2, B2, A3, B3 = (aff_cb(a1), aff_cb(b1), aff_cb(c1), aff_cb(d1))
        B2mA2, B3mA3 = (aff_sub(B2, A2), aff_sub(B3, A3))
        numC = aff_conj(aff_mul(W3mx3, B3mA3))
        denC = aff_conj(aff_mul(x2mW2, B2mA2))
        gVec = [aff_mul(numC, B2mA2), aff_mul(B3mA3, denC), aff_scaleInt(3, aff_mul(numC, aff_mul(aff_sq(a1), x2mW2))), aff_scaleInt(-3, aff_mul(numC, aff_mul(aff_sq(b1), x2mW2))), aff_scaleInt(-3, aff_mul(aff_mul(aff_sq(c1), W3mx3), denC)), aff_scaleInt(3, aff_mul(aff_mul(aff_sq(d1), W3mx3), denC)), IAff4.zero()]
        gKeep = [gVec[keepIdx(B.dc, i)] for i in range(6)]
        t6 = [aff_scaleC80(vs[i].c[0], gKeep[i]) for i in range(6)]
        cLead = aff_add(gVec[B.dc], aff_add(aff_add(aff_add(t6[0], t6[1]), aff_add(t6[2], t6[3])), aff_add(t6[4], t6[5])))
        lbLead = cLead.absLb()
        denom = SC - rho
        if denom <= 0:
            return (False, 'o2_denom', info)
        remFactor = rDc + ce(rho * mDc, denom)
        gScSum = sum((gKeep[i].absUb() * B.sc[i] for i in range(6)))
        remUb = ce(gScSum * remFactor, SC * SC)
        info['o2_margin'] = (lbLead - remUb) / SC
        if not remUb < lbLead:
            return (False, 'o2_remUb', info)
    elif B.killKind == 2:
        if not B.needNZ:
            return (False, 'kk2_needNZ', info)
    else:
        return (False, 'kk_bad', info)
    return (True, 'ok', info)

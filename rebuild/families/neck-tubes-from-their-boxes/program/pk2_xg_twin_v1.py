#!/usr/bin/env python3
"""pk2_xg_twin_v1.py (): EXACT Python twin of PK2.XTGV1 / PK2.XGCheckV1 / PK2.XGMixV1 over lean6eng8a's
MixTM5 inner ops (py/pk2_mixtm5_twin_v1.py = copy of mixk/py/mixtm4_twin_v1.py + MixTMKillOpsV1 mirrors), op for op:
gzip / gadd / gneg / gsub / gstep / gpcoef / gplen / gdrop / gmul / gcst / gcstD / gkmul, magN = mag1 re + mag1 im, row test
(rowTestG with ANg / BNg), exclusion (exclTestG: rePos (c2 - ccstD T 0 S)), data (decMixGo, csan, ccast).
Evaluators (tvalues / tslopes / yfT / mT / resOuts / slopeOuts) are the generic ones of py/pk2_exact_v1.py."""
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import pk2_mixtm5_twin_v1 as M  # noqa: E402
import pk2_exact_v1 as E  # noqa: E402

sys.set_int_max_str_digits(0)


class XG:
    __slots__ = ('cs', 'er')

    def __init__(self, cs, er):
        self.cs = cs
        self.er = er


class MixI:
    """the inner op set imix K hK (computational part)"""

    def __init__(self, K):
        self.K = K
        self.S = K.S

    def zero(self):
        return M.czero

    def cst(self, kr, ki):
        return M.ccst(self.K, kr, ki)

    def add(self, a, b):
        return M.cadd(self.K, a, b)

    def sub(self, a, b):
        return M.csub(self.K, a, b)

    def mul(self, a, b):
        return M.cmulC(self.K, a, b)

    def neg(self, a):
        return M.cneg(a)

    def kmul(self, a, kr, ki):
        return M.ckmul(self.K, a, kr, ki)

    def cstD(self, kr, ki, e):
        return M.ccstD(self.K, kr, ki, e)

    def magN(self, z):
        return M.mag1(self.K, z[0]) + M.mag1(self.K, z[1])

    def rePos(self, z):
        return M.rePos(self.K, z)


def gceil(S, z):
    return (z + (2 ** S - 1)) >> S


def gsmag(I, X):
    return sum(I.magN(c) for c in X.cs)


def gzip(f, xs, ys):
    n = min(len(xs), len(ys))
    return [f(xs[i], ys[i]) for i in range(n)] + list(xs[n:]) + list(ys[n:])


def gadd(I, a, b):
    return XG(gzip(I.add, a.cs, b.cs), a.er + b.er)


def gneg(I, a):
    return XG([I.neg(c) for c in a.cs], a.er)


def gsub(I, a, b):
    return gadd(I, a, gneg(I, b))


def gpcoef(I, a, b, m):
    acc = I.zero()
    for j in range(m + 1):
        mj = m - j if m >= j else 0
        if j < len(a) and mj < len(b):
            acc = I.add(acc, I.mul(a[j] if j < len(a) else I.zero(), b[mj] if mj < len(b) else I.zero()))
    return acc


def gplen(DX, la, lb):
    if la == 0 or lb == 0:
        return 0
    return min(la + lb - 1, DX + 1)


def gdrop(I, DX, a, b):
    ma = [I.magN(c) for c in a]
    mb = [I.magN(c) for c in b]
    acc = 0
    for j in range(len(a)):
        for k in range(len(b)):
            if DX < j + k:
                acc = acc + ma[j] * mb[k]
    return acc


def gmul(I, DX, a, b):
    sa = gsmag(I, a)
    sb = gsmag(I, b)
    cs = [gpcoef(I, a.cs, b.cs, m) for m in range(gplen(DX, len(a.cs), len(b.cs)))]
    return XG(cs, gceil(I.S, a.er * sb + b.er * sa + a.er * b.er + gdrop(I, DX, a.cs, b.cs)))


def gcst(I, kr, ki):
    return XG([I.cst(kr, ki)], 0)


def gcstD(I, kr, ki, e):
    return XG([I.cstD(kr, ki, e)], 0)


def gkmul(I, a, kr, ki):
    return XG([I.kmul(c, kr, ki) for c in a.cs], a.er * (abs(kr) + abs(ki)))


class XOpsG:
    """the computational part of PK2.xopsG I DX"""

    def __init__(self, I, DX):
        self.I = I
        self.DX = DX

    def zero(self):
        return XG([], 0)

    def cst(self, kr, ki):
        return gcst(self.I, kr, ki)

    def add(self, a, b):
        return gadd(self.I, a, b)

    def sub(self, a, b):
        return gsub(self.I, a, b)

    def mul(self, a, b):
        return gmul(self.I, self.DX, a, b)

    def neg(self, a):
        return gneg(self.I, a)

    def kmul(self, a, kr, ki):
        return gkmul(self.I, a, kr, ki)

    def cstD(self, kr, ki, e):
        return gcstD(self.I, kr, ki, e)


def gmagN(I, X):
    return gsmag(I, X) + X.er


def row_testG(IR, DXR, IM, DXM, nu, YR, F, YM, Sm, radN, diag=None):
    OR = XOpsG(IR, DXR)
    OM = XOpsG(IM, DXM)
    S = IR.S
    A = [gmagN(IR, E.yfT(OR, YR, F, nu, a if a < nu else a - nu)) for a in range(2 * nu)]
    Bm = {}
    for a in range(nu):
        for b in range(nu):
            Bm[(a, b)] = gmagN(IM, E.mT(OM, YM, Sm, nu, a, b))

    def B(a, b):
        return Bm[(a if a < nu else a - nu, b if b < nu else b - nu)]
    ok = all((radN[a] if a < len(radN) else 0) > 0 for a in range(2 * nu))
    worst = 0.0
    for a in range(2 * nu):
        lhs = A[a] * 2 ** S + sum(B(a, b) * (radN[b] if b < len(radN) else 0) for b in range(2 * nu))
        rhs = (radN[a] if a < len(radN) else 0) * 2 ** S
        if not lhs < rhs:
            ok = False
        if rhs > 0:
            worst = max(worst, lhs / rhs)
    if diag is not None:
        diag['A'] = A
        diag['B'] = Bm
        diag['worst'] = worst
    return ok


def gexclT(I, G):
    acc = 0
    for k in range(len(G.cs)):
        acc = acc + (0 if k == 2 else I.magN(G.cs[k]))
    return acc + G.er


def excl_testG(I, G, diag=None):
    if len(G.cs) < 3:
        return False
    T = gexclT(I, G)
    d = I.sub(G.cs[2], I.cstD(T, 0, I.S))
    res = I.rePos(d)
    if diag is not None:
        diag['T'] = T
        diag['c0'] = M.c0(I.K, d[0])
        diag['n1e'] = M.n1(I.K, d[0]) + d[0].e
    return res


def decMixGo(K, wd, ts, cur):
    acc = 0
    for t in ts:
        fld = cur % (2 ** wd)
        mag = fld // 2
        v = -mag if fld % 2 == 1 else mag
        acc = acc + v * 2 ** (K.L.w * M.pexp(K.L, t))
        cur = cur // (2 ** wd)
    return acc


def decMixC(K, wd, ts, p):
    return M.csan(K, (M.PM(decMixGo(K, wd, ts, p[0]), 0, 0), M.PM(decMixGo(K, wd, ts, p[1]), 0, 0)))


def gdataX(K, wd, ts, st):
    return XG([decMixC(K, wd, ts, p) for p in st], 0)


def gdataXM(K, KM, wd, ts, st):
    return XG([M.ccast(K, KM, decMixC(K, wd, ts, p)) for p in st], 0)


def gwiden(X, d):
    return XG(X.cs, X.er + d)


def enc_stream(wd, ts, coef):
    """coef: dict monomial -> int digit (at scale S); fields LSB first, |digit| < 2^(wd-1)"""
    cur = 0
    off = 0
    for t in ts:
        v = coef.get(t, 0)
        mag = abs(v)
        assert mag < 2 ** (wd - 1), ('field overflow', t, v, wd)
        cur = cur + (((mag << 1) | (1 if v < 0 else 0)) << off)
        off = off + wd
    return cur


def selftest():
    K6 = M.mk_kit(6, 64, 192)
    I = MixI(K6)
    ts = M.monos(6)
    a = gdataX(K6, 80, ts, [(enc_stream(80, ts, {(0, 0, 0): 3 << 64}), 0), (0, enc_stream(80, ts, {(1, 0, 0): 1 << 63}))])
    b = gmul(I, 10, a, a)
    print('selftest: len', len(b.cs), 'er', b.er, 'smag/2^64 %.6f' % (gsmag(I, b) / 2.0 ** 64))


if __name__ == '__main__':
    selftest()

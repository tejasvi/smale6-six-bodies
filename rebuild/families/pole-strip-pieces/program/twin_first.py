"""The outer layer of the exact arithmetic (polynomials with an error part)."""
import sys
sys.dont_write_bytecode = True
import twin_numbers as M
import row_exact as E
sys.set_int_max_str_digits(0)

class XG:
    __slots__ = ('cs', 'er')

    def __init__(self, cs, er):
        self.cs = cs
        self.er = er

class MixI:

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
    return z + (2 ** S - 1) >> S

def gsmag(I, X):
    return sum((I.magN(c) for c in X.cs))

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

def decMixGo(K, wd, ts, cur):
    acc = 0
    for t in ts:
        fld = cur & (1 << wd) - 1
        mag = fld >> 1
        v = -mag if fld & 1 else mag
        acc = acc + (v << K.L.w * M.pexp(K.L, t))
        cur = cur >> wd
    return acc

def decMixC(K, wd, ts, p):
    return M.csan(K, (M.PM(decMixGo(K, wd, ts, p[0]), 0, 0), M.PM(decMixGo(K, wd, ts, p[1]), 0, 0)))

def gdataX(K, wd, ts, st):
    return XG([decMixC(K, wd, ts, p) for p in st], 0)

def gwiden(X, d):
    return XG(X.cs, X.er + d)

def enc_stream(wd, ts, coef):
    cur = 0
    off = 0
    for t in ts:
        v = coef.get(t, 0)
        mag = abs(v)
        assert mag < 2 ** (wd - 1), ('field overflow', t, v, wd)
        cur = cur + ((mag << 1 | (1 if v < 0 else 0)) << off)
        off = off + wd
    return cur

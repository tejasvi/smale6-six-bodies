"""Float polynomials with radii."""
import numpy as np
import fixed_order as FX

class Alg:

    def __init__(s, D, DX):
        s.D, s.DX = (D, DX)
        s.mon = [(i, j, n - i - j) for n in range(D + 1) for i in range(n, -1, -1) for j in range(n - i, -1, -1)]
        ix = {m: k for k, m in enumerate(s.mon)}
        s.ix = ix
        n = len(s.mon)
        s.n = n
        I, J, K = ([], [], [])
        for a, p in enumerate(s.mon):
            for b, q in enumerate(s.mon):
                r = tuple((x + y for x, y in zip(p, q)))
                if r in ix:
                    I.append(a)
                    J.append(b)
                    K.append(ix[r])
        s.I, s.J, s.K = map(np.array, (I, J, K))
        s.nmul = s.ninv = 0
        s.log = []

    def of(s, o):
        if isinstance(o, M):
            return o
        c = np.zeros((1, s.n), complex)
        c[0, 0] = o
        return M(s, c, 0.0)

    def poly(s, d, r=0.0):
        c = np.zeros((1, s.n), complex)
        for t, v in d.items():
            c[0, s.ix[t]] = v
        return M(s, c, r)

    def xi(s, rho):
        c = np.zeros((2, s.n), complex)
        c[1, 0] = rho
        return M(s, c, 0.0)

def l1(c):
    return float(np.abs(c.real).sum() + np.abs(c.imag).sum())

class M:
    __slots__ = ('A', 'c', 'r')

    def __init__(s, A, c, r):
        s.A, s.c, s.r = (A, c, r)

    def __add__(s, o):
        o = s.A.of(o)
        a, b = (s.c, o.c)
        if a.shape[0] < b.shape[0]:
            a, b = (b, a)
        c = a.copy()
        c[:b.shape[0]] += b
        return M(s.A, c, s.r + o.r)
    __radd__ = __add__

    def __neg__(s):
        return M(s.A, -s.c, s.r)

    def __sub__(s, o):
        return s + -s.A.of(o)

    def __rsub__(s, o):
        return s.A.of(o) + -s

    def __mul__(s, o):
        A = s.A
        if not isinstance(o, M):
            return M(A, FX.times(s.c, o), s.r * (abs(complex(o).real) + abs(complex(o).imag)))
        A.nmul += 1
        a, b = (s.c, o.c)
        n = min(a.shape[0] + b.shape[0] - 1, A.DX + 1)
        c = np.zeros((n, A.n), complex)
        drop = 0.0
        aa, bb = (np.abs(a.real) + np.abs(a.imag), np.abs(b.real) + np.abs(b.imag))
        for i in range(a.shape[0]):
            for j in range(b.shape[0]):
                if i + j < n:
                    w = FX.times(a[i][A.I], b[j][A.J])
                    c[i + j] += np.bincount(A.K, w.real, A.n) + 1j * np.bincount(A.K, w.imag, A.n)
                    drop += aa[i].sum() * bb[j].sum() - float((aa[i][A.I] * bb[j][A.J]).sum())
                else:
                    drop += aa[i].sum() * bb[j].sum()
        return M(A, c, s.r * l1(b) + o.r * l1(a) + s.r * o.r + drop)
    __rmul__ = __mul__

    def __pow__(s, n):
        r = s
        for _ in range(n - 1):
            r = r * s
        return r

    def mag(s):
        return l1(s.c) + s.r

    def inv(s, name=''):
        A = s.A
        k = A.nmul
        w = M(A, s.c, 0.0)
        c = A.of(1.0 / s.c[0, 0])
        for _ in range(5):
            c = M(A, (c * (2.0 - w * c)).c, 0.0)
        d = 1.0 - s * c
        e = d.mag()
        A.nmul = k + 1
        A.ninv += 1
        assert e < 1, 'inverse %s: residual %.3g' % (name, e)
        r = c.mag() * e / (1 - e)
        A.log.append((name, abs(s.c[0, 0]), e, r / abs(c.c[0, 0])))
        return M(A, c.c, r)

    def __truediv__(s, o):
        return s * (o.inv() if isinstance(o, M) else 1.0 / o)

    def __rtruediv__(s, o):
        return s.A.of(o) * s.inv()

    def c0(s):
        return complex(s.c[0, 0])

    def rad(s):
        return l1(s.c) - l1(s.c[:1, :1]) + s.r

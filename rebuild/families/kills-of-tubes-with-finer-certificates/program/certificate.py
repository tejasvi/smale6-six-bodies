"""Certificates for a system of six polynomial equations F(p, x) = 0 in six complex unknowns x over a box of three real parameters p.

The box is p_t = pc_t + h_t q_t with q in [-1, 1]^3 (pc and h are integers over 2^64).  A certificate consists of
  X   six polynomials in q (degree cdeg): the centre of a tube around one branch of solutions,
  Y   a 6 x 6 matrix of polynomials in q (degree ydeg): an approximate inverse of the Jacobian matrix along the centre,
  r   six radii: over every point of the box there is exactly one solution within r_i of X_i(q).
All coefficients are rounded to integers over 2^64.  The numbers are found in double precision; Lean proves the inclusion
with exact integers afterwards, so nothing here has to be trusted.

The last digits of X and Y depend on the order in which the linear algebra library adds up: see README.md.
"""
import itertools
import math

import numpy as np

ONE = 2 ** 64


class Basis:
    """monomials in k variables up to total degree g, and the index lists of the truncated product"""
    store = {}

    def __new__(cls, k, g):
        if (k, g) not in cls.store:
            cls.store[(k, g)] = super().__new__(cls)
        return cls.store[(k, g)]

    def __init__(self, k, g):
        if hasattr(self, 'monos'):
            return
        self.k, self.g = k, g
        monos = []
        for d in range(g + 1):
            for a in sorted(itertools.product(range(d + 1), repeat=k), reverse=True):
                if sum(a) == d:
                    monos.append(a)
        self.nm = len(monos)
        self.idx = {a: i for i, a in enumerate(monos)}
        self.deg = np.array([sum(a) for a in monos], dtype=np.int64)
        I, J, T = [], [], []
        for i, a in enumerate(monos):
            for j, b in enumerate(monos):
                if sum(a) + sum(b) <= g:
                    I.append(i)
                    J.append(j)
                    T.append(self.idx[tuple(x + y for x, y in zip(a, b))])
        self.I = np.array(I, dtype=np.int64)
        self.J = np.array(J, dtype=np.int64)
        self.T = np.array(T, dtype=np.int64)
        self.unit = [self.idx[tuple(1 if s == t else 0 for s in range(k))] for t in range(k)] if g >= 1 else []
        self.monos = monos


class Model:
    """complex polynomial c over a basis B with a bound e for the part that is left out"""
    __slots__ = ('c', 'e', 'B')

    def __init__(self, B, c, e=0.0):
        self.B, self.c, self.e = B, c, e

    @staticmethod
    def const(B, v):
        c = np.zeros(B.nm, dtype=complex)
        c[0] = v
        return Model(B, c, 0.0)

    def norms(self):
        return np.bincount(self.B.deg, weights=np.abs(self.c), minlength=self.B.g + 1)

    def mag(self):
        return float(np.abs(self.c).sum() + self.e)

    def __add__(self, o):
        return Model(self.B, self.c + o.c, self.e + o.e)

    def __sub__(self, o):
        return Model(self.B, self.c - o.c, self.e + o.e)

    def __neg__(self):
        return Model(self.B, -self.c, self.e)

    def scale(self, s):
        return Model(self.B, self.c * s, self.e * abs(s))

    def mul(self, o, series=False):
        B = self.B
        p = self.c[B.I] * o.c[B.J]
        kept = np.bincount(B.T, weights=p.real, minlength=B.nm) + 1j * np.bincount(B.T, weights=p.imag, minlength=B.nm)
        if series:
            return Model(B, kept, 0.0)
        Na, Nb = self.norms(), o.norms()
        tail = np.concatenate([np.cumsum(Nb[::-1])[::-1], [0.0]])
        g = B.g
        hi = float(sum(Na[d1] * tail[g - d1 + 1] for d1 in range(g + 1)))
        ma, mb = float(Na.sum()), float(Nb.sum())
        return Model(B, kept, hi + ma * o.e + mb * self.e + self.e * o.e)

    def trunc(self, B2):
        """the same polynomial in a basis of another degree; what does not fit goes into the bound"""
        c2 = np.zeros(B2.nm, dtype=complex)
        drop = 0.0
        for i, a in enumerate(self.B.monos):
            j = B2.idx.get(a)
            if j is None:
                drop += abs(self.c[i])
            else:
                c2[j] = self.c[i]
        return Model(B2, c2, self.e + drop)


class Chart:
    """one chart of the equations as a straight-line program: k parameters, then n unknowns; instructions
    v input, c constant, a sum, s difference, m product, n negative, k multiple, p power"""

    def __init__(self, P):
        self.k, self.n = P['k'], P['n']
        self.ins = [('c', x[1] / 2.0 ** x[3], x[2] / 2.0 ** x[3]) if x[0] == 'd' else tuple(x) for x in P['ins']]
        self.out = list(P['out'])

    def rows(self, env, cst, mul):
        """the equations on models; also returns the registers and the powers for the slopes"""
        V = [None] * len(self.ins)
        PW = {}
        for r, t in enumerate(self.ins):
            op = t[0]
            if op == 'v':
                V[r] = env[t[1]]
            elif op == 'c':
                V[r] = cst(complex(t[1], t[2]))
            elif op == 'a':
                V[r] = V[t[1]] + V[t[2]]
            elif op == 's':
                V[r] = V[t[1]] - V[t[2]]
            elif op == 'm':
                V[r] = mul(V[t[1]], V[t[2]])
            elif op == 'n':
                V[r] = -V[t[1]]
            elif op == 'k':
                V[r] = V[t[1]].scale(complex(t[2], t[3]))
            else:
                A = V[t[1]]
                acc = A
                for _ in range(t[2] - 2):
                    acc = mul(acc, A)
                PW[r] = acc
                V[r] = mul(acc, A)
        return V, PW

    def values(self, env, cst, mul):
        V, _ = self.rows(env, cst, mul)
        return [V[o] for o in self.out]

    def slopes(self, env, cst, mul):
        """the Jacobian matrix on models, row by row"""
        k, n = self.k, self.n
        V, PW = self.rows(env, cst, mul)
        S = [None] * len(self.ins)
        for r, t in enumerate(self.ins):
            op = t[0]
            if op == 'v':
                j = t[1] - k
                S[r] = {j: cst(1.0)} if 0 <= j < n else {}
            elif op == 'c':
                S[r] = {}
            elif op in ('a', 's'):
                d = dict(S[t[1]])
                for j, v in S[t[2]].items():
                    if j in d:
                        d[j] = d[j] + v if op == 'a' else d[j] - v
                    else:
                        d[j] = v if op == 'a' else -v
                S[r] = d
            elif op == 'n':
                S[r] = {j: -v for j, v in S[t[1]].items()}
            elif op == 'k':
                kk = complex(t[2], t[3])
                S[r] = {j: v.scale(kk) for j, v in S[t[1]].items()}
            elif op == 'm':
                A, Bv, Sa, Sb = V[t[1]], V[t[2]], S[t[1]], S[t[2]]
                d = {}
                for j in set(Sa) | set(Sb):
                    acc = mul(A, Sb[j]) if j in Sb else None
                    if j in Sa:
                        u = mul(Sa[j], Bv)
                        acc = u if acc is None else acc + u
                    d[j] = acc
                S[r] = d
            else:
                mA = PW[r].scale(float(t[2]))
                S[r] = {j: mul(mA, v) for j, v in S[t[1]].items()}
        zero = cst(0.0)
        return [S[o].get(j, zero) for o in self.out for j in range(n)]

    def point(self, args):
        """equations and Jacobian matrix at one point"""
        k, n = self.k, self.n
        val = [0j] * len(self.ins)
        gr = [None] * len(self.ins)
        z = np.zeros(n, dtype=complex)
        for r, t in enumerate(self.ins):
            op = t[0]
            if op == 'v':
                val[r] = complex(args[t[1]])
                j = t[1] - k
                if 0 <= j < n:
                    g = np.zeros(n, dtype=complex)
                    g[j] = 1
                    gr[r] = g
                else:
                    gr[r] = z
            elif op == 'c':
                val[r] = complex(t[1], t[2])
                gr[r] = z
            elif op == 'a':
                val[r] = val[t[1]] + val[t[2]]
                gr[r] = gr[t[1]] + gr[t[2]]
            elif op == 's':
                val[r] = val[t[1]] - val[t[2]]
                gr[r] = gr[t[1]] - gr[t[2]]
            elif op == 'm':
                a, b = val[t[1]], val[t[2]]
                val[r] = a * b
                gr[r] = a * gr[t[2]] + b * gr[t[1]]
            elif op == 'n':
                val[r] = -val[t[1]]
                gr[r] = -gr[t[1]]
            elif op == 'k':
                kk = complex(t[2], t[3])
                val[r] = kk * val[t[1]]
                gr[r] = kk * gr[t[1]]
            else:
                a = val[t[1]]
                m = t[2]
                val[r] = a ** m
                gr[r] = (m * a ** (m - 1)) * gr[t[1]]
        return np.array([val[o] for o in self.out], dtype=complex), np.array([gr[o] for o in self.out], dtype=complex)

    def parameters(self, B, pc, h):
        out = []
        for t in range(self.k):
            c = np.zeros(B.nm, dtype=complex)
            c[0] = pc[t]
            if B.g >= 1:
                c[B.unit[t]] = h[t]
            out.append(Model(B, c, 0.0))
        return out

    def centre(self, x0, pc, h, cdeg):
        """the solution through x0 as a power series in q (simplified Newton steps with one inverse matrix)"""
        B = Basis(self.k, cdeg)
        P = self.parameters(B, pc, h)
        J0 = np.array(self.point((*pc, *x0))[1], dtype=complex)
        Y0 = np.linalg.inv(J0)
        X = [Model.const(B, v) for v in x0]
        cst = lambda v: Model.const(B, v)
        mul = lambda a, b: a.mul(b, series=True)
        for _ in range(cdeg + 3):
            Fv = self.values(P + X, cst, mul)
            for i in range(self.n):
                d = sum(Y0[i, j] * Fv[j].c for j in range(self.n))
                X[i] = Model(B, X[i].c - d, 0.0)
        return X

    def inverse(self, X, pc, h, ydeg):
        """the inverse of the Jacobian matrix along the centre as a power series in q"""
        B = Basis(self.k, ydeg)
        Xt = [Model(B, x.trunc(B).c, 0.0) for x in X]
        P = self.parameters(B, pc, h)
        cst = lambda v: Model.const(B, v)
        mul = lambda a, b: a.mul(b, series=True)
        Jv = self.slopes(P + Xt, cst, mul)
        n = self.n
        J = [[Jv[i * n + j] for j in range(n)] for i in range(n)]
        J0 = np.array([[J[i][j].c[0] for j in range(n)] for i in range(n)])
        Y0 = np.linalg.inv(J0)
        Y = [[Model.const(B, Y0[i, j]) for j in range(n)] for i in range(n)]
        for _ in range(5):
            JY = [[None] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    acc = Model.const(B, 0)
                    for l in range(n):
                        acc = acc + J[i][l].mul(Y[l][j], series=True)
                    JY[i][j] = acc
            Z = [[Model.const(B, 2.0 if i == j else 0.0) - JY[i][j] for j in range(n)] for i in range(n)]
            Yn = [[None] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    acc = Model.const(B, 0)
                    for l in range(n):
                        acc = acc + Y[i][l].mul(Z[l][j], series=True)
                    Yn[i][j] = acc
            Y = Yn
        return Y

    def radii(self, X, Y, pc, h, gR, gM):
        """radii with |Y F(X)|_i + sum_l |1 - Y J|_il r_l < r_i in double precision, or None"""
        n, k = self.n, self.k
        BR = Basis(k, gR)
        P = self.parameters(BR, pc, h)
        Xc = [x.trunc(BR) for x in X]
        Fv = self.values(P + Xc, lambda v: Model.const(BR, v), lambda a, b: a.mul(b))
        YR = [[y.trunc(BR) for y in row] for row in Y]
        A = np.zeros(n)
        for i in range(n):
            acc = Model.const(BR, 0)
            for j in range(n):
                acc = acc + YR[i][j].mul(Fv[j])
            A[i] = acc.mag()
        BM = Basis(k, gM)
        PM = self.parameters(BM, pc, h)
        XM0 = [x.trunc(BM) for x in X]
        YM = [[y.trunc(BM) for y in row] for row in Y]

        def bmat(r):
            XM = [Model(BM, XM0[j].c, XM0[j].e + r[j]) for j in range(n)]
            Jv = self.slopes(PM + XM, lambda v: Model.const(BM, v), lambda a, b: a.mul(b))
            Bm = np.zeros((n, n))
            for i in range(n):
                for l in range(n):
                    acc = Model.const(BM, 1.0 if i == l else 0.0)
                    for j in range(n):
                        acc = acc - YM[i][j].mul(Jv[j * n + l])
                    Bm[i, l] = acc.mag()
            return Bm

        r = np.maximum(3.0 * A, 1e-300)
        best = None
        for _ in range(6):
            Bm = bmat(r)
            img = A + Bm @ r
            ratio = float(np.max(img / r))
            if best is None or ratio < best[1]:
                best = (ratio < 1.0, ratio, r.copy())
            if ratio < 1.0:
                break
            if not np.all(np.isfinite(img)) or ratio > 1e6:
                break
            r = img * 1.25
        return best[2] if best[0] else None


def certificate(chart, pc, h, start, degrees):
    """the certificate over the box pc, h around the branch near start; degrees = (cdeg, ydeg, gR, gM); None if the test fails"""
    cd, yd, gR, gM = degrees
    pcf, hf = [v / ONE for v in pc], [v / ONE for v in h]
    X = np.array([complex(re / ONE, im / ONE) for re, im in start])
    for _ in range(30):
        F, J = chart.point(pcf + list(X))
        dX = np.linalg.solve(np.array(J, dtype=complex), -np.array(F, dtype=complex))
        X = X + dX
        if np.abs(dX).max() < 1e-15:
            break
    Xs = chart.centre(list(X), pcf, hf, cd)
    Ys = chart.inverse(Xs, pcf, hf, yd)
    rf = chart.radii(Xs, Ys, pcf, hf, gR, gM)
    if rf is None:
        return None
    ti = lambda v: int(round(v * ONE))
    pair = lambda p: ([ti(z.real) for z in p.c], [ti(z.imag) for z in p.c])
    return dict(r=[max(1, int(math.ceil(v * ONE * 1.02)) + 2 ** 20) for v in rf], X=[pair(x) for x in Xs], Y=[[pair(y) for y in row] for row in Ys])


def part(pc, h, X, path):
    """a part of a box: path = list of (axis, upper half?); returns its integer box (a little larger) and the values of the
    centre polynomials X (degree 5) of the whole box at the middle of the part"""
    cn, d = [0] * 3, [0] * 3
    for a, hi in path:
        cn[a] = cn[a] * 2 + (1 if hi else -1)
        d[a] += 1
    ps = [(p * 2 ** e + k * n + (2 ** e) // 2) // 2 ** e for p, k, n, e in zip(pc, h, cn, d)]
    hs = [k // 2 ** e + 2 for k, e in zip(h, d)]
    u = [n / 2. ** e for n, e in zip(cn, d)]
    v = np.array([u[0] ** a * u[1] ** b * u[2] ** c for a, b, c in ORDER[5]])
    x0 = [complex(sum(float(x) * y for x, y in zip(re, v)), sum(float(x) * y for x, y in zip(im, v))) / ONE for re, im in X]
    return ps, hs, [(int(round(z.real * ONE)), int(round(z.imag * ONE))) for z in x0]


# ---- packed numbers: the coefficients of a polynomial as one integer with 160 bits a coefficient
WEIGHTS = {3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100), 9: (114, 162)}
ORDER = {D: [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)] for D in WEIGHTS}
PLACE = {D: [160 * (t[0] + w[0] * t[1] + w[1] * t[2]) for t in ORDER[D]] for D, w in WEIGHTS.items()}


def packed(D, cs):
    """the Lean term of one packed polynomial: value, error 0, sum of the absolute values"""
    v = 0
    for a, s in zip(cs, PLACE[D], strict=True):
        v += a << s
    return '⟨%s, 0, %d⟩' % (v if v >= 0 else '(%d)' % v, sum(abs(a) for a in cs))


def unpacked(D, v):
    """the coefficients of a packed polynomial"""
    H, W, o, e = 1 << 159, (1 << 160) - 1, {}, 0
    for s in sorted(PLACE[D]):
        v >>= s - e
        e = s
        a = ((v + H) & W) - H
        o[s] = a
        v -= a
    if v:
        raise ValueError('not a packed polynomial of degree %d' % D)
    return [o[s] for s in PLACE[D]]


def pair_term(D, c):
    return '(%s, %s)' % (packed(D, c[0]), packed(D, c[1]))


def list_term(f, v):
    return '[' + ', '.join(f(x) for x in v) + ']'

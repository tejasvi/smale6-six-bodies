#!/usr/bin/env python3
# hotm_proto_v1.py (models ): FLOAT PROTOTYPE of an order-g complex-coefficient Taylor-model Krawczyk check in k real
# parameters with a POLYNOMIAL centre (degree c_deg) and a POLYNOMIAL complex preconditioner Y(q) (degree ydeg).
# Parameters normalized: p_t = pc_t + h_t q_t, q in [-1, 1]^k. A TM = (c, e): complex coefficients c over the monomials of total
# degree <= g, remainder e >= 0 bounding |error| (complex modulus). mag = sum |c| + e. Product: kept part exact (degree <= g),
# dropped part bounded by graded norms sum_{d1+d2>g} N_d1(a) N_d2(b) (option exact), error |Pa| eb + |Pb| ea + ea eb.
# Krawczyk on the polydisc X(q) = x_c(q) + D(r):  A_i = mag((Y F(x_c))_i) at order gR, B_il = mag((I - Y J(X))_il) at order gM;
# pass iff A_i + sum_l B_il r_l < r_i for all i. (Rounding is NOT tracked: width estimates only; the exact mirror comes later.)
import itertools
import math

import numpy as np
import sympy as sp


class Basis:
    def __init__(self, k, g):
        self.k, self.g = k, g
        monos = []
        for d in range(g + 1):
            for a in sorted(itertools.product(range(d + 1), repeat=k), reverse=True):
                if sum(a) == d:
                    monos.append(a)
        self.monos = monos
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
        self._full = None

    def full_tables(self):
        """exact high part: all pairs, target monomial index in the degree-2g basis."""
        if self._full is None:
            B2 = Basis.__new__(Basis)
            monos2 = []
            for d in range(2 * self.g + 1):
                for a in sorted(itertools.product(range(d + 1), repeat=self.k), reverse=True):
                    if sum(a) == d:
                        monos2.append(a)
            idx2 = {a: i for i, a in enumerate(monos2)}
            I, J, T, H = [], [], [], []
            for i, a in enumerate(self.monos):
                for j, b in enumerate(self.monos):
                    c = tuple(x + y for x, y in zip(a, b))
                    if sum(c) > self.g:
                        I.append(i)
                        J.append(j)
                        T.append(idx2[c])
            self._full = (np.array(I), np.array(J), np.array(T), len(monos2))
        return self._full


class TM:
    __slots__ = ('c', 'e', 'B')

    def __init__(self, B, c, e=0.0):
        self.B, self.c, self.e = B, c, e

    @staticmethod
    def const(B, v):
        c = np.zeros(B.nm, dtype=complex)
        c[0] = v
        return TM(B, c, 0.0)

    def norms(self):
        return np.bincount(self.B.deg, weights=np.abs(self.c), minlength=self.B.g + 1)

    def mag(self):
        return float(np.abs(self.c).sum() + self.e)

    def __add__(self, o):
        return TM(self.B, self.c + o.c, self.e + o.e)

    def __sub__(self, o):
        return TM(self.B, self.c - o.c, self.e + o.e)

    def __neg__(self):
        return TM(self.B, -self.c, self.e)

    def scale(self, s):
        return TM(self.B, self.c * s, self.e * abs(s))

    def conj(self):
        return TM(self.B, np.conj(self.c), self.e)

    def mul(self, o, exact_hi=False, series=False):
        B = self.B
        p = self.c[B.I] * o.c[B.J]
        kept = np.bincount(B.T, weights=p.real, minlength=B.nm) + 1j * np.bincount(B.T, weights=p.imag, minlength=B.nm)
        if series:
            return TM(B, kept, 0.0)
        Na, Nb = self.norms(), o.norms()
        if exact_hi:
            I, J, T, n2 = B.full_tables()
            q = self.c[I] * o.c[J]
            hv = np.bincount(T, weights=q.real, minlength=n2) + 1j * np.bincount(T, weights=q.imag, minlength=n2)
            hi = float(np.abs(hv).sum())
        else:
            tail = np.concatenate([np.cumsum(Nb[::-1])[::-1], [0.0]])
            g = B.g
            hi = float(sum(Na[d1] * tail[g - d1 + 1] for d1 in range(g + 1)))
        ma, mb = float(Na.sum()), float(Nb.sum())
        return TM(B, kept, hi + ma * o.e + mb * self.e + self.e * o.e)

    def trunc(self, B2):
        """re-express in a basis of lower (or equal) degree; dropped coefficients go to the remainder."""
        c2 = np.zeros(B2.nm, dtype=complex)
        drop = 0.0
        for i, a in enumerate(self.B.monos):
            j = B2.idx.get(a)
            if j is None:
                drop += abs(self.c[i])
            else:
                c2[j] = self.c[i]
        return TM(B2, c2, self.e + drop)


# ---------------------------------------------------------------- straight-line programs from sympy (factored structure kept)
class Prog:
    def __init__(self, exprs, syms):
        self.syms = list(syms)
        self.si = {s: i for i, s in enumerate(self.syms)}
        self.ins = []  # ('c', complex) | ('v', i) | ('a', r1, r2) | ('m', r1, r2) | ('n', r1)
        self.memo = {}
        self.out = [self._c(e) for e in exprs]

    def _emit(self, ins):
        key = ins
        if key in self.memo:
            return self.memo[key]
        self.ins.append(ins)
        r = len(self.ins) - 1
        self.memo[key] = r
        return r

    def _c(self, e):
        if e.is_Symbol:
            return self._emit(('v', self.si[e]))
        if e.is_number:
            return self._emit(('c', complex(sp.N(e, 30))))
        if e.is_Add:
            args = list(e.args)
            r = self._c(args[0])
            for a in args[1:]:
                r = self._emit(('a', r, self._c(a)))
            return r
        if e.is_Mul:
            args = list(e.args)
            r = self._c(args[0])
            for a in args[1:]:
                r = self._emit(('m', r, self._c(a)))
            return r
        if e.is_Pow:
            b, ex = e.args
            if not (ex.is_Integer and ex > 0):
                raise ValueError('bad power %s' % e)
            rb = self._c(b)
            n = int(ex)
            res, sq = None, rb
            while n > 0:
                if n & 1:
                    res = sq if res is None else self._emit(('m', res, sq))
                n >>= 1
                if n:
                    sq = self._emit(('m', sq, sq))
            return res
        raise ValueError('unsupported %s' % type(e))

    def nmul(self):
        return sum(1 for x in self.ins if x[0] == 'm')

    def run(self, env, cst, mul):
        R = [None] * len(self.ins)
        for i, ins in enumerate(self.ins):
            t = ins[0]
            if t == 'c':
                R[i] = cst(ins[1])
            elif t == 'v':
                R[i] = env[ins[1]]
            elif t == 'a':
                R[i] = R[ins[1]] + R[ins[2]]
            elif t == 'm':
                R[i] = mul(R[ins[1]], R[ins[2]])
            else:
                R[i] = -R[ins[1]]
        return [R[o] for o in self.out]


# ---------------------------------------------------------------- engine
class Engine:
    def __init__(self, F, pars, unk):
        self.k, self.n = len(pars), len(unk)
        self.syms = list(pars) + list(unk)
        self.rows = Prog(F, self.syms)
        Jx = [sp.diff(f, u) for f in F for u in unk]
        self.jac = Prog(Jx, self.syms)
        self.fF = sp.lambdify(self.syms, F, 'numpy')
        self.fJ = sp.lambdify(self.syms, [[sp.diff(f, u) for u in unk] for f in F], 'numpy')

    def par_tms(self, B, pc, h):
        out = []
        for t in range(self.k):
            c = np.zeros(B.nm, dtype=complex)
            c[0] = pc[t]
            if B.g >= 1:
                c[B.unit[t]] = h[t]
            out.append(TM(B, c, 0.0))
        return out

    def centre_series(self, x0, pc, h, c_deg, iters=None):
        B = Basis(self.k, c_deg)
        P = self.par_tms(B, pc, h)
        J0 = np.array(self.fJ(*pc, *x0), dtype=complex)
        Y0 = np.linalg.inv(J0)
        X = [TM.const(B, v) for v in x0]
        cst = lambda v: TM.const(B, v)  # noqa: E731
        mul = lambda a, b: a.mul(b, series=True)  # noqa: E731
        for _ in range(iters if iters is not None else c_deg + 3):
            Fv = self.rows.run(P + X, cst, mul)
            for i in range(self.n):
                d = sum(Y0[i, j] * Fv[j].c for j in range(self.n))
                X[i] = TM(B, X[i].c - d, 0.0)
        return B, X

    def y_series(self, X, pc, h, ydeg, iters=5):
        B = Basis(self.k, ydeg)
        Xt = [x.trunc(B) for x in X]
        Xt = [TM(B, x.c, 0.0) for x in Xt]
        P = self.par_tms(B, pc, h)
        cst = lambda v: TM.const(B, v)  # noqa: E731
        mul = lambda a, b: a.mul(b, series=True)  # noqa: E731
        Jv = self.jac.run(P + Xt, cst, mul)
        n = self.n
        J = [[Jv[i * n + j] for j in range(n)] for i in range(n)]
        J0 = np.array([[J[i][j].c[0] for j in range(n)] for i in range(n)])
        Y0 = np.linalg.inv(J0)
        Y = [[TM.const(B, Y0[i, j]) for j in range(n)] for i in range(n)]
        for _ in range(iters):
            JY = [[None] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    acc = TM.const(B, 0)
                    for l in range(n):
                        acc = acc + J[i][l].mul(Y[l][j], series=True)
                    JY[i][j] = acc
            Z = [[TM.const(B, 2.0 if i == j else 0.0) - JY[i][j] for j in range(n)] for i in range(n)]
            Yn = [[None] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    acc = TM.const(B, 0)
                    for l in range(n):
                        acc = acc + Y[i][l].mul(Z[l][j], series=True)
                    Yn[i][j] = acc
            Y = Yn
        return B, Y

    def check(self, X, Y, pc, h, gR, gM, exact_hi=False, rinit=None, iters=6, verbose=False):
        """X: centre TMs (any degree), Y: preconditioner TMs. Returns (ok, worst ratio, r, A, Bm)."""
        n, k = self.n, self.k
        BR = Basis(k, gR)
        P = self.par_tms(BR, pc, h)
        Xc = [x.trunc(BR) for x in X]
        cst = lambda v: TM.const(BR, v)  # noqa: E731
        mul = lambda a, b: a.mul(b, exact_hi=exact_hi)  # noqa: E731
        Fv = self.rows.run(P + Xc, cst, mul)
        YR = [[y.trunc(BR) for y in row] for row in Y]
        A = np.zeros(n)
        for i in range(n):
            acc = TM.const(BR, 0)
            for j in range(n):
                acc = acc + YR[i][j].mul(Fv[j], exact_hi=exact_hi)
            A[i] = acc.mag()
        BM = Basis(k, gM)
        PM = self.par_tms(BM, pc, h)
        XM0 = [x.trunc(BM) for x in X]
        YM = [[y.trunc(BM) for y in row] for row in Y]
        cstM = lambda v: TM.const(BM, v)  # noqa: E731
        mulM = lambda a, b: a.mul(b, exact_hi=exact_hi)  # noqa: E731

        def bmat(r):
            XM = [TM(BM, XM0[j].c, XM0[j].e + r[j]) for j in range(n)]
            Jv = self.jac.run(PM + XM, cstM, mulM)
            Bm = np.zeros((n, n))
            for i in range(n):
                for l in range(n):
                    acc = TM.const(BM, 1.0 if i == l else 0.0)
                    for j in range(n):
                        acc = acc - YM[i][j].mul(Jv[j * n + l], exact_hi=exact_hi)
                    Bm[i, l] = acc.mag()
            return Bm

        r = np.maximum(3.0 * A, 1e-300) if rinit is None else np.array(rinit)
        best = None
        for _ in range(iters):
            Bm = bmat(r)
            img = A + Bm @ r
            ratio = float(np.max(img / r))
            if best is None or ratio < best[1]:
                best = (ratio < 1.0, ratio, r.copy(), A.copy(), Bm)
            if ratio < 1.0:
                break
            if not np.all(np.isfinite(img)) or ratio > 1e6:
                break
            r = img * 1.25
        return best

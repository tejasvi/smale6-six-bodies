#!/usr/bin/env python3
"""corner_chart_v1.py: the a2-CHART of the Mono-(A) corner (rho near (1, 1), a2 near W) for the TM2GK packed
Krawczyk kernel (k = 2 parameters, n = 7 unknowns), built by SUBSTITUTION from the plain-chart trees (CE_TREES_v1.json;
Lean TM2GK.RGP), exactly as the Lean side SPS13LO.CornerA defines them:
  plain layout  : var 0 = rho2, var 1 = rho3 (parameters), var 2 = a2, var 3 .. 7 = e, d35, d12, d13, d23 (unknowns)
  a2-chart      : var 0 = Re a2, var 1 = Im a2 (parameters), var 2 = rho2, var 3 = rho3, var 4 .. 8 = e, d35, d12, d13, d23
  sigma(A)      : var 0 -> var 2, var 1 -> var 3, var 2 -> A, var i (i >= 3) -> var (i + 1)
  A2  = ['add', ['var', 0], ['mul', ['cst', 0, 2^80], ['var', 1]]]   (a2 = Re a2 + i Im a2)
  A2B = ['sub', ['var', 0], ['mul', ['cst', 0, 2^80], ['var', 1]]]   (conj a2; the parameters are real)
  rows FA 0 = sigma(A2)(F 0) (Qm at a2), FA 1 = sigma(A2B)(F 0) (Qm at conj a2: square system; equal to conj of FA 0 at real rho),
       FA (1 + i) = sigma(A2)(F i), i = 1 .. 5;   kill trees = sigma(A2)(plain kill trees) (KILL KR KPHI KHOLD and N forms).
Library: A2Chart() with CE (rows), slopes (gk_aa_v1.slope3, N = 9), K (kill trees), fF / fJ / fP (mpmath lambdas),
refine(x, ar, ai), build(x, arc, aic, h0, h1) -> KData dict (k 2, n 7), rho_of(a2) (2x2 Newton for real rho with Qm = 0).
"""
import json
import os
import sys

import mpmath as mp
import plain_matrix as np  # in place of numpy
import sympy as sp

import gk_aa_v1 as GA  # noqa: E402

TREES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'CE_TREES_v1.json')
SC = 2 ** 80
KEYS = ['KILL', 'KR', 'KPHI', 'KHOLD', 'KILLN', 'KRN', 'KPHIN', 'KHOLDN']
A2 = ['add', ['var', 0], ['mul', ['cst', 0, SC], ['var', 1]]]
A2B = ['sub', ['var', 0], ['mul', ['cst', 0, SC], ['var', 1]]]
N_UNK = 7


def subst(e, A):
    """Lean SPS13LO.CornerA.subst (sig A): node for node."""
    t = e[0]
    if t == 'var':
        i = int(e[1])
        if i == 0:
            return ['var', 2]
        if i == 1:
            return ['var', 3]
        if i == 2:
            return A
        return ['var', i + 1]
    if t == 'cst':
        return ['cst', int(e[1]), int(e[2])]
    if t in ('add', 'sub', 'mul'):
        return [t, subst(e[1], A), subst(e[2], A)]
    if t in ('neg', 'conj'):
        return [t, subst(e[1], A)]
    raise ValueError(t)


def corner_trees(path=TREES):
    tj = json.load(open(path))['plain']
    F = tj['F']
    FA = [subst(F[0], A2), subst(F[0], A2B)] + [subst(F[i], A2) for i in range(1, 6)]
    K = {k: subst(tj[k], A2) for k in KEYS}
    return FA, K


def to_sym(e, syms):
    t = e[0]
    if t == 'var':
        return syms[int(e[1])]
    if t == 'cst':
        return sp.Rational(int(e[1]), SC) + sp.I * sp.Rational(int(e[2]), SC)
    if t == 'add':
        return to_sym(e[1], syms) + to_sym(e[2], syms)
    if t == 'sub':
        return to_sym(e[1], syms) - to_sym(e[2], syms)
    if t == 'mul':
        return to_sym(e[1], syms) * to_sym(e[2], syms)
    if t == 'neg':
        return -to_sym(e[1], syms)
    if t == 'conj':
        return sp.conjugate(to_sym(e[1], syms))
    raise ValueError(t)


def qm(r2, r3, a):
    return a ** 2 * (1 + r2 * a) ** 2 + r2 * (1 + r2 * a) ** 2 + r3 ** 3 * a ** 2


def rho_of(a, tol=None):
    """real (rho2, rho3) near (1, 1) with Qm(rho, a) = 0 (2x2 real Newton)."""
    tol = tol if tol is not None else mp.mpf(10) ** (-(mp.mp.dps - 8))
    r2, r3 = mp.mpf(1), mp.mpf(1)
    for _ in range(100):
        f = qm(r2, r3, a)
        d2 = 2 * a * (1 + r2 * a) * (a ** 2 + r2) + (1 + r2 * a) ** 2
        d3 = 3 * r3 ** 2 * a ** 2
        J = mp.matrix([[d2.real, d3.real], [d2.imag, d3.imag]])
        s = mp.lu_solve(J, mp.matrix([f.real, f.imag]))
        r2 -= s[0]
        r3 -= s[1]
        if abs(s[0]) + abs(s[1]) < tol:
            break
    return r2, r3


class A2Chart:
    def __init__(self, path=TREES):
        self.name = 'a2c'
        self.FA, self.K = corner_trees(path)
        ar, ai = sp.symbols('ar ai', real=True)
        unk = list(sp.symbols('r2 r3 e d35 d12 d13 d23'))
        self.syms = [ar, ai] + unk
        self.unk = unk
        Fs = [sp.expand(to_sym(f, self.syms)) for f in self.FA]
        self.Fs = Fs
        self.CE = self.FA
        self.slopes = [[GA.slope3(self.FA[a], 2 + j, 2 + N_UNK) for j in range(N_UNK)] for a in range(N_UNK)]
        self.fF = sp.lambdify(self.syms, Fs, 'mpmath')
        self.fJ = sp.lambdify(self.syms, [[sp.diff(f, u) for u in unk] for f in Fs], 'mpmath')
        self.fP = sp.lambdify(self.syms, [[sp.diff(f, q) for q in (ar, ai)] for f in Fs], 'mpmath')
        for k in KEYS:
            setattr(self, k, self.K[k])

    def refine(self, x, ar, ai, it=60, dps=50):
        with mp.workdps(dps):
            x = [mp.mpc(v) for v in x]
            ar, ai = mp.mpf(ar), mp.mpf(ai)
            for _ in range(it):
                Fv = mp.matrix(self.fF(ar, ai, *x))
                Jv = mp.matrix(self.fJ(ar, ai, *x))
                dx = mp.lu_solve(Jv, Fv)
                x = [x[i] - dx[i] for i in range(N_UNK)]
                if max(abs(v) for v in dx) < mp.mpf(10) ** -40:
                    break
            return x

    def track(self, x, p_from, p_to, nsteps):
        with mp.workdps(50):
            x = [mp.mpc(v) for v in x]
            a0, b0 = mp.mpf(p_from[0]), mp.mpf(p_from[1])
            a1, b1 = mp.mpf(p_to[0]), mp.mpf(p_to[1])
            for k in range(1, nsteps + 1):
                pa, pb = a0 + (a1 - a0) * (k - 1) / nsteps, b0 + (b1 - b0) * (k - 1) / nsteps
                qa, qb = a0 + (a1 - a0) * k / nsteps, b0 + (b1 - b0) * k / nsteps
                Jv = mp.matrix(self.fJ(pa, pb, *x))
                Pv = mp.matrix(self.fP(pa, pb, *x))
                dp = mp.matrix([[qa - pa], [qb - pb]])
                dx = mp.lu_solve(Jv, -(Pv * dp))
                x = [x[i] + dx[i] for i in range(N_UNK)]
                for _ in range(10):
                    Fv = mp.matrix(self.fF(qa, qb, *x))
                    Jv = mp.matrix(self.fJ(qa, qb, *x))
                    d = mp.lu_solve(Jv, Fv)
                    x = [x[i] - d[i] for i in range(N_UNK)]
                    if max(abs(v) for v in d) < mp.mpf(10) ** -35:
                        break
            return x

    def build(self, x, arc, aic, h0, h1):
        n = N_UNK
        Jm = mp.matrix(self.fJ(arc, aic, *x))
        Fp = mp.matrix(self.fP(arc, aic, *x))
        J0 = np.array([[complex(Jm[i, j]) for j in range(n)] for i in range(n)], dtype=complex)
        P0 = np.array([[complex(Fp[i, t]) for t in range(2)] for i in range(n)], dtype=complex)
        Y0 = np.linalg.inv(J0)
        dx = -Y0 @ P0

        def rl(M):
            return np.block([[M.real, -M.imag], [M.imag, M.real]])
        D = dict(k=2, n=n, F=self.CE)
        D['pc'] = [int(mp.nint(mp.mpf(arc) * SC)), int(mp.nint(mp.mpf(aic) * SC))]
        D['h'] = [int(mp.ceil(mp.mpf(h0) * SC)), int(mp.ceil(mp.mpf(h1) * SC))]
        D['cR'] = [int(mp.nint(mp.re(v) * SC)) for v in x]
        D['cI'] = [int(mp.nint(mp.im(v) * SC)) for v in x]
        D['V'] = [[int(round(dx[j, t].real * SC)) for t in range(2)] for j in range(n)] + \
                 [[int(round(dx[j, t].imag * SC)) for t in range(2)] for j in range(n)]
        D['Y'] = [[int(round(v * SC)) for v in row] for row in rl(Y0)]
        xf = [complex(v) for v in x]
        Y1 = []
        for t in range(2):
            hh = 1e-7
            dp = [0.0, 0.0]
            dp[t] = hh
            Jp = np.array([[complex(v) for v in row] for row in
                           self.fJ(float(arc) + dp[0], float(aic) + dp[1], *[xf[j] + dx[j, t] * hh for j in range(n)])], dtype=complex)
            Jn = np.array([[complex(v) for v in row] for row in
                           self.fJ(float(arc) - dp[0], float(aic) - dp[1], *[xf[j] - dx[j, t] * hh for j in range(n)])], dtype=complex)
            dY = -Y0 @ ((Jp - Jn) / (2 * hh)) @ Y0
            Y1.append([[int(round(v * SC)) for v in row] for row in rl(dY)])
        D['Y1'] = Y1
        D['rR'] = [1] * n
        D['rI'] = [1] * n
        return D


if __name__ == '__main__':
    ch = A2Chart()
    print('rows', len(ch.CE), 'slopes', len(ch.slopes), 'kill trees', sorted(ch.K))
    W = mp.mpc(-0.5, mp.sqrt(3) / 2)
    mp.mp.dps = 50
    a2 = W + mp.mpf('0.03') * mp.expj(mp.radians(100))
    r2, r3 = rho_of(a2)
    print('rho', mp.nstr(r2, 15), mp.nstr(r3, 15), 'FA0 at (rho, a2) ~', mp.nstr(abs(ch.fF(a2.real, a2.imag, r2, r3, 1, 1, 1, 1, 1)[0]), 5))

#!/usr/bin/env python3

import sys

import sympy as sp

sys.path.insert(0, __import__('os').environ['LIBROOT'] + '/part10/py')
import hotm_charts_v1 as HC

r2s, r3s, ss = HC.r2s, HC.r3s, HC.ss
IU = sp.I

def cls_cP(cls, A2):
    tt = ss ** 3
    if cls == 'mix1':
        return 1 - IU * tt, (1 + IU * tt) + r2s * A2 * (1 - IU * tt)
    if cls == 'mix2':
        return 1 - IU * tt, (1 - IU * tt) + r2s * A2 * (1 + IU * tt)
    if cls == 'mix3':
        return 1 + IU * tt, (1 + r2s * A2) * (1 - IU * tt)
    raise ValueError(cls)

def fact_rows(cls='mix1'):
    A2, E, D35, R12, R13, R23 = sp.symbols('a2 e d35 r12 r13 r23')
    unk = [A2, E, D35, R12, R13, R23]
    c, P = cls_cP(cls, A2)
    F = [A2**2 * P**2 + r2s * P**2 + r3s**3 * A2**2 * c**2,
         D35**3 * (A2**2 + r2s) - A2**2 - r2s * E**3,
         R12**2 * (A2**2 - 1) * (E**2 - A2**2) - A2**2,
         R13**2 * (P**2 - r3s**2 * c**2) * (r3s**2 * D35**2 * c**2 - P**2) - P**2 * r3s**2 * c**2,
         R23**2 * (P**2 - r3s**2 * A2**2 * c**2) * (r3s**2 * A2**2 * D35**2 * c**2 - P**2 * E**2)
         - A2**2 * P**2 * r3s**2 * c**2,
         r3s**4 * E * R12**3 * (E**2 - A2**4) * c**4 - D35 * R13**3 * (r3s**4 * D35**2 * c**4 - P**4)
         - E * D35 * R23**3 * (P**4 * E**2 - r3s**4 * A2**4 * D35**2 * c**4)]
    Nc = (E**3 * R12**3 * r3s**2 * (A2**2 - 1) * c**2 - D35**3 * R13**3 * (P**2 - r3s**2 * c**2)
          + E**3 * D35**3 * R23**3 * (P**2 - r3s**2 * A2**2 * c**2))
    Dc = r3s**2 * (E**3 - D35**3) * c**2
    return unk, F, Nc, Dc

class FChart(HC.Chart):
    def __init__(self, cls='mix1'):
        self.name = 'factored'
        self.cls = cls
        unk, F, Nc, Dc = fact_rows(cls)
        self.pars = [r2s, r3s, ss]
        self.unk = unk
        self.F = F
        self.Nc, self.Dc = Nc, Dc
        self.syms = self.pars + unk
        self.fF = sp.lambdify(self.syms, F, 'mpmath')
        self.fJ = sp.lambdify(self.syms, [[sp.diff(f, u) for u in unk] for f in F], 'mpmath')
        self.fP = sp.lambdify(self.syms, [[sp.diff(f, q) for q in self.pars] for f in F], 'mpmath')
        self.fmu = sp.lambdify(self.syms, [Nc, Dc], 'mpmath')

    def from_plain(self, x):
        a2, e, d35, d12, d13, d23 = x
        return [a2, e, d35, d12 / e, d13 / d35, d23 / (e * d35)]

    def to_plain(self, X):
        a2, e, d35, r12, r13, r23 = X
        return [a2, e, d35, e * r12, d35 * r13, e * d35 * r23]

def selftest():

    pl = HC.chart('plain')
    unk, F, _, _ = fact_rows('mix1')
    A2, E, D35, R12, R13, R23 = unk
    sub = dict(zip(pl.unk, [A2, E, D35, E * R12, D35 * R13, E * D35 * R23]))
    mult = [1, 1, E**2, D35**2, E**2 * D35**2, E**2 * D35**2]
    bad = [k for k in range(6) if sp.expand(pl.F[k].subs(sub, simultaneous=True) - mult[k] * F[k]) != 0]
    print('SELFTEST factored vs plain (mix1):', 'OK' if not bad else f'FAIL rows {bad}')
    return not bad

if __name__ == '__main__':
    selftest()

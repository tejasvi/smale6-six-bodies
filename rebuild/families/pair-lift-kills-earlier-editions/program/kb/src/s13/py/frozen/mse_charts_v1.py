#!/usr/bin/env python3


# (rho2, rho3, s), t = s^3, class mix1 / mix2 / mix3 via C1PL's PP / cc:
#   mix1: P = (1 + i t) + rho2 a2 (1 - i t), c = 1 - i t;  mix2: P = (1 - i t) + rho2 a2 (1 + i t), c = 1 - i t;
#   mix3: P = (1 + rho2 a2)(1 - i t),        c = 1 + i t;  a3 = -P / (c rho3).
# Charts:
#  'scaled'  (small e, MixSE.ScaledV1): unknowns (a2, e, d35, q12, d13, q23), d12 = e q12, d23 = e q23.
#  'pole', signs (te, sg) in {+1, -1}^2 (TRIPLE POLE y2 = y3 = 1): unknowns (a2, eps, phi, lam, r13, r23),
#     e = te a2 (1 + eps), d35 = sg a3 (1 + phi), d12 = lam^(-1/2) (either root: the two are the -d partner pair),
#     d13 = d12 / r13, d23 = d12 / r23. Rows: F0 quartic; F1' = sg (1+phi)^3 P - c - c rho2 te a2 (1+eps)^3 (c3 law reduced
#     by the quartic); R2' = A eps (2+eps) - lam a2^2 (1+eps)^2; R3' = C phi (2+phi) - lam r13^2 P^2 (1+phi)^2;
#     R4' = E A r13^2 P^2 (1+phi)^2 - E C a2^2 (1+eps)^2 - A C r23^2 a2^2 (1+eps)^2 P^2 (1+phi)^2 (fiber 23 reduced by
#     fibers 12 / 13 and divided by lam); G = row 5 times r13^3 r23^3 / (d12^3 P^2 a2^2)
#     (A = a2^2 - 1, C = P^2 - rho3^2 c^2, E = P^2 - rho3^2 a2^2 c^2). Regular at lam = 0 (d = oo) generically: block-triangular
#     Jacobian, det = dF0/da2 * 6 [sg (P/c) A r13^2 P^2 - rho2 a2^3 C] * det(d(R4', G)/d(r13, r23)).

import mpmath as mp
import sympy as sp

r2s, r3s, ss = sp.symbols('rho2 rho3 s')
IU = sp.I


def class_pc(cls, A2):
    tt = ss ** 3
    if cls == 'mix1':
        return (1 + IU * tt) + r2s * A2 * (1 - IU * tt), 1 - IU * tt
    if cls == 'mix2':
        return (1 - IU * tt) + r2s * A2 * (1 + IU * tt), 1 - IU * tt
    if cls == 'mix3':
        return (1 + r2s * A2) * (1 - IU * tt), 1 + IU * tt
    raise ValueError(cls)


def class_pc_num(cls, rho2, s, a2):
    t = s ** 3
    if cls == 'mix1':
        return (1 + 1j * t) + rho2 * a2 * (1 - 1j * t), 1 - 1j * t
    if cls == 'mix2':
        return (1 - 1j * t) + rho2 * a2 * (1 + 1j * t), 1 - 1j * t
    return (1 + rho2 * a2) * (1 - 1j * t), 1 + 1j * t


class Chart:
    def __init__(self, name, cls='mix1', te=1, sg=1):
        self.name, self.cls, self.te, self.sg = name, cls, te, sg
        if name == 'scaled':
            A2, E, D35, Q12, D13, Q23 = sp.symbols('a2 e d35 q12 d13 q23')
            unk = [A2, E, D35, Q12, D13, Q23]
            P, c = class_pc(cls, A2)
            F = [A2**2 * P**2 + r2s * P**2 + r3s**3 * A2**2 * c**2,
                 D35**3 * (A2**2 + r2s) - A2**2 - r2s * E**3,
                 Q12**2 * (A2**2 - 1) * (E**2 - A2**2) - A2**2,
                 D13**2 * (P**2 - r3s**2 * c**2) * (r3s**2 * D35**2 * c**2 - P**2) - P**2 * r3s**2 * D35**2 * c**2,
                 Q23**2 * (P**2 - r3s**2 * A2**2 * c**2) * (r3s**2 * A2**2 * D35**2 * c**2 - P**2 * E**2)
                 - A2**2 * P**2 * r3s**2 * D35**2 * c**2,
                 (r3s**4 * E * Q12**3 * (E**2 - A2**4) * D35**2 * c**4 - D13**3 * (r3s**4 * D35**2 * c**4 - P**4)
                  - E * Q23**3 * (P**4 * E**2 - r3s**4 * A2**4 * D35**2 * c**4))]
        elif name == 'pole':
            A2, EPS, PHI, LAM, R13, R23 = sp.symbols('a2 eps phi lam r13 r23')
            unk = [A2, EPS, PHI, LAM, R13, R23]
            P, c = class_pc(cls, A2)
            Aq = A2**2 - 1; Cq = P**2 - r3s**2 * c**2; Eq = P**2 - r3s**2 * A2**2 * c**2
            F = [A2**2 * P**2 + r2s * P**2 + r3s**3 * A2**2 * c**2,
                 sg * (1 + PHI)**3 * P - c - c * r2s * te * A2 * (1 + EPS)**3,
                 Aq * EPS * (2 + EPS) - LAM * A2**2 * (1 + EPS)**2,
                 Cq * PHI * (2 + PHI) - LAM * R13**2 * P**2 * (1 + PHI)**2,
                 (Eq * Aq * R13**2 * P**2 * (1 + PHI)**2 - Eq * Cq * A2**2 * (1 + EPS)**2
                  - Aq * Cq * R23**2 * A2**2 * (1 + EPS)**2 * P**2 * (1 + PHI)**2),
                 (R13**3 * R23**3 * r3s**2 * c**2 * (1 + PHI)**2 * ((1 + EPS)**2 - A2**2)
                  - R23**3 * (r3s**2 * c**2 * (1 + PHI)**2 - P**2) * (1 + EPS)**2
                  - R13**3 * (P**2 * (1 + EPS)**2 - A2**2 * r3s**2 * c**2 * (1 + PHI)**2))]
        else:
            raise ValueError(name)
        self.pars = [r2s, r3s, ss]
        self.unk = unk
        self.F = F
        self.syms = self.pars + unk
        self.fF = sp.lambdify(self.syms, F, 'mpmath')
        self.fJ = sp.lambdify(self.syms, [[sp.diff(f, u) for u in unk] for f in F], 'mpmath')
        self.fP = sp.lambdify(self.syms, [[sp.diff(f, q) for q in self.pars] for f in F], 'mpmath')

    def from_plain(self, x, par):
        a2, e, d35, d12, d13, d23 = x
        if self.name == 'scaled':
            return [a2, e, d35, d12 / e, d13, d23 / e]
        rho2, rho3, s = par
        P, c = class_pc_num(self.cls, rho2, s, a2)
        a3 = -P / (c * rho3)
        return [a2, e / (self.te * a2) - 1, d35 / (self.sg * a3) - 1, 1 / d12 ** 2, d12 / d13, d12 / d23]

    def to_plain(self, X, par):
        if self.name == 'scaled':
            a2, e, d35, q12, d13, q23 = X
            return [a2, e, d35, e * q12, d13, e * q23]
        a2, eps, phi, lam, r13, r23 = X
        rho2, rho3, s = par
        P, c = class_pc_num(self.cls, rho2, s, a2)
        a3 = -P / (c * rho3)
        d12 = 1 / mp.sqrt(lam)
        return [a2, self.te * a2 * (1 + eps), self.sg * a3 * (1 + phi), d12, d12 / r13, d12 / r23]

    @staticmethod
    def signs_for(x, par, cls='mix1'):
        """the (te, sg) pole regime nearest to a plain point."""
        a2, e, d35 = x[0], x[1], x[2]
        rho2, rho3, s = par
        P, c = class_pc_num(cls, rho2, s, a2)
        a3 = -P / (c * rho3)
        te = 1 if abs(e / a2 - 1) < abs(e / a2 + 1) else -1
        sg = 1 if abs(d35 / a3 - 1) < abs(d35 / a3 + 1) else -1
        return te, sg

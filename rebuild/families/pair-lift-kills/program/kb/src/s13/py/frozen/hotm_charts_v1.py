#!/usr/bin/env python3


# HugeRows times c^2 / c^4 (exactly the Mixed-1 rows of mx1_charts_v2 with the engine parameter t replaced by s^3).
# PLAIN unknowns (a2, e, d35, d12, d13, d23); HUGE (a2, w, sd, d12, d13, tq) with e = 1/w, d35 = sd/w, d23 = tq/w.
import mpmath as mp
import sympy as sp

r2s, r3s, ss = sp.symbols('rho2 rho3 s')
IU = sp.I


class Chart:
    def __init__(self, name):
        self.name = name
        tt = ss ** 3
        c = 1 - IU * tt
        if name == 'plain':
            A2, E, D35, D12, D13, D23 = sp.symbols('a2 e d35 d12 d13 d23')
            unk = [A2, E, D35, D12, D13, D23]
            P = (1 + IU * tt) + r2s * A2 * c
            F = [A2**2 * P**2 + r2s * P**2 + r3s**3 * A2**2 * c**2,
                 D35**3 * (A2**2 + r2s) - A2**2 - r2s * E**3,
                 D12**2 * (A2**2 - 1) * (E**2 - A2**2) - A2**2 * E**2,
                 D13**2 * (P**2 - r3s**2 * c**2) * (r3s**2 * D35**2 * c**2 - P**2) - P**2 * r3s**2 * D35**2 * c**2,
                 D23**2 * (P**2 - r3s**2 * A2**2 * c**2) * (r3s**2 * A2**2 * D35**2 * c**2 - P**2 * E**2)
                 - A2**2 * P**2 * E**2 * r3s**2 * D35**2 * c**2,
                 (r3s**4 * D12**3 * (E**2 - A2**4) * D35**2 * c**4 - D13**3 * (r3s**4 * D35**2 * c**4 - P**4) * E**2
                  - D23**3 * (P**4 * E**2 - r3s**4 * A2**4 * D35**2 * c**4))]
        elif name == 'huge':
            A2, W, S, D12, D13, T = sp.symbols('a2 w sd d12 d13 tq')
            unk = [A2, W, S, D12, D13, T]
            P = (1 + IU * tt) + r2s * A2 * c
            F = [A2**2 * P**2 + r2s * P**2 + r3s**3 * A2**2 * c**2,
                 S**3 * (A2**2 + r2s) - A2**2 * W**3 - r2s,
                 D12**2 * (A2**2 - 1) * (1 - A2**2 * W**2) - A2**2,
                 D13**2 * (P**2 - r3s**2 * c**2) * (r3s**2 * S**2 * c**2 - P**2 * W**2) - P**2 * r3s**2 * S**2 * c**2,
                 T**2 * (P**2 - r3s**2 * A2**2 * c**2) * (r3s**2 * A2**2 * S**2 * c**2 - P**2) - A2**2 * P**2 * r3s**2 * S**2 * c**2,
                 (r3s**4 * D12**3 * S**2 * (1 - A2**4 * W**2) * W * c**4 - D13**3 * (r3s**4 * S**2 * c**4 - P**4 * W**2) * W
                  - T**3 * (P**4 - r3s**4 * A2**4 * S**2 * c**4))]
        elif name == 'scaled':

            A2, E, D35, Q12, D13, Q23 = sp.symbols('a2 e d35 q12 d13 q23')
            unk = [A2, E, D35, Q12, D13, Q23]
            P = (1 + IU * tt) + r2s * A2 * c
            F = [A2**2 * P**2 + r2s * P**2 + r3s**3 * A2**2 * c**2,
                 D35**3 * (A2**2 + r2s) - A2**2 - r2s * E**3,
                 Q12**2 * (A2**2 - 1) * (E**2 - A2**2) - A2**2,
                 D13**2 * (P**2 - r3s**2 * c**2) * (r3s**2 * D35**2 * c**2 - P**2) - P**2 * r3s**2 * D35**2 * c**2,
                 Q23**2 * (P**2 - r3s**2 * A2**2 * c**2) * (r3s**2 * A2**2 * D35**2 * c**2 - P**2 * E**2)
                 - A2**2 * P**2 * r3s**2 * D35**2 * c**2,
                 (r3s**4 * E * Q12**3 * (E**2 - A2**4) * D35**2 * c**4 - D13**3 * (r3s**4 * D35**2 * c**4 - P**4)
                  - E * Q23**3 * (P**4 * E**2 - r3s**4 * A2**4 * D35**2 * c**4))]
        elif name == 'factored':

            # by e^2 / d35^2 (no radicals; e = 0 and d35 = 0 ordinary points)
            A2, E, D35, R12, R13, R23 = sp.symbols('a2 e d35 r12 r13 r23')
            unk = [A2, E, D35, R12, R13, R23]
            P = (1 + IU * tt) + r2s * A2 * c
            F = [A2**2 * P**2 + r2s * P**2 + r3s**3 * A2**2 * c**2,
                 D35**3 * (A2**2 + r2s) - A2**2 - r2s * E**3,
                 R12**2 * (A2**2 - 1) * (E**2 - A2**2) - A2**2,
                 R13**2 * (P**2 - r3s**2 * c**2) * (r3s**2 * D35**2 * c**2 - P**2) - P**2 * r3s**2 * c**2,
                 R23**2 * (P**2 - r3s**2 * A2**2 * c**2) * (r3s**2 * A2**2 * D35**2 * c**2 - P**2 * E**2)
                 - A2**2 * P**2 * r3s**2 * c**2,
                 (r3s**4 * E * R12**3 * (E**2 - A2**4) * c**4 - D35 * R13**3 * (r3s**4 * D35**2 * c**4 - P**4)
                  - E * D35 * R23**3 * (P**4 * E**2 - r3s**4 * A2**4 * D35**2 * c**4))]
        elif name == 'hugef':
            # huge chart with d13, d23 factored by d35 (regular at w = 0 and d35 = 0): w = 1/e, sd = d35/e, d12,
            # r13 = d13/d35, r23 = d23/(e d35); rows = huge rows / factored rows with powers of w and sd cleared
            A2, W, SD, D12, R13, R23 = sp.symbols('a2 w sd d12 r13 r23')
            unk = [A2, W, SD, D12, R13, R23]
            P = (1 + IU * tt) + r2s * A2 * c
            F = [A2**2 * P**2 + r2s * P**2 + r3s**3 * A2**2 * c**2,
                 SD**3 * (A2**2 + r2s) - A2**2 * W**3 - r2s,
                 D12**2 * (A2**2 - 1) * (1 - A2**2 * W**2) - A2**2,
                 R13**2 * (P**2 - r3s**2 * c**2) * (r3s**2 * SD**2 * c**2 - P**2 * W**2) - P**2 * r3s**2 * c**2 * W**2,
                 R23**2 * (P**2 - r3s**2 * A2**2 * c**2) * (r3s**2 * A2**2 * SD**2 * c**2 - P**2) - A2**2 * P**2 * r3s**2 * c**2 * W**2,
                 (r3s**4 * D12**3 * (1 - A2**4 * W**2) * W**4 * c**4 - SD * R13**3 * (r3s**4 * SD**2 * c**4 - P**4 * W**2) * W
                  - SD * R23**3 * (P**4 - r3s**4 * A2**4 * SD**2 * c**4))]
        else:
            raise ValueError(name)
        self.pars = [r2s, r3s, ss]
        self.unk = unk
        self.F = F
        self.syms = self.pars + unk
        self.fF = sp.lambdify(self.syms, F, 'mpmath')
        self.fJ = sp.lambdify(self.syms, [[sp.diff(f, u) for u in unk] for f in F], 'mpmath')
        self.fP = sp.lambdify(self.syms, [[sp.diff(f, q) for q in self.pars] for f in F], 'mpmath')

    def from_plain(self, x):
        a2, e, d35, d12, d13, d23 = x
        if self.name == 'plain':
            return list(x)
        if self.name == 'scaled':
            return [a2, e, d35, d12 / e, d13, d23 / e]
        if self.name == 'factored':
            return [a2, e, d35, d12 / e, d13 / d35, d23 / (e * d35)]
        if self.name == 'hugef':
            return [a2, 1 / e, d35 / e, d12, d13 / d35, d23 / (e * d35)]
        return [a2, 1 / e, d35 / e, d12, d13, d23 / e]

    def to_plain(self, X):
        if self.name == 'plain':
            return list(X)
        if self.name == 'scaled':
            a2, e, d35, q12, d13, q23 = X
            return [a2, e, d35, e * q12, d13, e * q23]
        if self.name == 'factored':
            a2, e, d35, r12, r13, r23 = X
            return [a2, e, d35, e * r12, d35 * r13, e * d35 * r23]
        if self.name == 'hugef':
            a2, w, sd, d12, r13, r23 = X
            e = 1 / w
            d35 = sd / w
            return [a2, e, d35, d12, d35 * r13, e * d35 * r23]
        a2, w, s, d12, d13, t = X
        return [a2, 1 / w, s / w, d12, d13, t / w]

    def refine(self, x, par, it=40):
        mp.mp.dps = 40
        par = [mp.mpf(q) for q in par]
        x = [mp.mpc(v) for v in x]
        n = len(x)
        for _ in range(it):
            Fv = mp.matrix(self.fF(*par, *x))
            Jv = mp.matrix(self.fJ(*par, *x))
            dx = mp.lu_solve(Jv, Fv)
            x = [x[i] - dx[i] for i in range(n)]
            if max(abs(v) for v in dx) < mp.mpf(10) ** -35 * max(1, max(abs(v) for v in x)):
                break
        return x

    def track(self, x, p_from, p_to, nsteps):
        mp.mp.dps = 40
        x = [mp.mpc(v) for v in x]
        n, k = len(x), len(p_from)
        a = [mp.mpf(q) for q in p_from]
        b = [mp.mpf(q) for q in p_to]
        for st in range(1, nsteps + 1):
            pa = [a[t] + (b[t] - a[t]) * (st - 1) / nsteps for t in range(k)]
            qa = [a[t] + (b[t] - a[t]) * st / nsteps for t in range(k)]
            Jv = mp.matrix(self.fJ(*pa, *x))
            Pv = mp.matrix(self.fP(*pa, *x))
            dp = mp.matrix([[qa[t] - pa[t]] for t in range(k)])
            dx = mp.lu_solve(Jv, -(Pv * dp))
            x = [x[i] + dx[i] for i in range(n)]
            for _ in range(8):
                Fv = mp.matrix(self.fF(*qa, *x))
                Jv = mp.matrix(self.fJ(*qa, *x))
                d = mp.lu_solve(Jv, Fv)
                x = [x[i] - d[i] for i in range(n)]
                if max(abs(v) for v in d) < mp.mpf(10) ** -30 * max(1, max(abs(v) for v in x)):
                    break
        return x


CH = {}


def chart(name):
    if name not in CH:
        CH[name] = Chart(name)
    return CH[name]

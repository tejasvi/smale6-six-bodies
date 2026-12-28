#!/usr/bin/env python3
"""npa_tp_taylor_v1.py: Taylor polynomial, up to total degree D in K parameters, of the path z(p) of a regular solution of F(p, z) = 0, by Newton
steps on truncated polynomials with the derivative at the start point; each pass gives one more order. Rows without 'conj'.
TP(K, D) is the context, taylor(rows, K, n, pc, z0, D) returns coefficients, exponents and the largest remaining coefficient."""
import itertools
import numpy as np

SC = 2 ** 80


class TP:
    def __init__(self, K, D):
        self.K, self.D = K, D
        mon = [m for d in range(D + 1) for m in itertools.product(range(d + 1), repeat=K) if sum(m) == d]
        self.monos = sorted(set(mon), key=lambda m: (sum(m), [-x for x in m]))
        self.idx = {m: i for i, m in enumerate(self.monos)}
        self.M = len(self.monos)
        I, J, Kk = [], [], []
        for i, a in enumerate(self.monos):
            for j, b in enumerate(self.monos):
                s = tuple(x + y for x, y in zip(a, b))
                if sum(s) <= D:
                    I.append(i)
                    J.append(j)
                    Kk.append(self.idx[s])
        self.I, self.J, self.Kk = np.array(I), np.array(J), np.array(Kk)

    def const(self, c):
        v = np.zeros(self.M, complex)
        v[0] = c
        return v

    def var(self, t, c0):
        v = self.const(c0)
        m = [0] * self.K
        m[t] = 1
        v[self.idx[tuple(m)]] = 1.0
        return v

    def mul(self, a, b):
        out = np.zeros(self.M, complex)
        np.add.at(out, self.Kk, a[self.I] * b[self.J])
        return out


def ceval_tp(e, env, X, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    if t == 'cst':
        r = X.const(complex(int(e[1]), int(e[2])) / SC)
    elif t == 'var':
        r = env(e[1])
    elif t == 'add':
        r = ceval_tp(e[1], env, X, memo) + ceval_tp(e[2], env, X, memo)
    elif t == 'sub':
        r = ceval_tp(e[1], env, X, memo) - ceval_tp(e[2], env, X, memo)
    elif t == 'mul':
        r = X.mul(ceval_tp(e[1], env, X, memo), ceval_tp(e[2], env, X, memo))
    elif t == 'neg':
        r = -ceval_tp(e[1], env, X, memo)
    else:
        raise ValueError('node %s not allowed in rows' % t)
    memo[key] = (e, r)
    return r


def taylor(rows, K, n, pc, z0, D, J0):
    """rows: CE trees; pc: K floats; z0: n complex (converged); J0: n x n complex dF/dz at (pc, z0)"""
    X = TP(K, D)
    Jinv = np.linalg.inv(J0)
    z = [X.const(z0[j]) for j in range(n)]
    resid = None
    for it in range(max(D + 2, int(__import__('os').environ.get('TP_PASSES', '0')))):
        def env(i):
            if i < K:
                return X.var(i, pc[i])
            return z[i - K]
        memo = {}
        F = np.array([ceval_tp(f, env, X, memo) for f in rows])     # n x M
        resid = float(np.max(np.abs(F)))
        dz = Jinv @ F
        z = [z[j] - dz[j] for j in range(n)]
    return np.array(z), X.monos, resid

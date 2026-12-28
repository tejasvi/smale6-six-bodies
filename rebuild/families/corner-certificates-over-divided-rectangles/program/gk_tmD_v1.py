#!/usr/bin/env python3
"""gk_tmD_v1.py: EXACT Int mirror of an ORDER-D TAYLOR-MODEL Krawczyk check.
Number: (P, e) with P a dict {exponent tuple alpha (|alpha| <= D): Int coefficient at scale SC}, value = sum_alpha (P_alpha/SC) q^alpha + eps,
|eps| <= e/SC, |q_t| <= h_t/SC. Product: exact convolution of the polynomial parts; monomials of degree <= D kept (floor / SC), degree > D
bounded by sum |c| h^alpha (exact coefficients, so cancellation inside one product is kept); error terms mag(P_a) e_b + mag(P_b) e_a + e_a e_b;
rounding of every kept coefficient covered by sum_alpha (ceil(h^alpha / SC^|alpha|) + 1).
"""
import itertools
import sys

import gk_aa_v1 as GA  # noqa: E402

SC = GA.SC


def cdiv(a, b):
    return -((-a) // b)


class Ctx:
    def __init__(self, k, h, D):
        self.k = k
        self.h = h
        self.D = D
        self.monos = [a for d in range(D + 1) for a in itertools.product(range(d + 1), repeat=k) if sum(a) == d]
        # h^alpha / SC^(|alpha| - 1) as an Int bound: value bound of q^alpha scaled by SC
        self.hpow = {}
        for a in itertools.product(range(2 * D + 1), repeat=k):
            if sum(a) <= 2 * D:
                num = 1
                for t in range(k):
                    num *= h[t] ** a[t]
                self.hpow[a] = (num, SC ** sum(a))
        self.rsum = sum(cdiv(self.hpow[a][0], self.hpow[a][1]) + 1 for a in self.monos if sum(a) >= 1)

    def mono_bound(self, coef, a):
        """bound (scale SC) of |coef/SC * q^alpha| * SC = |coef| h^alpha / SC^|alpha|."""
        num, den = self.hpow[a]
        return cdiv(abs(coef) * num, den)


def const(x, X):
    return ({(0,) * X.k: x}, 0)


def mag(T, X):
    P, e = T
    return sum(X.mono_bound(c, a) for a, c in P.items()) + e


def add(a, b):
    P = dict(a[0])
    for m, c in b[0].items():
        P[m] = P.get(m, 0) + c
    return (P, a[1] + b[1])


def neg(a):
    return ({m: -c for m, c in a[0].items()}, a[1])


def sub(a, b):
    return add(a, neg(b))


def mul(a, b, X):
    D = X.D
    full = {}
    for ma, ca in a[0].items():
        if ca == 0:
            continue
        for mb, cb in b[0].items():
            if cb == 0:
                continue
            m = tuple(x + y for x, y in zip(ma, mb))
            full[m] = full.get(m, 0) + ca * cb
    P = {}
    hi = 0
    for m, c in full.items():
        if sum(m) <= D:
            P[m] = c // SC
        else:
            hi += X.mono_bound(cdiv(abs(c), SC), m)
    ma_, mb_ = mag((a[0], 0), X), mag((b[0], 0), X)
    err = cdiv(ma_ * b[1] + mb_ * a[1] + a[1] * b[1], SC)
    return (P, hi + err + 1 + X.rsum)


def cmul(z, w, X):
    return (sub(mul(z[0], w[0], X), mul(z[1], w[1], X)), add(mul(z[0], w[1], X), mul(z[1], w[0], X)))


def ceval(e, env, X, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    if t == 'cst':
        r = (const(e[1], X), const(e[2], X))
    elif t == 'var':
        r = env(e[1])
    elif t == 'add':
        a = ceval(e[1], env, X, memo)
        b = ceval(e[2], env, X, memo)
        r = (add(a[0], b[0]), add(a[1], b[1]))
    elif t == 'sub':
        a = ceval(e[1], env, X, memo)
        b = ceval(e[2], env, X, memo)
        r = (sub(a[0], b[0]), sub(a[1], b[1]))
    elif t == 'mul':
        r = cmul(ceval(e[1], env, X, memo), ceval(e[2], env, X, memo), X)
    elif t == 'neg':
        a = ceval(e[1], env, X, memo)
        r = (neg(a[0]), neg(a[1]))
    elif t == 'conj':
        a = ceval(e[1], env, X, memo)
        r = (a[0], neg(a[1]))
    else:
        raise ValueError(t)
    memo[key] = (e, r)
    return r


def parts(D_, slopes, deg):
    k, n = D_['k'], D_['n']
    N = k + n
    X = Ctx(k, D_['h'], deg)
    unit = [tuple(1 if s == t else 0 for s in range(k)) for t in range(k)]
    z0 = (0,) * k

    def par(t):
        return (({z0: D_['pc'][t], unit[t]: SC}, 0), const(0, X))

    def unk(j, withr):
        Pr = {z0: D_['cR'][j]}
        Pi = {z0: D_['cI'][j]}
        for t in range(k):
            Pr[unit[t]] = D_['V'][j][t]
            Pi[unit[t]] = D_['V'][n + j][t]
        return ((Pr, D_['rR'][j] if withr else 0), (Pi, D_['rI'][j] if withr else 0))

    def envC(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k, False)
        return (const(0, X), const(0, X))

    def envX(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k, True)
        return (const(0, X), const(0, X))

    def envS(t):
        return envX(t) if t < N else envX(t - N)
    memoC = {}
    Rc = [ceval(D_['F'][i], envC, X, memoC) for i in range(n)]
    memoS = {}
    Sc = [[ceval(slopes[i][j], envS, X, memoS) for j in range(n)] for i in range(n)]

    def frv(a):
        return Rc[a][0] if a < n else Rc[a - n][1]

    def srv(a, b):
        if a < n:
            return Sc[a][b][0] if b < n else neg(Sc[a][b - n][1])
        return Sc[a - n][b][1] if b < n else Sc[a - n][b - n][0]
    m2 = 2 * n
    S = [[srv(c, b) for b in range(m2)] for c in range(m2)]
    Fr = [frv(c) for c in range(m2)]

    def yt(a, c):
        P = {z0: D_['Y'][a][c]}
        for t in range(k):
            P[unit[t]] = D_['Y1'][t][a][c]
        return (P, 0)
    YFm, Mm = [], []
    for a in range(m2):
        acc = const(0, X)
        for c in range(m2):
            acc = add(acc, mul(yt(a, c), Fr[c], X))
        YFm.append(mag(acc, X))
        row = []
        for b in range(m2):
            s = const(0, X)
            for c in range(m2):
                s = add(s, mul(yt(a, c), S[c][b], X))
            row.append(mag(sub(const(SC if a == b else 0, X), s), X))
        Mm.append(row)
    return YFm, Mm


def tune(D_, slopes, deg, iters=40, grow=1.25):
    n = D_['n']
    m2 = 2 * n
    r = [1] * m2
    worst = None
    for it in range(iters):
        D_['rR'], D_['rI'] = r[:n], r[n:]
        YFm, Mm = parts(D_, slopes, deg)
        T = [YFm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)]
        worst = max(T[a] / (r[a] * SC) for a in range(m2))
        if all(T[a] < r[a] * SC for a in range(m2)):
            return True, worst, r
        if it >= 8 and worst > 1e6:
            return False, worst, r
        r = [max(r[a], (int(grow * 1000) * T[a]) // (1000 * SC) + 1) for a in range(m2)]
    return False, worst, r

#!/usr/bin/env python3
"""Arithmetic of Taylor models of order 2 in whole numbers."""
SC = 2 ** 80

def cdiv(a, b):
    return -((-a) // b)


def pairs(k):
    return [(s, t) for s in range(k) for t in range(s, k)]


def tconst(x, k):
    return (x, [0] * k, {p: 0 for p in pairs(k)}, 0)


def linmag(T, h):
    return cdiv(sum(abs(lt) * ht for lt, ht in zip(T[1], h)), SC)


def quadmag(T, h):
    return cdiv(sum(abs(q) * h[s] * h[t] for (s, t), q in T[2].items()), SC * SC)


def mag(T, h):
    return abs(T[0]) + linmag(T, h) + quadmag(T, h) + T[3]


def tadd(a, b):
    return (a[0] + b[0], [x + y for x, y in zip(a[1], b[1])], {p: a[2][p] + b[2][p] for p in a[2]}, a[3] + b[3])


def tneg(a):
    return (-a[0], [-x for x in a[1]], {p: -v for p, v in a[2].items()}, a[3])


def tsub(a, b):
    return tadd(a, tneg(b))


class Ctx:
    def __init__(self, k, h):
        self.k = k
        self.h = h
        self.P = pairs(k)
        self.hsum = sum(cdiv(ht, SC) + 1 for ht in h)
        self.qsum = sum(cdiv(h[s] * h[t], SC * SC) + 1 for (s, t) in self.P)


def tmul(a, b, X):
    k, h = X.k, X.h
    c = (a[0] * b[0]) // SC
    l = [(a[0] * b[1][t] + b[0] * a[1][t]) // SC for t in range(k)]
    Q = {}
    for (s, t) in X.P:
        ll = a[1][s] * b[1][t] + (a[1][t] * b[1][s] if s != t else 0)
        Q[(s, t)] = (a[0] * b[2][(s, t)] + b[0] * a[2][(s, t)] + ll) // SC
    la, lb = linmag(a, h), linmag(b, h)
    qa, qb = quadmag(a, h), quadmag(b, h)
    ea, eb = a[3], b[3]
    rest = abs(a[0]) * eb + abs(b[0]) * ea + (la + qa + ea) * (lb + qb + eb) - la * lb
    e = cdiv(rest, SC) + 1 + X.hsum + X.qsum
    return (c, l, Q, e)


def cmul(z, w, X):
    return (tsub(tmul(z[0], w[0], X), tmul(z[1], w[1], X)), tadd(tmul(z[0], w[1], X), tmul(z[1], w[0], X)))


def ceval(e, env, X, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    k = X.k
    if t == 'cst':
        r = (tconst(e[1], k), tconst(e[2], k))
    elif t == 'var':
        r = env(e[1])
    elif t == 'add':
        a = ceval(e[1], env, X, memo)
        b = ceval(e[2], env, X, memo)
        r = (tadd(a[0], b[0]), tadd(a[1], b[1]))
    elif t == 'sub':
        a = ceval(e[1], env, X, memo)
        b = ceval(e[2], env, X, memo)
        r = (tsub(a[0], b[0]), tsub(a[1], b[1]))
    elif t == 'mul':
        r = cmul(ceval(e[1], env, X, memo), ceval(e[2], env, X, memo), X)
    elif t == 'neg':
        a = ceval(e[1], env, X, memo)
        r = (tneg(a[0]), tneg(a[1]))
    elif t == 'conj':
        a = ceval(e[1], env, X, memo)
        r = (a[0], tneg(a[1]))
    else:
        raise ValueError(t)
    memo[key] = (e, r)
    return r


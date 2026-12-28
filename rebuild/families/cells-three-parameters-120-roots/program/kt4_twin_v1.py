#!/usr/bin/env python3
"""kt4_twin_v1.py: the order-4 check of a record in exact integers, equal bit for bit to Lean's O3P1.TM4.KT4.ellOK4: the residual at the
centre with models of order 4, the slopes with models of order 2."""
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
EXT = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
sys.path.insert(0, EXT)
import gk_tm2_v1 as T2  # noqa: E402
assert os.path.dirname(os.path.abspath(T2.__file__)) == EXT, T2.__file__
sys.path.insert(0, HERE)
import pk4_proto_v1 as P  # noqa: E402
assert os.path.dirname(os.path.abspath(P.__file__)) == HERE, P.__file__

SC = P.SC
K = 4


def tm2to4(c, l):
    return P.t4ofTM2(c, list(l), P.zQ(), 0)


def env4(D, t):
    n = D['n']
    if t < K:
        return (tm2to4(D['pc'][t], [SC if s == t else 0 for s in range(K)]), P.t4const(0))
    if t < K + n:
        j = t - K
        return (tm2to4(D['cR'][j], D['V'][j][:K]), tm2to4(D['cI'][j], D['V'][n + j][:K]))
    return (P.t4const(0), P.t4const(0))


def c4eval(e, D, h, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    if t == 'cst':
        r = (P.t4const(int(e[1])), P.t4const(int(e[2])))
    elif t == 'var':
        r = env4(D, e[1])
    elif t == 'add':
        a, b = c4eval(e[1], D, h, memo), c4eval(e[2], D, h, memo)
        r = (P.t4add(a[0], b[0]), P.t4add(a[1], b[1]))
    elif t == 'sub':
        a, b = c4eval(e[1], D, h, memo), c4eval(e[2], D, h, memo)
        r = (P.t4add(a[0], P.t4neg(b[0])), P.t4add(a[1], P.t4neg(b[1])))
    elif t == 'mul':
        a, b = c4eval(e[1], D, h, memo), c4eval(e[2], D, h, memo)
        r = (P.t4add(P.t4mul(a[0], b[0], h), P.t4neg(P.t4mul(a[1], b[1], h))),
             P.t4add(P.t4mul(a[0], b[1], h), P.t4mul(a[1], b[0], h)))
    elif t == 'neg':
        a = c4eval(e[1], D, h, memo)
        r = (P.t4neg(a[0]), P.t4neg(a[1]))
    elif t == 'conj':
        a = c4eval(e[1], D, h, memo)
        r = (a[0], P.t4neg(a[1]))
    else:
        raise ValueError(t)
    memo[key] = (e, r)
    return r


def yf4(D):
    assert D['k'] == K
    n, h = D['n'], list(D['h'])
    memo = {}
    R = [c4eval(f, D, h, memo) for f in D['F']]
    frv = [R[a][0] if a < n else R[a - n][1] for a in range(2 * n)]
    out = []
    for a in range(2 * n):
        acc = P.t4const(0)
        for c in range(2 * n):
            y = tm2to4(D['Y'][a][c], [D['Y1'][t][a][c] for t in range(K)])
            acc = P.t4add(acc, P.t4mul(y, frv[c], h))
        out.append(acc)
    return out


def rowq4(D, slopes):
    n, h = D['n'], list(D['h'])
    _, Mm = T2.parts(D, slopes)
    r = list(D['rR']) + list(D['rI'])
    Y = yf4(D)
    return [P.t4mag(Y[a], h) * SC + sum(Mm[a][b] * r[b] for b in range(2 * n)) for a in range(2 * n)]


def ell4(rowq):
    return [-((-q) // SC) for q in rowq]


def ellok4(D, slopes, ell):
    n = D['n']
    r = list(D['rR']) + list(D['rI'])
    rq = rowq4(D, slopes)
    return (all(rq[a] <= ell[a] * SC and ell[a] < r[a] for a in range(2 * n)) and all(x > 0 for x in r) and
            all(x >= 0 for x in D['h']))

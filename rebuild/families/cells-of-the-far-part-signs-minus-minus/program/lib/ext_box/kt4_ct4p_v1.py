#!/usr/bin/env python3
"""evaluation of an expression tree with order-4 Taylor models"""
import os
_ROOT = __import__('os').path.dirname(__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kt4_twin_v1 as TW  # noqa: E402

P = TW.P
T2 = TW.T2
K = P.K


def _lift(tm):
    c, lin, quad, e = tm
    return P.t4ofTM2(c, list(lin[:K]) + [0] * (K - len(lin[:K])), {p: quad.get(p, 0) for p in P.PAIRS}, e)


def _ev(e, env, h, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    if t == 'cst':
        r = (P.t4const(int(e[1])), P.t4const(int(e[2])))
    elif t == 'var':
        a, b = env(e[1])
        r = (_lift(a), _lift(b))
    elif t == 'add':
        a, b = _ev(e[1], env, h, memo), _ev(e[2], env, h, memo)
        r = (P.t4add(a[0], b[0]), P.t4add(a[1], b[1]))
    elif t == 'sub':
        a, b = _ev(e[1], env, h, memo), _ev(e[2], env, h, memo)
        r = (P.t4add(a[0], P.t4neg(b[0])), P.t4add(a[1], P.t4neg(b[1])))
    elif t == 'mul':
        a, b = _ev(e[1], env, h, memo), _ev(e[2], env, h, memo)
        r = (P.t4add(P.t4mul(a[0], b[0], h), P.t4neg(P.t4mul(a[1], b[1], h))),
             P.t4add(P.t4mul(a[0], b[1], h), P.t4mul(a[1], b[0], h)))
    elif t == 'neg':
        a = _ev(e[1], env, h, memo)
        r = (P.t4neg(a[0]), P.t4neg(a[1]))
    elif t == 'conj':
        a = _ev(e[1], env, h, memo)
        r = (a[0], P.t4neg(a[1]))
    else:
        raise ValueError(t)
    memo[key] = (e, r)
    return r


def _dec(y, h):
    quad = {(s, t): y.Q[(s, t)] for t in range(K) for s in range(t + 1)}
    return (y.c, list(y.l), quad, P.t4ca(y, h) + P.t4da(y, h) + y.e)


def cteval4p(k, h, env, e):
    h = list(h)
    if k == K and min(P.hsum(h), P.qsum(h), P.csum(h), P.dsum(h)) >= 0:
        z = _ev(e, env, h, {})
        return _dec(z[0], h), _dec(z[1], h)
    return T2.ceval(e, env, T2.Ctx(k, h), {})

#!/usr/bin/env python3
"""npa_ce_v1.py: expression trees: reading from JSON, derivatives, substitution, Lean text. Expression trees: ('cst', re, im) with integers over 2^80, ('var', i), ('add' | 'sub' | 'mul', a, b), ('neg' | 'conj', a)."""
import sys
import numpy as np

SC = 2 ** 80
sys.setrecursionlimit(1000000)


def load(x, H):
    """JSON tree -> hash-consed tuple tree (H: dict shared across all trees of one file)"""
    op = x[0]
    if op == 'cst':
        key = ('cst', int(x[1]), int(x[2]))
        node = key
    elif op == 'var':
        key = ('var', int(x[1]))
        node = key
    elif op in ('neg', 'conj'):
        a = load(x[1], H)
        key = (op, id(a))
        node = (op, a)
    elif op in ('add', 'sub', 'mul'):
        a = load(x[1], H)
        b = load(x[2], H)
        key = (op, id(a), id(b))
        node = (op, a, b)
    else:
        raise ValueError(op)
    got = H.get(key)
    if got is not None:
        return got[0]
    H[key] = (node, )
    return node


def to_json(e):
    op = e[0]
    if op in ('cst', 'var'):
        return list(e)
    if op in ('neg', 'conj'):
        return [op, to_json(e[1])]
    return [op, to_json(e[1]), to_json(e[2])]


def size(e, seen=None):
    """number of distinct nodes"""
    if seen is None:
        seen = set()
    if id(e) in seen:
        return 0
    seen.add(id(e))
    op = e[0]
    if op in ('cst', 'var'):
        return 1
    if op in ('neg', 'conj'):
        return 1 + size(e[1], seen)
    return 1 + size(e[1], seen) + size(e[2], seen)


def cst(z):
    z = complex(z)
    return ('cst', int(round(z.real * SC)), int(round(z.imag * SC)))


class CEx:
    __slots__ = ('e',)

    def __init__(self, e):
        self.e = e

    @staticmethod
    def _w(o):
        if isinstance(o, CEx):
            return o
        assert isinstance(o, int), 'only integer constants (use CEx(cst(z)) for others)'
        return CEx(('cst', o * SC, 0))

    def __add__(self, o): return CEx(('add', self.e, CEx._w(o).e))
    def __radd__(self, o): return CEx(('add', CEx._w(o).e, self.e))
    def __sub__(self, o): return CEx(('sub', self.e, CEx._w(o).e))
    def __rsub__(self, o): return CEx(('sub', CEx._w(o).e, self.e))
    def __mul__(self, o): return CEx(('mul', self.e, CEx._w(o).e))
    def __rmul__(self, o): return CEx(('mul', CEx._w(o).e, self.e))
    def __neg__(self): return CEx(('neg', self.e))

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        r = self
        for _ in range(n - 1):
            r = r * self
        return r


def var(i):
    return CEx(('var', i))


I_CE = CEx(('cst', 0, SC))


def feval(e, env, memo=None):
    """complex float value of e; env: list / dict var -> complex"""
    if memo is None:
        memo = {}
    k = id(e)
    if k in memo:
        return memo[k]
    op = e[0]
    if op == 'cst':
        r = complex(e[1], e[2]) / SC
    elif op == 'var':
        r = complex(env[e[1]])
    elif op == 'add':
        r = feval(e[1], env, memo) + feval(e[2], env, memo)
    elif op == 'sub':
        r = feval(e[1], env, memo) - feval(e[2], env, memo)
    elif op == 'mul':
        r = feval(e[1], env, memo) * feval(e[2], env, memo)
    elif op == 'neg':
        r = -feval(e[1], env, memo)
    elif op == 'conj':
        r = feval(e[1], env, memo).conjugate()
    else:
        raise ValueError(op)
    memo[k] = r
    return r


def adeval(e, env, N, memo=None):
    """(value, gradient[N]) of e (holomorphic part only: 'conj' is not allowed in rows); env[i] = (value, grad array)"""
    if memo is None:
        memo = {}
    k = id(e)
    if k in memo:
        return memo[k]
    op = e[0]
    if op == 'cst':
        r = (complex(e[1], e[2]) / SC, None)
    elif op == 'var':
        r = env[e[1]]
    elif op in ('add', 'sub'):
        a = adeval(e[1], env, N, memo)
        b = adeval(e[2], env, N, memo)
        if op == 'add':
            g = a[1] if b[1] is None else (b[1] if a[1] is None else a[1] + b[1])
            r = (a[0] + b[0], g)
        else:
            if b[1] is None:
                g = a[1]
            elif a[1] is None:
                g = -b[1]
            else:
                g = a[1] - b[1]
            r = (a[0] - b[0], g)
    elif op == 'mul':
        a = adeval(e[1], env, N, memo)
        b = adeval(e[2], env, N, memo)
        if a[1] is None and b[1] is None:
            g = None
        elif a[1] is None:
            g = a[0] * b[1]
        elif b[1] is None:
            g = b[0] * a[1]
        else:
            g = a[0] * b[1] + b[0] * a[1]
        r = (a[0] * b[0], g)
    elif op == 'neg':
        a = adeval(e[1], env, N, memo)
        r = (-a[0], None if a[1] is None else -a[1])
    else:
        raise ValueError('adeval: ' + op)
    memo[k] = r
    return r


def ad_env(vals, N):
    """env for adeval: variable i has value vals[i] and unit gradient e_i"""
    env = {}
    for i, v in enumerate(vals):
        g = np.zeros(N, dtype=complex)
        g[i] = 1.0
        env[i] = (complex(v), g)
    return env

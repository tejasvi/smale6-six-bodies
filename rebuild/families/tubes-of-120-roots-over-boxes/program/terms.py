"""Terms: reading them from a json file (equal parts become one object), values and gradients in double precision."""
import sys
import numpy as np
SC = 2 ** 80
sys.setrecursionlimit(1000000)

def load(x, H):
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
    H[key] = (node,)
    return node

def feval(e, env, memo=None):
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
            g = a[1] if b[1] is None else b[1] if a[1] is None else a[1] + b[1]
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
    env = {}
    for i, v in enumerate(vals):
        g = np.zeros(N, dtype=complex)
        g[i] = 1.0
        env[i] = (complex(v), g)
    return env

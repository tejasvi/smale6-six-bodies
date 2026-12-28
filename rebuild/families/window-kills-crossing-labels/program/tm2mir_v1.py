#!/usr/bin/env python3
"""The Lean arithmetic of one leaf (Taylor models of degree two, reciprocal, square root, balls) in exact whole numbers."""
import math
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gk_tm2_v1 as T
SC = T.SC

def cdiv(a, b):
    return -(-a // b)

class Ctx(T.Ctx):
    pass

def tconst(x, k):
    return T.tconst(x, k)

def tcst(re, im, k):
    return (T.tconst(re, k), T.tconst(im, k))

def tla(a, h):
    return T.linmag(a, h)

def tqa(a, h):
    return T.quadmag(a, h)

def tdev(a, h):
    return tla(a, h) + tqa(a, h) + a[3]

def tmag(a, h):
    return abs(a[0]) + tdev(a, h)

def ctadd(z, w):
    return (T.tadd(z[0], w[0]), T.tadd(z[1], w[1]))

def ctsub(z, w):
    return (T.tsub(z[0], w[0]), T.tsub(z[1], w[1]))

def ctneg(z):
    return (T.tneg(z[0]), T.tneg(z[1]))

def ctmul(z, w, X):
    return T.cmul(z, w, X)

def rcen(z):
    a, b = (z[0][0], z[1][0])
    den = a * a + b * b
    if den == 0:
        return (0, 0)
    return (SC * SC * a // den, -(SC * SC * b) // den)

def cdef(z, Rr, Ri, X):
    zr = ctmul(z, tcst(Rr, Ri, X.k), X)
    return ctsub(tcst(SC, 0, X.k), zr)

def cdefmag(z, Rr, Ri, X):
    d = cdef(z, Rr, Ri, X)
    return tmag(d[0], X.h) + tmag(d[1], X.h)

def crecip(z, X):
    Rr, Ri = rcen(z)
    rho = cdefmag(z, Rr, Ri, X)
    if not rho < SC:
        return (None, rho)
    d = cdef(z, Rr, Ri, X)
    y = ctmul(tcst(Rr, Ri, X.k), ctadd(tcst(SC, 0, X.k), d), X)
    ex = cdiv((abs(Rr) + abs(Ri)) * rho * rho, SC * (SC - rho)) + 1
    return (((y[0][0], y[0][1], y[0][2], y[0][3] + ex), (y[1][0], y[1][1], y[1][2], y[1][3] + ex)), rho)
RCP2 = False

def crecip2(z, X):
    Rr, Ri = rcen(z)
    rho = cdefmag(z, Rr, Ri, X)
    if not rho < SC:
        return (None, rho)
    d = cdef(z, Rr, Ri, X)
    d2 = ctmul(d, d, X)
    one = tcst(SC, 0, X.k)
    y = ctmul(tcst(Rr, Ri, X.k), ctadd(ctadd(one, d), d2), X)
    ex = cdiv((abs(Rr) + abs(Ri)) * rho * rho * rho, SC * SC * (SC - rho)) + 1
    return (((y[0][0], y[0][1], y[0][2], y[0][3] + ex), (y[1][0], y[1][1], y[1][2], y[1][3] + ex)), rho)

def isqrt(n):
    return math.isqrt(max(n, 0))

def sqrtcen(z):
    N = isqrt(z[0][0] * z[0][0] + z[1][0] * z[1][0])
    re = isqrt(SC * (N + z[0][0]) // 2)
    im = isqrt(SC * (N - z[0][0]) // 2)
    return (re, im if z[1][0] >= 0 else -im)

def sqrtrem(D, m):
    return cdiv(D * D * SC * SC, 2 * m * m * m) + 1

def csqrtT(z, X):
    Rr, Ri = sqrtcen(z)
    k, h = (X.k, X.h)
    two = tcst(2 * Rr, 2 * Ri, k)
    r2r, r2i = rcen(two)
    if not (cdefmag(two, r2r, r2i, X) < SC and 0 < (abs(Rr) + abs(Ri)) // 2):
        return None
    sqd = ctsub(z, ctmul(tcst(Rr, Ri, k), tcst(Rr, Ri, k), X))
    inv, _ = crecip(two, X)
    y0 = ctadd(tcst(Rr, Ri, k), ctmul(sqd, inv, X))
    ex = sqrtrem(tmag(sqd[0], h) + tmag(sqd[1], h), (abs(Rr) + abs(Ri)) // 2)
    y = ((y0[0][0], y0[0][1], y0[0][2], y0[0][3] + ex), (y0[1][0], y0[1][1], y0[1][2], y0[1][3] + ex))
    if not tposB(y[0], h):
        return None
    return y

def tposB(a, h):
    return tdev(a, h) < a[0]

def tnegB(a, h):
    return a[0] + tdev(a, h) < 0

def atomOK(env, n, h):
    z = env[n // 4]
    j = n % 4
    return [tposB(z[0], h), tnegB(z[0], h), tposB(z[1], h), tnegB(z[1], h)][j]

def atom_margin(env, n, h):
    z = env[n // 4]
    j = n % 4
    a = z[0] if j < 2 else z[1]
    sgn = 1 if j in (0, 2) else -1
    return (sgn * a[0] - tdev(a, h)) / max(1, abs(a[0]))

def fmOK(env, f, h):
    return any((all((atomOK(env, a, h) for a in cl)) for cl in f))

def tball(a, h):
    k = len(a[1])
    return (a[0], [0] * k, {p: 0 for p in a[2]}, tla(a, h) + tqa(a, h) + a[3])

def reshape(a, k):
    return (a[0], [0] * k, {p: 0 for p in T.pairs(k)}, a[3])

def ceval(t, env, X):
    op = t[0]
    k = X.k
    if op == 'var':
        return env[t[1]]
    if op == 'cst':
        if len(t) == 2:
            return tcst(int(t[1]) * SC, 0, k)
        return tcst(int(t[1]), int(t[2]), k)
    if op == 'icst':
        return tcst(0, SC, k)
    if op == 'neg':
        return ctneg(ceval(t[1], env, X))
    if op == 'conj':
        z = ceval(t[1], env, X)
        return (z[0], T.tneg(z[1]))
    a = ceval(t[1], env, X)
    b = ceval(t[2], env, X)
    if op == 'add':
        return ctadd(a, b)
    if op == 'sub':
        return ctsub(a, b)
    if op == 'mul':
        return ctmul(a, b, X)
    raise ValueError(op)

def run3(steps, env, X, names=None, verbose=False):
    for st in steps:
        s = st['slot']
        if st['kind'] == 'ce':
            env[s] = ceval(st['x'], env, X)
        elif st['kind'] == 'rcp':
            r, rho = (crecip2 if RCP2 else crecip)(env[st['x']], X)
            if r is None:
                if verbose:
                    print('RCP FAIL slot', s, 'arg', st['x'], 'rho/SC %.3e' % (rho / SC))
                return (env, s)
            env[s] = r
        elif st['kind'] == 'sqrt':
            r = csqrtT(env[st['x']], X)
            if r is None:
                if verbose:
                    print('SQRT FAIL slot', s)
                return (env, s)
            env[s] = r
        else:
            raise ValueError(st['kind'])
    return (env, None)

def rel_dev(z, h):
    c = complex(z[0][0] / SC, z[1][0] / SC)
    dv = (tdev(z[0], h) + tdev(z[1], h)) / SC
    return (abs(c), dv / abs(c) if abs(c) > 0 else float('inf'))

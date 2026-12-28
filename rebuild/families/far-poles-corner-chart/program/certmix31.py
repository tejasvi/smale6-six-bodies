#!/usr/bin/env python3
"""Part of the program: starting values."""
import json, os, importlib.util
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('cm', HERE + '/certmix.py')
cm = importlib.util.module_from_spec(spec); spec.loader.exec_module(cm)
gk = cm.gk; SC = cm.SC; S3C = cm.S3C; S3H = cm.S3H
cst, var, add, sub, mul = cm.cst, cm.var, cm.add, cm.sub, cm.mul
yv, pv, cube = cm.yv, cm.pv, cm.cube
CLASSES = cm.CLASSES; coef = cm.coef
def FB31(A, B):   # RegMhR1.Mix31.FB31
    e2 = mul(pv(2), pv(2))
    return [sub(mul(e2, mul(yv(0), yv(0))), add(add(mul(pv(0), yv(1)), mul(pv(1), yv(2))), yv(3))),
            sub(mul(e2, mul(yv(1), yv(1))), add(add(yv(0), mul(pv(1), yv(2))), mul(A, yv(3)))),
            sub(mul(e2, mul(yv(2), yv(2))), add(add(yv(0), mul(pv(0), yv(1))), mul(B, yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(mul(A, pv(0)), yv(1))), mul(mul(B, pv(1)), yv(2))))]
gB31CE = add(mul(mul(pv(2), pv(2)), add(add(cube(yv(0)), mul(pv(0), cube(yv(1)))), mul(pv(1), cube(yv(2))))), cube(yv(3)))
def pmul(p, q):
    r = [mp.mpc(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i + j] += x * y
    return r
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def pscale(p, s): return [s * x for x in p]
def peval(p, x):
    v = mp.mpc(0)
    for cf in reversed(p): v = v * x + cf
    return v
def heavy_sols(c, a):
    """the 7 nonzero solutions (y0, y1, y2) of the heavy-triple system (masses 1, c, a)."""
    N = [0, (a * a - 1) * c, a * a, 0, 1]
    D = [a * (a * a + 1), 0, 2 * a]
    Q = [0, c, 1]
    P = padd(padd(pmul(N, N), pscale(pmul(N, D), a)), pscale(pmul(Q, pmul(D, D)), -1))
    while abs(P[-1]) == 0: P.pop()
    roots = mp.polyroots(list(reversed(P)), maxsteps=400, extraprec=400)
    out = []
    for y1 in roots:
        if abs(y1) < mp.mpf(10) ** (-30): continue
        y2 = peval(N, y1) / peval(D, y1); y0 = y1 * y1 - a * y2
        F = lambda y: mp.matrix([y[0]**2 - (c*y[1] + a*y[2]), y[1]**2 - (y[0] + a*y[2]), y[2]**2 - (y[0] + c*y[1])])
        J = lambda y: mp.matrix([[2*y[0], -c, -a], [-1, 2*y[1], -a], [-1, -c, 2*y[2]]])
        y = cm.newton(F, J, [y0, y1, y2])
        out.append([y[0], y[1], y[2]])
    return out
def famA31_start(c, a, A, B):
    out = []
    for (y0, y1, y2) in heavy_sols(c, a):
        q = mp.sqrt(y0 + A * c * y1 + B * a * y2)
        out.append([y0, y1, y2, q]); out.append([y0, y1, y2, -q])
    return out
def famB31_start(c, a, A, B):
    kap = (A + B - 1) ** 2 - 4 * A * B
    if abs(kap) < mp.mpf(10) ** (-20): return []
    Y3 = kap / 2
    return [[(1 - A - B) * Y3 / 2, (A - B - 1) * Y3 / (2 * c), -(A - B + 1) * Y3 / (2 * a), Y3]]

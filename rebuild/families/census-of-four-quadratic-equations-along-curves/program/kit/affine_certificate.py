"""Certificate of all solutions of one class over a box, affine form."""
import os
BASE = os.path.dirname(os.path.abspath(__file__))
import sys, json, math, cmath, itertools, importlib.util, os
import numpy as np
import steps
import mpmath as mp
HERE = BASE
spec = importlib.util.spec_from_file_location('gk', HERE + '/affine_arithmetic.py')
gk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gk)
SC = gk.SC
HALF = SC // 2
mp.mp.dps = 60
S3C = int(mp.nint(mp.sqrt(3) * SC))
S3H = 1

def cst(a, b):
    return ('cst', a, b)

def var(i):
    return ('var', i)

def add(a, b):
    return ('add', a, b)

def sub(a, b):
    return ('sub', a, b)

def mul(a, b):
    return ('mul', a, b)

def conj(a):
    return ('conj', a)
cOne = cst(SC, 0)
cOm = add(cst(-HALF, 0), mul(cst(0, HALF), var(3)))
cOm2 = add(cst(-HALF, 0), mul(cst(0, -HALF), var(3)))

def yv(j):
    return var(4 + j)

def mv(t):
    return var(t)

def cube(e):
    return mul(e, mul(e, e))
gCE = add(add(add(cube(yv(0)), mul(mv(0), cube(yv(1)))), mul(mv(1), cube(yv(2)))), mul(mv(2), cube(yv(3))))
CLASSES = {'11': (cOne, cOne, 'cOne', 'cOne', '1', '1', False), '1w': (cOne, cOm, 'cOne', 'cOm', '1', 'om', False), 'w1': (cOm, cOne, 'cOm', 'cOne', 'om', '1', False), 'ww': (cOm, cOm, 'cOm', 'cOm', 'om', 'om', False), 'ww2': (cOm, cOm2, 'cOm', 'cOm2', 'om', 'om ^ 2', True)}

def coef_values(name, s):
    w = mp.mpc(-0.5, s / 2)
    w2 = mp.mpc(-0.5, -s / 2)
    return {'11': (1, 1), '1w': (1, w), 'w1': (w, 1), 'ww': (w, w), 'ww2': (w, w2)}[name]

def amat(m, a, b):
    z = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (1, 2): 1, (1, 3): a, (2, 3): b}
    mh = [mp.mpf(1), m[0], m[1], m[2]]
    A = mp.matrix(4, 4)
    for i in range(4):
        for j in range(4):
            if i != j:
                A[i, j] = z[min(i, j), max(i, j)] * mh[j]
    return A

def track(A, start, gam):
    x = np.array(start, dtype=complex)
    t, dt = (0.0, 0.02)
    Ax = steps.vector(A)
    while t < 1.0:
        t1 = min(1.0, t + dt)
        Hx = lambda x, t: (1 - t) * gam * np.diag(2 * x) + t * (np.diag(2 * x) - A)
        Ht = lambda x, t: -gam * (x * x - 1) + (x * x - Ax(x))
        H = lambda x, t: (1 - t) * gam * (x * x - 1) + t * (x * x - Ax(x))
        try:
            dx = steps.solve(Hx(x, t), -Ht(x, t))
        except np.linalg.LinAlgError:
            return None
        xp = x + dx * (t1 - t)
        ok = False
        for it in range(10):
            try:
                st = steps.solve(Hx(xp, t1), -H(xp, t1))
            except np.linalg.LinAlgError:
                break
            xp = xp + st
            if np.max(np.abs(st)) < 1e-13 * (1 + np.max(np.abs(xp))):
                ok = True
                break
        if ok and np.max(np.abs(xp - x)) < 0.25 * (1 + np.max(np.abs(x))):
            x, t = (xp, t1)
            dt = min(0.05, dt * 1.6)
        else:
            dt *= 0.5
            if dt < 1e-12:
                return None
    return x

def newton_mp(Am, y0, iters=80):
    y = mp.matrix([mp.mpc(c) for c in y0])
    for it in range(iters):
        F = mp.matrix(4, 1)
        J = mp.matrix(4, 4)
        Ay = Am * y
        for i in range(4):
            F[i] = y[i] ** 2 - Ay[i]
            for j in range(4):
                J[i, j] = (2 * y[i] if i == j else 0) - Am[i, j]
        st = mp.lu_solve(J, -F)
        y = y + st
        if mp.norm(st) < mp.mpf(10) ** (-50) * (1 + mp.norm(y)):
            break
    return y

def solve_all(m, a, b, want):
    Am = amat(m, a, b)
    A = np.array([[complex(Am[i, j]) for j in range(4)] for i in range(4)])
    sols = []
    for gam in (complex(0.8, 0.6), complex(-0.3, 0.95), complex(0.6, -0.8), complex(0.28, 0.96), complex(-0.96, -0.28)):
        for s in itertools.product([1, -1], repeat=4):
            x = track(A, s, gam)
            if x is None or np.max(np.abs(x)) < 1e-09 * (1 + np.max(np.abs(A))):
                continue
            y = newton_mp(Am, x)
            if mp.norm(y) < mp.mpf(10) ** (-30):
                continue
            if all((mp.norm(y - z) > mp.mpf(10) ** (-20) * (1 + mp.norm(y)) for z in sols)):
                sols.append(y)
        if len(sols) >= want:
            break
    return (Am, sols)

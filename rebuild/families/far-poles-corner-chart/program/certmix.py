#!/usr/bin/env python3
"""Part of the program: the classes of sign patterns, the system, one record and its printing."""
import sys, json, math, cmath, itertools, importlib.util, os
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('gk', HERE + '/krawczyk_affine.py')
gk = importlib.util.module_from_spec(spec); spec.loader.exec_module(gk)
SC = gk.SC; HALF = SC // 2
mp.mp.dps = 60
S3C = int(mp.nint(mp.sqrt(3) * SC)); S3H = 1
def cst(a, b): return ('cst', a, b)
def var(i): return ('var', i)
def add(a, b): return ('add', a, b)
def sub(a, b): return ('sub', a, b)
def mul(a, b): return ('mul', a, b)
def conj(a): return ('conj', a)
cOne = cst(SC, 0)
cOm = add(cst(-HALF, 0), mul(cst(0, HALF), var(3)))
cOm2 = add(cst(-HALF, 0), mul(cst(0, -HALF), var(3)))
def yv(j): return var(4 + j)
def mv(t): return var(t)
pv = mv
def cube(e): return mul(e, mul(e, e))
def nsq(j): return mul(yv(j), conj(yv(j)))
def sysF(A, B):   # P1CN.B4.Cert.sysF
    return [sub(mul(yv(0), yv(0)), add(add(mul(mv(0), yv(1)), mul(mv(1), yv(2))), mul(mv(2), yv(3)))),
            sub(mul(yv(1), yv(1)), add(add(yv(0), mul(mv(1), yv(2))), mul(mul(A, mv(2)), yv(3)))),
            sub(mul(yv(2), yv(2)), add(add(yv(0), mul(mv(0), yv(1))), mul(mul(B, mv(2)), yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(mul(A, mv(0)), yv(1))), mul(mul(B, mv(1)), yv(2))))]
gCE = add(add(add(cube(yv(0)), mul(mv(0), cube(yv(1)))), mul(mv(1), cube(yv(2)))), mul(mv(2), cube(yv(3))))
def FB(A, B):     # RegMhR1.Mix.FB
    return [sub(mul(mul(pv(2), pv(2)), mul(yv(0), yv(0))), add(add(mul(pv(0), yv(1)), mul(pv(1), yv(2))), yv(3))),
            sub(mul(mul(pv(2), pv(2)), mul(yv(1), yv(1))), add(add(yv(0), mul(pv(1), yv(2))), mul(A, yv(3)))),
            sub(mul(yv(2), yv(2)), add(add(yv(0), mul(pv(0), yv(1))), mul(B, yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(mul(A, pv(0)), yv(1))), mul(mul(B, pv(1)), yv(2))))]
gBCE = add(add(mul(mul(pv(2), pv(2)), add(cube(yv(0)), mul(pv(0), cube(yv(1))))), mul(pv(1), cube(yv(2)))), cube(yv(3)))
def lbCE(b2): return sub(nsq(0), cst(b2, 0))
def ubCE(K2): return sub(cst(K2, 0), nsq(0))
CLASSES = {'11': (cOne, cOne, 'cOne', 'cOne', False), '1w': (cOne, cOm, 'cOne', 'cOm', False),
           'w1': (cOm, cOne, 'cOm', 'cOne', False), 'ww': (cOm, cOm, 'cOm', 'cOm', False),
           'ww2': (cOm, cOm2, 'cOm', 'cOm2', True)}
def coef(name, s):
    w = mp.mpc(-0.5, s / 2); w2 = mp.mpc(-0.5, -s / 2)
    A, B = {'11': (1, 1), '1w': (1, w), 'w1': (w, 1), 'ww': (w, w), 'ww2': (w, w2)}[name]
    dA = {'11': 0, '1w': 0, 'w1': mp.mpc(0, .5), 'ww': mp.mpc(0, .5), 'ww2': mp.mpc(0, .5)}[name]
    dB = {'11': 0, '1w': mp.mpc(0, .5), 'w1': 0, 'ww': mp.mpc(0, .5), 'ww2': mp.mpc(0, -.5)}[name]
    return A, B, dA, dB
def realify(Jc):
    n = Jc.rows; M = mp.matrix(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            M[i, j] = mp.re(Jc[i, j]); M[i, n + j] = -mp.im(Jc[i, j])
            M[n + i, j] = mp.im(Jc[i, j]); M[n + i, n + j] = mp.re(Jc[i, j])
    return M
def sepA(a, b, h):
    d = gk.asub(a, b); return gk.arad(d, h) < abs(a[0] - b[0])
def form(D, j, im):
    n, k = D['n'], D['k']
    return (D['cR'][j], list(D['V'][j][:k]), D['rR'][j]) if not im else (D['cI'][j], list(D['V'][n + j][:k]), D['rI'][j])
def disjA(D, E): return any(sepA(form(D, j, im), form(E, j, im), D['h']) for j in range(4) for im in (False, True))
def nzA(D, j):
    z = (0, [0] * D['k'], 0); return sepA(form(D, j, False), z, D['h']) or sepA(form(D, j, True), z, D['h'])
def newton(Ffun, Jfun, y, iters=80):
    y = mp.matrix([mp.mpc(v) for v in y])
    for _ in range(iters):
        st = mp.lu_solve(Jfun(y), -Ffun(y)); y = y + st
        if mp.norm(st) < mp.mpf(10) ** (-50) * (1 + mp.norm(y)): break
    return y
def record(D, y, Jc, Fp, slopes, killce_fn, extra):
    Ji = mp.inverse(Jc); dy = -(Ji * Fp)
    D['V'] = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(4)] for j in range(4)] + \
             [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(4)] for j in range(4)]
    Mi = mp.inverse(realify(Jc))
    D['Y'] = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(8)] for a_ in range(8)]
    D['cR'] = [int(mp.nint(SC * mp.re(y[j]))) for j in range(4)]
    D['cI'] = [int(mp.nint(SC * mp.im(y[j]))) for j in range(4)]
    D['rR'] = [1] * 4; D['rI'] = [1] * 4
    okt, worst, r = gk.tune(D, slopes=slopes)
    D['rR'], D['rI'] = r[:4], r[4:]
    okk, wk, _ = gk.kcheckA(D, slopes=slopes)
    Z = gk.zinv(D); okz, wz = gk.zinvOK(D, Z)
    ay = [abs(complex(y[j])) for j in range(4)]
    jn = max(range(4), key=lambda j: ay[j])
    oknz = nzA(D, jn)
    kce, kd = killce_fn(y)
    okp, mg = gk.posA(D, kce)
    oke = [gk.posA(D, e)[0] for e in extra]
    D['Z'] = Z; D['jn'] = jn; D['kill'] = kd
    return {'tune': okt, 'kcheckA': okk, 'zinvOK': okz, 'nzA': oknz, 'kill': okp, 'extra': oke, 'rmax': max(r),
            'y': [[float(mp.re(v)), float(mp.im(v))] for v in y]}
def famA_start(c, A, B):
    out = []
    for k in range(3):
        x0 = mp.cbrt(c * c) * mp.expjpi(mp.mpf(2) * k / 3); x1 = x0 * x0 / c
        for s2 in (1, -1):
            for s3 in (1, -1):
                out.append([x0, x1, s2 * mp.sqrt(x0 + c * x1), s3 * mp.sqrt(x0 + A * c * x1)])
    return out
def famB_start(c, r, A, B):
    k = 1 + A - B
    roots = mp.polyroots([1, 4 * r, 4 * r * r - 2 * A * k, r * k ** 3 - 4 * A * k * r], maxsteps=200, extraprec=200)
    out = []
    for Y2 in roots:
        Y3 = -(Y2 * Y2 + 2 * r * Y2) / k; Y1 = -(r * Y2 + Y3) / c; Y0 = -(r * Y2 + A * Y3)
        if abs(Y2) + abs(Y3) > mp.mpf(10) ** (-20):
            out.append([Y0, Y1, Y2, Y3])
    return out
def lean_li(xs): return '[' + ', '.join('(%d)' % x for x in xs) + ']'
def lean_lli(rows): return '[' + ', '.join(lean_li(rw) for rw in rows) + ']'
def lean_rec(D):
    kill = D['kill']
    return ('  { cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    jn := %d, kill := .g (%d) (%d) }' %
            (lean_li(D['cR']), lean_li(D['cI']), lean_lli([rw[:4] for rw in D['V']]), lean_li(D['rR']), lean_li(D['rI']),
             lean_lli(D['Y']), lean_lli(D['Z']), D['jn'], kill[1], kill[2]))

# tm2_slp_mirror_v3.py: the lists of steps of the zero rows
import os as _os
_H = _os.path.dirname(_os.path.abspath(__file__))
_D = _H + '/../../data'
import json
import math
import sys
from collections import Counter

sys.path.insert(0, _H)
import gk_tm2_v1 as T

SC = T.SC

def tcst(re, im, k):
    return (T.tconst(re, k), T.tconst(im, k))

def cdef(z, Rr, Ri, X):
    k = X.k
    zr = T.cmul(z, tcst(Rr, Ri, k), X)
    one = tcst(SC, 0, k)
    return (T.tsub(one[0], zr[0]), T.tsub(one[1], zr[1]))

def crecip(z, Rr, Ri, X):
    k = X.k
    d = cdef(z, Rr, Ri, X)
    rho = T.mag(d[0], X.h) + T.mag(d[1], X.h)
    one = tcst(SC, 0, k)
    y = T.cmul(tcst(Rr, Ri, k), (T.tadd(one[0], d[0]), T.tadd(one[1], d[1])), X)
    if rho >= SC:
        return None, rho
    ex = -((-((abs(Rr) + abs(Ri)) * rho * rho)) // (SC * (SC - rho))) + 1
    return ((y[0][0], y[0][1], y[0][2], y[0][3] + ex), (y[1][0], y[1][1], y[1][2], y[1][3] + ex)), rho

def crecip2(z, Rr, Ri, X):
    k = X.k
    d = cdef(z, Rr, Ri, X)
    rho = T.mag(d[0], X.h) + T.mag(d[1], X.h)
    if rho >= SC:
        return None, rho
    one = tcst(SC, 0, k)
    d2 = T.cmul(d, d, X)
    s = (T.tadd(T.tadd(one[0], d[0]), d2[0]), T.tadd(T.tadd(one[1], d[1]), d2[1]))
    y = T.cmul(tcst(Rr, Ri, k), s, X)
    ex = -((-((abs(Rr) + abs(Ri)) * rho * rho * rho)) // (SC * SC * (SC - rho))) + 1
    return ((y[0][0], y[0][1], y[0][2], y[0][3] + ex), (y[1][0], y[1][1], y[1][2], y[1][3] + ex)), rho

TIGHT = '--tight' in sys.argv

def tight_tm(mons, pc0, h0, q, h, r):
    from fractions import Fraction as Fr
    co = {}
    for i, j, c in mons:
        co[(i, j)] = co.get((i, j), 0) + int(c)
    c0 = co.get((0, 0), 0)
    l0, l1 = co.get((1, 0), 0), co.get((0, 1), 0)
    Q00, Q01, Q11 = co.get((2, 0), 0), co.get((1, 1), 0), co.get((0, 2), 0)
    d0, d1 = q[0] - pc0[0], q[1] - pc0[1]
    c = Fr(c0) + Fr(l0 * d0 + l1 * d1, SC) + Fr(Q00 * d0 * d0 + Q01 * d0 * d1 + Q11 * d1 * d1, SC * SC)
    lin = [Fr(l0) + Fr(2 * Q00 * d0 + Q01 * d1, SC), Fr(l1) + Fr(Q01 * d0 + 2 * Q11 * d1, SC)]
    ci = round(c)
    li = [round(x) for x in lin]
    err = abs(c - ci) + sum(abs(lin[t] - li[t]) * h[t] / SC for t in range(2))
    e = int(err) + 2 + int(r)
    return (ci, li, {(0, 0): Q00, (0, 1): Q01, (1, 1): Q11}, e)

RECIP = crecip2 if '--rcp2' in sys.argv else crecip

def rcen(z):
    a, b = z[0][0], z[1][0]
    den = a * a + b * b
    if den == 0:
        return 0, 0
    return (SC * SC * a) // den, (-(SC * SC * b)) // den

def ceval(tree, env, X):
    t = tree[0]
    k = X.k
    if t == 'var':
        return env[tree[1]]
    if t == 'cst':
        return tcst(tree[1] * SC, 0, k)
    if t == 'neg':
        a = ceval(tree[1], env, X)
        return (T.tneg(a[0]), T.tneg(a[1]))
    if t == 'conj':
        a = ceval(tree[1], env, X)
        return (a[0], T.tneg(a[1]))
    a = ceval(tree[1], env, X)
    b = ceval(tree[2], env, X)
    if t == 'add':
        return (T.tadd(a[0], b[0]), T.tadd(a[1], b[1]))
    if t == 'sub':
        return (T.tsub(a[0], b[0]), T.tsub(a[1], b[1]))
    if t == 'mul':
        return T.cmul(a, b, X)
    raise ValueError(t)

def run(prog, d, pc, h, scales, stop_name=None):
    k, n = 2, 6
    X = T.Ctx(k, h)
    pc0 = [int(x) for x in d['pc']]
    cR = [int(x) for x in d['cR']] if not TIGHT else None
    cI = [int(x) for x in d['cI']] if not TIGHT else None
    rR = [int(x) for x in d['rR']]
    rI = [int(x) for x in d['rI']]
    V = [[int(x) for x in row] for row in d['V']] if not TIGHT else None
    dl = [pc[t] - pc0[t] for t in range(k)]
    env = {}
    for t in range(k):
        env[t] = ((pc[t], [SC if s == t else 0 for s in range(k)], {p: 0 for p in T.pairs(k)}, 0), T.tconst(0, k))
    for j in range(n):
        if TIGHT:
            env[k + j] = (tight_tm(d['P'][j], pc0, [int(x) for x in d['h']], pc, h, rR[j]),
                          tight_tm(d['P'][n + j], pc0, [int(x) for x in d['h']], pc, h, rI[j]))
            continue
        shR = sum(V[j][t] * dl[t] for t in range(k))
        shI = sum(V[n + j][t] * dl[t] for t in range(k))
        env[k + j] = ((cR[j] + shR // SC, [V[j][t] for t in range(k)], {p: 0 for p in T.pairs(k)}, rR[j] + 2),
                      (cI[j] + shI // SC, [V[n + j][t] for t in range(k)], {p: 0 for p in T.pairs(k)}, rI[j] + 2))
    if TIGHT and d.get('chart') == 'huge':
        iw = RECIP(env[3], *rcen(env[3]), X)[0]
        if iw is None:
            return ('fail', 3, 'hugeT', 0)
        env[4] = T.cmul(env[4], iw, X)
        env[7] = T.cmul(env[7], iw, X)
        env[3] = iw
    for i in range(8, prog['N0']):
        env[i] = tcst(0, 0, k)
    for i, e in zip((21, 22, 23), scales):
        env[i] = tcst(2 ** (80 - e), 0, k)
    for st in prog['steps']:
        s = st['slot']
        if st['kind'] == 'ce':
            env[s] = ceval(st['x'], env, X)
        else:
            z = env[st['x']]
            Rr, Ri = rcen(z)
            r, rho = RECIP(z, Rr, Ri, X)
            if r is None:
                return ('fail', s, st['name'], rho)
            env[s] = r
        if stop_name and st['name'] == stop_name:
            return ('stop', env[s])
    return ('ok', env)

def split_e(E):
    if E <= 0:
        return [E, 0, 0]
    out = []
    for _ in range(3):
        p = min(50, E)
        out.append(p)
        E -= p
    if E > 0:
        out[2] += E
    return out

def main():
    prog = json.load(open(sys.argv[1]))
    L = open(sys.argv[2]).read().split('\n')
    lines = [int(x) for x in sys.argv[3].split(',')]
    fracs = [tuple(int(y) for y in x.split('x')) if 'x' in x else (int(x), int(x)) for x in sys.argv[4].split(',')]
    den = 'den'
    kgn = 'KG'
    for a in sys.argv:
        if a.startswith('--den='):
            den = a.split('=')[1]
    show = '--show' in sys.argv
    for li in lines:
        d = json.loads(L[li])
        h0 = [int(x) for x in d['h']]
        pc0 = [int(x) for x in d['pc']]
        E = None
        for frs in [(1, 1)] + sorted(fracs)[::-1]:
            r0 = run(prog, d, pc0, [h0[0] // frs[0], h0[1] // frs[1]], [0, 0, 0], stop_name=den)
            if r0[0] == 'stop':
                z = r0[1]
                mg = math.hypot(z[0][0], z[1][0]) / SC
                E = int(round(math.log2(mg))) if mg > 0 else 0
                break
        sc = split_e(E if E is not None else 0)
        for a in sys.argv:
            if a.startswith('--scale='):
                sc = [int(x) for x in a.split('=')[1].split(',')]
        for fr in fracs:
            h = [h0[0] // fr[0], h0[1] // fr[1]]
            res = Counter()
            kgdev = []
            rhos = []
            for i in range(fr[0]):
                for j in range(fr[1]):
                    pc = [pc0[0] + (2 * i + 1 - fr[0]) * h0[0] // fr[0], pc0[1] + (2 * j + 1 - fr[1]) * h0[1] // fr[1]]
                    r = run(prog, d, pc, h, sc)
                    if r[0] == 'ok':
                        res['ok'] += 1
                        z = r[1][[st['slot'] for st in prog['steps'] if st['name'] == kgn][0]]
                        c = math.hypot(z[0][0], z[1][0])
                        dv = T.linmag(z[0], h) + T.quadmag(z[0], h) + z[0][3] + T.linmag(z[1], h) + T.quadmag(z[1], h) + z[1][3]
                        kgdev.append(dv / c if c else float('inf'))
                    else:
                        res['%s@%d' % (r[2], r[1])] += 1
                        rhos.append(r[3] / SC)
            kgs = ('KG dev/|c| max %.3e' % max(kgdev)) if kgdev else ''
            rs = (' fail rho/SC min %.3g max %.3g' % (min(rhos), max(rhos))) if rhos else ''
            print('line %d root %s frac %dx%d scale %s: %s %s%s' % (li, d.get('root'), fr[0], fr[1], sc, dict(res), kgs, rs), flush=True)

main()

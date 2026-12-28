#!/usr/bin/env python3

import math
import sys
sys.set_int_max_str_digits(0)
SC = 1 << 80
MON10 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
IX = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

def ga(z, w):
    return (z[0] + w[0], z[1] + w[1])

def gm(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])

def nb(z):
    a, b = abs(z[0]), abs(z[1])
    if a <= b:
        return b + 61 * a // 256 + 1 if 2 * a <= b else (211 * b + 152 * a) // 256 + 1
    return a + 61 * b // 256 + 1 if 2 * b <= a else (211 * a + 152 * b) // 256 + 1

def dv(n, z):
    return (z[0] // n, z[1] // n)

class Q2:
    __slots__ = ('c', 'l', 'm', 'r')

    def __init__(s, c, l=((0, 0),) * 3, m=((0, 0),) * 6, r=0):
        s.c, s.l, s.m, s.r = c, tuple(l), tuple(m), r

    def ln(s):
        return sum(map(nb, s.l))

    def mn(s):
        return sum(map(nb, s.m))

    def rest(s):
        return s.ln() + s.mn() + s.r

    def hi(s):
        return nb(s.c) + s.rest()

    def __add__(s, o):
        return Q2(ga(s.c, o.c), [ga(p, q) for p, q in zip(s.l, o.l)], [ga(p, q) for p, q in zip(s.m, o.m)], s.r + o.r)

    def __neg__(s):
        n = lambda z: (-z[0], -z[1])
        return Q2(n(s.c), [n(p) for p in s.l], [n(p) for p in s.m], s.r)

    def __mul__(x, y):
        c = dv(SC, gm(x.c, y.c))
        l = [dv(SC, ga(gm(x.c, y.l[i]), gm(x.l[i], y.c))) for i in range(3)]
        m = []
        for k, (i, j) in enumerate(IX):
            t = gm(x.l[i], y.l[j]) if i == j else ga(gm(x.l[i], y.l[j]), gm(x.l[j], y.l[i]))
            m.append(dv(SC, ga(ga(gm(x.c, y.m[k]), gm(x.m[k], y.c)), t)))
        a, b, A, B = x.ln(), x.mn(), y.ln(), y.mn()
        r = (a * B + b * A + b * B + (nb(x.c) + a + b) * y.r + (nb(y.c) + A + B) * x.r + x.r * y.r) // SC + 21
        return Q2(c, l, m, r)

def cst(a, b):
    return Q2((a, b))

def half(x, i, pos):
    sg = (lambda z: z) if pos else (lambda z: (-z[0], -z[1]))
    K = {ij: k for k, ij in enumerate(IX)}
    kk = lambda a, b: K[(min(a, b), max(a, b))]
    l, m = list(x.l), list(x.m)
    d = kk(i, i)
    c = ga(x.c, dv(4, ga(ga(sg(l[i]), sg(l[i])), m[d])))
    nl, nm = list(l), list(m)
    nl[i] = dv(2, ga(l[i], sg(m[d])))
    nm[d] = dv(4, m[d])
    for j in range(3):
        if j != i:
            k = kk(i, j)
            nl[j] = ga(l[j], dv(2, sg(m[k])))
            nm[k] = dv(2, m[k])
    return Q2(c, nl, nm, x.r + 14)

def monos(D):
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]

def dec(w, wd, n):
    out, m = [], (1 << wd) - 1
    for _ in range(n):
        f = w & m
        out.append(-(f >> 1) if f & 1 else f >> 1)
        w >>= wd
    assert w == 0
    return out

def forms(C):

    assert C['N'] == 18 and C['SDATA'] == 64 and C['row_ok'] is True
    f, wd, ts = 1 << 16, C['wd'], None
    for D in range(2, 13):
        if monos(D)[:10] == MON10 and D == C.get('DC', C.get('D', 6)):
            ts = monos(D)
    ts = ts or monos(6)
    cp, hp = [], []
    for t, c in enumerate(C['pcs']):
        e = {tuple(m): int(v) for m, v in c}
        cp.append(e[(0, 0, 0)])
        hp.append(e[tuple(1 if i == t else 0 for i in range(3))])
    F = [Q2((f * cp[b], 0), [(f * hp[b], 0) if k == b else (0, 0) for k in range(3)]) for b in range(3)]
    rin = [int(x) for x in C['rinN']]
    for j in range(18):
        st = C['cen_st'][j]
        re, im = dec(int(st[0][0]), wd, len(ts)), dec(int(st[0][1]), wd, len(ts))
        g = [(f * a, f * b) for a, b in zip(re, im)]
        F.append(Q2(g[0], g[1:4], g[4:10], f * (sum(map(abs, re[10:])) + sum(map(abs, im[10:])) + rin[j] + rin[18 + j])))
    return F, cp, hp

def oadd(a, b):
    return b if a is None else (a if b is None else a + b)

def oscale(x, b):
    return None if b is None else x * b

def ohi(x):
    return 0 if x is None else x.hi()

def slot(J, v):
    return v - 6 if v < J else v - 7

def envW(F, J):
    e = {v: (F[v], None, None) for v in range(6)}
    for v in range(6, 11):
        e[v] = (F[v], cst(SC, 0), None) if v == J else (F[v], F[11 + slot(J, v)], F[15 + slot(J, v)])
    return e

def rcT(z, x):
    zq = cst(*z)
    a, b, c = x
    a1 = oadd(a, oscale(zq, b))
    return (oadd(a1, oscale(zq * zq, c)), oadd(b, oscale(zq + zq, c)), c)

def rad(rho, x):
    return x[0].rest() + (ohi(x[1]) * rho // SC + 1) + (ohi(x[2]) * rho * rho // SC // SC + 2)

def rootB(rho, p, q):
    return p.hi() * rho * SC + q.hi() * SC * SC < rho * rho * rho

def rootR(p, q):

    a, b = p.hi(), q.hi()
    lo, hi = 0, max(SC, a + b) + SC
    while hi - lo > 1 << 40:
        m = (lo + hi) // 2
        if a * m * SC + b * SC * SC < m * m * m:
            hi = m
        else:
            lo = m
    rho = hi + hi // 300 + 1
    assert rootB(rho, p, q)
    return rho

def eBig(rho, zs, p, q):

    z0, z1, z2 = zs
    n = lambda z: (-z[0], -z[1])
    s1 = ga(ga(z0, z1), z2)
    s2 = ga(ga(gm(z0, z1), gm(z0, z2)), gm(z1, z2))
    s3 = gm(gm(z0, z1), z2)
    a2 = p.rest() + nb(ga((SC * p.c[0], SC * p.c[1]), n(s2))) // SC + 1
    a3 = q.rest() + nb(ga((SC * SC * q.c[0], SC * SC * q.c[1]), s3)) // SC // SC + 2
    return nb(s1) * rho * rho + a2 * rho * SC + a3 * SC * SC

def icbrt(n):
    x = 1 << ((n.bit_length() + 2) // 3 + 1)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    return x

def gdist(zs, i, j):
    return math.isqrt((zs[i][0] - zs[j][0]) ** 2 + (zs[i][1] - zs[j][1]) ** 2)

OTH = {0: (1, 2), 1: (0, 2), 2: (0, 1)}

def locate(rho, zs, p, q):

    E = eBig(rho, zs, p, q)
    dl = icbrt(E) + 1
    assert E < dl ** 3
    ds = []
    for i in range(3):
        j, k = OTH[i]
        a, b = gdist(zs, i, j) - dl, gdist(zs, i, k) - dl
        d2 = -(-E // (a * b)) if a > 0 and b > 0 else dl
        ds.append(min(dl, d2))
    return dl, ds

def polyroots(p, q):

    import cmath
    P, Q = complex(p), complex(q)
    if abs(P) + abs(Q) < 1e-30:
        return [0j, 1e-12 + 0j, -1e-12 + 0j]
    d = cmath.sqrt(Q * Q / 4 + P * P * P / 27)
    u = max((-Q / 2 + d, -Q / 2 - d), key=abs)
    u = u ** (1 / 3)
    w = complex(-0.5, math.sqrt(3) / 2)
    out = []
    for k in range(3):
        a = u * w ** k
        t = a - P / (3 * a) if abs(a) > 0 else 0j
        for _ in range(4):
            g = 3 * t * t + P
            if abs(g) > 1e-9:
                t = t - (t * t * t + P * t + Q) / g
        out.append(t)
    return out

def toz(t):
    return (round(t.real * SC), round(t.imag * SC))

def up96(c, r):

    return (65536 * c[0], 65536 * c[1], 65536 * r)

def rd_one(F, J, rho):
    e = envW(F, J)
    return dict(hF=[up96(e[v][0].c, rad(rho, e[v])) for v in range(6, 11)], U0=up96(F[3].c, F[3].rest()), U1=up96(F[4].c, F[4].rest()))

def idm(x, y):
    return (dv(SC, gm(x[0], y[0])), (nb(x[0]) * y[1] + nb(y[0]) * x[1] + x[1] * y[1]) // SC + 3)

def idv(x, T, T2):
    a = (x[0].c, x[0].rest())
    for o, t in ((x[1], T), (x[2], T2)):
        if o is not None:
            m = idm((o.c, o.rest()), t)
            a = (ga(a[0], m[0]), a[1] + m[1])
    return a

def rd_at(F, J, z, d):

    e, T = envW(F, J), (z, d)
    T2 = idm(T, T)
    y = [idv(e[v], T, T2) for v in range(6, 11)]
    return dict(hF=[up96(v[0], v[1]) for v in y], U0=up96(F[3].c, F[3].rest()), U1=up96(F[4].c, F[4].rest()))

MP = (65536, 65536, 4194304)

def clip(F, box):

    TC, TH = [], []
    for b in range(3):
        lo, hi = MP[b] * (F[b].c[0] - F[b].rest()), MP[b] * (F[b].c[0] + F[b].rest())
        r0, r1 = box[0][b] - box[1][b], box[0][b] + box[1][b]
        lo, hi = max(lo, r0), min(hi, r1)
        if lo > hi:
            return None
        if (lo + hi) % 2:
            hi += 1
        TC.append((lo + hi) // 2)
        TH.append((hi - lo) // 2)
    return TC, TH

def parts(F, J, box):

    pb = clip(F, box)
    if pb is None:
        return None
    p, q = F[19], F[20]
    rho = rootR(p, q)
    one = rd_one(F, J, rho)
    w1 = max(x[2] for x in one['hF'])
    c = lambda x: complex(x.c[0] / SC, x.c[1] / SC)
    zs = [toz(t) for t in polyroots(c(p), c(q))]
    zs[2] = (-zs[0][0] - zs[1][0], -zs[0][1] - zs[1][1])
    dl, ds = locate(rho, zs, p, q)
    three = [rd_at(F, J, zs[i], ds[i]) for i in range(3)]
    w3 = max(x[2] for t in three for x in t['hF'])
    if 5 * w3 <= 4 * w1:
        return dict(TC=pb[0], TH=pb[1], rho=rho, dl=dl, zs=zs, ds=ds, parts=three, w=w3)
    return dict(TC=pb[0], TH=pb[1], rho=rho, dl=None, zs=None, ds=None, parts=[one], w=w1)

def nodes(F, J, box, split=(), rmax=None, dmax=0, path=''):

    x = parts(F, J, box)
    if x is None:
        return ('v', path)
    if path in split or (rmax is not None and len(path) < dmax and x['w'] > rmax):
        best = None
        for i in range(3):
            k = [[half(f, i, pos) for f in F] for pos in (False, True)]
            w = max((y['w'] for y in (parts(g, J, box) for g in k) if y is not None), default=0)
            if best is None or w < best[0]:
                best = (w, i, k)
        _, i, k = best
        return ('n', i, nodes(k[0], J, box, split, rmax, dmax, path + '0'), nodes(k[1], J, box, split, rmax, dmax, path + '1'))
    return ('l', path, x)

def leaves(t):
    if t[0] == 'n':
        return leaves(t[2]) + leaves(t[3])
    return [t] if t[0] == 'l' else []

def region_box(lo, hi):

    RC, RH = [], []
    for a, b in zip(lo, hi):
        a, b = a * (1 << 96), b * (1 << 96)
        assert a.denominator == 1 and b.denominator == 1
        a, b = int(a), int(b)
        assert (a + b) % 2 == 0, 'the middle of the box is not on the grid 2^-96'
        RC.append((a + b) // 2)
        RH.append((b - a) // 2)
    return RC, RH

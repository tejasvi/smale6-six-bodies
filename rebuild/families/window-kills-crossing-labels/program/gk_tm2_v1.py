#!/usr/bin/env python3
"""Products of Taylor models of degree two in exact whole numbers, as the Lean definitions compute them."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gk_aa_v1 as GA
SC = GA.SC

def cdiv(a, b):
    return -(-a // b)

def pairs(k):
    return [(s, t) for s in range(k) for t in range(s, k)]

def tconst(x, k):
    return (x, [0] * k, {p: 0 for p in pairs(k)}, 0)

def linmag(T, h):
    return cdiv(sum((abs(lt) * ht for lt, ht in zip(T[1], h))), SC)

def quadmag(T, h):
    return cdiv(sum((abs(q) * h[s] * h[t] for (s, t), q in T[2].items())), SC * SC)

def mag(T, h):
    return abs(T[0]) + linmag(T, h) + quadmag(T, h) + T[3]

def tadd(a, b):
    return (a[0] + b[0], [x + y for x, y in zip(a[1], b[1])], {p: a[2][p] + b[2][p] for p in a[2]}, a[3] + b[3])

def tneg(a):
    return (-a[0], [-x for x in a[1]], {p: -v for p, v in a[2].items()}, a[3])

def tsub(a, b):
    return tadd(a, tneg(b))

class Ctx:

    def __init__(self, k, h):
        self.k = k
        self.h = h
        self.P = pairs(k)
        self.hsum = sum((cdiv(ht, SC) + 1 for ht in h))
        self.qsum = sum((cdiv(h[s] * h[t], SC * SC) + 1 for s, t in self.P))
        self.more = 1 + self.hsum + self.qsum
        self.plain = SC == 1 << 80 and len(h) == k and k in (2, 3, 4)
        self.hh = tuple((h[s] * h[t] for s, t in self.P)) if self.plain else None
        self.seen = {}
        self.open = {2: open2, 3: open3, 4: open4}.get(k)

    def opened(self, a):
        """the model a written out; kept, for most models stand in several products"""
        o = self.seen.get(id(a))
        if o is None:
            o = self.seen[id(a)] = (a, self.open(a, self.h, self.hh))
        return o[1]

def tmul(a, b, X):
    k, h = (X.k, X.h)
    c = a[0] * b[0] // SC
    l = [(a[0] * b[1][t] + b[0] * a[1][t]) // SC for t in range(k)]
    Q = {}
    for s, t in X.P:
        ll = a[1][s] * b[1][t] + (a[1][t] * b[1][s] if s != t else 0)
        Q[s, t] = (a[0] * b[2][s, t] + b[0] * a[2][s, t] + ll) // SC
    la, lb = (linmag(a, h), linmag(b, h))
    qa, qb = (quadmag(a, h), quadmag(b, h))
    ea, eb = (a[3], b[3])
    rest = abs(a[0]) * eb + abs(b[0]) * ea + (la + qa + ea) * (lb + qb + eb) - la * lb
    e = cdiv(rest, SC) + 1 + X.hsum + X.qsum
    return (c, l, Q, e)

P00, P01, P02, P03, P11, P12, P13, P22, P23, P33 = (0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)

def open2(a, h, hh):
    """a model in 2 letters written out, with the sizes of its linear and quadratic part over the box (rounded up)"""
    c, l, Q, e = a
    l0, l1 = l
    q00, q01, q11 = (Q[P00], Q[P01], Q[P11])
    u = -(-(abs(l0) * h[0] + abs(l1) * h[1]) >> 80)
    v = -(-(abs(q00) * hh[0] + abs(q01) * hh[1] + abs(q11) * hh[2]) >> 160)
    return (c, l0, l1, q00, q01, q11, e, abs(c), u, u + v + e)

def mul2(a, b, more):
    c, l0, l1, q00, q01, q11, e, ac, u, s = a
    d, m0, m1, r00, r01, r11, f, ad, v, t = b
    return (c * d >> 80, c * m0 + d * l0 >> 80, c * m1 + d * l1 >> 80, c * r00 + d * q00 + l0 * m0 >> 80, c * r01 + d * q01 + l0 * m1 + l1 * m0 >> 80, c * r11 + d * q11 + l1 * m1 >> 80, -(-(ac * f + ad * e + s * t - u * v) >> 80) + more)

def open3(a, h, hh):
    """a model in 3 letters written out, with the sizes of its linear and quadratic part over the box (rounded up)"""
    c, l, Q, e = a
    l0, l1, l2 = l
    q00, q01, q02, q11, q12, q22 = (Q[P00], Q[P01], Q[P02], Q[P11], Q[P12], Q[P22])
    u = -(-(abs(l0) * h[0] + abs(l1) * h[1] + abs(l2) * h[2]) >> 80)
    v = -(-(abs(q00) * hh[0] + abs(q01) * hh[1] + abs(q02) * hh[2] + abs(q11) * hh[3] + abs(q12) * hh[4] + abs(q22) * hh[5]) >> 160)
    return (c, l0, l1, l2, q00, q01, q02, q11, q12, q22, e, abs(c), u, u + v + e)

def mul3(a, b, more):
    c, l0, l1, l2, q00, q01, q02, q11, q12, q22, e, ac, u, s = a
    d, m0, m1, m2, r00, r01, r02, r11, r12, r22, f, ad, v, t = b
    return (c * d >> 80, c * m0 + d * l0 >> 80, c * m1 + d * l1 >> 80, c * m2 + d * l2 >> 80, c * r00 + d * q00 + l0 * m0 >> 80, c * r01 + d * q01 + l0 * m1 + l1 * m0 >> 80, c * r02 + d * q02 + l0 * m2 + l2 * m0 >> 80, c * r11 + d * q11 + l1 * m1 >> 80, c * r12 + d * q12 + l1 * m2 + l2 * m1 >> 80, c * r22 + d * q22 + l2 * m2 >> 80, -(-(ac * f + ad * e + s * t - u * v) >> 80) + more)

def open4(a, h, hh):
    """a model in 4 letters written out, with the sizes of its linear and quadratic part over the box (rounded up)"""
    c, l, Q, e = a
    l0, l1, l2, l3 = l
    q00, q01, q02, q03, q11, q12, q13, q22, q23, q33 = (Q[P00], Q[P01], Q[P02], Q[P03], Q[P11], Q[P12], Q[P13], Q[P22], Q[P23], Q[P33])
    u = -(-(abs(l0) * h[0] + abs(l1) * h[1] + abs(l2) * h[2] + abs(l3) * h[3]) >> 80)
    v = -(-(abs(q00) * hh[0] + abs(q01) * hh[1] + abs(q02) * hh[2] + abs(q03) * hh[3] + abs(q11) * hh[4] + abs(q12) * hh[5] + abs(q13) * hh[6] + abs(q22) * hh[7] + abs(q23) * hh[8] + abs(q33) * hh[9]) >> 160)
    return (c, l0, l1, l2, l3, q00, q01, q02, q03, q11, q12, q13, q22, q23, q33, e, abs(c), u, u + v + e)

def mul4(a, b, more):
    c, l0, l1, l2, l3, q00, q01, q02, q03, q11, q12, q13, q22, q23, q33, e, ac, u, s = a
    d, m0, m1, m2, m3, r00, r01, r02, r03, r11, r12, r13, r22, r23, r33, f, ad, v, t = b
    return (c * d >> 80, c * m0 + d * l0 >> 80, c * m1 + d * l1 >> 80, c * m2 + d * l2 >> 80, c * m3 + d * l3 >> 80, c * r00 + d * q00 + l0 * m0 >> 80, c * r01 + d * q01 + l0 * m1 + l1 * m0 >> 80, c * r02 + d * q02 + l0 * m2 + l2 * m0 >> 80, c * r03 + d * q03 + l0 * m3 + l3 * m0 >> 80, c * r11 + d * q11 + l1 * m1 >> 80, c * r12 + d * q12 + l1 * m2 + l2 * m1 >> 80, c * r13 + d * q13 + l1 * m3 + l3 * m1 >> 80, c * r22 + d * q22 + l2 * m2 >> 80, c * r23 + d * q23 + l2 * m3 + l3 * m2 >> 80, c * r33 + d * q33 + l3 * m3 >> 80, -(-(ac * f + ad * e + s * t - u * v) >> 80) + more)

def cmul(z, w, X):
    """the product of two complex models: four real products, every division rounded as in the Lean definition"""
    if not X.plain:
        return (tsub(tmul(z[0], w[0], X), tmul(z[1], w[1], X)), tadd(tmul(z[0], w[1], X), tmul(z[1], w[0], X)))
    more = X.more
    if X.k == 4:
        a, b, c, d = (X.opened(z[0]), X.opened(z[1]), X.opened(w[0]), X.opened(w[1]))
        p, q, r, s = (mul4(a, c, more), mul4(b, d, more), mul4(a, d, more), mul4(b, c, more))
        return ((p[0] - q[0], [p[1] - q[1], p[2] - q[2], p[3] - q[3], p[4] - q[4]], {P00: p[5] - q[5], P01: p[6] - q[6], P02: p[7] - q[7], P03: p[8] - q[8], P11: p[9] - q[9], P12: p[10] - q[10], P13: p[11] - q[11], P22: p[12] - q[12], P23: p[13] - q[13], P33: p[14] - q[14]}, p[15] + q[15]),
                (r[0] + s[0], [r[1] + s[1], r[2] + s[2], r[3] + s[3], r[4] + s[4]], {P00: r[5] + s[5], P01: r[6] + s[6], P02: r[7] + s[7], P03: r[8] + s[8], P11: r[9] + s[9], P12: r[10] + s[10], P13: r[11] + s[11], P22: r[12] + s[12], P23: r[13] + s[13], P33: r[14] + s[14]}, r[15] + s[15]))
    if X.k == 3:
        a, b, c, d = (X.opened(z[0]), X.opened(z[1]), X.opened(w[0]), X.opened(w[1]))
        p, q, r, s = (mul3(a, c, more), mul3(b, d, more), mul3(a, d, more), mul3(b, c, more))
        return ((p[0] - q[0], [p[1] - q[1], p[2] - q[2], p[3] - q[3]], {P00: p[4] - q[4], P01: p[5] - q[5], P02: p[6] - q[6], P11: p[7] - q[7], P12: p[8] - q[8], P22: p[9] - q[9]}, p[10] + q[10]),
                (r[0] + s[0], [r[1] + s[1], r[2] + s[2], r[3] + s[3]], {P00: r[4] + s[4], P01: r[5] + s[5], P02: r[6] + s[6], P11: r[7] + s[7], P12: r[8] + s[8], P22: r[9] + s[9]}, r[10] + s[10]))
    a, b, c, d = (X.opened(z[0]), X.opened(z[1]), X.opened(w[0]), X.opened(w[1]))
    p, q, r, s = (mul2(a, c, more), mul2(b, d, more), mul2(a, d, more), mul2(b, c, more))
    return ((p[0] - q[0], [p[1] - q[1], p[2] - q[2]], {P00: p[3] - q[3], P01: p[4] - q[4], P11: p[5] - q[5]}, p[6] + q[6]),
            (r[0] + s[0], [r[1] + s[1], r[2] + s[2]], {P00: r[3] + s[3], P01: r[4] + s[4], P11: r[5] + s[5]}, r[6] + s[6]))

def ceval(e, env, X, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    k = X.k
    if t == 'cst':
        r = (tconst(e[1], k), tconst(e[2], k))
    elif t == 'var':
        r = env(e[1])
    elif t == 'add':
        a = ceval(e[1], env, X, memo)
        b = ceval(e[2], env, X, memo)
        r = (tadd(a[0], b[0]), tadd(a[1], b[1]))
    elif t == 'sub':
        a = ceval(e[1], env, X, memo)
        b = ceval(e[2], env, X, memo)
        r = (tsub(a[0], b[0]), tsub(a[1], b[1]))
    elif t == 'mul':
        r = cmul(ceval(e[1], env, X, memo), ceval(e[2], env, X, memo), X)
    elif t == 'neg':
        a = ceval(e[1], env, X, memo)
        r = (tneg(a[0]), tneg(a[1]))
    elif t == 'conj':
        a = ceval(e[1], env, X, memo)
        r = (a[0], tneg(a[1]))
    else:
        raise ValueError(t)
    memo[key] = (e, r)
    return r

def parts(D, slopes):
    k, n = (D['k'], D['n'])
    N = k + n
    X = Ctx(k, D['h'])
    P = X.P
    W = D.get('W')

    def par(t):
        lin = [SC if s == t else 0 for s in range(k)]
        return ((D['pc'][t], lin, {p: 0 for p in P}, 0), tconst(0, k))

    def unk(j, withr):
        Qr = dict(W[j]) if W else {p: 0 for p in P}
        Qi = dict(W[n + j]) if W else {p: 0 for p in P}
        return ((D['cR'][j], list(D['V'][j][:k]), Qr, D['rR'][j] if withr else 0), (D['cI'][j], list(D['V'][n + j][:k]), Qi, D['rI'][j] if withr else 0))

    def envC(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k, False)
        return (tconst(0, k), tconst(0, k))

    def envX(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k, True)
        return (tconst(0, k), tconst(0, k))

    def envS(t):
        return envX(t) if t < N else envX(t - N)
    memoC = {}
    Rc = [ceval(D['F'][i], envC, X, memoC) for i in range(n)]
    memoS = {}
    Sc = [[ceval(slopes[i][j], envS, X, memoS) for j in range(n)] for i in range(n)]

    def frv(a):
        return Rc[a][0] if a < n else Rc[a - n][1]

    def srv(a, b):
        if a < n:
            return Sc[a][b][0] if b < n else tneg(Sc[a][b - n][1])
        return Sc[a - n][b][1] if b < n else Sc[a - n][b - n][0]
    m2 = 2 * n
    S = [[srv(c, b) for b in range(m2)] for c in range(m2)]
    Fr = [frv(c) for c in range(m2)]

    def yt(a, c):
        return (D['Y'][a][c], [D['Y1'][t][a][c] for t in range(k)], {p: 0 for p in P}, 0)
    YFm, Mm = ([], [])
    for a in range(m2):
        acc = tconst(0, k)
        for c in range(m2):
            acc = tadd(acc, tmul(yt(a, c), Fr[c], X))
        YFm.append(mag(acc, X.h))
        row = []
        for b in range(m2):
            s = tconst(0, k)
            for c in range(m2):
                s = tadd(s, tmul(yt(a, c), S[c][b], X))
            m_ = tsub(tconst(SC if a == b else 0, k), s)
            row.append(mag(m_, X.h))
        Mm.append(row)
    return (YFm, Mm)

def kcheck(D, slopes):
    n = D['n']
    m2 = 2 * n
    YFm, Mm = parts(D, slopes)
    r = list(D['rR']) + list(D['rI'])
    worst = 0.0
    ok = True
    for a in range(m2):
        lhs = YFm[a] * SC + sum((Mm[a][b] * r[b] for b in range(m2)))
        rhs = r[a] * SC
        if not lhs < rhs:
            ok = False
        worst = max(worst, lhs / rhs)
    ok = ok and all((x > 0 for x in r))
    return (ok, worst)

def tune(D, slopes, iters=40, grow=1.25):
    n = D['n']
    m2 = 2 * n
    r = [1] * m2
    worst = None
    for it in range(iters):
        D['rR'], D['rI'] = (r[:n], r[n:])
        YFm, Mm = parts(D, slopes)
        T = [YFm[a] * SC + sum((Mm[a][b] * r[b] for b in range(m2))) for a in range(m2)]
        worst = max((T[a] / (r[a] * SC) for a in range(m2)))
        if all((T[a] < r[a] * SC for a in range(m2))):
            return (True, worst, r)
        if it >= 8 and worst > 1000000.0:
            return (False, worst, r)
        r = [max(r[a], int(grow * 1000) * T[a] // (1000 * SC) + 1) for a in range(m2)]
    return (False, worst, r)

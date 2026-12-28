#!/usr/bin/env python3
"""gk_tm2_v1.py:
HA1.GK.KrawAA; same scale SC = 2^80, same CE trees and slope3 from gk_aa_v1, same KDataA layout plus affine-Y data).

TM2 number (real), k parameters with deviations |q_t| <= h_t / SC:
    T = (c, l, Q, e):  value = c/SC + sum_t (l_t/SC) q_t + sum_{s<=t} (Q_st/SC) q_s q_t + eps,   |eps| <= e/SC.
  Q is stored as a dict over pairs (s, t) with s <= t. All Ints. Centre / linear / quadratic parts are computed with floor division and
  every rounding error, all cubic and quartic terms and all error products go into e (outward, ceil).
Complex numbers: pairs (re, im) of TM2.
Krawczyk (as KrawAA, but every quantity a TM2 and the preconditioner AFFINE: Y(q) = Y0 + sum_t q_t Y1_t):
    row a OK  iff  mag(YF_a) * SC + sum_b mag(M_ab) * r_b < r_a * SC,
    YF = Y(q) F(c(q)),  M = I - Y(q) S(X(q) x X(q))  (slopes over pairs, so the uniqueness / existence logic of KrawAA carries over),
    mag(T) = |c| + linmag + quadmag + e.
Not a Lean engine: this mirror measures what an order-2 TM layer would certify.
"""
import sys

import gk_aa_v1 as GA  # noqa: E402

SC = GA.SC


def cdiv(a, b):
    return -((-a) // b)


def pairs(k):
    return [(s, t) for s in range(k) for t in range(s, k)]


def tconst(x, k):
    return (x, [0] * k, {p: 0 for p in pairs(k)}, 0)


def linmag(T, h):
    return cdiv(sum(abs(lt) * ht for lt, ht in zip(T[1], h)), SC)


def quadmag(T, h):
    return cdiv(sum(abs(q) * h[s] * h[t] for (s, t), q in T[2].items()), SC * SC)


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
        self.hsum = sum(cdiv(ht, SC) + 1 for ht in h)                       # bound of sum_t |q_t| (scaled) + slack
        self.qsum = sum(cdiv(h[s] * h[t], SC * SC) + 1 for (s, t) in self.P)  # bound of sum |q_s q_t|


def tmul(a, b, X):
    k, h = X.k, X.h
    c = (a[0] * b[0]) // SC
    l = [(a[0] * b[1][t] + b[0] * a[1][t]) // SC for t in range(k)]
    Q = {}
    for (s, t) in X.P:
        ll = a[1][s] * b[1][t] + (a[1][t] * b[1][s] if s != t else 0)
        Q[(s, t)] = (a[0] * b[2][(s, t)] + b[0] * a[2][(s, t)] + ll) // SC
    la, lb = linmag(a, h), linmag(b, h)
    qa, qb = quadmag(a, h), quadmag(b, h)
    ea, eb = a[3], b[3]
    # all terms not captured exactly: |a.c| eb + |b.c| ea + (la + qa + ea)(lb + qb + eb) - la lb   (la lb is in Q exactly)
    rest = abs(a[0]) * eb + abs(b[0]) * ea + (la + qa + ea) * (lb + qb + eb) - la * lb
    e = cdiv(rest, SC) + 1 + X.hsum + X.qsum
    return (c, l, Q, e)


def cmul(z, w, X):
    return (tsub(tmul(z[0], w[0], X), tmul(z[1], w[1], X)), tadd(tmul(z[0], w[1], X), tmul(z[1], w[0], X)))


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
    """D: KDataA fields of gk_aa_v1 plus Y1 (list over t of 2n x 2n Int matrices, coefficient of q_t at scale SC) and optionally
    W (2n rows of dicts over pairs: quadratic centre coefficients). Returns (YF mags, M mags)."""
    k, n = D['k'], D['n']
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
        return ((D['cR'][j], list(D['V'][j][:k]), Qr, D['rR'][j] if withr else 0),
                (D['cI'][j], list(D['V'][n + j][:k]), Qi, D['rI'][j] if withr else 0))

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
    YFm, Mm = [], []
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
    return YFm, Mm


def kcheck(D, slopes):
    n = D['n']
    m2 = 2 * n
    YFm, Mm = parts(D, slopes)
    r = list(D['rR']) + list(D['rI'])
    worst = 0.0
    ok = True
    for a in range(m2):
        lhs = YFm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2))
        rhs = r[a] * SC
        if not lhs < rhs:
            ok = False
        worst = max(worst, lhs / rhs)
    ok = ok and all(x > 0 for x in r)
    return ok, worst


def tune(D, slopes, iters=40, grow=1.25):
    n = D['n']
    m2 = 2 * n
    r = [1] * m2
    worst = None
    for it in range(iters):
        D['rR'], D['rI'] = r[:n], r[n:]
        YFm, Mm = parts(D, slopes)
        T = [YFm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)]
        worst = max(T[a] / (r[a] * SC) for a in range(m2))
        if all(T[a] < r[a] * SC for a in range(m2)):
            return True, worst, r
        if it >= 8 and worst > 1e6:
            return False, worst, r
        r = [max(r[a], (int(grow * 1000) * T[a]) // (1000 * SC) + 1) for a in range(m2)]
    return False, worst, r

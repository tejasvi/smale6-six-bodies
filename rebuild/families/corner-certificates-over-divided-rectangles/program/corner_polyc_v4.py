#!/usr/bin/env python3
"""corner_polyc_v4.py: POLYNOMIAL-CENTRE tight records for the corner a2-chart records (CertA, n = 7) plus the t1 / mu kill mirror over each
tight box: Taylor root in q to total degree DEG by implicit differentiation of the chart rows, split S x S of the record rectangle, radii tuned
with gk_tmD_v1 parts at order 3 with polynomial centres (certify_sub), and the kill mirror (kill_checks; KILL Im test = knz, KR Re tests = kng / kpz).
  * rows / slopes / kill trees: corner_chart_v1.A2Chart (plain a2 chart, record 'chart' None) or corner_chartk_v1.A2ChartK(k)
    (scaled chart K_k, record 'chart' k): unknowns var 2 .. 8 = rho2, rho3, e, d35, d12, d13, d23 (n = 7, 14 real rows);
  * parameters in the RECORD's units (normalized for K_k: a2 = W~ + 2^-k (x + i y)); the chart's fJ / refine / build take true a2, so
    NChart converts (true = W~ + p / 2^k) and build() returns Y, Y1 in normalized units (A2ChartK.build).
Called by numbers_of_parts.py; this is the program that found the records, only its own loop over tables is left out."""
import mpmath as mp

import gk_tmD_v1 as TD  # noqa: E402
import corner_chart_v1 as CC  # noqa: E402
import corner_chartk_v1 as CK  # noqa: E402

SC = TD.SC
N = CC.N_UNK
M2 = 2 * N
KO = 2 ** 255
Z0 = (0, 0)
MONO3 = [(i, j) for i in range(4) for j in range(4) if i + j <= 3]
mp.mp.dps = 40


class NChart:
    """chart in the record's parameter units (normalized for K_k)."""

    def __init__(self, k):
        self.k = k
        if k is None:
            self.ch = CC.A2Chart()
        else:
            self.ch = CK.A2ChartK(k)
        self.CE = self.ch.CE
        self.slopes = self.ch.slopes
        self.KILL = self.ch.K['KILL']
        self.KR = self.ch.K['KR']

    def tp(self, p0, p1):
        if self.k is None:
            return mp.mpf(p0), mp.mpf(p1)
        s = mp.mpf(2) ** self.k
        return mp.mpf(CK.WX) / SC + mp.mpf(p0) / s, mp.mpf(CK.WY) / SC + mp.mpf(p1) / s

    def fJ(self, p0, p1, *x):
        a, b = self.tp(p0, p1)
        return self.ch.fJ(a, b, *x)

    def refine(self, x, p0, p1):
        a, b = self.tp(p0, p1)
        return self.ch.refine(x, a, b)

    def build(self, x, p0, p1, h0, h1):
        a, b = self.tp(p0, p1)
        if self.k is None:
            return self.ch.build(x, a, b, h0, h1)
        s = mp.mpf(2) ** self.k
        return self.ch.build(x, a, b, mp.mpf(h0) / s, mp.mpf(h1) / s)


# ---------- truncated bivariate series (polyc v2) ----------
def s_const(v):
    return {(0, 0): mp.mpc(v)}


def s_add(a, b):
    r = dict(a)
    for m, v in b.items():
        r[m] = r.get(m, 0) + v
    return r


def s_neg(a):
    return {m: -v for m, v in a.items()}


def s_mul(a, b, D):
    r = {}
    for ma, va in a.items():
        for mb, vb in b.items():
            m = (ma[0] + mb[0], ma[1] + mb[1])
            if m[0] + m[1] <= D:
                r[m] = r.get(m, 0) + va * vb
    return r


def s_eval(e, env, D, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    if t == 'cst':
        r = s_const(mp.mpc(e[1], e[2]) / SC)
    elif t == 'var':
        r = env[e[1]]
    elif t == 'add':
        r = s_add(s_eval(e[1], env, D, memo), s_eval(e[2], env, D, memo))
    elif t == 'sub':
        r = s_add(s_eval(e[1], env, D, memo), s_neg(s_eval(e[2], env, D, memo)))
    elif t == 'mul':
        r = s_mul(s_eval(e[1], env, D, memo), s_eval(e[2], env, D, memo), D)
    elif t == 'neg':
        r = s_neg(s_eval(e[1], env, D, memo))
    else:
        raise ValueError('node %s not allowed in rows' % t)
    memo[key] = (e, r)
    return r


def taylor_root(ch, x0, p0, D):
    J = mp.matrix(ch.fJ(p0[0], p0[1], *x0))
    Jinv = mp.inverse(J)
    X = [{(0, 0): mp.mpc(v)} for v in x0]
    par = [{(0, 0): mp.mpf(p0[0]), (1, 0): mp.mpf(1)}, {(0, 0): mp.mpf(p0[1]), (0, 1): mp.mpf(1)}]
    for d in range(1, D + 1):
        env = par + X
        Fs = [s_eval(f, env, d, {}) for f in ch.CE]
        for i in range(d + 1):
            m = (d - i, i)
            Fm = mp.matrix([[Fs[r].get(m, 0)] for r in range(N)])
            dX = Jinv * Fm
            for j in range(N):
                X[j][m] = X[j].get(m, 0) - dX[j]
    return X


# ---------- order-3 parts with polynomial centres (polyc v2 parts_P, n generic) ----------
def parts_P(D_, slopes, deg):
    k, n = D_['k'], D_['n']
    NN = k + n
    X = TD.Ctx(k, D_['h'], deg)
    unit = [tuple(1 if s == t else 0 for s in range(k)) for t in range(k)]
    z0 = (0,) * k

    def par(t):
        return (({z0: D_['pc'][t], unit[t]: SC}, 0), TD.const(0, X))

    def unk(j, withr):
        return ((dict(D_['P'][j]), D_['rR'][j] if withr else 0), (dict(D_['P'][n + j]), D_['rI'][j] if withr else 0))

    def envC(t):
        if t < k:
            return par(t)
        if t < NN:
            return unk(t - k, False)
        return (TD.const(0, X), TD.const(0, X))

    def envX(t):
        if t < k:
            return par(t)
        if t < NN:
            return unk(t - k, True)
        return (TD.const(0, X), TD.const(0, X))

    def envS(t):
        return envX(t) if t < NN else envX(t - NN)
    memoC = {}
    Rc = [TD.ceval(D_['F'][i], envC, X, memoC) for i in range(n)]
    memoS = {}
    Sc = [[TD.ceval(slopes[i][j], envS, X, memoS) for j in range(n)] for i in range(n)]

    def frv(a):
        return Rc[a][0] if a < n else Rc[a - n][1]

    def srv(a, b):
        if a < n:
            return Sc[a][b][0] if b < n else TD.neg(Sc[a][b - n][1])
        return Sc[a - n][b][1] if b < n else Sc[a - n][b - n][0]
    m2 = 2 * n
    S = [[srv(c, b) for b in range(m2)] for c in range(m2)]
    Fr = [frv(c) for c in range(m2)]

    def yt(a, c):
        P = {z0: D_['Y'][a][c]}
        for t in range(k):
            P[unit[t]] = D_['Y1'][t][a][c]
        return (P, 0)
    YFm, Mm = [], []
    for a in range(m2):
        acc = TD.const(0, X)
        for c in range(m2):
            acc = TD.add(acc, TD.mul(yt(a, c), Fr[c], X))
        YFm.append(TD.mag(acc, X))
        row = []
        for b in range(m2):
            s = TD.const(0, X)
            for c in range(m2):
                s = TD.add(s, TD.mul(yt(a, c), S[c][b], X))
            row.append(TD.mag(TD.sub(TD.const(SC if a == b else 0, X), s), X))
        Mm.append(row)
    return YFm, Mm


def tune_P(D_, slopes, deg, iters=40, grow=1.25):
    n = D_['n']
    m2 = 2 * n
    r = [1] * m2
    worst = None
    for it in range(iters):
        D_['rR'], D_['rI'] = r[:n], r[n:]
        YFm, Mm = parts_P(D_, slopes, deg)
        T = [YFm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)]
        worst = max(T[a] / (r[a] * SC) for a in range(m2))
        if all(T[a] < r[a] * SC for a in range(m2)):
            return True, worst, r
        if it >= 8 and worst > 1e6:
            return False, worst, r
        r = [max(r[a], (int(grow * 1000) * T[a]) // (1000 * SC) + 1) for a in range(m2)]
    return False, worst, r


def rnd40(v):
    q, r_ = divmod(int(v), 1 << 40)
    if 2 * r_ >= (1 << 40):
        q += 1
    return q << 40


def peval(Xs, dq):
    out = []
    for X in Xs:
        v = mp.mpc(0)
        for (i, k), c in X.items():
            v += c * dq[0] ** i * dq[1] ** k
        out.append(v)
    return out


def certify_sub(ch, x0, pc, h, deg, Ypar=None):
    p0 = (mp.mpf(pc[0]) / SC, mp.mpf(pc[1]) / SC)
    x0 = ch.refine(x0, p0[0], p0[1])
    Xs = taylor_root(ch, x0, p0, deg)
    P = []
    for part in (0, 1):
        for j in range(N):
            P.append({m: int(mp.nint((mp.re(v) if part == 0 else mp.im(v)) * SC)) for m, v in Xs[j].items()})
    if Ypar is None:
        Db = ch.build(x0, p0[0], p0[1], mp.mpf(h[0]) / SC, mp.mpf(h[1]) / SC)
        Y = [[rnd40(v) for v in row] for row in Db['Y']]
        Y1 = [[[rnd40(v) for v in row] for row in m] for m in Db['Y1']]
    else:
        Y, Y1 = Ypar
    D = dict(k=2, n=N, F=ch.CE, pc=list(pc), h=list(h), P=P, Y=Y, Y1=Y1)
    try:
        ok, worst, rad = tune_P(D, ch.slopes, 3)
    except (OverflowError, ZeroDivisionError):
        ok, rad = False, None
    return ok, P, rad, Xs, Y, Y1


# ---------- kill mirror (rk_ktable_v1 GEval, n = 7) ----------
def bnd(P):
    return max([abs(P.get(m, 0)) for m in MONO3] + [0])


class GEval:
    def __init__(self, h, env):
        self.X = TD.Ctx(2, h, 3)
        self.env = env
        self.memo = {}

    def ev(self, e):
        key = id(e)
        if key in self.memo:
            return self.memo[key][1]
        t = e[0]
        X = self.X
        if t == 'cst':
            re_, im_ = TD.const(e[1], X), TD.const(e[2], X)
            r = ((re_, abs(e[1]) < KO), (im_, abs(e[2]) < KO))
        elif t == 'var':
            r = self.env(e[1])
        elif t in ('add', 'sub'):
            a, b = self.ev(e[1]), self.ev(e[2])
            f = TD.add if t == 'add' else TD.sub
            r = tuple((f(a[c][0], b[c][0]), a[c][1] and b[c][1] and bnd(a[c][0][0]) + bnd(b[c][0][0]) < KO) for c in (0, 1))
        elif t == 'mul':
            a, b = self.ev(e[1]), self.ev(e[2])

            def m(x, y):
                return (TD.mul(x[0], y[0], X), x[1] and y[1] and 10 * bnd(x[0][0]) * bnd(y[0][0]) < KO)

            def s(x, y, sign):
                v = TD.add(x[0], y[0]) if sign > 0 else TD.sub(x[0], y[0])
                return (v, x[1] and y[1] and bnd(x[0][0]) + bnd(y[0][0]) < KO)
            rr, ii = m(a[0], b[0]), m(a[1], b[1])
            ri, ir = m(a[0], b[1]), m(a[1], b[0])
            r = (s(rr, ii, -1), s(ri, ir, 1))
        elif t == 'neg':
            a = self.ev(e[1])
            r = ((TD.neg(a[0][0]), a[0][1]), (TD.neg(a[1][0]), a[1][1]))
        elif t == 'conj':
            a = self.ev(e[1])
            r = (a[0], (TD.neg(a[1][0]), a[1][1]))
        else:
            raise ValueError(t)
        self.memo[key] = (e, r)
        return r

    def rng(self, v):
        (P, e), ok = v
        c = P.get(Z0, 0)
        dev = TD.mag(({m: x for m, x in P.items() if m != Z0}, e), self.X)
        return c, dev, ok


def kill_checks(ch, pc, h, P, rR, rI):
    unit = [(1, 0), (0, 1)]

    def env(t):
        if t < 2:
            return ((({Z0: pc[t], unit[t]: SC}, 0), abs(pc[t]) < KO), (({Z0: 0}, 0), True))
        if t < 2 + N:
            j = t - 2
            return (((dict(P[j]), rR[j]), bnd(P[j]) < KO and rR[j] >= 0),
                    ((dict(P[N + j]), rI[j]), bnd(P[N + j]) < KO and rI[j] >= 0))
        return ((({Z0: 0}, 0), True), (({Z0: 0}, 0), True))
    if h[0] < 0 or h[1] < 0 or any(m[0] + m[1] > 3 for row in P for m in row):
        return False, False, False, 0.0
    G = GEval(h, env)
    ci, ri, oki = G.rng(G.ev(ch.KILL)[1])
    t1 = oki and abs(ci) > ri
    cr, rr, okr = G.rng(G.ev(ch.KR)[0])
    muA = okr and cr + rr < 0
    muB = okr and cr - rr > 0
    return t1, muA, muB, (abs(ci) / ri if ri > 0 else float('inf'))

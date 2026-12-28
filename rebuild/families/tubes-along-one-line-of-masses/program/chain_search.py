"""Search of the records: a zero of the ten equations is followed along the parameter, slab by slab; every slab is an interval Newton record (centre, slope,
approximate inverse, radii). The step grows by 1.3 after a record and is halved after a refusal. Floating point only chooses, the test is in integers."""
import math
import time
import cmath
import numpy as np
import interval_kit as G
import linear

SC = G.SC
N = 10
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
PIDX = {pr: k for k, pr in enumerate(PAIRS)}
C_END = 111.0 / 11.0
ANCHOR_KB = (20, 10, 4)
ANCHOR_LIM = (1, 1, 52)


def ci(k):
    return ('cst', int(k) * SC, 0)


def add(a, b): return ('add', a, b)
def sub(a, b): return ('sub', a, b)
def mul(a, b): return ('mul', a, b)


def prod(*xs):
    r = xs[0]
    for x in xs[1:]:
        r = mul(r, x)
    return r


def sm(*xs):
    r = xs[0]
    for x in xs[1:]:
        r = add(r, x)
    return r


def raw_ce():
    C = ('var', 0)
    d = [('var', 1 + j) for j in range(4)]
    R = {pr: ('var', 5 + k) for k, pr in enumerate(PAIRS)}
    ONE = ci(1)
    H = add(ci(1), mul(ci(99), C))
    M = [ci(75), ci(300), mul(ci(25344), H), mul(ci(25600), H)]

    def Rab(a, b):
        return R[(min(a, b), max(a, b))]
    r = [sm(mul(M[0], d[0]), mul(M[1], d[1]), mul(M[2], d[2]), mul(M[3], d[3]))]
    for (a, b) in PAIRS:
        q = add(ONE, mul(d[a], d[b]))
        r.append(sub(prod(Rab(a, b), Rab(a, b), Rab(a, b), q, q), ONE))
    cm = sm(prod(M[1], d[1], Rab(0, 1)), prod(M[2], d[2], Rab(0, 2)), prod(M[3], d[3], Rab(0, 3)))
    for a in (1, 2, 3):
        terms = [prod(M[b], d[b], Rab(a, b)) for b in range(4) if b != a]
        r.append(sub(sm(*terms), cm))
    return r


def far_ce():
    C = ('var', 0)
    v0, v1, v2, v3, v4, v5, v6, v7, v8, v9 = (('var', 1 + j) for j in range(10))
    ONE = ci(1)
    W = add(ci(1), mul(ci(99), C))
    W2 = mul(W, W)
    W3 = mul(W2, W)
    W4 = mul(W3, W)
    W6 = mul(W3, W3)
    E = sub(v1, W3)                                                  # tau - W^3 = W^3 d0 d1
    r = []
    r.append(sm(prod(ci(75), W3, v0, v0), mul(ci(300), E), prod(W4, v0, add(mul(ci(25344), v2), mul(ci(25600), v3)))))
    r.append(sub(prod(v4, v4, v4, v1, v1), ONE))
    r.append(sub(prod(v5, v5, v5, add(ONE, mul(v0, v2)), add(ONE, mul(v0, v2))), ONE))
    r.append(sub(prod(v6, v6, v6, add(ONE, mul(v0, v3)), add(ONE, mul(v0, v3))), ONE))
    q4 = add(mul(W3, v0), mul(E, v2))
    q5 = add(mul(W3, v0), mul(E, v3))
    r.append(sub(prod(v7, v7, v7, q4, q4), prod(W6, v0, v0)))
    r.append(sub(prod(v8, v8, v8, q5, q5), prod(W6, v0, v0)))
    r.append(sub(prod(v9, v9, v9, add(ONE, mul(v2, v3)), add(ONE, mul(v2, v3))), ONE))
    # r7 = W v0 (W^2 v0 v4 + m1 v2 v7 + m2 v3 v8) - m0 (v1 - W^3) v4 - W v0 (m1 v2 v5 + m2 v3 v6), x 75 (m1 = 337.92 W, m2 = 341.33.. W, m0 = 4)
    r.append(sub(sub(prod(W, v0, sm(prod(ci(75), W2, v0, v4), prod(ci(25344), W, v2, v7), prod(ci(25600), W, v3, v8))),
                     prod(ci(300), E, v4)),
                 prod(W, v0, add(prod(ci(25344), W, v2, v5), prod(ci(25600), W, v3, v6)))))
    # r8 = W^3 v0 (v0 v5 + m2 v3 v9) + m0 E v7 - W^2 m0 E v4 - W^3 v0 (m1 v2 v5 + m2 v3 v6), x 75
    r.append(sub(sub(add(prod(W3, v0, add(prod(ci(75), v0, v5), prod(ci(25600), W, v3, v9))), prod(ci(300), E, v7)),
                     prod(ci(300), W2, E, v4)),
                 prod(W3, v0, add(prod(ci(25344), W, v2, v5), prod(ci(25600), W, v3, v6)))))
    # r9 = W^3 v0 (v0 v6 + m1 v2 v9) + m0 E v8 - W^2 m0 E v4 - W^3 v0 (m1 v2 v5 + m2 v3 v6), x 75
    r.append(sub(sub(add(prod(W3, v0, add(prod(ci(75), v0, v6), prod(ci(25344), W, v2, v9))), prod(ci(300), E, v8)),
                     prod(ci(300), W2, E, v4)),
                 prod(W3, v0, add(prod(ci(25344), W, v2, v5), prod(ci(25600), W, v3, v6)))))
    return r


def raw_f(u, c):
    d = u[:4]
    R = {pr: u[4 + k] for k, pr in enumerate(PAIRS)}
    H = 1 + 99 * c
    M = [75.0, 300.0, 25344.0 * H, 25600.0 * H]

    def Rab(a, b):
        return R[(min(a, b), max(a, b))]
    out = [M[0] * d[0] + M[1] * d[1] + M[2] * d[2] + M[3] * d[3]]
    for (a, b) in PAIRS:
        out.append(Rab(a, b) ** 3 * (1 + d[a] * d[b]) ** 2 - 1)
    cm = M[1] * d[1] * Rab(0, 1) + M[2] * d[2] * Rab(0, 2) + M[3] * d[3] * Rab(0, 3)
    for a in (1, 2, 3):
        out.append(sum(M[b] * d[b] * Rab(a, b) for b in range(4) if b != a) - cm)
    return np.array(out, dtype=complex)


def ce_ad(F, x, p):
    """forward-mode AD over the exact CE rows (the rows Lean checks): values (N,) and the full gradient (N, 1 + N), column 0 = d/dp.
    Replaces the finite-difference Jacobian (relative step 1e-7), which is useless where 1 + d_a d_b ~ 1e-8 (far family, W ~ 1000)."""
    nv = 1 + N
    memo = {}

    def ev(e):
        key = id(e)
        if key in memo:
            return memo[key][1]
        t = e[0]
        if t == 'cst':
            r = (complex(e[1], e[2]) / SC, None)
        elif t == 'var':
            g = np.zeros(nv, dtype=complex)
            g[e[1]] = 1.0
            r = ((p if e[1] == 0 else x[e[1] - 1]), g)
        elif t == 'add' or t == 'sub':
            a, ga = ev(e[1])
            b, gb = ev(e[2])
            if t == 'sub':
                v = a - b
                g = (None if gb is None else -gb) if ga is None else (ga if gb is None else ga - gb)
            else:
                v = a + b
                g = gb if ga is None else (ga if gb is None else ga + gb)
            r = (v, g)
        elif t == 'mul':
            a, ga = ev(e[1])
            b, gb = ev(e[2])
            if ga is None and gb is None:
                g = None
            elif ga is None:
                g = a * gb
            elif gb is None:
                g = b * ga
            else:
                g = a * gb + b * ga
            r = (a * b, g)
        elif t == 'neg':
            a, ga = ev(e[1])
            r = (-a, None if ga is None else -ga)
        else:
            raise ValueError(t)
        memo[key] = (e, r)
        return r
    vals = np.empty(N, dtype=complex)
    Jf = np.zeros((N, nv), dtype=complex)
    for i in range(N):
        v, g = ev(F[i])
        vals[i] = v
        if g is not None:
            Jf[i] = g
    return vals, Jf


def eq_solve(J, f, x):
    """solve J y = f with column scaling by |x| and row equilibration."""
    ax = np.abs(x)
    Dc = np.where(ax > 1e-200, ax, 1.0)
    Js = J * Dc[None, :]
    rn = np.max(np.abs(Js), axis=1)
    rn = np.where(rn > 0, rn, 1.0)
    return Dc * linear.solve(Js / rn[:, None], f / rn)


class Sys:
    def __init__(self, kind):
        self.kind = kind
        self.F = raw_ce()
        self.f_np = raw_f
        self.slopes = [[G.slope3(self.F[i], 1 + j, 11) for j in range(N)] for i in range(N)]

    def f(self, u, p):
        return ce_ad(self.F, u, p)[0]

    def jac(self, u, p):
        return ce_ad(self.F, u, p)[1][:, 1:]

    def dFdp(self, u, p):
        return ce_ad(self.F, u, p)[1][:, 0]

    def tangent(self, u, p):
        _, Jf = ce_ad(self.F, u, p)
        return -eq_solve(Jf[:, 1:], Jf[:, 0], u)

    def newton(self, u, p, it=60):
        for _ in range(it):
            fv, Jf = ce_ad(self.F, u, p)
            du = eq_solve(Jf[:, 1:], fv, u)
            u = u - du
            if np.all(np.abs(du) <= 1e-15 * np.abs(u) + 1e-300):
                break
        return u


def realify(Mx):
    return np.block([[Mx.real, -Mx.imag], [Mx.imag, Mx.real]])


def eq_inv(J, x):
    """inverse of J via column scaling by |x| and row equilibration (same matrix, better float64 conditioning)."""
    ax = np.abs(x)
    Dc = np.where(ax > 1e-200, ax, 1.0)
    Js = J * Dc[None, :]
    rn = np.max(np.abs(Js), axis=1)
    rn = np.where(rn > 0, rn, 1.0)
    Js = Js / rn[:, None]
    return (Dc[:, None] * linear.inverse(Js)) / rn[None, :]


def tune2(D, iters=40, grow=1.25, slopes=None, deadline=None):
    """G.tune with guards: radii capped at the largest centre coordinate (a diverging slab can no longer grow its radii doubly
    exponentially: T is polynomial in r), optional wall-clock deadline. Same fixed point r <- grow (|YF| + |M| r) + 1."""
    n = D['n']
    m2 = 2 * n
    rcap = max([SC] + [abs(x) for x in D['cR']] + [abs(x) for x in D['cI']])
    r = [1] * m2
    worst = None
    for it in range(iters):
        D['rR'] = r[:n]
        D['rI'] = r[n:]
        YFm, Mmm = G.parts(D, slopes)
        T = [YFm[a] * SC + sum(Mmm[a][b] * r[b] for b in range(m2)) for a in range(m2)]
        worst = max((T[a] / (r[a] * SC)) if T[a] < r[a] * SC * 10 ** 300 else float('inf') for a in range(m2))
        if all(T[a] < r[a] * SC for a in range(m2)):
            return True, worst, r
        if it >= 8 and worst > 1e6:
            return False, worst, r
        r = [max(r[a], (int(grow * 1000) * T[a]) // (1000 * SC) + 1) for a in range(m2)]
        if max(r) > rcap:
            return False, worst, r
        if deadline is not None and time.time() > deadline:
            return False, worst, r
    return False, worst, r


def kdata(sy, ba, bb, um, V):
    pc, h = (ba + bb) // 2, (bb - ba) // 2
    pm = pc / SC
    Y = realify(eq_inv(sy.jac(um, pm), um))
    return {'k': 1, 'n': N, 'F': sy.F, 'pc': [pc], 'h': [h],
            'cR': [int(round(v.real * SC)) for v in um], 'cI': [int(round(v.imag * SC)) for v in um],
            'V': [[int(round(V[j].real * SC))] for j in range(N)] + [[int(round(V[j].imag * SC))] for j in range(N)],
            'rR': [1] * N, 'rI': [1] * N, 'Y': [[int(round(Y[a][b] * SC)) for b in range(2 * N)] for a in range(2 * N)]}


def ends(D):
    h = D['h'][0]
    cen = list(D['cR']) + list(D['cI'])
    right = [cen[a] * SC + D['V'][a][0] * h for a in range(2 * N)]
    left = [cen[a] * SC - D['V'][a][0] * h for a in range(2 * N)]
    rad = [(list(D['rR']) + list(D['rI']))[a] * SC for a in range(2 * N)]
    return right, left, rad


def nest(Dp, Dn):
    rp, _, radp = ends(Dp)
    _, ln, radn = ends(Dn)
    p_in_n = all(abs(rp[a] - ln[a]) + radp[a] <= radn[a] for a in range(2 * N))
    n_in_p = all(abs(rp[a] - ln[a]) + radn[a] <= radp[a] for a in range(2 * N))
    return p_in_n, n_in_p, rp, ln, radp


def even_floor(v):
    b = int(math.floor(v))
    return b - (b % 2)


def even_ceil(v):
    b = int(math.ceil(v))
    return b + (b % 2)


def anchor_record(sy, seed_ints, u):
    """first record at c = 0: the centre is the zero given with many digits, rounded at 2^80, on a very short slab, with radii at most 2^-52 of the coordinate"""
    V = sy.tangent(u, 0.0)
    an, ad, ash = ANCHOR_LIM                     # |u_i| an / ad 2^-ash at scale 2^80 (exact Int); default 2^-52
    lim = [max(1, (math.isqrt(a * a + b_ * b_) * an // ad) >> ash) for (a, b_) in seed_ints]
    why = 'tune'
    for kb in ANCHOR_KB:                       # slab [0, 2^kb] at 2^80; smaller slabs shrink the V h part of the radii
        ba, bb = 0, 2 ** kb
        D = kdata(sy, ba, bb, u, V)
        D['cR'] = [a for (a, b_) in seed_ints]
        D['cI'] = [b_ for (a, b_) in seed_ints]
        ok, worst, r = tune2(D, iters=60, slopes=sy.slopes)
        if not ok:
            why = 'tune (slab 2^%d)' % kb
            continue
        if any(r[j] > lim[j] or r[N + j] > lim[j] for j in range(N)):
            why = 'radius > 2^-52 rel: %s (slab 2^%d)' % (max(max(r[j] / lim[j], r[N + j] / lim[j]) for j in range(N)), kb)
            continue
        D['rR'], D['rI'] = list(r[:N]), list(r[N:])
        return D, 'ok worst %.3g slab 2^%d' % (worst, kb)
    return None, why


def chain(sy, u0, p_lo, p_hi, next_bb, dt0, max_secs=1800, tvar=None, anchor=None):
    """slabs from p_lo (start parameter, u0 = zero there) up to >= p_hi; next_bb(b, dt) -> next breakpoint (even int).
    anchor = exact seed ints [(cR, cI)] at 2^80: first record = anchor slab [0, 2^-60], the chain continues from 2^-60."""
    b = even_floor(p_lo * SC)
    b_stop = p_hi * SC
    u = sy.newton(u0, b / SC)
    recs, rejects, infl, dt, t0 = [], 0, 0, dt0, time.time()
    if anchor is not None:
        A, why = anchor_record(sy, anchor, u)
        if A is None:
            return None, dict(fail='anchor ' + why, p=0.0, recs=0, rejects=0)
        recs.append(A)
        b = A['pc'][0] + A['h'][0]
        u = sy.newton(u + np.array([complex(A['V'][j][0], A['V'][N + j][0]) / SC for j in range(N)]) * (b / SC), b / SC)
    while b < b_stop:
        if time.time() - t0 > max_secs:
            return None, dict(fail='time', p=b / SC, recs=len(recs), rejects=rejects)
        bb = next_bb(b, dt)
        if bb <= b:
            bb = b + 2
        pm = ((b + bb) // 2) / SC
        V0 = sy.tangent(u, b / SC)
        um = sy.newton(u + V0 * (pm - b / SC), pm)
        V = sy.tangent(um, pm)
        D = kdata(sy, b, bb, um, V)
        try:
            ok, worst, r = tune2(D, iters=40, slopes=sy.slopes, deadline=t0 + max_secs)
        except (OverflowError, MemoryError, ZeroDivisionError):
            ok = False
        if not ok:
            rejects += 1
            dt *= 0.5
            if dt < 1e-9:
                return None, dict(fail='stuck', p=b / SC, recs=len(recs), rejects=rejects)
            continue
        D['rR'], D['rI'] = list(r[:N]), list(r[N:])
        if recs:
            p_in_n, n_in_p, rp, ln, radp = nest(recs[-1], D)
            if not (p_in_n or n_in_p):
                rr = list(D['rR']) + list(D['rI'])
                for a in range(2 * N):
                    need = (abs(rp[a] - ln[a]) + radp[a] + SC - 1) // SC
                    rr[a] = max(rr[a], need)
                D2 = dict(D)
                D2['rR'], D2['rI'] = rr[:N], rr[N:]
                ok2, w2, _ = G.kcheckA(D2, sy.slopes)
                if not ok2:
                    rejects += 1
                    dt *= 0.5
                    continue
                D = D2
                infl += 1
        recs.append(D)
        u = sy.newton(um + V * (bb / SC - pm), bb / SC)
        b = bb
        dt *= 1.3
    allok = all(G.kcheckA(D, sy.slopes)[0] for D in recs)
    touch = all(recs[i]['pc'][0] + recs[i]['h'][0] == recs[i + 1]['pc'][0] - recs[i + 1]['h'][0] for i in range(len(recs) - 1))
    nests = all(any(nest(recs[i], recs[i + 1])[:2]) for i in range(len(recs) - 1))
    return recs, dict(recs=len(recs), rejects=rejects, inflations=infl, kcheck_all=allok, touch=touch, nest=nests,
                      p_lo=(recs[0]['pc'][0] - recs[0]['h'][0]) / SC, p_hi=(recs[-1]['pc'][0] + recs[-1]['h'][0]) / SC, secs=time.time() - t0)


def cof(s):
    return (1.0 / s - 1.0) / 99.0


def sof(c):
    return 1.0 / (1.0 + 99.0 * c)


def next_bb_c(b, dt):                       # raw: parameter c, step dt in log s
    c = b / SC
    return even_ceil(min(cof(sof(max(c, 0.0)) * math.exp(-dt)), C_END * 1.0000001) * SC)


def strip(D):
    return {k: D[k] for k in ('pc', 'h', 'cR', 'cI', 'V', 'rR', 'rI', 'Y')}


def triv_chain(sy, u0):
    """constant chain at the exact trivial zero: slabs in log(1 + 99 c) with V = 0."""
    b = even_floor(0.0 * SC) - 2
    recs, rejects, dl, t0 = [], 0, 0.3, time.time()
    while b < C_END * SC:
        c = max(b / SC, 0.0)
        bb = even_ceil(min(((1 + 99 * c) * math.exp(dl) - 1) / 99.0, C_END * 1.0000001) * SC)
        if bb <= b:
            bb = b + 2
        D = kdata(sy, b, bb, u0, np.zeros(N, dtype=complex))
        try:
            ok, worst, r = tune2(D, iters=40, slopes=sy.slopes)
        except (OverflowError, MemoryError, ZeroDivisionError):
            ok = False
        if not ok:
            rejects += 1
            dl *= 0.5
            if dl < 1e-6:
                return None, dict(fail='stuck', p=b / SC, recs=len(recs), rejects=rejects)
            continue
        D['rR'], D['rI'] = list(r[:N]), list(r[N:])
        if recs:
            p_in_n, n_in_p, rp, ln, radp = nest(recs[-1], D)
            if not (p_in_n or n_in_p):
                rr = list(D['rR']) + list(D['rI'])
                for a in range(2 * N):
                    rr[a] = max(rr[a], (abs(rp[a] - ln[a]) + radp[a] + SC - 1) // SC)
                D['rR'], D['rI'] = rr[:N], rr[N:]
                if not G.kcheckA(D, sy.slopes)[0]:
                    rejects += 1
                    dl *= 0.5
                    continue
        recs.append(D)
        b = bb
        dl *= 1.3
    allok = all(G.kcheckA(D, sy.slopes)[0] for D in recs)
    touch = all(recs[i]['pc'][0] + recs[i]['h'][0] == recs[i + 1]['pc'][0] - recs[i + 1]['h'][0] for i in range(len(recs) - 1))
    nests = all(any(nest(recs[i], recs[i + 1])[:2]) for i in range(len(recs) - 1))
    return recs, dict(recs=len(recs), rejects=rejects, kcheck_all=allok, touch=touch, nest=nests,
                      p_lo=(recs[0]['pc'][0] - recs[0]['h'][0]) / SC, p_hi=(recs[-1]['pc'][0] + recs[-1]['h'][0]) / SC, secs=time.time() - t0)


def triv_zero(ks):
    w = cmath.exp(2j * math.pi / 3)
    return [0j, 0j, 0j, 0j] + [w ** k for k in ks]

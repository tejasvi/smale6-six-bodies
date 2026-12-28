#!/usr/bin/env python3
""
import sys
import math
import cmath
import numpy as np
import mpmath as mp
from flint import acb_poly, acb, ctx

W = complex(-0.5, math.sqrt(3.0) / 2.0)
DPS = 60


# ---------------------------------------------------------------- polynomial helpers (lists of mpc, index = degree)
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pscale(a, s):
    return [s * x for x in a]


def pmul(a, b):
    if not a or not b:
        return []
    out = [mp.mpc(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def ppow(a, n):
    out = [mp.mpc(1)]
    for _ in range(n):
        out = pmul(out, a)
    return out


# bivariate polynomials in (e, g): dict (i, j) -> mpc
def bmul(A, B):
    out = {}
    for (i, j), x in A.items():
        for (k, l), y in B.items():
            out[(i + k, j + l)] = out.get((i + k, j + l), 0) + x * y
    return out


def badd(A, B, s=1):
    out = dict(A)
    for k, y in B.items():
        out[k] = out.get(k, 0) + s * y
    return out


def bpow(A, n):
    out = {(0, 0): mp.mpc(1)}
    for _ in range(n):
        out = bmul(out, A)
    return out


def class_weights(cls, beta):
    """own-label Psub weights (c1, c2, c3) of a bridge-sign class"""
    b = complex(beta)
    return {'mono': (1.0 + 0j, 1.0 + 0j, 1.0 + 0j), 'mix1': (b, 1.0 + 0j, 1.0 + 0j),
            'mix2': (1.0 + 0j, b, 1.0 + 0j), 'mix3': (1.0 + 0j, 1.0 + 0j, b)}[cls]


def _cw(beta):
    if isinstance(beta, (tuple, list)):
        return tuple(complex(c) for c in beta)
    return (complex(beta), 1.0 + 0j, 1.0 + 0j)


def _cw_mp(beta):
    return tuple(mp.mpc(c) for c in _cw(beta))


def _bout(beta):
    return [complex(c) for c in _cw(beta)] if isinstance(beta, (tuple, list)) else complex(beta)


def quartic_roots(rho2, rho3, beta):
    c1, c2, c3 = _cw(beta)
    p = np.poly1d([c2 * rho2, c1])
    p2 = p * p
    q = np.poly1d([1.0, 0.0, 0.0]) * p2 + rho2 * p2 + np.poly1d([c3 * c3 * rho3 ** 3, 0.0, 0.0])
    return [complex(z) for z in np.roots(q.coeffs)]


def num_bivariate(x2, x3):
    ""
    E = lambda i, c: {(i, 0): mp.mpc(c)}
    Gm = lambda j, c: {(0, j): mp.mpc(c)}
    one = {(0, 0): mp.mpc(1)}
    Pn = bmul(E(2, x3 ** 2 * x2), bpow(badd(E(2, x2 ** 2), one, -1), 2))
    Dp = bmul({(0, 0): (1 - x2) ** 3}, bpow(badd(E(2, x2), one, -1), 3))
    Qn = bmul(Gm(1, x2 ** 2 * x3), bpow(badd(Gm(1, x3 ** 2), one, -1), 2))
    Dq = bmul({(0, 0): (1 - x3) ** 3}, bpow(badd(Gm(1, x3), one, -1), 3))
    Sn = bmul({(2, 1): x2 * x3}, bpow(badd(E(2, x2 ** 2), Gm(1, x3 ** 2), -1), 2))
    Ds = bmul({(0, 0): (x2 - x3) ** 3}, bpow(badd(Gm(1, x3), E(2, x2), -1), 3))
    T = badd(badd(bmul(bmul(Pn, Dq), Ds), bmul(bmul(Qn, Dp), Ds)), bmul(bmul(Sn, Dp), Dq), -1)
    return badd(bmul(T, T), bmul(bmul(bmul(bmul(Pn, Qn), Dp), Dq), bmul(Ds, Ds)), -4)


def num_eval(e, g, x2, x3):
    Pn = x3 ** 2 * x2 * e ** 2 * (x2 ** 2 * e ** 2 - 1) ** 2
    Dp = (1 - x2) ** 3 * (x2 * e ** 2 - 1) ** 3
    Qn = x2 ** 2 * x3 * g * (x3 ** 2 * g - 1) ** 2
    Dq = (1 - x3) ** 3 * (x3 * g - 1) ** 3
    Sn = x2 * x3 * e ** 2 * g * (x2 ** 2 * e ** 2 - x3 ** 2 * g) ** 2
    Ds = (x2 - x3) ** 3 * (x3 * g - x2 * e ** 2) ** 3
    return (Pn * Dq * Ds + Qn * Dp * Ds - Sn * Dp * Dq) ** 2 - 4 * Pn * Qn * Dp * Dq * Ds ** 2



def num_rel(e, g, x2, x3):
    """relative residual |Num| / (|T|^2 + 4 |Pn Qn Dp Dq Ds^2|) of the sign-class norm at (e, g)."""
    Pn = x3 ** 2 * x2 * e ** 2 * (x2 ** 2 * e ** 2 - 1) ** 2
    Dp = (1 - x2) ** 3 * (x2 * e ** 2 - 1) ** 3
    Qn = x2 ** 2 * x3 * g * (x3 ** 2 * g - 1) ** 2
    Dq = (1 - x3) ** 3 * (x3 * g - 1) ** 3
    Sn = x2 * x3 * e ** 2 * g * (x2 ** 2 * e ** 2 - x3 ** 2 * g) ** 2
    Ds = (x2 - x3) ** 3 * (x3 * g - x2 * e ** 2) ** 3
    T = Pn * Dq * Ds + Qn * Dp * Ds - Sn * Dp * Dq
    X = Pn * Qn * Dp * Dq * Ds ** 2
    sc = abs(T) ** 2 + 4 * abs(X)
    if sc == 0:
        return mp.mpf(0)
    return abs(T ** 2 - 4 * X) / sc

def p_coeffs(rho2, x2, x3):
    """coefficients (ascending) of P(e) = prod_k Num(e, g_k), g^3 = c3^2, in mpmath."""
    rho2 = mp.mpf(rho2)
    x2 = mp.mpc(x2); x3 = mp.mpc(x3)
    N = num_bivariate(x2, x3)
    dmax_g = max(j for (_, j) in N)
    dmax_e = max(i for (i, _) in N)
    Nj = [[mp.mpc(0)] * (dmax_e + 1) for _ in range(dmax_g + 1)]
    for (i, j), c in N.items():
        Nj[j][i] += c
    den = 1 + rho2 * x2
    c3 = [1 / den, mp.mpc(0), mp.mpc(0), rho2 * x2 / den]          # c3(e)
    C = pmul(c3, c3)
    Cp = [[mp.mpc(1)]]
    for _ in range(dmax_g // 3 + 1):
        Cp.append(pmul(Cp[-1], C))
    A = [[], [], []]
    for j in range(dmax_g + 1):
        A[j % 3] = padd(A[j % 3], pmul(Nj[j], Cp[j // 3]))
    A0, A1, A2 = A
    P = padd(padd(ppow(A0, 3), pmul(C, ppow(A1, 3))), pmul(pmul(C, C), ppow(A2, 3)))
    P = padd(P, pscale(pmul(C, pmul(A0, pmul(A1, A2))), -3))
    return P


def trim_degree(P, rel=mp.mpf(10) ** (-40)):
    """strip exact top zeros (structural cancellation), then strip a top coefficient only if it is negligible after the
    scaling e = R t that balances the end coefficients (R = |P0/Pd|^(1/d))."""
    d = len(P) - 1
    while d > 0 and P[d] == 0:
        d -= 1
    while d > 0:
        lo = 0
        while lo < d and P[lo] == 0:
            lo += 1
        if lo >= d:
            break
        R = (abs(P[lo]) / abs(P[d])) ** (mp.mpf(1) / (d - lo))
        sc = [abs(P[i]) * R ** i for i in range(d + 1)]
        if sc[d] < rel * max(sc):
            d -= 1
            while d > 0 and P[d] == 0:
                d -= 1
            continue
        break
    return P[:d + 1], d


def synth_div(P, r):
    """P(e) = (e - r) Q(e) + rem (ascending coefficients)."""
    n = len(P) - 1
    q = [mp.mpc(0)] * n
    acc = P[n]
    for i in range(n - 1, -1, -1):
        q[i] = acc
        acc = P[i] + acc * r
    return q, acc


def deflate(P, r, relrem=mp.mpf(10) ** (-30), maxm=40):
    m = 0
    scale = max(abs(c) for c in P)
    while m < maxm and len(P) > 1:
        q, rem = synth_div(P, r)
        # compare remainder with the size of P near r
        sz = sum(abs(c) * abs(r) ** i for i, c in enumerate(P)) + mp.mpf(10) ** (-300)
        if abs(rem) > relrem * sz:
            break
        P = q
        m += 1
    return P, m


def horner_d(P, z):
    v = mp.mpc(0); dv = mp.mpc(0)
    for c in reversed(P):
        dv = dv * z + v
        v = v * z + c
    return v, dv


def _aberth_mp(P, z, idx, iters=200):
    """mp Aberth corrections for the indices idx, all other approximations fixed."""
    n = len(z)
    tol = mp.mpf(10) ** (-(mp.mp.dps - 10))
    for it in range(iters):
        mxstep = mp.mpf(0)
        for i in idx:
            v, dv = horner_d(P, z[i])
            if v == 0 or dv == 0:
                continue
            ratio = v / dv
            s_ = mp.mpc(0)
            for j in range(n):
                if j != i:
                    s_ += 1 / (z[i] - z[j])
            w = ratio / (1 - ratio * s_)
            z[i] = z[i] - w
            rel = abs(w) / max(abs(z[i]), mp.mpf(10) ** (-30))
            if rel > mxstep:
                mxstep = rel
        if mxstep < tol:
            break
    return z


def roots_of(P):
    """numpy companion roots of the scaled double polynomial, double Aberth, then mp Newton per root; any root closer than
    1e-3 (relative) to another, or any duplicate after Newton, gets mp Aberth with the other roots fixed."""
    n = len(P) - 1
    cabs = [abs(c) for c in P]
    R = (cabs[0] / cabs[n]) ** (mp.mpf(1) / n) if cabs[0] > 0 else mp.mpf(1)
    Rf = float(R)
    sc = np.array([complex(P[i] * R ** i) for i in range(n + 1)])
    sc = sc / np.max(np.abs(sc))
    t = np.roots(sc[::-1])
    # double Aberth on the scaled polynomial
    dsc = np.polyder(sc[::-1])
    for it in range(100):
        v = np.polyval(sc[::-1], t); dv = np.polyval(dsc, t)
        ratio = np.where(dv != 0, v / np.where(dv != 0, dv, 1), 0)
        diff = t[:, None] - t[None, :]
        np.fill_diagonal(diff, 1.0)
        inv = 1.0 / diff
        np.fill_diagonal(inv, 0.0)
        ssum = inv.sum(axis=1)
        w = ratio / (1 - ratio * ssum)
        w = np.where(np.isfinite(w), w, 0)
        t = t - w
        if np.max(np.abs(w) / np.maximum(np.abs(t), 1e-30)) < 1e-14:
            break
    z = [mp.mpc(complex(x * Rf)) for x in t]
    # mp Newton per root
    tol = mp.mpf(10) ** (-(mp.mp.dps - 10))
    for i in range(n):
        zi = z[i]
        for _ in range(80):
            v, dv = horner_d(P, zi)
            if dv == 0:
                break
            step = v / dv
            zi -= step
            if abs(step) < tol * max(1, abs(zi)):
                break
        z[i] = zi
    # clusters / duplicates -> mp Aberth on those indices
    zc = np.array([complex(x) for x in z])
    rel = np.abs(zc[:, None] - zc[None, :]) / np.maximum(np.abs(zc[:, None]), np.abs(zc[None, :]))
    np.fill_diagonal(rel, 1.0)
    bad = sorted(set(np.where(rel.min(axis=1) < 1e-3)[0].tolist()))
    if bad:
        z = _aberth_mp(P, z, bad)
    # final residual sweep: any root not at working precision gets mp Aberth (all others fixed), up to 3 rounds
    for rnd in range(3):
        worst = []
        for i in range(n):
            v, dv = horner_d(P, z[i])
            sz = sum(abs(c) * abs(z[i]) ** k for k, c in enumerate(P))
            if abs(v) > mp.mpf(10) ** (-(mp.mp.dps - 15)) * sz:
                worst.append(i)
        if not worst:
            break
        z = _aberth_mp(P, z, worst, iters=400)
    return z


def g_branches(e, rho2, x2):
    c3 = (1 + rho2 * x2 * e ** 3) / (1 + rho2 * x2)
    g0 = c3 ** (mp.mpf(2) / 3)
    w = mp.mpc(-0.5, mp.sqrt(3) / 2)
    return [g0, g0 * w, g0 * w ** 2], c3


def bk_masses(x2, x3, rho2, e, d35, d12, d13, d23):
    ""
    u = e ** 3
    k1 = e ** 3 - d35 ** 3; k2 = (d35 ** 3 - 1) / x2; k3 = (1 - u) / x3
    A1 = k2 * d12 ** 3 * (1 - x2) + k3 * d13 ** 3 * (1 - x3)
    A2 = k1 * d12 ** 3 * (x2 - 1) + k3 * d23 ** 3 * (x2 - x3)
    B2 = u * x2
    det = A1 * B2 - A2
    tt = (B2 - x2) / det
    bm5 = (A1 * x2 - A2) / det
    bm1, bm2, bm3 = tt * k1, tt * k2, tt * k3
    y2 = 1 / (x2 * e ** 2); y3 = 1 / (x3 * d35 ** 2)
    Y1 = bm2 * d12 ** 3 * (1 - y2) + bm3 * d13 ** 3 * (1 - y3) + bm5 - 1
    t = [Y1 + y2, bm1 * d12 ** 3 * (y2 - 1), bm3 * d23 ** 3 * (y2 - y3), bm5 * d25cube(e) * y2]
    res25 = t[0] - t[1] - t[2] - t[3]
    rel = abs(res25) / (sum(abs(z) for z in t) + mp.mpf(10) ** (-300))
    return dict(bm1=bm1, bm2=bm2, bm3=bm3, bm5=bm5, det=det, Y1=Y1, res25rel=rel)


def d25cube(e):
    return e ** 3


def lifts_of(e, rho2, x2, x3, both=False, tolnum=mp.mpf(10) ** (-20), tolG=mp.mpf(10) ** (-20)):
    gs, c3 = g_branches(e, rho2, x2)
    nr = [num_rel(e, gg, x2, x3) for gg in gs]
    out = []
    for gi, gg in enumerate(gs):
        if nr[gi] > mp.mpf(10) ** (-15):
            continue
        d35 = c3 / gg
        y2 = 1 / (x2 * e ** 2); y3 = 1 / (x3 * gg)
        try:
            r12 = mp.sqrt(1 / ((1 - x2) * (1 - y2))); r13 = mp.sqrt(1 / ((1 - x3) * (1 - y3)))
            r23 = mp.sqrt(1 / ((x2 - x3) * (y2 - y3)))
        except ZeroDivisionError:
            out.append(dict(e=e, flags=['fibre_pole']))
            continue
        cand = []
        for sa in (1, -1):
            for sb in (1, -1):
                for sc in (1, -1):
                    d12, d13, d23 = sa * r12, sb * r13, sc * r23
                    e12, e13, e23 = d12 ** 3, d13 ** 3, d23 ** 3
                    G = e12 * x3 * (x2 - y2) - e13 * x2 * (x3 - y3) - e23 * (x2 * y3 - x3 * y2)
                    sG = abs(e12 * x3 * (x2 - y2)) + abs(e13 * x2 * (x3 - y3)) + abs(e23 * (x2 * y3 - x3 * y2))
                    cand.append((abs(G) / sG, d12, d13, d23))
        cand.sort(key=lambda t: t[0])
        for relG, d12, d13, d23 in cand[:2]:
            if relG > mp.mpf(10) ** (-15):
                continue
            ms = bk_masses(x2, x3, rho2, e, d35, d12, d13, d23)
            mu = ms['bm5'] / ms['bm1']
            if both or mu.real > 0:
                flags = []
                if abs(c3) < mp.mpf(10) ** (-3):
                    flags.append('near_c3_zero')
                if abs(e ** 3 - 1) < mp.mpf(10) ** (-3):
                    flags.append('near_u_one')
                out.append(dict(e=e, g=gg, d35=d35, d12=d12, d13=d13, d23=d23, x2=x2, x3=x3, mu=mu, relG=relG,
                                flags=flags, **ms))
    return out


def block_k_roots_mp(rho2, rho3, a2, beta, both=False, dps=DPS):
    with mp.workdps(dps):
        cwm = _cw_mp(beta); a2 = mp.mpc(a2)
        rho2m = mp.mpf(rho2); rho3m = mp.mpf(rho3)
        # polish a2 on the quartic
        a2 = _polish_a2(rho2m, rho3m, a2, cwm, dps)
        a3 = -(cwm[0] + cwm[1] * rho2m * a2) / (cwm[2] * rho3m)
        x2 = 1 / a2 ** 2; x3 = 1 / a3 ** 2
        P, deg_formal = p_coeffs(rho2m, x2, x3), None
        P, deg = trim_degree(P)
        defl = []
        for r in (a2, -a2):
            P, m = deflate(P, r)
            if m:
                defl.append((complex(r), m))
        rts = roots_of(P)
        # checks
        res = []
        for z in rts:
            v, dv = horner_d(P, z)
            sz = sum(abs(c) * abs(z) ** i for i, c in enumerate(P))
            res.append(float(abs(v) / sz))
        seps = []
        for i in range(len(rts)):
            for j in range(i):
                seps.append(float(abs(rts[i] - rts[j]) / max(abs(rts[i]), abs(rts[j]))))
        lifts = []
        for z in rts:
            lifts.extend(lifts_of(z, rho2m, x2, x3, both=both))
        return dict(rho2=rho2, rho3=rho3, beta=_bout(beta), a2=complex(a2), x2=complex(x2), x3=complex(x3),
                    degree=deg, deflated=defl, n_roots=len(rts), roots=[complex(z) for z in rts], lifts=lifts,
                    checks=dict(max_rel_residual=max(res) if res else 0.0, min_rel_sep=min(seps) if seps else 1.0,
                                n_clustered=sum(1 for s in seps if s < 1e-3)))



# ---------------------------------------------------------------- flint (ball arithmetic) path
def _acb(z):
    z = mp.mpc(z)
    return acb(mp.nstr(z.real, mp.mp.dps + 5, strip_zeros=False), mp.nstr(z.imag, mp.mp.dps + 5, strip_zeros=False))


def _bmul(A, B):
    out = {}
    for j, a in A.items():
        for k, b in B.items():
            out[j + k] = out[j + k] + a * b if (j + k) in out else a * b
    return out


def _badd(A, B, s=1):
    out = dict(A)
    for k, b in B.items():
        out[k] = out[k] + s * b if k in out else s * b
    return out


def p_coeffs_flint(rho2, x2, x3):
    """P(e) = prod_k Num(e, g_k) as an acb_poly; bivariate polys = dict g-degree -> acb_poly in e."""
    X2, X3, R2 = _acb(x2), _acb(x3), _acb(rho2)
    one = acb(1)
    E = lambda coeffs: acb_poly(coeffs)
    Pn = {0: E([0, 0, X3 ** 2 * X2]) * E([-one, 0, X2 ** 2]) ** 2}
    Dp = {0: E([(one - X2) ** 3]) * E([-one, 0, X2]) ** 3}
    Qn = _bmul(_bmul({1: E([X2 ** 2 * X3])}, {0: E([-one]), 1: E([X3 ** 2])}), {0: E([-one]), 1: E([X3 ** 2])})
    Dq = {0: E([(one - X3) ** 3])}
    for _ in range(3):
        Dq = _bmul(Dq, {0: E([-one]), 1: E([X3])})
    Sn = _bmul({1: E([0, 0, X2 * X3])}, _bmul({0: E([0, 0, X2 ** 2]), 1: E([-X3 ** 2])}, {0: E([0, 0, X2 ** 2]), 1: E([-X3 ** 2])}))
    Ds = {0: E([(X2 - X3) ** 3])}
    for _ in range(3):
        Ds = _bmul(Ds, {0: E([0, 0, -X2]), 1: E([X3])})
    T = _badd(_badd(_bmul(_bmul(Pn, Dq), Ds), _bmul(_bmul(Qn, Dp), Ds)), _bmul(_bmul(Sn, Dp), Dq), -1)
    N = _badd(_bmul(T, T), _bmul(_bmul(_bmul(_bmul(Pn, Qn), Dp), Dq), _bmul(Ds, Ds)), -4)
    den = one + R2 * X2
    c3 = E([one / den, 0, 0, R2 * X2 / den])
    C = c3 * c3
    jmax = max(N)
    Cp = [E([one])]
    for _ in range(jmax // 3 + 1):
        Cp.append(Cp[-1] * C)
    A = [E([0]), E([0]), E([0])]
    for j, nj in N.items():
        A[j % 3] = A[j % 3] + nj * Cp[j // 3]
    A0, A1, A2 = A
    return A0 ** 3 + C * A1 ** 3 + C * C * A2 ** 3 - 3 * C * A0 * A1 * A2


def _trim_flint(P):
    cs = P.coeffs()
    d = len(cs) - 1
    while d > 0 and cs[d].contains(0):
        d -= 1
    return acb_poly(cs[:d + 1]), d


def _deflate_flint(P, r, maxm=40):
    m = 0
    lin = acb_poly([-r, acb(1)])
    while m < maxm and P.degree() > 0:
        q, rem = divmod(P, lin)
        cs = P.coeffs()
        sz = sum(abs(c.mid()) * abs(r.mid()) ** i for i, c in enumerate(cs))
        if not (abs(rem.coeffs()[0].mid()) < 1e-35 * sz if rem.degree() >= 0 and rem.coeffs() else True):
            break
        P = q
        m += 1
    return P, m


def _polish_a2(rho2m, rho3m, a2, cwm, dps):
    c1, c2, c3 = cwm
    for _ in range(80):
        Pq = c1 + c2 * rho2m * a2
        q = a2 ** 2 * Pq ** 2 + rho2m * Pq ** 2 + c3 ** 2 * rho3m ** 3 * a2 ** 2
        dq = (2 * a2 * Pq ** 2 + 2 * a2 ** 2 * Pq * c2 * rho2m + 2 * rho2m * Pq * c2 * rho2m + 2 * c3 ** 2 * rho3m ** 3 * a2)
        st = q / dq
        a2 -= st
        if abs(st) < mp.mpf(10) ** (-(dps - 5)) * max(1, abs(a2)):
            break
    return a2


def _mid_list(P, dps):
    return [mp.mpc(mp.mpf(c.real.mid().str(dps + 5, radius=False)), mp.mpf(c.imag.mid().str(dps + 5, radius=False)))
            for c in P.coeffs()]


def _p_at(rho2, rho3, a2c, beta, dps):
    with mp.workdps(dps):
        ctx.prec = int(dps * 3.33) + 30
        cwm = _cw_mp(beta); rho2m = mp.mpf(rho2); rho3m = mp.mpf(rho3)
        a2 = _polish_a2(rho2m, rho3m, mp.mpc(a2c), cwm, dps)
        a3 = -(cwm[0] + cwm[1] * rho2m * a2) / (cwm[2] * rho3m)
        x2 = 1 / a2 ** 2; x3 = 1 / a3 ** 2
        P = p_coeffs_flint(rho2m, x2, x3)
        return _mid_list(P, dps), a2, x2, x3


def block_k_roots_flint(rho2, rho3, a2, beta, both=False, dps=DPS, maxprec=8000):
    lo, hi = dps, dps + 40
    Pl, a2l, _, _ = _p_at(rho2, rho3, a2, beta, lo)
    Ph, a2h, x2h, x3h = _p_at(rho2, rho3, a2, beta, hi)
    with mp.workdps(hi):
        # degree: exact structural zeros, then strip top coefficients that are precision noise (change between dps levels)
        d = len(Ph) - 1
        while d > 0 and Ph[d] == 0:
            d -= 1
        while d > 0 and (abs(Pl[d] - Ph[d]) > mp.mpf(10) ** (-(lo // 3)) * abs(Ph[d]) if d < len(Pl) else True):
            d -= 1
            while d > 0 and Ph[d] == 0:
                d -= 1
        P = Ph[:d + 1]
        deg = d
        # structural deflation: Mono (beta = 1) has the 12-fold extraneous root e = a2 (y2 = y3 = 1); checked remainders
        defl = []
        mono = all(abs(c - 1) < 1e-12 for c in _cw(beta))
        tolrem = mp.mpf(10) ** (-(lo // 2))
        if mono:
            for k in range(12):
                q, rem = synth_div(P, a2h)
                sz = sum(abs(c) * abs(a2h) ** i for i, c in enumerate(P))
                if abs(rem) > tolrem * sz:
                    raise ValueError('extraneous root e = a2: multiplicity check failed at k = %d' % k)
                P = q
            defl.append((complex(a2h), 12))
        # Mixed (beta != 1): no structural extraneous root; none is deflated (a squareful P makes flint fail -> more digits)
        ctx.prec = int(hi * 3.33) + 30
        Pa = acb_poly([_acb(c) for c in P])
        balls = Pa.roots(tol=1e-30, maxprec=maxprec)
        rts = [mp.mpc(mp.mpf(b.real.mid().str(hi + 5, radius=False)), mp.mpf(b.imag.mid().str(hi + 5, radius=False)))
               for b in balls]
        rads = [float(abs(b.rad())) for b in balls]
        # validity: every root must zero the sign-class norm on some cube-root branch (relative residual)
        worst = mp.mpf(0)
        for z in rts:
            gs, _ = g_branches(z, mp.mpf(rho2), x2h)
            r_ = min(num_rel(z, gg, x2h, x3h) for gg in gs)
            if r_ > worst:
                worst = r_
        if worst > mp.mpf(10) ** (-12):
            raise ValueError('root validity failed (relative Num residual %s at %d digits)' % (mp.nstr(worst, 3), lo))
    with mp.workdps(lo):
        rho2m = mp.mpf(rho2)
        x2 = mp.mpc(x2h); x3 = mp.mpc(x3h)
        rts_lo = [mp.mpc(z) for z in rts]
        seps = []
        for i in range(len(rts_lo)):
            for j in range(i):
                seps.append(float(abs(rts_lo[i] - rts_lo[j]) / max(abs(rts_lo[i]), abs(rts_lo[j]))))
        lifts = []
        for z in rts_lo:
            lifts.extend(lifts_of(z, rho2m, x2, x3, both=both))
        return dict(rho2=rho2, rho3=rho3, beta=_bout(beta), a2=complex(a2h), x2=complex(x2), x3=complex(x3),
                    degree=deg, deflated=defl, n_roots=len(rts_lo), roots=[complex(z) for z in rts_lo], lifts=lifts,
                    dps=lo, checks=dict(max_num_rel=float(worst), max_ball_radius=max(rads) if rads else 0.0, min_rel_sep=min(seps) if seps else 1.0,
                                        n_clustered=sum(1 for s_ in seps if s_ < 1e-3), certified_isolation=True))


def block_k_roots(rho2, rho3, a2, beta, both=False, dps=DPS):
    """MAIN ENTRY. All genuine block-K roots e = d25 at (rho2, rho3, a2, beta) with their lifts (see module doc).
    flint path (certified isolation of the deflated polynomial, ~1-2 s per branch); falls back to the pure mpmath path
    (Aberth polish, slower) if flint reports a failure. The result dict carries 'method'."""
    out = None
    errs = []
    for dd in (dps, 2 * dps, 4 * dps):
        try:
            out = block_k_roots_flint(rho2, rho3, a2, beta, both=both, dps=dd)
            out['method'] = 'flint dps %d' % dd
            break
        except (ValueError, ZeroDivisionError) as ex:
            errs.append('dps %d: %s' % (dd, str(ex)[:120]))
    if out is None:
        raise ValueError('bkroots: all precision levels failed: ' + '; '.join(errs))
    out['failed_levels'] = errs
    roots_with = set()
    for L in out['lifts']:
        if 'mu' in L:
            roots_with.add(complex(L['e']))
    out['checks']['n_roots_without_positive_lift'] = sum(1 for z in out['roots'] if complex(z) not in roots_with) if not both else None
    return out


def all_branches(rho2, rho3, beta, both=False, dps=DPS):
    """block_k_roots for the four quartic branches a2 of Q_beta (list of result dicts)."""
    return [block_k_roots(rho2, rho3, a2, beta, both=both, dps=dps) for a2 in quartic_roots(rho2, rho3, beta)]

def _main():
    r2, r3 = float(sys.argv[1]), float(sys.argv[2])
    bs = sys.argv[3]
    beta = {'mono': 1.0 + 0j, 'ip': 1j, 'im': -1j}.get(bs)
    if beta is None:
        re_, im_ = (float(t) for t in bs.split(','))
        beta = complex(re_, im_)
    a2s = quartic_roots(r2, r3, beta)
    brs = [int(sys.argv[4])] if len(sys.argv) > 4 else range(len(a2s))
    for b in brs:
        out = block_k_roots(r2, r3, a2s[b], beta)
        lf = out['lifts']
        nmu = sum(1 for L in lf if 'mu' in L)
        print('[%s] ' % out['method'] + 'branch %d a2 %s: degree %d, deflated %s, genuine roots %d, Re mu > 0 lifts %d, max ball radius %.1e, '
              'min rel sep %.1e, clustered pairs %d' % (b, out['a2'], out['degree'], out['deflated'], out['n_roots'], nmu,
                                                        out['checks'].get('max_ball_radius', out['checks'].get('max_rel_residual', -1.0)), out['checks']['min_rel_sep'],
                                                        out['checks']['n_clustered']))
        bad = [L for L in lf if 'mu' in L and (L['res25rel'] > 1e-12 or L['relG'] > 1e-12)]
        print('   lifts with res25 / G residual > 1e-12: %d' % len(bad))


if __name__ == '__main__':
    _main()

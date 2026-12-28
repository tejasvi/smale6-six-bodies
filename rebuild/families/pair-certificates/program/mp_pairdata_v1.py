"""The member test of a pair certificate: disk around the square root of tau, hulls of the two zeros in plain variables (Lean: MixPair1.PairTM.checkPair)."""
import json
import math
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mixtm4_twin_v1 as T
import mixcore_twin_v4 as C
import mixcheckE_twin_v1 as E
import mixfact_twin_v1 as F

sys.set_int_max_str_digits(0)
_P = json.load(open(os.path.dirname(os.path.abspath(__file__)) + '/progs/plain.json'))
PPROG, POUT = [tuple(x) for x in _P['ins']], _P['out']
S = 64


def fkind(xi, j):
    if j == 0:
        return ('zero',)
    if j == xi:
        return ('one',)
    return ('var', j - 1 if j < xi else j - 2)


def memT(K, xi, env, rT, j):
    base = C.getD(env, 3 + j, T.czero)
    k = fkind(xi, j)
    if k[0] == 'zero':
        return base
    if k[0] == 'one':
        return T.cadd(K, base, rT)
    return T.cadd(K, base, T.cmulC(K, rT, C.getD(env, 9 + k[1], T.czero)))


def memEnv(K, xi, env, rT):
    return env[:3] + [memT(K, xi, env, rT, j) for j in range(6)]


def rootT(K, tr, ti, te, dN):
    return T.caddErr(F.ccstD(K, tr, ti, te), dN, dN)


def csqrt_dy(cr, ci, te):
    """dyadic t0 = (tr + i ti) / 2^te with t0^2 ~ (cr + i ci) / 2^S (integer Newton on the Gaussian square root)"""
    x = complex(cr, ci) / 2.0 ** S
    t = x ** 0.5
    tr, ti = int(round(t.real * 2 ** te)), int(round(t.imag * 2 ** te))
    from fractions import Fraction as Fr
    xr, xi_ = Fr(cr, 2 ** S), Fr(ci, 2 ** S)
    a, b = Fr(tr, 2 ** te), Fr(ti, 2 ** te)
    for _ in range(2):
        n2 = a * a + b * b
        if n2 == 0:
            break
        qr, qi = (xr * a + xi_ * b) / n2, (xi_ * a - xr * b) / n2
        a, b = (a + qr) / 2, (b + qi) / 2
    return int(round(a * 2 ** te)), int(round(b * 2 ** te))


def ceil_sqrt(n):
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r >= n else r + 1


def tauB(K, T13, tr, ti, te, er, ei, dN):
    hb = F.hullB(K, T13, (tr * tr - ti * ti, 2 * tr * ti, 2 * te, er, ei))
    if tr == 0 and ti == 0:
        cond = (er + ei) * 2 ** K.S <= dN * dN
    else:
        cond = (er + ei) ** 2 * 2 ** (2 * te) <= dN * dN * (tr * tr + ti * ti)
    return hb and cond


def tau_data(K, T13, mode):
    """-> (tr, ti, te, er, ei, dN) for mode 'sep' (t0 = sqrt of the centre) or 'disk' (t0 = 0)"""
    te = K.S
    if mode == 'disk':
        tr = ti = 0
    else:
        tr, ti = csqrt_dy(E.c0(K, T13[0]), E.c0(K, T13[1]), te)
    D = T.csub(K, T13, F.ccstD(K, tr * tr - ti * ti, 2 * tr * ti, 2 * te))
    er, ei = T.mag1(K, D[0]), T.mag1(K, D[1])
    if mode == 'disk':
        dN = ceil_sqrt((er + ei) * 2 ** K.S)
    else:
        n2 = tr * tr + ti * ti
        if n2 == 0:
            return None
        num = (er + ei) ** 2 * 2 ** (2 * te)
        dN = ceil_sqrt(-(-num // n2))
    return (tr, ti, te, er, ei, dN)


def member(KM, O, xi, envM, rT):
    env = memEnv(KM, xi, envM, rT)
    flag = E.nzTest(KM, C.getD(env, 4, T.czero)) and E.nzTest(KM, C.getD(env, 5, T.czero))
    V = C.tvalues(O, env, PPROG)
    HD = []
    for c in range(5):
        reg = C.getD(POUT, c, 0)
        HD.append((reg,) + F.hull_data(KM, C.tget(O, V, reg)))
    ok = all(F.hullB(KM, C.tget(O, V, d[0]), d[1:]) for d in HD)
    return flag, ok, HD


def prod_test(KM, xi, envM):
    """the products c_k^2 - tau eta_k^2, k = 1, 2, over the box, each turned by a constant near the conjugate of its middle value (Lean: SCPP.prodB): do they stay away from zero, and the two constants"""
    ok, W, tau = [], [], C.getD(envM, 13, T.czero)
    for k in (1, 2):
        c, f = C.getD(envM, 3 + k, T.czero), fkind(xi, k)
        if f[0] == 'one':
            m = tau
        else:
            e = C.getD(envM, 9 + f[1], T.czero)
            m = T.cmulC(KM, tau, T.cmulC(KM, e, e))
        p = T.csub(KM, T.cmulC(KM, c, c), m)
        a, b = E.c0(KM, p[0]), E.c0(KM, p[1])
        n = math.hypot(a, b)
        W.append((1, 0, 0) if n == 0 else (int(round(1024 * a / n)), -int(round(1024 * b / n)), 10))
        ok.append(bool(E.nzTest(KM, T.cmulC(KM, F.ccstD(KM, *W[-1]), p))))
    return ok, W


def pair_data(Ks, ct, xi, prod=False):
    gR, gM, xdeg, ydeg = ct['cfg']
    KR, KM, KC = Ks[gR], Ks[gM], Ks[xdeg]
    X, Y = C.newton(Ks, 3, 11, xdeg, ydeg, ct['pc'], ct['h'], ct['x0'], ct['y0'], ct['prog'], ct['out'])
    verdict = None
    if os.environ.get('PAIRDATA_VERDICT') == '1':
        try:
            vok, vworst, _, _ = C.checkCore(KR, KM, KC, Ks[ydeg], 3, 11, ct['prog'], ct['out'], ct['pc'], ct['h'], ct['rR'],
                                           ct['rI'], X, Y, detail=True)
        except OverflowError:
            vok, vworst = False, float('inf')
        verdict = dict(ok=bool(vok), worst=float(vworst))
    XR = E.xR(KR, KC, X)
    envM = E.envMof(KR, KM, 11, ct['pc'], ct['h'], ct['rR'], ct['rI'], XR)
    O = C.rops(KM)
    res = dict(pos=F.posB(ct['pc'], ct['h']), c3=E.nzTest(KM, C.getD(envM, 6, T.czero)),
               A2D=F.hull_data(KM, C.getD(envM, 3, T.czero)))
    T13 = C.getD(envM, 13, T.czero)
    best = None
    for mode in ('sep', 'disk'):
        td = tau_data(KM, T13, mode)
        if td is None:
            continue
        tr, ti, te, er, ei, dN = td
        if not tauB(KM, T13, tr, ti, te, er, ei, dN):
            continue
        fA, okA, HAD = member(KM, O, xi, envM, rootT(KM, tr, ti, te, dN))
        fB, okB, HBD = member(KM, O, xi, envM, rootT(KM, -tr, -ti, te, dN))
        cand = dict(mode=mode, tau=td, delta=dN / 2.0 ** KM.S, flagA=fA, flagB=fB, hullsA=okA, hullsB=okB, HAD=HAD, HBD=HBD)
        cand['pass'] = fA and fB and okA and okB
        if best is None or (cand['pass'] and (not best['pass'] or cand['delta'] < best['delta'])):
            best = cand
    res['member'] = best
    res['verdict'] = verdict
    res['pass'] = bool(res['pos'] and res['c3'] and best is not None and best['pass'] and (verdict is None or verdict['ok']))
    if prod:
        ok, res['turn'] = prod_test(KM, xi, envM)
        res['pass'] = bool(res['pos'] and res['c3'] and best is not None and best['hullsA'] and best['hullsB'] and all(ok))
    return res

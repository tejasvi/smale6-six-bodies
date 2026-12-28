import numpy as np

import mmd_kh_v1 as KH
from mma_singj_v1 import values

def ineq2(la, ha, ln, ld, he, hu, ls, sn):
    sd, O = 1024, KH.O
    M = ln * sn ** 3 + (ha + ln) * sd ** 3
    P = O * ln ** 2 * sn ** 4 + O * ln ** 2 * sn ** 3 * sd + O * ln * la * (sn ** 3 * sd + sd ** 4) + ls * la ** 2 * sd ** 4
    a, b = M * ha ** 3 * he ** 3 * hu * sd ** 9 * O ** 2, ld * P ** 3
    return a < b, (a / b if b else float('inf'))

def hints(P, PG, V4, ly, chart, zt, pv):

    prog, o = KH.program(chart)
    v = values(prog, zt, pv, max(o[0], o[2]))
    out = []
    for k in (o[2], o[0]):
        A = np.broadcast_to(v[k], np.broadcast(*zt).shape)
        if not np.all(np.isfinite(A)) or np.abs(A).min() < 1e-6 * np.abs(A).max() or np.abs(A).min() == 0:
            out.append(None)
            continue
        try:
            co = PG.to_model(ly, P.taylor3(1 / A, P.G['N'], 6)[0])[1]
            out.append(tuple(V4.rnd_abs(p, ly.s, 24) for p in co))
        except (AssertionError, OverflowError):
            out.append(None)
    return out

def hkillj2(P, R, KL, chart, fins, pins, kl, HJ):

    ly = P.G['ly']
    dn = lambda v: max(v - (v >> 24) - 1, 0)
    up = lambda v: v + (v >> 24) + 1
    if HJ[1] is None:
        return None, 'no hint for A1'
    prog, o = KH.program(chart)
    res, ok = R.eval_prog(ly, prog, fins, pins, [])
    if not ok:
        return None, 'guard'
    A0, N0, D0, E0, S = [R.node_at(res, k) for k in o]
    U = pins[3]
    j1, ok1 = R.cm_mk(ly, *HJ[1])
    a1, g1 = R.cm_mul(ly, A0, j1)
    if not ok1 or not g1 or not KL.lo_ok(ly, a1, 1):
        return None, 'A1 may vanish'
    if any(m[2] >= ly.HALF for m in (S, U)):
        return None, 'size'
    ls, hu, sn, best = dn(KL.lo_best(ly, S)), up(KL.hiv(ly, U)), KH.sn_of(kl), None
    for w in (0, 1):
        if HJ[w] is None:
            continue
        j, okj = R.cm_mk(ly, *HJ[w])
        pr = [R.cm_mul(ly, m, j) for m in (A0, N0, D0, E0)]
        if not okj or not all(g for _, g in pr) or any(m[2] >= ly.HALF for m, _ in pr):
            continue
        A, N, D, E = [m for m, _ in pr]
        la, ln, ld = [dn(KL.lo_best(ly, m)) for m in (A, N, D)]
        ha, he = up(KL.hiv(ly, A)), up(KL.hiv(ly, E))
        if ld <= 0 or max(la, ld, ls) >> 100:
            continue
        good, ratio = ineq2(la, ha, ln, ld, he, hu, ls, sn)
        if best is None or ratio < best[1]:
            best = (dict(la=la, ld=ld, ln=ln, ls=ls, sn=sn, which=w, good=good), ratio)
    if best is None:
        return None, 'B1 may vanish'
    return best if best[0]['good'] else (None, 'ratio %.3g' % best[1])

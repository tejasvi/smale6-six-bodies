import numpy as np

import mmd_kh_v1 as KH

def values(prog, fv, pv, last):

    v = []
    for i, t in enumerate(prog[:last + 1]):
        if t[0] == 'fv':
            v.append(np.asarray(fv[t[1]], dtype=complex))
        elif t[0] == 'pv':
            v.append(np.asarray(pv[t[1]], dtype=complex))
        elif t[0] == 'cst':
            v.append(np.asarray(complex(t[1], t[2]) / KH.O))
        else:
            x, y = v[i - t[1]], v[i - t[2]]
            v.append(x * y if t[0] == 'mul' else x + y if t[0] == 'add' else x - y)
    return v

def hint(P, PG, V4, ly, chart, zt, pv):

    prog, o = KH.program(chart)
    A = values(prog, zt, pv, o[0])[o[0]]
    A = np.broadcast_to(A, np.broadcast(*zt).shape)
    if not np.all(np.isfinite(A)) or np.abs(A).min() < 1e-7 * np.abs(A).max() or np.abs(A).min() == 0:
        return None
    try:
        co = PG.to_model(ly, P.taylor3(1 / A, P.G['N'], 6)[0])[1]
    except (AssertionError, OverflowError):
        return None
    return tuple(V4.rnd_abs(p, ly.s, 24) for p in co)

def hkillj(P, R, KL, chart, fins, pins, kl, J):

    ly = P.G['ly']
    dn = lambda v: max(v - (v >> 24) - 1, 0)
    up = lambda v: v + (v >> 24) + 1
    prog, o = KH.program(chart)
    res, ok = R.eval_prog(ly, prog, fins, pins, [])
    if not ok:
        return None, 'guard'
    j, okj = R.cm_mk(ly, *J)
    if not okj:
        return None, 'hint'
    A, N, D, E, S = [R.node_at(res, k) for k in o]
    pr = [R.cm_mul(ly, m, j) for m in (A, N, D, E)]
    if not all(g for _, g in pr):
        return None, 'guard of the products'
    A, N, D, E = [m for m, _ in pr]
    U = pins[3]
    if any(m[2] >= ly.HALF for m in (A, N, D, E, S, U)):
        return None, 'size'
    la, ln, ld, ls = [dn(KL.lo_best(ly, m)) for m in (A, N, D, S)]
    ha, he, hu = up(KL.hiv(ly, A)), up(KL.hiv(ly, E)), up(KL.hiv(ly, U))
    sn = KH.sn_of(kl)
    if la <= 0 or ld <= 0:
        return None, 'A1 or B1 may vanish'
    if la >> 100 or ld >> 100 or ls >> 100:
        return None, 'range'
    good, ratio = KH.ineq(la, ha, ln, ld, he, hu, ls, sn)
    return ((la, ld, ln, ls, sn), ratio) if good else (None, 'ratio %.3g' % ratio)

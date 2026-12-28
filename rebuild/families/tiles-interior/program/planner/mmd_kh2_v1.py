from math import isqrt
import mmd_kh_v1 as KH

def up2(R, KL, ly, M):

    m, ok = R.cm_mul(ly, M, (M[0], -M[1], M[2], M[3]))
    if not ok or m[2] >= ly.HALF:
        return None
    v = KL.hiv(ly, m) << 60
    h = isqrt(v)
    return h if h * h >= v else h + 1

def hkill2(P, R, KL, chart, fins, pins, kl):

    ly = P.G['ly']
    dn = lambda v: max(v - (v >> 24) - 1, 0)
    prog, o = KH.program(chart)
    res, ok = R.eval_prog(ly, prog, fins, pins, [])
    if not ok:
        return None, 'guard'
    A, N, D, E, S = [R.node_at(res, k) for k in o]
    if any(m[2] >= ly.HALF for m in (A, N, D, E, S, pins[3])):
        return None, 'size'
    ha, he, hu = [up2(R, KL, ly, m) for m in (A, E, pins[3])]
    if None in (ha, he, hu):
        return None, 'size of a square'
    la, ln, ld, ls = [dn(KL.lo_best(ly, m)) for m in (A, N, D, S)]
    if la <= 0 or ld <= 0:
        return None, 'A1 or B1 may vanish'
    sn = KH.sn_of(kl)
    good, ratio = KH.ineq(la, ha, ln, ld, he, hu, ls, sn)
    return ((la, ld, ln, ls, sn, ha, he, hu), ratio) if good else (None, 'ratio %.3g' % ratio)

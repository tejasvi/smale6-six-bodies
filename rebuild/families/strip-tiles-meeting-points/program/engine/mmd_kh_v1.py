import mmd_khgen_v1 as GN

O = 1 << 60
PR = {}

def icbrt(n):
    x = int(round(n ** (1 / 3)))
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x

def program(chart):
    k = tuple(q in chart for q in ('12', '13', '23'))
    if k not in PR:
        b, o = GN.compact(*GN.prog(*k))
        L = []
        for i, t in enumerate(b.n):
            L.append(('cst', O, 0) if t[0] == 'cst' else (t if t[0] in ('fv', 'pv') else (t[0], i - t[1], i - t[2])))
        PR[k] = (L, o)
    return PR[k]

def sn_of(kl):

    return max(2048, icbrt(max(kl - 1024, 0) << 20))

def ineq(la, ha, ln, ld, he, hu, ls, sn):
    sd = 1024
    M = ln * sn ** 3 + (ha + ln) * sd ** 3
    P = O * ln ** 2 * sn ** 4 + O * ln * (ha + ln) * sn ** 3 * sd + (O * ln * ha + ls * ha ** 2) * sd ** 4
    a, b = M * he ** 3 * hu * ha ** 5 * sd ** 9 * O ** 2, P ** 3 * ld * la ** 2
    return a < b, (a / b if b else float('inf'))

def hkill(P, R, KL, chart, fins, pins, kl):

    ly = P.G['ly']
    dn = lambda v: max(v - (v >> 24) - 1, 0)
    up = lambda v: v + (v >> 24) + 1
    prog, o = program(chart)
    res, ok = R.eval_prog(ly, prog, fins, pins, [])
    if not ok:
        return None, 'guard'
    A, N, D, E, S = [R.node_at(res, k) for k in o]
    U = pins[3]
    if any(m[2] >= ly.HALF for m in (A, N, D, E, S, U)):
        return None, 'size'
    la, ln, ld, ls = [dn(KL.lo_best(ly, m)) for m in (A, N, D, S)]
    ha, he, hu = up(KL.hiv(ly, A)), up(KL.hiv(ly, E)), up(KL.hiv(ly, U))
    sn = sn_of(kl)
    if la <= 0 or ld <= 0:
        return None, 'A1 or B1 may vanish'
    good, ratio = ineq(la, ha, ln, ld, he, hu, ls, sn)
    return ((la, ld, ln, ls, sn), ratio) if good else (None, 'ratio %.3g' % ratio)

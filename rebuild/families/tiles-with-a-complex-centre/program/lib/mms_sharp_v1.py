import ptm_ref_v1 as R
from ptm_pp_gen_v1 import tube_check_models
DH = 10
LH = {}

def layh(pinsf):
    if 'ly' not in LH:
        LH['ly'] = R.Lay(3, DH, 60, 184)
        LH['pins'] = pinsf(LH['ly'])
    return (LH['ly'], LH['pins'])

def resid(sysm, cc, yy, pinsf):
    lh, pins = layh(pinsf)
    cen = [R.cm_mk(lh, lh.pack(p), lh.pack(q))[0] for p, q in cc]
    res, ok = R.eval_prog(lh, sysm.Fprog, cen, pins, [])
    if not ok:
        return None
    F = [R.node_at(res, k) for k in sysm.Fo]
    out = []
    for row in yy:
        acc = R.cm_cst(lh, 0, 0)
        for (p, q), f in zip(row, F):
            m, o0 = R.cm_mk(lh, lh.pack(p), lh.pack(q))
            t, o = R.cm_mul(lh, m, f)
            if not (o and o0):
                return None
            acc = R.cm_add(acc, t)
        acc, o = R.cm_norm(lh, acc)
        if not o:
            return None
        v = R.cm_hi(acc)
        out.append(int(v) + int(v) // 100 + 16)
    return out

def radii(l6, sysm, cenD, Ym, pins, rho, maxit=12):
    O, n = (l6.ONE, sysm.n)
    rad, last = ([r * 27 // 20 + 64 for r in rho], None)
    for _ in range(maxit):
        _, _, Bm = tube_check_models(l6, sysm, cenD, Ym, pins, rad)
        tot = [rho[i] + sum((Bm[i][k] * rad[k] for k in range(n))) // O for i in range(n)]
        tot = [t + t // 100 + 8 for t in tot]
        if all((a < b for a, b in zip(tot, rad))):
            return ([int(v) for v in rad], max((sum(Bm[i]) / O for i in range(n))))
        gr = max((t / r for t, r in zip(tot, rad)))
        if max(tot) > O // 2 or gr > 60 or (last is not None and gr > 1.3 and (gr > 0.98 * last)):
            return None
        last = gr
        rad = [t * 27 // 20 + 1 for t in tot]
    return None

def ints(co):
    f = float(1 << 60)
    return ({a: int(round(c.real * f)) for a, c in co.items()}, {a: int(round(c.imag * f)) for a, c in co.items()})

def sharp(l6, sysm, cos, Yc, pins, pinsf):
    cc = [ints(c) for c in cos]
    yy = [[ints(c) for c in row] for row in Yc]
    rs = resid(sysm, cc, yy, pinsf)
    if rs is None:
        return (False, None, None, None)
    cenD = [(l6.pack(p), l6.pack(q)) for p, q in cc]
    Ym = [[R.cm_mk(l6, l6.pack(p), l6.pack(q))[0] for p, q in row] for row in yy]
    r = radii(l6, sysm, cenD, Ym, pins, rs)
    return (False, None, None, rs) if r is None else (True, r[0], r[1], rs)

import numpy as np

def track2(P, c, move=0.25, smin=1.0 / 512, h0=0.125):
    from ptm_pp_gen_v1 import newton
    sysm = P.system_for(c['chart'])
    shp = P.G['T'][0].shape
    z = [np.full(shp, v, dtype=complex) for v in c['z0']]
    z, _ = newton(sysm, z, P.base(0.0, 0.0), iters=3)
    s, h, good, nst = (0.0, h0, 0, 0)
    prev = None
    while s < 1.0 - 1e-12:
        h = min(h, 1.0 - s)
        nst += 1
        if nst > 400:
            return (None, nst)
        z0 = z if prev is None else [v + (v - w) * (h / prev[1]) for v, w in zip(z, prev[0])]
        with np.errstate(all='ignore'):
            try:
                z1, err = newton(sysm, [v.copy() for v in z0], P.base(s + h, s + h), iters=4)
                z2, err2 = newton(sysm, [v.copy() for v in z1], P.base(s + h, s + h), iters=1)
                ok = all((np.all(np.isfinite(v)) for v in z2))
                if ok:
                    rel = max((float(np.max(np.abs(u - v) / (np.abs(v) + 0.05))) for u, v in zip(z2, z1)))
                    mv = max((float(np.max(np.abs(u - v) / (np.abs(v) + 0.05))) for u, v in zip(z2, z)))
                    ok = rel < 1e-09 and mv < move
            except np.linalg.LinAlgError:
                ok = False
        if ok:
            prev = (z, h)
            z = z2
            s += h
            good += 1
            if good >= 2:
                h *= 2
                good = 0
        else:
            h /= 2
            good = 0
            if h < smin:
                return (None, nst)
    return (z, nst)

import numpy as np

def sharp_tube(P, sysm, zt, pins, z0, safety=1.6, maxit=7):
    import ptm_pp_gen_v1 as PG
    to_model = PG.to_model
    G = P.G
    ly, N, d, O = G['ly'], G['N'], G['d'], G['ly'].ONE
    n = sysm.n
    ft = [P.taylor3(z, N, d) for z in zt]
    cos, tails = [f[0] for f in ft], [float(f[1]) for f in ft]
    res = dict(tails=tails)
    try:
        cenD = [to_model(ly, co)[1] for co in cos]
        T0, T1, T2 = G['T']
        cv = [P.peval3(co, T0, T1, T2) for co in cos]
        bv = P.base(1.0, 1.0)
        Jv = sysm.Jnum(cv, bv)
        Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T0.shape) for j in range(n)], -1) for i in range(n)], -2)
        Yv = np.linalg.inv(Jm)
        Ym = [[to_model(ly, P.taylor3(Yv[..., i, j], N, d)[0])[0] for j in range(n)] for i in range(n)]
    except (AssertionError, np.linalg.LinAlgError) as ex:
        res.update(ok=False, reason='layout' if isinstance(ex, AssertionError) else 'singular')
        return res, None
    Fv = [np.broadcast_to(np.asarray(v, dtype=complex), T0.shape) for v in sysm.Fnum(cv, bv)]
    l1 = []
    for i in range(n):
        co, tl = P.taylor3(sum(Yv[..., i, k] * Fv[k] for k in range(n)), N, d)
        l1.append(int((sum(abs(v) for v in co.values()) + float(tl)) * O) + 64)

    fs = list(zt) + [np.broadcast_to(np.asarray(bv[3], dtype=complex), T0.shape)]
    sz = [float(np.mean(np.abs(z))) + 0.02 for z in fs]
    t6 = max(float(P.taylor3(z, N, 6)[1]) / c for z, c in zip(fs, sz)) + 1e-14
    t10 = max(float(P.taylor3(z, N, 10)[1]) / c for z, c in zip(fs, sz)) + 1e-14
    q10 = min(1.0, t10 / t6)
    _, rho6, _ = PG.tube_check_models(ly, sysm, cenD, Ym, pins, [1 << 20] * n)
    rs = [int(1.35 * a + safety * q10 * b) + 256 for a, b in zip(l1, rho6)]
    rad = [r * 27 // 20 + 1 for r in rs]
    ok, Bm, hist = False, None, []
    for it in range(maxit):
        g, rho, Bm = PG.tube_check_models(ly, sysm, cenD, Ym, pins, rad)
        tot = [rs[i] + sum(Bm[i][k] * rad[k] for k in range(n)) // O for i in range(n)]
        if all(a < b for a, b in zip(tot, rad)):
            ok = True
            break
        gr = max(t / r for t, r in zip(tot, rad))
        hist.append(gr)
        if max(tot) > O // 2 or (it >= 1 and hist[-1] > 0.98 * hist[-2] and gr > 1.35) or gr > 40:
            break
        rad = [t * 27 // 20 + 1 for t in tot]
    sc = [max(abs(complex(v)), 1e-3) for v in z0]
    res.update(ok=ok, reason=None if ok else 'krawczyk', its=it + 1, rad=[int(v) for v in rad], cenD=[[int(a), int(b)] for a, b in cenD],
               maxBrow=max(sum(Bm[i]) / O for i in range(n)), relr=max(rad[k] / O / sc[k] for k in range(n)), rs=[int(v) for v in rs], sharp=True, q10=q10)
    return res, (cos, cenD, cv, bv)

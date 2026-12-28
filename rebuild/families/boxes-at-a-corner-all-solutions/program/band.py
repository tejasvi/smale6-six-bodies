"""band.py: the certificate of a box |t - tc| <= h, |g - gc| <= hg of the end chart: a tube for each of the 120 solutions."""
import centre_roots
import end_kit as EK
mp = EK.mp


def classify(b, x):
    s, v = x['s'], x['v']; A2 = b['A2']
    d = {'S': abs(s), 'V0': abs(v), 'Mp': abs(s - b['sMp']), 'Mm': abs(s - b['sMm']), 'Up': abs(v - b['vUp']),
         'Um': abs(v - b['vUm']), 'L1': abs(v - A2 * s), 'L2': abs(v + A2 * s)}
    k = min(d, key=lambda k: d[k])
    rho = mp.re(x['u13'] / x['u23'])               # u13 / u23 -> +1 or -1 in the L clusters
    if k == 'L1':
        if abs(s - 1) < 0.3: return 'L1op' if rho > 0 else 'L1om'
        return 'L1d' if rho > 0 else 'L1'
    if k == 'L2':
        return 'L2d' if rho < 0 else 'L2'
    return k


def start(kind, b, x):
    t = b['t']; s, v, u12, u13, u23 = x['s'], x['v'], x['u12'], x['u13'], x['u23']
    if kind == 'S': return s / t ** 3, [v, t * u12, u13, u23]
    if kind == 'V0': return v / t ** 3, [s, t * u12, u13, u23]
    if kind in ('Mp', 'Mm'):
        sM = b['sMp'] if kind == 'Mp' else b['sMm']
        return (s - sM) / t ** 2, [v, t * u12, u13, t * u23]
    if kind in ('Up', 'Um'):
        vU = b['vUp'] if kind == 'Up' else b['vUm']
        return (v - vU) / t ** 2, [s, t * u12, t * u13, u23]
    lam, m, mode = EK.LKINDS[kind]
    A2, A3 = b['A2'], b['A3']
    r = v / s
    refs = [1 / (r ** 3 + b['mu2'] * A2), s, t ** 2 * u12, u13, u23]
    if mode in ('om', 'op'): refs.append(1 / (A3 * A3 - A3 * A2 * s + A2 * A2 * s * s))
    if mode in ('d', 'op'):
        T13 = -(1 - A3) * (A3 - v * v); T23 = -(A2 - A3) * (A3 - A2 * s * s)
        refs.append(1 / (T13 * T23 * (u13 + lam * u23)))
    return (r - lam * A2) / t ** m, refs


def rot_refs(pr, b, zval, xs):
    env = [zval] + EK.base_env_pt(b) + list(xs)
    out = []
    for kind, R in pr['rot']:
        Rv = EK.ev_c(R.t, env); x = 1 / mp.sqrt(Rv); env.append(x); out.append(x)
    return out


RADII = [EK.fx(mp.mpf(10) ** -e) for e in (12, 9, 7, 6, 5, 4, 3, 2)]


def certificate(tc, h, gc, hg, without=()):
    """dict(box, basecands, recs): recs = the solutions in the order of python-flint, without the families named in `without`"""
    BT, why = EK.base_tk(tc, h, gc, hg); assert BT is not None, why; b0 = BT['b0']; C = BT['C']; roots = centre_roots.as_numbers(centre_roots.solutions(tc, gc, 120)); mp.mp.dps = 60; recs = []
    for x in roots:
        kind = classify(b0, x)
        if kind in without: continue
        pr = EK.PROGS[kind]; z0, refs = start(kind, b0, x); z, refs = EK.newton(pr, b0, z0, refs); zf, xf, rf = EK.track(pr, tc, h, gc, hg, z, refs, rot_refs(pr, b0, z, refs))
        kc, why = EK.krawczyk(pr, BT, zf, xf, RADII); assert kc is not None, why; envD = EK.cert_steps(C, pr['rot'], kc['envB'], rf); assert envD is not None; kP, kM = EK.class_kills(pr, BT, envD); assert kP and kM
        recs.append(dict(kind=kind, rad=kc['rad'], A=kc['A'], zf=zf, xf=xf, rf=rf, killP=kP, killM=kM, sT=EK.ev_tk(pr['sexp'].t, envD, C), comps=[EK.ev_tk(e.t, envD, C) for e in pr['comps'].values()]))
    return dict(box=(tc, h, gc, hg), recs=recs, basecands=BT['cands'])

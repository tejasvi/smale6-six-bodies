import json
import os
import sys

import numpy as np

SCALE = 2 ** 30

def load_engine(root):
    root = os.path.abspath(root)
    for p in ('d3lean/ptm', 'd3np_end/adisc', 'd3np_adisc'):
        sys.path.insert(0, os.path.join(root, p))
    import prodrec_verify_v1 as PV
    return PV, PV.P, PV.D

# ------------------------------------------------------------------ the MM quartic
def coef(m1, m2, T):
    m3 = 1 - m1 - m2
    z = (T - 1j) / (T + 1j)
    return [m1 * m2 ** 2 * z ** 2, 2 * m1 ** 2 * m2 * z, m1 ** 3 + (m2 ** 3 + m3 ** 3) * z ** 2, 2 * m1 * m2 ** 2 * z, m1 ** 2 * m2]

def pval(c, u):
    p = c[0] * u + c[1]
    dp = c[0]
    dp = dp * u + p
    p = p * u + c[2]
    dp = dp * u + p
    p = p * u + c[3]
    dp = dp * u + p
    p = p * u + c[4]
    return p, dp

def roots_at(m1, m2, T):
    return np.roots(coef(m1, m2, T))

def newton_u(m1, m2, T, u, its=6):
    c = coef(m1, m2, T)
    step = np.inf
    for _ in range(its):
        p, dp = pval(c, u)
        du = p / dp
        u = u - du
        step = np.max(np.abs(du))
    return u, float(step)

def follow(m1c, m2c, T0, u0, m1, m2, T, steps=12):

    m1, m2, T = [np.asarray(v, dtype=complex) for v in (m1, m2, T)]
    while True:
        u = np.full(np.broadcast(m1, m2, T).shape, u0, dtype=complex)
        ok = True
        for k in range(1, steps + 1):
            s = k / steps
            v, e = newton_u(m1c + s * (m1 - m1c), m2c + s * (m2 - m2c), T0 + s * (T - T0), u, 5)
            if not np.isfinite(e) or np.max(np.abs(v - u) / np.abs(u)) > 0.03 or e > 1e-9:
                ok = False
                break
            u = v
        if ok:
            return u
        steps *= 2
        if steps > 400:
            raise RuntimeError('root continuation fails (branch point near the base box)')

def named_roots(m1c, m2c, Tc):

    out = []
    for u in roots_at(m1c, m2c, Tc):
        cur = u
        ts = np.linspace(Tc, 0.0, 41)
        for T in ts[1:]:
            cur, _ = newton_u(m1c, m2c, T, cur, 6)
        out.append(dict(u=complex(u), a=complex(u) ** 2, upp=complex(cur), app=complex(cur) ** 2))
    return out

# ------------------------------------------------------------------ base charts
def chart_T(m1q, m2q, hq, T0, T1, uc):

    return dict(kind='T', m1q=m1q, m2q=m2q, hq=hq, Tc=0.5 * (T0 + T1), rT=0.5 * (T1 - T0), uc=complex(uc))

def band_fit(m1c, m2c, h, T0, T1, uc, n=5, nT=9):

    Tc = 0.5 * (T0 + T1)
    g = np.linspace(-1, 1, n)
    A1, A2, A3 = np.meshgrid(g, g, np.linspace(-1, 1, nT), indexing='ij')
    A1, A2, A3 = A1.ravel(), A2.ravel(), A3.ravel()
    u = follow(m1c, m2c, Tc, uc, m1c + h * A1, m2c + h * A2, Tc + 0.5 * (T1 - T0) * A3)
    a = u ** 2
    M = np.stack([np.ones_like(A1), A1, A2], 1).astype(complex)
    w = np.ones(len(a))
    for _ in range(60):
        W = np.sqrt(w)[:, None]
        co = np.linalg.lstsq(M * W, a * W[:, 0], rcond=None)[0]
        res = np.abs(a - M @ co)
        w = w * (res + 1e-300)
        w = w / w.sum()
    res = np.abs(a - M @ co)
    ctr = 0.5 * (a.real.max() + a.real.min()) + 0.5j * (a.imag.max() + a.imag.min())
    return complex(co[0]), complex(co[1]), complex(co[2]), float(res.max()), complex(ctr), float(np.max(np.abs(a - ctr)))

def setup_chart(P, R, ch, d, SC=60, s=184, N=None):

    from ptm_pp_gen_v1 import to_model
    N = N or max(16, 2 * d + 4)
    G = P.G
    m1q, m2q, hq = ch['m1q'], ch['m2q'], ch['hq']
    m1c, m2c, h = m1q / SCALE, m2q / SCALE, hq / SCALE
    if ch['kind'] == 'T':
        ac = ch['uc'] ** 2
        r = 1e-3
        c1 = c2 = 0
    else:
        ac, r = ch['ac'], ch['r']
        c1, c2 = ch.get('c1', 0), ch.get('c2', 0)
    q = lambda v: int(round(v * SCALE))
    acr, aci = q(ac.real), q(ac.imag)
    P.setup(m1q, m2q, hq, acr, aci, [r], d, d, SC, s, N)
    G.update(adapt=6, maxmove=0.2)
    ly = G['ly']
    ONE = 1 << SC
    sh = SC - 30
    T0, T1, T2 = G['T']
    acx = complex(acr, aci) / SCALE
    if ch['kind'] == 'T':
        Tc, rT, uc = ch['Tc'], ch['rT'], ch['uc']
        cache = {}

        def base(sm, sa, T=None):
            t0, t1, t2 = G['T'] if T is None else T
            key = (float(sm), float(sa)) if T is None else None
            m1 = m1c + h * sm * t0
            m2 = m2c + h * sm * t1
            if key is not None and key in cache:
                a = cache[key]
            else:
                a = follow(m1c, m2c, Tc, uc, m1, m2, Tc + rT * sa * t2) ** 2
                if key is not None:
                    cache[key] = a
            m3 = 1 - m1 - m2
            return [m1, m2, m3, a, -m3 * a / (m1 * a + m2)]
        av = base(1.0, 1.0)[3]
        co, tail = P.taylor3(av, N, d)
        pa, padat = to_model(ly, co)
        fit = P.peval3(co, T0, T1, T2)
        err = float(np.max(np.abs(fit - av))) * 2 + float(tail) * 2
        pa = R.cm_adde(pa, int(err * ONE) + 4)
        G['ra'] = float(np.max(np.abs(av - acx)))
        info = dict(a_err=err, a_tail=float(tail), a_move=G['ra'], a_t2=float(abs(co[(0, 0, 1)])), a_t0=float(abs(co[(1, 0, 0)])),
                    a_t1=float(abs(co[(0, 1, 0)])))
        ok0 = True
    else:
        raq = q(r)
        c1r, c1i, c2r, c2i = q(complex(c1).real), q(complex(c1).imag), q(complex(c2).real), q(complex(c2).imag)
        pa, ok0 = R.cm_mk(ly, ly.pack({(0, 0, 0): acr << sh, (1, 0, 0): c1r << sh, (0, 1, 0): c2r << sh, (0, 0, 1): raq << sh}),
                          ly.pack({(0, 0, 0): aci << sh, (1, 0, 0): c1i << sh, (0, 1, 0): c2i << sh}))
        k1, k2, rr = complex(c1r, c1i) / SCALE, complex(c2r, c2i) / SCALE, raq / SCALE

        def base(sm, sa, T=None):
            t0, t1, t2 = G['T'] if T is None else T
            m1 = m1c + h * sm * t0
            m2 = m2c + h * sm * t1
            m3 = 1 - m1 - m2
            a = acx + sm * (k1 * t0 + k2 * t1) + rr * sa * t2
            return [m1, m2, m3, a, -m3 * a / (m1 * a + m2)]
        info = dict(c1=[c1r, c1i], c2=[c2r, c2i], raq=raq)
        av = base(1.0, 1.0)[3]
    P.base = base
    m1v, m2v = m1c + h * T0, m2c + h * T1
    pm = G['pm']
    qm, ok1 = R.cm_mul(ly, pm[0], pa)
    qm = R.cm_add(qm, pm[1])
    seed, _ = to_model(ly, P.taylor3(1 / (m1v * av + m2v), N, d)[0])
    inv, ok2 = R.cm_rcp(ly, qm, seed)
    m3a, ok3 = R.cm_mul(ly, pm[2], pa)
    pb, ok4 = R.cm_mul(ly, m3a, inv)
    pb = R.cm_neg(pb)
    G['pins_r'] = {1.0: pm + [pa, pb]}
    G['b_info'] = {1.0: dict(ok=bool(ok0 and ok1 and ok2 and ok3 and ok4), b_err=pb[3] / ONE)}
    G['ac'] = acx
    info.update(pins_ok=G['b_info'][1.0]['ok'], b_err=G['b_info'][1.0]['b_err'], N=N, d=d)
    return info

# ------------------------------------------------------------------ classes at the centre
def classes_from_states(P, states, m1c, m2c, ac, labels=None, steps=40, depth=8):

    from ptm_pp_gen_v1 import newton
    S = states
    A, X, Y, Gm = S['a'], S['x'], S['y'], S['g']
    i0 = int(np.argmin(np.abs(A - ac)))
    m3 = 1 - m1c - m2c

    def base_at(av):
        b = -m3 * av / (m1c * av + m2c)
        return [np.array([v], dtype=complex) for v in (m1c, m2c, m3, av, b)]

    def to_chart(full):
        x, y, h = full[0], full[1], full[2:]
        chart = tuple(k for k, v in zip(('12', '13', '23'), h) if abs(1 / v) < 0.5)
        return chart, [x, y] + [(1 / v if k in chart else v) for k, v in zip(('12', '13', '23'), h)]

    def to_full(chart, z):
        return [z[0], z[1]] + [(1 / z[2 + i] if k in chart else z[2 + i]) for i, k in enumerate(('12', '13', '23'))]

    def step(chart, z, a0, a1, dep):
        z1, err = newton(P.system_for(chart), [np.array([v], dtype=complex) for v in z], base_at(a1), iters=6)
        z1 = [complex(v[0]) for v in z1]
        move = max(abs(u - v) for u, v in zip(z1, z))
        if np.isfinite(err) and err <= 1e-9 and move < 0.2:
            return z1, True
        if dep <= 0:
            return z1, False
        am = 0.5 * (a0 + a1)
        zm, ok = step(chart, z, a0, am, dep - 1)
        return step(chart, zm, am, a1, dep - 1) if ok else (zm, False)

    out, bad = [], []
    av0 = complex(A[i0])
    for j in (range(X.shape[1]) if labels is None else labels):
        full = [complex(X[i0, j]), complex(Y[i0, j])] + [complex(Gm[i0, k, j]) for k in range(3)]
        chart, z = to_chart(full)
        ok_all = True
        path = np.linspace(0, 1, steps + 1)
        for s0, s1 in zip(path[:-1], path[1:]):
            z, ok = step(chart, z, av0 + s0 * (ac - av0), av0 + s1 * (ac - av0), depth)
            ok_all = ok_all and ok
            c2, z2 = to_chart(to_full(chart, z))
            if c2 != chart:
                chart, z = c2, z2
        zz, err = newton(P.system_for(chart), [np.array([v], dtype=complex) for v in z], base_at(ac), iters=8)
        zf = [complex(v[0]) for v in zz]
        out.append(dict(label=int(j), chart=chart, z0=zf, move=0.0, res=float(err), ok_path=bool(ok_all)))
        if not ok_all or not (np.isfinite(err) and err < 1e-10):
            bad.append(int(j))
    return out, dict(arc_t=float(S['t'][i0]), arc_dist=float(abs(A[i0] - ac)), bad=bad)

def run_classes(P, D, cls, d, procs=1, idx=None, msteps=21, retrack=0):
    D.H.clear()
    D.H.update(cls=cls, r=1.0, d=d, msteps=msteps, retrack=retrack)
    return D.run_pool(list(range(len(cls))) if idx is None else idx, procs)

def load_box(boxes_json, bid):
    return {b['id']: b for b in json.load(open(boxes_json))}[bid]

def follow1(m1a, m2a, Ta, ua, m1b, m2b, Tb, hmin=1e-7):

    s, h, u = 0.0, 0.125, complex(ua)
    prev = None
    while s < 1.0 - 1e-15:
        h = min(h, 1.0 - s)
        q = s + h
        r = roots_at(m1a + q * (m1b - m1a), m2a + q * (m2b - m2a), Ta + q * (Tb - Ta))
        g = u if prev is None else u + (u - prev[0]) * (h / prev[1])
        d = np.abs(r - g)
        o = np.argsort(d)
        if d[o[0]] * 3 < d[o[1]] and abs(r[o[0]] - u) < 0.05 * abs(u) + 1e-12:
            prev = (u, h)
            u = complex(r[o[0]])
            s = q
            h *= 1.6
        else:
            h /= 2
            if h < hmin:
                raise RuntimeError('follow1: double root on the segment near s = %.6f (T %.6f)' % (q, Ta + q * (Tb - Ta)))
    return u

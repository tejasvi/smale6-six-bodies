import numpy as np

def leg(cx, E, tc, full, p0, u0, p1, n0=8, depth=10):

    from ptm_pp_gen_v1 import newton
    to_chart, to_full = tc
    P = cx.P
    chart, z = to_chart(full)
    cache = leg.UC
    ky = (p0, p1, round(u0.real, 9), round(u0.imag, 9))

    def step(z, chart, u, s0, s1, dep):
        q = [p0[i] + s1 * (p1[i] - p0[i]) for i in range(3)]
        v = cache.get((ky, s0, s1))
        if v is None:
            qa = [p0[i] + s0 * (p1[i] - p0[i]) for i in range(3)]
            v = cache[(ky, s0, s1)] = E.follow1(qa[0], qa[1], qa[2], u, q[0], q[1], q[2])
        try:
            z1, err = newton(P.system_for(chart), [np.array([w], dtype=complex) for w in z], cx.base_at(q[0], q[1], v * v), iters=6)
            z1 = [complex(w[0]) for w in z1]
            mv = max(abs(x - y) / max(1.0, abs(y) / 3.0) for x, y in zip(z1, z))
            if np.isfinite(err) and err <= 1e-9 and mv < 0.15 and abs(v - u) < 0.2 * abs(u):
                return z1, complex(v), True
        except np.linalg.LinAlgError:
            pass
        if dep <= 0:
            return z, complex(v), False
        sm = 0.5 * (s0 + s1)
        zm, um, ok = step(z, chart, u, s0, sm, dep - 1)
        return step(zm, chart, um, sm, s1, dep - 1) if ok else (zm, um, False)
    u = u0
    for k in range(n0):
        z, u, ok = step(z, chart, u, k / n0, (k + 1) / n0, depth)
        if not ok:
            return to_full(chart, z), u, False
        c2, z2 = to_chart(to_full(chart, z))
        if c2 != chart:
            chart, z = c2, z2
    return to_full(chart, z), u, True

leg.UC = {}

def twins(F, tol=1e-6):

    ks = sorted(F)
    if len(ks) < 2:
        return []
    A = np.array([F[k] for k in ks], dtype=complex)
    bad = set()
    for sg in (np.ones(5), np.array([1, 1, -1, -1, -1.0])):
        d = np.max(np.abs(A[:, None, :] - A[None, :, :] * sg) / (1e-3 + np.abs(A[None, :, :])), axis=2)
        d[np.arange(len(ks)), np.arange(len(ks))] = 1.0
        i, j = np.where(d < tol)
        bad |= {ks[q] for q in i} | {ks[q] for q in j}
    return sorted(bad)

def way(cx, E, tc, full, labs, pts, u0, u1, n0=8, most=10 ** 9):

    leg.UC.clear()
    out, bad = {}, []
    for k in labs:
        f, u, ok = full[k], u0, True
        try:
            for a, b in zip(pts[:-1], pts[1:]):
                f, u, ok = leg(cx, E, tc, f, a, u, b, n0)
                if not ok:
                    break
        except RuntimeError:
            return None
        if ok and abs(u - u1) > 1e-6 * abs(u1):
            return None
        out[k] = f
        if not ok:
            bad.append(k)
            if len(bad) >= most:
                return out, bad
    dup = twins({k: v for k, v in out.items() if k not in bad})
    return out, bad + [k for k in dup if k not in bad]

OFF = [(0, 0, 1), (0, 0, -1), (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (1, 1, 0), (-1, -1, 0), (1, -1, 0), (-1, 1, 0)]

def fix(cx, E, tc, cell, kid, labs, arc=None):

    Q = 2.0 ** 30
    p1, u1 = tuple(kid['pc']), complex(kid['uc'])
    S = []
    if not cell.get('cbad'):
        S.append((tuple(cell['pc']), complex(cell['uc']), cell['full'], cell['hq'] / Q, (cell['T1q'] - cell['T0q']) / 2 / Q))
    if cell.get('src'):
        S.append(cell['src'])
    best, kind = None, 'none'
    good = lambda: best is not None and not best[1]
    for p0, u0, F, h, w in S:
        if any(k not in F for k in labs):
            continue
        mid = [0.5 * (a + b) for a, b in zip(p0, p1)]
        hard = set(cell.get('cbad') or [])
        for r in (0.0, 0.3, 0.7):
            for o in OFF if r else [(0, 0, 0)]:
                m = (mid[0] + r * o[0] * h, mid[1] + r * o[1] * h, min(max(mid[2] + r * o[2] * w, 1e-5), 1 - 1e-5))
                g = way(cx, E, tc, F, sorted(labs, key=lambda k: (k not in hard, k)), [p0, m, p1] if r else [p0, p1], u0, u1, most=len(best[1]) if best else 10 ** 9)
                if g is not None:
                    hard |= set(g[1])
                if g is not None and (best is None or len(g[1]) < len(best[1])):
                    best, kind = g, 'bent %s %.1f' % (o, r) if r else 'straight'
                if good():
                    break
            if good():
                break
        if good():
            break
    for q0, us, f0 in arc or []:
        if good():
            break
        h, w = cell['hq'] / Q, (cell['T1q'] - cell['T0q']) / 2 / Q
        for o in [(0, 0, 0)] + OFF:
            m = (0.5 * (q0[0] + p1[0]) + 0.5 * o[0] * h, 0.5 * (q0[1] + p1[1]) + 0.5 * o[1] * h, min(max(0.5 * (q0[2] + p1[2]) + 0.5 * o[2] * w, 1e-5), 1 - 1e-5))
            g = way(cx, E, tc, f0, labs, [q0, m, p1], us, u1, n0=16, most=len(best[1]) if best else 10 ** 9)
            if g is not None and (best is None or len(g[1]) < len(best[1])):
                best, kind = g, 'start data %s' % (o,)
            if good():
                break
    F0 = S[0][2] if S else cell['full']
    if best is None:
        best = ({k: F0.get(k, cell['full'][k]) for k in labs}, list(labs))
    kid['full'] = {k: best[0].get(k, cell['full'][k]) for k in labs}
    kid['cbad'] = [k for k in labs if k in best[1] or k not in best[0]]
    if kid['cbad'] and S:
        kid['src'] = S[0]
    return kind + (', %d of %d classes without a value' % (len(kid['cbad']), len(labs)) if kid['cbad'] else '')

def root_near(cx, E, c):

    Q = 2.0 ** 30
    p = c['pc']
    h, w = c['hq'] / Q, (c['T1q'] - c['T0q']) / 2 / Q
    for r in (0.3, 0.8):
        for o in OFF:
            m = (p[0] + r * o[0] * h, p[1] + r * o[1] * h, min(max(p[2] + r * o[2] * w, 1e-5), 1 - 1e-5))
            try:
                um = cx.root_at(*m)
            except RuntimeError:
                continue
            try:
                return complex(E.follow1(m[0], m[1], m[2], um, p[0], p[1], p[2])), False
            except RuntimeError:
                return complex(min(E.roots_at(*p), key=lambda u: abs(u - um))), True
    return complex(min(E.roots_at(*p), key=lambda u: abs(u - cx.u02))), True

def first_fix(cx, E, tc, st, cell, log=print):

    Q = 2.0 ** 30
    bad = list(cell['cbad'])
    p1, u1, h = tuple(cell['pc']), complex(cell['uc']), cell['hq'] / Q
    T = np.asarray(st['t'], dtype=float) ** 3
    tried = 0
    for Ts in sorted([0.02, 0.06, 0.12, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.96], key=lambda v: abs(v - p1[2])):
        i = int(np.argmin(np.abs(T - Ts)))
        F = {k: [complex(st['x'][i, k]), complex(st['y'][i, k])] + [complex(st['g'][i, q, k]) for q in range(3)] for k in bad}
        if not all(np.isfinite(v) and 1e-7 < abs(v) < 1e7 for f in F.values() for v in f):
            continue
        ps = (p1[0], p1[1], float(T[i]))
        try:
            us = cx.root_at(*ps)
        except RuntimeError:
            continue
        for r in (3.0, 0.9, 8.0, 0.4, 20.0):
            for o in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)):
                a, b = p1[0] + r * o[0] * h, p1[1] + r * o[1] * h
                if min(a, b) < 0.02 or a + 2 * b > 1.0:
                    continue
                tried += 1
                g = way(cx, E, tc, F, bad, [ps, (a, b, ps[2]), (a, b, p1[2]), p1], us, u1, n0=16, most=1)
                if g is None or g[1]:
                    continue
                if not twins({**{k: v for k, v in cell['full'].items() if k not in bad}, **{k: g[0][k] for k in bad}}, 1e-5):
                    for k in bad:
                        cell['full'][k] = g[0][k]
                    cell['cbad'] = []
                    return 'values of %s from T %.3f around by (%.2f, %.2f) of the half width' % (bad, ps[2], r * o[0], r * o[1])
    return 'no values for %s after %d ways' % (bad, tried)

def values(cx, E, tc, arcs, cell, labs):

    Q = 2.0 ** 30
    p1, u1, h, w = tuple(cell['pc']), complex(cell['uc']), cell['hq'] / Q, (cell['T1q'] - cell['T0q']) / 2 / Q
    for q0, us, f0 in arcs:
        L = [k for k in labs if k in f0]
        for o in [(0, 0, 0)] + OFF:
            m = (0.5 * (q0[0] + p1[0]) + 0.5 * o[0] * h, 0.5 * (q0[1] + p1[1]) + 0.5 * o[1] * h, min(max(0.5 * (q0[2] + p1[2]) + 0.5 * o[2] * w, 1e-5), 1 - 1e-5))
            g = way(cx, E, tc, f0, L, [q0, m, p1], us, u1, n0=16, most=1)
            if g is not None and not g[1]:
                return g[0]
    return None

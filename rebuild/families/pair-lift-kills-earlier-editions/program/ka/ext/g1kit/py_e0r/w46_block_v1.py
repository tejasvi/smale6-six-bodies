#!/usr/bin/env python3
""
import json, sys, time
sys.path.insert(0, '/pair-lift-kit/src/s07/py')
import m8_ray_v1 as M
from flint import arb, acb
A, cube, sgn, I = M.A, M.cube, M.sgn, M.I


class Rec(M.Rec):
    def __init__(s, rec):
        r = dict(rec); r.setdefault('te', 1); r.setdefault('sg', 1)
        super().__init__(r); s.chart = rec['chart']

    def q(s, c, w, lift):
        e = lambda a: tuple(acb(s.h[a] * w[a]) if b == a else acb(0) for b in range(3))
        r2, r3, sv = (A(acb(s.pc[a] + s.h[a] * c[a]), e(a)) for a in range(3))
        z = s.z(c, w)
        a2 = z[0]
        t = sv * sv * sv
        cc = 1 - t * I
        a3 = -(((1 + t * I) + r2 * a2 * cc) * (cc * r3).inv())
        e2, e3 = a2 * a2, a3 * a3
        if s.chart != 'huge_mix1':
            if s.chart == 'factored_mix1':
                d25, d35 = z[1], z[2]
                d12, d13, d23 = d25 * z[3], d35 * z[4], d25 * (d35 * z[5])
            else:
                d25, d35 = a2 * (z[1] + 1) * s.te, a3 * (z[2] + 1) * s.sg
                d12 = z[3].sqrt().inv(); d13, d23 = d12 * z[4].inv(), d12 * z[5].inv()
            if lift == 'B': d12, d13, d23 = -d12, -d13, -d23
            c2, c3 = cube(d25), cube(d35)
            c12, c13 = cube(d12), cube(d13)
            A1 = (c3 - 1) * c12 * (e2 - 1) + (1 - c2) * c13 * (e3 - 1)
            A2 = (c2 - c3) * c12 * (1 - e2) + (1 - c2) * cube(d23) * (e3 - e2)
            m = ((c2 - 1) * (c2 - c3), (c2 - 1) * (c3 - 1) * e2, (c2 - 1) * (1 - c2) * e3, A1 - A2)
            i25, i35 = (d25 * d25).inv(), (d35 * d35).inv()
        else:
            u, w_, d12, d13, y = z[1:]
            if lift == 'B': d12, d13, y = -d12, -d13, -y
            C, W = cube(u), cube(w_)
            c12, c13 = cube(d12), cube(d13)
            K1, K2, K3 = 1 - W, (W - C) * e2, (C - 1) * e3
            A1 = (W - C) * c12 * (e2 - 1) + (C - 1) * c13 * (e3 - 1)
            A2 = C * K1 * c12 * (1 - e2) + (C - 1) * cube(y) * (e3 - e2)
            m = ((1 - C) * K1, (1 - C) * K2, (1 - C) * K3, C * A1 - A2)
            i25 = u * u; i35 = i25 * (w_ * w_).inv()
        S1 = r2 * c12 * (1 - e2.inv()) + r3 * c13 * (1 - e3.inv())
        return r2, r3, sv, m, S1, 1 + r2 * i25 + r3 * i35


def third(x):
    return (x ** 2).root(3)


def ev(R, c, w, lift):
    """one evaluation: (tag, z1, hol, en, slo2, axis)"""
    lo2, hi3 = R.pc[0] + R.h[0] * (c[0] - w[0]), R.pc[1] + R.h[1] * (c[1] + w[1])
    if lo2 >= hi3:
        return 'CH', True, 0.0, 0.0, 9.0, 0
    r2, r3, sv, m, S1, Eh = R.q(c, w, lift)
    lam = m[0] * m[3].inv()
    ax = lambda x: [float(M.up(a)) for a in x.l]
    la = float(M.up(lam.c)) or 1.0
    if sgn(lam.im()) or sgn(lam.re()) < 0:
        return 'MU', True, 0.0, 0.0, 9.0, 0
    T = 1 + lam * S1
    R1, ee = 1 + r2 + r3, r2 + r3 + r2 * r3
    V = cube(Eh) * T * T
    va = float(M.up(V.c)) or 1.0
    sc = [a / la + b / va for a, b in zip(ax(lam), ax(V))]
    i = max(range(3), key=lambda a: sc[a])
    lo = (R1 + lam * ee).lo()
    hol = float(((1 + lam * R1).hi() * Eh.hi() ** 3 * T.hi() ** 2 / lo ** 3).upper()) if lo > 0 else 9e99
    en = float(((lam * Eh).hi() * third(T.hi())).upper())
    slo = float((sv.re()[0] - sv.re()[1]).lower())
    z1, tag = False, 'hol'
    if hol < 1:
        tag = 'ray'
        if sgn(V.im()) or sgn((cube(lam) * V).im()): z1, tag = True, 'RAY'
        else:
            for a in range(3):
                li = lam.l[a].imag
                if abs(li) > 0:
                    kk = arb((-V.l[a].imag / li).mid())
                    if sgn((V + lam * acb(kk)).im()):
                        z1, tag = True, 'RAYK'; break
    return tag, z1, hol, en, slo * slo, i


GOALS = {'z1': lambda e: e[1], 'hh': lambda e: e[2] <= 1 / 4096 or (e[2] < 1 and e[4] >= 0.285715), 'en3e-2': lambda e: e[3] <= 3e-2, 'en1e-2': lambda e: e[3] <= 1e-2, 'en3e-3': lambda e: e[3] <= 3e-3, 'en1e-3': lambda e: e[3] <= 1e-3}


def run(R, lift, goal, mp, md, cache):
    st, n, op, pc, wy = [((0, 0, 0), (0, 0, 0))], 0, 0, {}, {}
    g = GOALS[goal]
    while st and n < mp and op < 5:
        d, ix = st.pop(); n += 1                                   # box = product of dyadic intervals: depth d[a], index ix[a]
        key = (d, ix)
        if key not in cache:
            w = [arb(1) / 2 ** d[a] for a in range(3)]
            c = [-1 + (2 * ix[a] + 1) * w[a] for a in range(3)]
            try: cache[key] = ev(R, c, w, lift)
            except ZeroDivisionError: cache[key] = ('div', False, 9e99, 9e99, 0.0, min(range(3), key=lambda a: d[a]))
        e = cache[key]
        if e[0] in ('MU', 'CH') or g(e):
            t = e[0] if goal == 'z1' or e[0] in ('MU', 'CH') else 'ok'
            pc[t] = pc.get(t, 0) + 1
        elif sum(d) < md:
            a = e[5]
            for b in (0, 1):
                d2, i2 = list(d), list(ix); d2[a] += 1; i2[a] = 2 * i2[a] + b
                st.append((tuple(d2), tuple(i2)))
        else:
            op += 1; wy[e[0]] = wy.get(e[0], 0) + 1
    return dict(ok=not st and not op, n=n, pc=pc, op=op, why=wy)


def main():
    out, ids, root, sh, ns, mp, md = sys.argv[1], sys.argv[2], sys.argv[3], *[int(x) for x in sys.argv[4:8]]
    rows = [l.rstrip('\n').split('\t') for l in open(ids)]
    mine = rows[sh::ns]
    want = {}
    for r in mine: want.setdefault((r[2], r[1]), set()).add(r[0])
    recs = {}
    for (rn, fn), s in want.items():
        for l in open('%s/%s/out/%s' % (root, rn, fn)):
            q = l[:80]
            d = json.loads(l) if any(x in q for x in s) or '"id"' not in q else None
            if d and d.get('id') in s: recs[d['id']] = d
    done = set()
    try: done = {(d['cert'], d['lift']) for d in map(json.loads, open(out))}
    except (OSError, ValueError): pass
    with open(out, 'a') as fo:
        for cid, fn, rn, lift, cls in mine:
            if (cid, lift) in done: continue
            t0 = time.time(); o = dict(cert=cid, lift=lift, cls=cls)
            try:
                rec = recs[cid]; R = Rec(rec); o['chart'] = rec['chart']
                pc, h = rec['box']['pc'], rec['box']['h']
                o['wrong'] = pc[0] > pc[1] and pc[0] - h[0] >= pc[1] + h[1] - 64
                o['diag'] = not (pc[0] + h[0] <= pc[1] - h[1]) and not o['wrong']
                lifts = ('A', 'B') if rec['chart'].startswith('pole') else (lift,)
                for lf in lifts:
                    cache = {}
                    for g in GOALS:
                        t1 = time.time(); x = run(R, lf, g, mp, md, cache); x['sec'] = round(time.time() - t1, 2)
                        o[g + ('' if len(lifts) == 1 else '_' + lf)] = x
            except Exception as ex:  # noqa: BLE001
                o['err'] = repr(ex)[:200]
            o['sec'] = round(time.time() - t0, 1)
            fo.write(json.dumps(o) + '\n'); fo.flush()


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""npamh_seeds_wall_v2.py GEN RED_PNEP RED_PNF CONV W Q T OUT: as npamh_seeds_wall_v1.py, but the 108 roots that do not meet the pole
are followed on a straight line from the start point (400 steps), away from the place near t = 0.635, w = 0.884 where two of them lie close together."""
import sys
import json
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import numpy as np  # noqa: E402
import npa_kt4_core_v1 as C4  # noqa: E402
import npamh_emit_b2_v1 as B2  # noqa: E402

G = C4.G
KEYS = ('PNa', 'PNb', 'PNeP', 'PNeM', 'PNf')


def plain_move(Kd, key, w0, q0, t0, w1, q1, t1, z, nstep=30):
    cur = z
    for s in range(1, nstep + 1):
        lam = s / nstep
        p = B2.par_of(key, w0 + lam * (w1 - w0), q0 + lam * (q1 - q0), t0 + lam * (t1 - t0))
        cur, ok = Kd.newton(p, cur, 60)
        if not ok:
            return cur, False
    return cur, True


def main():
    gen, rp_f, rf_f, conv, Ws, Qs, Ts, out = sys.argv[1:9]
    W, Q, T = Fr(Ws), Fr(Qs), Fr(Ts)
    Wf, Qf, Tf = float(W), float(Q), float(T)
    TR = json.load(open(gen))
    rp, rf = json.load(open(rp_f)), json.load(open(rf_f))
    S = json.load(open(conv))
    sw, sq, st = [float(Fr(x)) for x in S['target_wqt']]
    H = {}
    kp, kc = {}, {}
    for key in KEYS:
        kp[key] = G.Kind({'rows': TR['kinds'][key]['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, H)
        if key in B2.AB:
            sp = B2.b2_spec(TR, rp, rf, key)
            kc[key] = G.Kind({'rows': sp['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, H)

    res = {'tool': 'npamh_seeds_wall_v2', 'source': conv, 'from_wqt': S['target_wqt'],
           'target_wqt': [str(W), str(Q), str(T)], 'seeds': []}
    nf = 0
    for sd in S['seeds']:
        key, idx = sd['key'], sd['idx']
        z0 = np.array([complex(float(x), float(y)) for x, y in sd['zeta']])
        # Step 1: (q, t) move at fixed sw
        z, ok = plain_move(kp[key], key, sw, sq, st, sw, Qf, Tf, z0, 30)
        if not ok:
            z, ok = plain_move(kp[key], key, sw, sq, st, sw, Qf, Tf, z0, 90)
        is_wall = key in B2.WALL and idx in B2.WALL[key]
        if ok and is_wall and Wf > 0.885:
            wjoin = 0.885
            z, ok = plain_move(kp[key], key, sw, Qf, Tf, wjoin, Qf, Tf, z, 30)
            if ok:
                a2, a3 = B2.AB[key]
                vv = 1 / z[4]
                y = np.array([z[0], z[1], (z[2] - a2) / vv ** 2, (z[3] - a3) / vv ** 2, vv, z[5] / z[4], z[6] / z[4]])
                y, ok = kc[key].newton(B2.par_of(key, wjoin, Qf, Tf), y, 60)
            if ok:
                nst = max(20, int(abs(Wf - wjoin) / 1e-4))
                prev = []
                for s in range(1, nst + 1):
                    w = wjoin + (Wf - wjoin) * s / nst
                    yg = prev[-1] + (prev[-1] - prev[-2]) if len(prev) >= 2 else (prev[-1] if prev else y)
                    y, ok = kc[key].newton(B2.par_of(key, w, Qf, Tf), yg, 60)
                    if not ok:
                        break
                    prev.append(y)
            if ok:
                a2, a3 = B2.AB[key]
                vv = y[4]
                if abs(vv) < 1e-12:
                    ok = False
                else:
                    z = np.array([y[0], y[1], a2 + vv ** 2 * y[2], a3 + vv ** 2 * y[3], 1 / vv, y[5] / vv, y[6] / vv])
                    z, ok = kp[key].newton(B2.par_of(key, Wf, Qf, Tf), z, 60)
        else:
            # v2: straight from the conv point; the (q, t)-then-w path passes the PNb82 / PNeP26 merge point (t ~ .635, w ~ .884)
            z, ok = plain_move(kp[key], key, sw, sq, st, Wf, Qf, Tf, z0, 400)
        nf += not ok
        res['seeds'].append({'idx': idx, 'key': key, 'ok': ok,
                             'zeta': [[repr(float(c.real)), repr(float(c.imag))] for c in z]})

    mind = {}
    for key in KEYS:
        zs = [np.array([complex(float(x), float(y)) for x, y in r['zeta']]) for r in res['seeds'] if r['key'] == key]
        m = float('inf')
        for i in range(len(zs)):
            for j in range(i + 1, len(zs)):
                m = min(m, float(np.max(np.abs(zs[i] - zs[j]))))
        mind[key] = m
    res['min_dist'] = mind
    res['track_failures'] = nf
    with open(out, 'w') as fo:
        json.dump(res, fo)
    print('WALLSEEDS %d tracked %s -> %s failures %d min_dist %s' % (
        len(res['seeds']), res['from_wqt'], res['target_wqt'], nf, {k: '%.3g' % v for k, v in mind.items()}))
    assert nf == 0 and all(v > 1e-6 for v in mind.values()), 'wall-safe tracking failed or merged roots'


if __name__ == '__main__':
    main()

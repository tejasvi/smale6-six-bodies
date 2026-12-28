import json, os, sys
from fractions import Fraction as F
SC = 2 ** 80
_L = None

DATA = os.environ.get('LEAF_ROUTER', 'LEAF_ROUTER_PM_v1.json')

def _load():
    global _L
    if _L is None:
        J = json.load(open(DATA if DATA[0] == '/' else os.path.join(os.path.dirname(os.path.abspath(__file__)), DATA)))
        _L = {}
        for s, rows in J.items():
            _L[s] = []
            for leaf, b, pc, h, cR, cI, VR, VI, rR, rI in rows:
                s0, s1, r0, r1, T0, T1, TC = [float(F(x)) for x in b]
                _L[s].append((leaf, (r0 * s0 * s0, r1 * s1 * s1, 1 / r1, 1 / r0, T0, TC), [x / SC for x in pc], [x / SC for x in h], cR / SC, cI / SC, [x / SC for x in VR], [x / SC for x in VI], rR / SC, rI / SC))
    return _L

def ubox(chart, c):
    a0, a1, q0, q1, z0, z1 = [float(x) for x in c]
    if chart == 'C0N':
        return [(q0 * a0 * z0) ** 6, 1 / q1 ** 6, z0 ** 18], [(q1 * a1 * z1) ** 6, 1 / q0 ** 6, z1 ** 18], (a0 * z0, a1 * z1)
    if chart in ('NEAR', 'S6'):
        e = 3 if chart == 'NEAR' else 6
        return [(q0 * a0) ** 6, 1 / q1 ** 6, z0 ** e], [(q1 * a1) ** 6, 1 / q0 ** 6, z1 ** e], (a0, a1)
    return [(q0 * a0) ** 6, 1 / q1 ** 6, z0 ** 6 * a0 ** 18], [(q1 * a1) ** 6, 1 / q0 ** 6, z1 ** 6 * a1 ** 18], (a0, a1)

def leaves_of(slot, chart, c):
    LU, HU, (w0, w1) = ubox(chart, c)
    q0, q1 = float(c[2]), float(c[3])
    for x in _load()[slot]:
        m0, m1, k0, k1, T0, TC = x[1]
        if m0 < w1 ** 12 and m1 > w0 ** 12 and k0 < q1 ** 12 and k1 > q0 ** 12 and T0 < HU[2] and TC > LU[2]:
            lo = [max(LU[t], x[2][t] - x[3][t]) for t in range(3)]
            hi = [min(HU[t], x[2][t] + x[3][t]) for t in range(3)]
            if all(lo[t] <= hi[t] for t in range(3)):
                yield x, lo, hi

def need_radius(slot, chart, c, U):
    pc, cen, V = [x / SC for x in U['pc']], (U['cR'] / SC, U['cI'] / SC), [[x / SC for x in r] for r in U['V']]
    best, n = (0.0, None), 0
    for x, lo, hi in leaves_of(slot, chart, c):
        n += 1
        m = [(lo[t] + hi[t]) / 2 for t in range(3)]
        for k, (dc, dv, dr) in enumerate(((x[4], x[6], x[8]), (x[5], x[7], x[9]))):
            a = dc + sum(dv[t] * (m[t] - x[2][t]) for t in range(3))
            b = cen[k] + sum(V[k][t] * (m[t] - pc[t]) for t in range(3))
            v = abs(a - b) + sum(abs(dv[t] - V[k][t]) * (hi[t] - lo[t]) / 2 for t in range(3)) + dr
            if U.get('cs'):
                qb = [max(abs(lo[t] - pc[t]), abs(hi[t] - pc[t])) for t in range(3)]
                v += sum(abs(x[k]) / SC * qb[0] ** x[2] * qb[1] ** x[3] * qb[2] ** x[4] for x in U['cs'])
            if v > best[0]:
                best = (v, x[0])
    return best[0], best[1], n

def forecast(slot, chart, c):
    LU, HU, _ = ubox(chart, c)
    mid = [(LU[t] + HU[t]) / 2 for t in range(3)]
    L = [x for x, _, _ in leaves_of(slot, chart, c)]
    if not L:
        return None
    x = min(L, key=lambda y: max(abs(mid[t] - y[2][t]) / max(y[3][t], 1e-12) for t in range(3)))
    cen = [d + sum(v[t] * (mid[t] - x[2][t]) for t in range(3)) for d, v in ((x[4], x[6]), (x[5], x[7]))]
    I = lambda z: int(z * SC)
    out = []
    for keep in ((2,), (0, 1, 2)):
        U = {'pc': [I(z) for z in mid], 'cR': I(cen[0]), 'cI': I(cen[1]), 'V': [[I(v[t]) if t in keep else 0 for t in range(3)] for v in (x[6], x[7])]}
        out.append(need_radius(slot, chart, c, U)[0])
    return out[0], out[1], len(L)


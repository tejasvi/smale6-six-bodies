import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, json, time
import numpy as np
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import npamh_emit_b2u_v3 as B
G, WALL, AB = (B.G, B.WALL, B.AB)
M = ROOT_ + '/data/start/'
TR = json.load(open(M + 'bulk/in/gen_NR_MM_K.json'))
UG = json.load(open(M + 'bulk/in/gen_NR_MM_B2U_v1.json'))
KEYS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
KP = {k: G.Kind({'rows': TR['kinds'][k]['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {}) for k in KEYS}
KU = {k: G.Kind({'rows': B.b2u_spec(TR, UG, k)['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {}) for k in ('PNeP', 'PNf')}

def par(key, x):
    w, q, t = x
    return np.array([w ** 2, q ** 2, t] if key == 'PNf' else [w ** 6, q ** 6, t])

def newt(K, key, x, z, it=5, tol=1e-11):
    p = par(key, x)
    z = np.array(z, dtype=complex)
    z0 = z.copy()
    d = None
    for i in range(it):
        F, J, _ = K.jac(p, z)
        try:
            dz = np.linalg.solve(J, -F)
        except np.linalg.LinAlgError:
            return (None, None)
        z = z + dz
        d = np.max(np.abs(dz) / (1 + np.abs(z)))
        if not np.isfinite(d) or d > 0.5:
            return (None, None)
        if d < tol:
            return (z, np.max(np.abs(z - z0) / (1 + np.abs(z))))
    return (z, np.max(np.abs(z - z0) / (1 + np.abs(z)))) if d < 1e-08 else (None, None)

def follow(K, key, a, b, z, tol, dmax=0.02, nmax=20000):
    a, b = (np.array(a, float), np.array(b, float))
    s, ds, n, small = (0.0, 0.004, 0, 1.0)
    if np.max(np.abs(b - a)) < 1e-14:
        return (z, 0, 1.0)
    zp = None
    h = 1e-06
    while s < 1 - 1e-13:
        n += 1
        if n > nmax:
            return (None, n, small)
        if zp is None:
            F, J, _ = K.jac(par(key, a + s * (b - a)), z)
            F2, _, _ = K.jac(par(key, a + (s + h) * (b - a)), z)
            zp = np.linalg.solve(J, -(F2 - F) / h)
        d = min(ds, 1 - s)
        y, mv = newt(K, key, a + (s + d) * (b - a), z + d * zp)
        if y is None or mv > tol:
            ds = d / 2
            small = min(small, ds)
            if ds < 1e-09:
                return (None, n, small)
            continue
        s += d
        z = y
        zp = None
        ds = min(dmax, d * (2.0 if mv < tol / 4 else 1.2))
    return (z, n, small)

def to_u(key, z):
    a2, a3 = AB[key]
    r = z[4] ** 2
    return np.array([z[0], z[1], (z[2] - a2) * r, (z[3] - a3) * r, 1 / r, z[5] / z[4], z[6] / z[4]])

def to_pl(key, y):
    a2, a3 = AB[key]
    q = np.sqrt(1 / y[4])
    return np.array([y[0], y[1], a2 + y[4] * y[2], a3 + y[4] * y[3], q, q * y[5], q * y[6]])

def track(key, idx, z, way, tol):
    wall = key in WALL and idx in WALL[key]
    K = KU[key] if wall else KP[key]
    v = to_u(key, z) if wall else z
    nn, sm = (0, 1.0)
    if wall:
        v, _ = newt(K, key, way[0], v, 20)
        if v is None:
            return (None, 0, 0)
    for a, b in zip(way, way[1:]):
        v, n, s = follow(K, key, a, b, v, tol)
        nn += n
        sm = min(sm, s)
        if v is None:
            return (None, nn, sm)
    return (v, nn, sm)

def common(key, idx, v, x):
    w, q, t = x
    W, Q = (w ** 6, q ** 6)
    e = (t ** 3 - 1j) / (t ** 3 + 1j)
    z = to_pl(key, v) if key in WALL and idx in WALL[key] else v
    u2, u3 = (W * z[0], z[1])
    if key == 'PNb':
        r = [u2, u3, z[2], W * z[3], W * z[4], W * z[5], W * W * z[6]]
    elif key == 'PNeP':
        r = [u2, u3, u2 * (1 + W * W * z[2]), u3 * z[3], z[4], z[5], W * z[6]]
    elif key == 'PNeM':
        r = [u2, u3, -u2 * (1 + W * W * z[2]), u3 * z[3], z[4], z[5], W * z[6]]
    elif key == 'PNf':
        r = [u2, u3, u2 * z[2], u3 * z[3], W * z[4], z[5], e * z[6] / (q ** 8 * w ** 8)]
    else:
        r = [u2, u3, e * e * z[2] / (Q ** 4 * W ** 7), e * e * z[3] / (Q ** 4 * W ** 7), W * z[4], z[5], e * e * z[6] / (Q ** 4 * W ** 6)]
    return np.array(r)

def main():
    SM = json.load(open(sys.argv[1]))
    x1 = np.array([float(Fr(v)) for v in sys.argv[2:5]])
    out = sys.argv[5]
    x0 = np.array([float(Fr(v)) for v in SM['target_wqt']])
    t0 = time.time()
    R = {}
    ways = [[x0, x1], [x0, np.array([x0[0], x1[1], x1[2]]), x1], [x0, np.array([x1[0] - 0.04, x1[1], x0[2]]), x1], [x0, np.array([x0[0], x1[1], x0[2]]), np.array([x1[0], x1[1], x0[2]]), x1], [x0, np.array([x0[0], x0[1], x1[2]]), x1]]
    S = {(s['key'], s['idx']): np.array([complex(float(a), float(b)) for a, b in s['zeta']]) for s in SM['seeds']}
    todo = sorted(S)
    log = {}
    tol = 0.002
    for rd in range(8):
        way = ways[(rd + 1) // 2 % len(ways)]
        tl = tol / 4 ** rd if rd < 2 else tol / 16
        for c in todo:
            v, n, sm = track(c[0], c[1], S[c], way, tl)
            log[c] = (rd, n, sm)
            if v is not None:
                R[c] = v
            else:
                R.pop(c, None)
        L = sorted(R)
        V = {c: vec(c, R[c], x1) for c in L}
        dup = set()
        miss = [c for c in S if c not in R]
        us = np.array([V[c][:2] for c in L])
        print('spread of (u2, u3) over the classes %.1e' % np.max(np.abs(us - us[0])))
        for i, a in enumerate(L):
            for b in L[i + 1:]:
                A, C = (V[a], V[b])
                d = min((np.max(np.abs(np.concatenate([A[2:4] - C[2:4], A[4:] - s * C[4:]]) / (1 + np.abs(np.concatenate([A[2:4], A[4:]]))))) for s in (1, -1)))
                if d < 1e-06:
                    dup.update((a, b))
                    log.setdefault('pairs', []).append((rd, a, b))
        todo = sorted(set(dup) | set(miss))
        print('round', rd, 'followed', len(R), 'double', sorted(dup), 'lost', miss, 'secs %.0f' % (time.time() - t0), flush=True)
        if not todo:
            break
    enc = lambda v: [[repr(float(x.real)), repr(float(x.imag))] for x in v]
    o = {'point': list(x1), 'complete': not todo, 'left': [list(c) for c in todo], 'zeros': {}}
    for (k, i), v in R.items():
        o['zeros'].setdefault(k, {})[str(i)] = enc(v)
    json.dump(o, open(out, 'w'))
    st = [v[1] for v in log.values() if isinstance(v, tuple)]
    print('SEEDS', 'complete' if not todo else 'NOT complete', len(R), 'steps max', max(st), 'sum', sum(st), 'smallest step %.1e' % min((v[2] for v in log.values() if isinstance(v, tuple))), 'secs %.0f' % (time.time() - t0))

def vec(c, v, x):
    return common(c[0], c[1], v, x)
if __name__ == '__main__':
    main()

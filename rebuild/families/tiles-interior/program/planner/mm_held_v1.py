import math
import os
import re
import mmglue_lib_v1 as GL
import mm_box3_lib_v1 as B3
Q, HQ = GL.Q30, GL.HQ
W = complex(-.5, 3 ** .5 / 2)
i30 = lambda x: int(round(x * Q))
c_ = lambda v: ('m' if v < 0 else 'p') + '%02d' % abs(v)
f_ = lambda s: (1 if s[0] == 'p' else -1) * int(s[1:])

def atile(m1c, m2c, hq, sgn, T0, T1, rad):

    w = W if sgn > 0 else W.conjugate()
    a, b = m1c / Q, m2c / Q
    m3 = 1 - a - b
    z, g1, g2 = -(b + m3 * w) / a, (b + m3 * w) / a ** 2 + w / a, (w - 1) / a
    return dict(m1c=m1c, m2c=m2c, hq=hq, acr=i30(z.real), aci=i30(z.imag), raq=i30(rad), g1r=i30(g1.real), g1i=i30(g1.imag), g2r=i30(g2.real), g2i=i30(g2.imag), Tlo=T0, Thi=T1)

def load(code, d):

    sp, at = [], []
    for l in open(os.path.join(d, 'TILES_v2.tsv')):
        if l.startswith('#'):
            continue
        f = l.rstrip('\n').split('\t')
        m = re.match(r'([+-]\d+)([+-]\d+)$', f[1])
        if f[4] in ('STile', 'STileC', 'STileZ') and c_(int(m.group(1))) + c_(int(m.group(2))) == code:
            n = [int(x) for x in f[6:{'STile': 13, 'STileC': 14, 'STileZ': 15}[f[4]]]]
            sp.append(dict(tag=f[0], kind=n[0], m1c=n[1], m2c=n[2], hq=n[3], Tc=n[4], dT=n[5], r=n[-1], e0=n[6] if f[4] == 'STileC' else complex(n[6], n[7]) if f[4] == 'STileZ' else None))
    for l in open(os.path.join(d, 'DISCS_v1.tsv')):
        if l.startswith('#'):
            continue
        f = l.rstrip('\n').split('\t')
        if f[0][:6] == code:
            v = [int(x) for x in f[2:]]
            at.append(dict(zip(('m1c', 'm2c', 'hq', 'acr', 'aci', 'raq', 'g1r', 'g1i', 'g2r', 'g2i'), v[6:]), Tlo=v[4], Thi=v[5], win=v[:4], state=f[1]))
    return dict(code=code, spec=sp, disc=at, U=loadu(os.path.join(d, 'U', code + '.npz')))

def loadu(p):

    if not os.path.exists(p):
        return None
    import numpy as np
    z = np.load(p)
    return dict(c=z['c'].astype(np.int64), u=z['u'], g1=z['g1'], g2=z['g2'], gT=z['gT'], R=z['R'].astype(float), hmax=int(z['c'][:, 2].max()))

def uat(U, m1, m2, T, h, T0, T1, u):

    import numpy as np
    c = U['c']
    k = np.nonzero((abs(m1 - c[:, 0]) + h <= c[:, 2] + 8) & (abs(m2 - c[:, 1]) + h <= c[:, 2] + 8) & (T0 >= c[:, 3] - 8) & (T1 <= c[:, 4] + 8))[0]
    if len(k) == 0:
        return k
    v = U['u'][k] + (U['g1'][k] * (m1 - c[k, 0]) + U['g2'][k] * (m2 - c[k, 1]) + U['gT'][k] * (T - (c[k, 3] + c[k, 4]) / 2)) / Q
    return k[abs(u * Q - v) <= .6 * U['R'][k]]

def split_first(H, cell, u):

    import numpy as np
    U = H.get('U')
    m1, m2, h, T0, T1 = cell
    if not U or T1 - T0 < 64 or h < 32:
        return None
    c = U['c']
    k = np.nonzero((abs(m1 - c[:, 0]) < c[:, 2] + h) & (abs(m2 - c[:, 1]) < c[:, 2] + h) & (T0 < c[:, 4]) & (T1 > c[:, 3]) & (U['R'] > 0))[0]
    if len(k) == 0:
        return None
    v = U['u'][k] + (U['g1'][k] * (m1 - c[k, 0]) + U['g2'][k] * (m2 - c[k, 1]) + U['gT'][k] * ((T0 + T1) / 2 - (c[k, 3] + c[k, 4]) / 2)) / Q
    k = k[abs(u * Q - v) <= .55 * U['R'][k]]
    if len(k) == 0:
        return None
    w = _union(c[k], m1, m2, h, T0, T1, 5)
    if w:
        return w if w[0] != 'H' else None
    return _part(c[k], m1, m2, h, T0, T1) if h >= 1300 and T1 - T0 >= 4096 else None

def _part(K, m1, m2, h, T0, T1, need=.33):

    import numpy as np
    n, nt = 8, 24
    x = (2 * np.arange(n) + 1) / n - 1
    X, Y, S = m1 + x * h, m2 + x * h, T0 + (np.arange(nt) + .5) / nt * (T1 - T0)
    ok = np.zeros((n, n, nt), bool)
    for q in K[np.argsort(-K[:, 2])][:4000]:
        ok[np.ix_(abs(X - q[0]) <= q[2], abs(Y - q[1]) <= q[2], (S >= q[3]) & (S <= q[4]))] = True
    f = float(ok.mean())
    if f < need or f == 1:
        return None
    ft = ok.mean(axis=(0, 1))
    qm = [ok[a:a + n // 2, b:b + n // 2].mean() for a in (0, n // 2) for b in (0, n // 2)]
    vm, best = float(np.var(qm)), (0.0, None)
    e = np.unique(np.concatenate([K[:, 3], K[:, 4], [(T0 + T1) // 2]]))
    e = e[(e > T0 + max(64, (T1 - T0) // 16)) & (e < T1 - max(64, (T1 - T0) // 16))]
    if len(e) > 60:
        e = e[:: len(e) // 60 + 1]
    for y in e:
        lo = S < y
        w = lo.mean()
        if 0 < w < 1:
            v = float(w * (1 - w) * (ft[lo].mean() - ft[~lo].mean()) ** 2)
            if v > best[0]:
                best = (v, int(y))
    if best[1] is not None and best[0] >= vm and best[0] > 1e-4:
        return 'T', 2 * (best[1] // 2)
    return ('M', None) if h >= 2600 else ('T', 2 * ((T0 + T1) // 4))

def _union(K, m1, m2, h, T0, T1, dep):

    k = K[(abs(m1 - K[:, 0]) + h <= K[:, 2] + 8) & (abs(m2 - K[:, 1]) + h <= K[:, 2] + 8)]
    pos, cuts = T0, []
    while len(k):
        e = k[k[:, 3] <= pos + 8][:, 4]
        e = int(e.max()) if len(e) else pos
        if e + 8 >= T1:
            return ('T', min(cuts, key=lambda x: abs(2 * x - T0 - T1))) if cuts else ('H', None)
        if e < pos + 16:
            break
        n = k[(k[:, 3] <= e + 8) & (k[:, 4] > e + 16)]
        if len(n) == 0:
            break
        x = 2 * ((max(int(n[:, 3].min()), pos + 16) + e) // 4) if int(n[:, 3].min()) < e else 2 * (e // 2)
        if not pos + 4 < x < T1 - 4:
            break
        cuts.append(x)
        pos = x
    if dep <= 0 or h < 64:
        return None
    h2 = (h + 1) // 2
    o = h - h2
    q = K[(abs(m1 - K[:, 0]) < K[:, 2] + h) & (abs(m2 - K[:, 1]) < K[:, 2] + h)]
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            if _union(q[(abs(m1 + s1 * o - q[:, 0]) < q[:, 2] + h2) & (abs(m2 + s2 * o - q[:, 1]) < q[:, 2] + h2)], m1 + s1 * o, m2 + s2 * o, h2, T0, T1, dep - 1) is None:
                return None
    return 'M', None

def dist(kind, m1, m2, T, u, e0=0):
    v = (m1 * (T + 1j) / (T - 1j) + m2 * u) / (1 - m1 - m2)
    return abs((u * u - 1, v * v - 1, v * v / (u * u) - 1)[kind - 1] - (e0 or 0) / Q)

def clip(cell, y):

    a, b, h, T0, T1 = cell
    lo, hi = (y['Tc'] - y['dT'], y['Tc'] + y['dT']) if 'Tc' in y else (y['Tlo'], y['Thi'])
    if abs(a - y['m1c']) + h > y['hq'] + 8 or abs(b - y['m2c']) + h > y['hq'] + 8 or T0 < lo - 8 or T1 > hi + 8:
        return None
    if 'win' in y and (a - h < y['win'][0] - 8 or a + h > y['win'][1] + 8 or b - h < y['win'][2] - 8 or b + h > y['win'][3] + 8):
        return None
    h = min(h, y['hq'] - abs(a - y['m1c']), y['hq'] - abs(b - y['m2c']))
    return (a, b, h, max(T0, lo), min(T1, hi)) if h > 0 else None

def two_in(c, test):

    gs = GL.jets(c)
    pr = min(((k, l) for k in range(4) for l in range(k)), key=lambda p: abs(gs[p[0]][0] - gs[p[1]][0]))
    o = [k for k in range(4) if k not in pr]
    hw = [(c[2 * n + 1] - c[2 * n]) / 2 / Q for n in range(3)]
    m = sum(gs[k][0] for k in pr) / 2
    ds = [min([abs(gs[k][0] - gs[q][0]) for q in o if q != k] + [abs(gs[k][0] - m)]) - sum(abs(gs[k][n + 1]) * hw[n] for n in range(3)) for k in o]
    if min(ds) <= 0:
        return None
    td = [GL.tube_at(c, gs[k], max(1, 0.2 * e * Q)) for k, e in zip(o, ds)]
    P = B3.pair_disc(c, gs, pr[0], pr[1], *td)
    if not P['R'] or B3.pair_cell_ok(c, td[0], td[1], P) or not test(P):
        return None
    return [gs[k][0] for k in pr], [gs[k][0] for k in o]

def root_held(H, cell, u):
    m1, m2, T = cell[0] / Q, cell[1] / Q, (cell[3] + cell[4]) / 2 / Q
    if H.get('U'):
        k = uat(H['U'], cell[0], cell[1], (cell[3] + cell[4]) / 2, cell[2], cell[3], cell[4], u)
        if len(k):
            return 'union %d' % k[0]
    for y in H['spec']:
        k = clip(cell, y)
        if k is None or dist(y['kind'], m1, m2, T, u, y['e0']) > y['r'] / Q:
            continue
        try:
            t, _ = GL.tile_of(k, u=u)
            c = GL.box6(t)
            C = B3.tight(t, c)
            if C is not None and GL.tube_in(C, t, c) and B3.spec_in(C, y, c):
                return 'tile ' + y['tag']
        except (OverflowError, ValueError, ZeroDivisionError):
            pass
        try:
            z = two_in((k[0] - k[2], k[0] + k[2], k[1] - k[2], k[1] + k[2], k[3], k[4]), lambda P: B3.spec_in(P, y, GL.box6(P)))
        except (OverflowError, ValueError, ZeroDivisionError):
            z = None
        if z and min(abs(q - u) for q in z[0]) < min(abs(q - u) for q in z[1]):
            return 'pair ' + y['tag']
    for y in H['disc']:
        k = clip(cell, y)
        if k is None or abs(u * u - (complex(y['acr'], y['aci']) + (complex(y['g1r'], y['g1i']) * (cell[0] - y['m1c']) + complex(y['g2r'], y['g2i']) * (cell[1] - y['m2c'])) / Q) / Q) > 1.3 * y['raq'] / Q:
            continue
        try:
            t, _ = GL.tile_of(k, u=u)
            c = GL.box6(t)
            C = B3.tight(t, c)
            if C is not None and GL.tube_in(C, t, c) and B3.in_atile(C, y):
                return 'disc'
        except (OverflowError, ValueError, ZeroDivisionError):
            pass
        try:
            z = B3.pair_done((k[0] - k[2], k[0] + k[2], k[1] - k[2], k[1] + k[2], k[3], k[4]), [y])
        except (OverflowError, ValueError, ZeroDivisionError):
            z = None
        if z and min(abs(q - u) for q in z[0]) < min(abs(q - u) for q in z[1]):
            return 'disc'
    return None

def far(H, cell, u):
    if H.get('U') and split_first(H, cell, u):
        return False
    return far0(H, cell, u) and not unear(H, cell)

def unear(H, cell):

    U = H.get('U')
    if not U:
        return False
    c = U['c']
    return bool(((abs(cell[0] - c[:, 0]) < cell[2] + c[:, 2]) & (abs(cell[1] - c[:, 1]) < cell[2] + c[:, 2]) & (cell[3] < c[:, 4]) & (cell[4] > c[:, 3])).any())

def far0(H, cell, u):

    c = (cell[0] - cell[2], cell[0] + cell[2], cell[1] - cell[2], cell[1] + cell[2], cell[3], cell[4])
    g = min(GL.jets(c), key=lambda x: abs(x[0] - u))
    s = 1.5 * (cell[2] / Q * (abs(g[1]) + abs(g[2])) + (cell[4] - cell[3]) / 2 / Q * abs(g[3]))
    m1, m2, T = cell[0] / Q, cell[1] / Q, (cell[3] + cell[4]) / 2 / Q
    v = (m1 * (T + 1j) / (T - 1j) + m2 * u) / (1 - m1 - m2)
    for y in H['spec']:
        e = (2 * abs(u) * s, 2 * abs(v) * (s * m2 / (1 - m1 - m2) + 4 * cell[2] / Q * (1 + abs(v))), (2 * abs(v) * (s * m2 / (1 - m1 - m2) + 4 * cell[2] / Q * (1 + abs(v))) + 2 * abs(v * v / u) * s) / abs(u * u))[y['kind'] - 1]
        if dist(y['kind'], m1, m2, T, u, y['e0']) - e < 1.1 * y['r'] / Q:
            return False
    return all(abs(u * u - complex(y['acr'], y['aci']) / Q) - 2 * abs(u) * s - 40 * cell[2] / Q > 1.1 * y['raq'] / Q or cell[3] > y['Thi'] or cell[4] < y['Tlo'] or cell[0] - cell[2] > y['win'][1] or cell[0] + cell[2] < y['win'][0]
               or cell[1] - cell[2] > y['win'][3] or cell[1] + cell[2] < y['win'][2] for y in H['disc'])

if __name__ == '__main__':

    import sys
    code, d, DEPTH = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 6
    H = load(code, d)
    M1, M2 = GL.cen1(f_(code[:3])), GL.cen2(f_(code[3:]))
    st = {}

    def rec(cell, u, n):
        w = root_held(H, cell, u)
        if w:
            st['held'] = st.get('held', 0) + 1
            st['vol'] = st.get('vol', 0) + cell[2] ** 2 * (cell[4] - cell[3]) / HQ ** 2 / Q
            z = st.setdefault('T of ' + w, [1.0, 0.0])
            z[0], z[1] = min(z[0], cell[3] / Q), max(z[1], cell[4] / Q)
            st.setdefault('sizes', {}).setdefault(HQ // cell[2], 0)
            st['sizes'][HQ // cell[2]] += 1
            return
        if far(H, cell, u):
            st['outside'] = st.get('outside', 0) + 1
            return
        if n == 0:
            st['rest'] = st.get('rest', 0) + 1
            e = min([dist(y['kind'], cell[0] / Q, cell[1] / Q, (cell[3] + cell[4]) / 2 / Q, u, y['e0']) for y in H['spec']] or [9])
            if H['spec']:
                st['least distance in a rest cell'] = min(st.get('least distance in a rest cell', 9), e)
            return
        h, m = (cell[2] + 1) // 2, (cell[3] + cell[4]) // 4 * 2
        for a in (-1, 1):
            for b in (-1, 1):
                for T0, T1 in ((cell[3], m), (m, cell[4])):
                    k = (cell[0] + a * (cell[2] - h), cell[1] + b * (cell[2] - h), h, T0, T1)
                    q = [g[0] for g in GL.jets((k[0] - h, k[0] + h, k[1] - h, k[1] + h, T0, T1))]

                    v = u
                    for e in range(1, 9):
                        r = GL.roots_at(*((x + (y - x) * e / 8) / Q for x, y in zip((cell[0], cell[1], (cell[3] + cell[4]) / 2), (k[0], k[1], (T0 + T1) / 2))))
                        v = min(r, key=lambda x: abs(x - v))
                    rec(k, min(q, key=lambda x: abs(x - v)), n - 1)
    N = 16
    for k in range(N):
        cell = (M1, M2, HQ, k * Q // N, (k + 1) * Q // N)
        for g in GL.jets((M1 - HQ, M1 + HQ, M2 - HQ, M2 + HQ, cell[3], cell[4])):
            rec(cell, g[0], DEPTH)
    print(code, 'special tiles', len(H['spec']), 'discs', len(H['disc']), {k: ([round(x, 4) for x in v] if isinstance(v, list) else round(v, 5) if isinstance(v, float) else v) for k, v in st.items()})

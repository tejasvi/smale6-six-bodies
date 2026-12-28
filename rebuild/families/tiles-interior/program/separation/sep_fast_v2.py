import collections
import multiprocessing as mpr
import os

import numpy as np

ROOM = 16384.0

def arr(x, key):

    a = x.get('_A' + key)
    if a is None:
        R = x[key]
        assert all(r[0][0] == 0 and r[1][0] == 1 for r in R)
        g = lambda q: np.array([[complex(*r[k][q]) for k in (0, 1)] for r in R]).reshape(-1, 2)
        a = (g(1), g(2), g(3), g(4), np.array([[float(r[k][8]) for k in (0, 1)] for r in R]).reshape(-1, 2))
        x['_A' + key] = a
    return a

def at(x, c, key):

    c0, c1, c2, c3, r = arr(x, key)
    n1, n2, n3, h, d = (c[0] - x['m1c']) / x['hq'], (c[1] - x['m2c']) / x['hq'], (c[3] - x['Tc']) / x['dT'], c[2] / x['hq'], c[4] / x['dT']
    return c0 + c1 * n1 + c2 * n2 + c3 * n3, np.stack([c1 * h, c2 * h, c3 * d]), r

STK = collections.OrderedDict()

def stack(K, key):

    n = tuple(z['name'] for z in K)
    q = STK.get((key, n))
    if q is not None:
        STK.move_to_end((key, n))
        return q
    p = STK.get((key, n[:-1])) if len(K) > 1 else None
    W = K[-1:] if p is not None else K
    A = [([p[k] for k in range(6)] if p is not None else None)] if p is not None else []
    for z in W:
        a = arr(z, key)
        m = len(a[4])
        g = np.empty((5, m, 1))
        for k, v in enumerate(('m1c', 'm2c', 'hq', 'Tc', 'dT')):
            g[k] = z[v]
        A.append([a[0], a[1], a[2], a[3], a[4], g])
    q = tuple(np.concatenate([a[k] for a in A], axis=1 if k == 5 else 0) for k in range(6))
    off = list(p[6]) if p is not None else [0]
    for z in W:
        off.append(off[-1] + len(z['labs']))
    q += (off,)
    STK[key, n] = q
    if len(STK) > 300:
        STK.popitem(last=False)
    return q

class Reg:

    def __init__(s, C, K, key):
        s.C, s.S = C, stack(K, key)
        s.off = s.S[6]

    def val(s):
        c0, c1, c2, c3, r, g, _ = s.S
        c = s.C.c
        h, d = g[2], g[4]
        return c0 + c1 * ((c[0] - g[0]) / h) + c2 * ((c[1] - g[1]) / h) + c3 * ((c[3] - g[3]) / d), np.stack([c1 * (c[2] / h), c2 * (c[2] / h), c3 * (c[4] / d)]), r

def upz(z):
    a, b = np.abs(z.real), np.abs(z.imag)
    return np.maximum(a, b) + np.minimum(a, b) / 2

def clear(p, q):

    E = upz(p[1] - q[1]).sum(axis=0) + p[2] + q[2] + 26
    return (np.abs(p[0] - q[0]) > E * (1 + 1e-9) + ROOM + 1e-13 * (np.abs(p[0]) + np.abs(q[0]))).any(axis=-1)

def pairs(p, q):

    return clear((p[0][:, None, :], p[1][:, :, None, :], p[2][:, None, :]), (q[0][None, :, :], q[1][:, None, :, :], q[2][None, :, :]))

def left(C, K, D, key):

    s = Reg(C, K, key)
    c, a, r = s.val()
    o = s.off
    i, j = np.array([o[q[0]] + q[1] for q in D]), np.array([o[q[2]] + q[3] for q in D])
    ok = clear((c[i], a[:, i], r[i]), (c[j], a[:, j], r[j]))
    return [q for q, x in zip(D, ok.tolist()) if not x]

def cross(C, K, y, key):

    if not K:
        return []
    s = Reg(C, K, key)
    ok = pairs(C.at(y, key), s.val())
    I, J = np.nonzero(~ok)
    if not len(I):
        return []
    B = np.searchsorted(np.array(s.off), J, side='right') - 1

    return [(i, b, j - s.off[b]) for i, b, j in zip(I.tolist(), B.tolist(), J.tolist())]

def own(C, x, D, key):

    c, a, r = C.at(x, key)
    p, q = np.array([v[0] for v in D]), np.array([v[1] for v in D])
    ok = clear((c[p], a[:, p], r[p]), (c[q], a[:, q], r[q]))
    return [v for v, x_ in zip(D, ok.tolist()) if not x_]

# ------------------------------------------------------------------ the discs of all units, node by node, side by side
_G = {}

def _job(nds):
    U, up5, md, pd_, gd_ = _G['U'], _G['up5'], _G['mdiscs'], _G['pdiscs'], _G['gdiscs']
    out = []
    for nd in nds:
        u, n = U[nd], int(nd)
        for k in 'CW':
            for c, (h, rad, fl) in u[k].items():
                assert len(h) == 10 and len(rad) == 5, (nd, c)
                out.append(((k, n, int(c)), md(up5(h, 5), [int(v) for v in rad], [bool(v) for v in fl])))
        for e, (h, rad, fl, sp_, rho) in u['Q'].items():
            assert len(h) == 20 and len(rad) == 10, (nd, e)
            out.append((('Q', n, tuple(int(v) for v in e.split('_'))), pd_(up5(h, 10), [int(v) for v in rad], [bool(v) for v in fl], int(sp_), int(rho))))
        for e, (h, rad, fl, sp_, rho, tau) in u.get('G', {}).items():
            e = tuple(int(v) for v in e.split('_'))
            assert len(h) == 10 * len(e) and len(rad) == 5 * len(e), (nd, e)
            out.append((('G', n, e), gd_(up5(h, 5 * len(e)), [int(v) for v in rad], [bool(v) for v in fl], int(sp_), int(rho), [int(v) for v in tau])))
    return out

def disc_table(U, up5, mdiscs, pdiscs, gdiscs):

    _G.update(U=U, up5=up5, mdiscs=mdiscs, pdiscs=pdiscs, gdiscs=gdiscs)
    n = max(1, min(16, int(os.environ.get('SEPPROC') or os.environ.get('TWP') or os.environ.get('SPLITJ') or 1)))
    w = {nd: len(u['C']) + len(u['W']) + 40 * len(u['Q']) + 60 * len(u.get('G', {})) for nd, u in U.items()}
    if n == 1 or sum(w.values()) < 4000:
        return dict(_job(list(U)))
    J, q, z, lim = [], [], 0, max(200, sum(w.values()) / (12 * n))
    for nd in U:
        q.append(nd)
        z += w[nd]
        if z >= lim:
            J.append(q)
            q, z = [], 0
    if q:
        J.append(q)
    T = {}
    with mpr.get_context('fork').Pool(n) as P:
        for r in P.imap_unordered(_job, sorted(J, key=lambda q: -sum(w[x] for x in q))):
            T.update(r)
    assert len(T) == sum(len(u['C']) + len(u['W']) + len(u['Q']) + len(u.get('G', {})) for u in U.values())
    return T

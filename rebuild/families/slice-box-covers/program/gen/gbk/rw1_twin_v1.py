import os, sys, time, importlib.util
GB = os.path.dirname(os.path.abspath(__file__))

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
CV = _load('slice_cover_v4', os.path.join(GB, 'slice_cover_v4.py'))
L = CV.L
TE = CV.TE
SC = CV.SC

def rw1_test(lp, lq, lr):
    if not all((t.ok for t in lp + lq + lr)):
        return False
    Pl = CV.prodLo([L.pLo(t) for t in lp])
    Ph = CV.prodHi([L.pHi(t) for t in lp])
    Ql = CV.prodLo([L.pLo(t) for t in lq])
    Qh = CV.prodHi([L.pHi(t) for t in lq])
    Rl = CV.prodLo([L.pLo(t) for t in lr])
    Rh = CV.prodHi([L.pHi(t) for t in lr])
    return 2 * (Qh + Rh) < Pl or 2 * (Ph + Rh) < Ql or 2 * (Ph + Qh) < Rl

def lists_U(a1, a3, u, u2, u3, dX12, dX13, dX23, P, P2, DY12, Q):
    ONE = L.P_ONE
    Q2 = TE.sqT(Q)
    DY13 = TE.subT(Q2, ONE)
    DY23 = TE.subT(Q2, P2)
    P3 = TE.mulT(P2, P)
    P5 = TE.mulT(P3, P2)
    c = TE.addT(TE.mulT(a1, u2), ONE)
    w5 = TE.subT(ONE, TE.mulT(u3, P5))
    A = TE.addT(a1, TE.mulT(u, P3))
    y1 = TE.subT(TE.mulT(TE.mulT(A, u2), Q2), c)
    z1 = TE.subT(TE.mulT(A, Q2), TE.mulT(TE.mulT(u, P5), c))
    lp = [c, c, w5, w5, u, u, dX13] + [DY13] * 5 + [dX23] + [DY23] * 5
    lq = [y1, y1, a3, a3, u, u, dX12] + [DY12] * 5 + [dX23] + [DY23] * 5
    lr = [u, u, z1, z1, a3, a3, u, u, dX12] + [DY12] * 5 + [u, u, dX13] + [DY13] * 5
    return (lp, lq, lr)

def lists_I(a1, a3, iu, iu2, iu3, dX12, dX13, dX23, P, P2, DY12, Q):
    ONE = L.P_ONE
    Q2 = TE.sqT(Q)
    DY13 = TE.subT(Q2, ONE)
    DY23 = TE.subT(Q2, P2)
    P3 = TE.mulT(P2, P)
    P5 = TE.mulT(P3, P2)
    c = TE.addT(a1, iu2)
    w5 = TE.subT(iu3, P5)
    A = TE.addT(TE.mulT(a1, iu), P3)
    y1 = TE.subT(TE.mulT(A, Q2), TE.mulT(c, iu))
    z1 = TE.subT(TE.mulT(TE.mulT(A, Q2), iu2), TE.mulT(P5, c))
    lp = [c, c, w5, w5, dX13] + [DY13] * 5 + [dX23] + [DY23] * 5
    lq = [iu, iu, iu, iu, y1, y1, a3, a3, dX12] + [DY12] * 5 + [dX23] + [DY23] * 5
    lr = [z1, z1, a3, a3, dX12] + [DY12] * 5 + [dX13] + [DY13] * 5
    return (lp, lq, lr)
_PN = {}

def pnode(pg):
    if id(pg) not in _PN:
        _PN[id(pg)] = next((n for n in pg.ord_P if n.op == 'varP'))
    return _PN[id(pg)]

def rw1_eval(pg, v, Qtm):
    ino = pg.inodes
    o = pg.out
    P = v[pnode(pg).uid]
    P2 = v[o['P2'].uid]
    DY12 = v[o['DY12'].uid]
    if pg.mode == 'U':
        a = [v[ino[f].uid] for f in ('a1', 'a3', 'u', 'u2', 'u3', 'dX12_u', 'dX13_a', 'dX23_ua')]
        return rw1_test(*lists_U(*a, P, P2, DY12, Qtm))
    a = [v[ino[f].uid] for f in ('a1', 'a3', 'iu', 'iu2', 'iu3', 'dX12', 'dX13_b', 'dX23_b')]
    return rw1_test(*lists_I(*a, P, P2, DY12, Qtm))

def patch_kill_try(stats):
    orig = CV.kill_try
    first = os.environ.get('RW1FIRST', '0') == '1'

    def kt(pg, pval, Qtm, allow_lam=True):
        if first and rw1_eval(pg, pval, Qtm):
            stats['rw1'] = stats.get('rw1', 0) + 1
            return ('lu', None)
        k, sens = orig(pg, pval, Qtm, allow_lam)
        if k is not None:
            return (k, sens)
        if rw1_eval(pg, pval, Qtm):
            stats['rw1'] = stats.get('rw1', 0) + 1
            return ('lu', None)
        return (None, sens)
    CV.kill_try = kt
    return orig

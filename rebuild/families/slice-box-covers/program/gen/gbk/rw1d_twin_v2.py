import os, sys, json, time, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
TW = _load('rw1_twin_v1', os.path.join(HERE, 'rw1_twin_v1.py'))
CV = TW.CV
L = TW.L
TE = TW.TE

def prodT(ts):
    r = L.P_ONE
    for t in reversed(ts):
        r = TE.mulT(t, r)
    return r

def rw1d_test(lp, lq, lr):
    if not all((t.ok for t in lp + lq + lr)):
        return False
    P = prodT(lp)
    Q = prodT(lq)
    R = prodT(lr)
    D = TE.addT(TE.addT(P, Q), R)
    N = TE.subT(TE.mulT(D, D), L.pScaleNat(4, TE.mulT(Q, R)))
    return bool(N.ok and L.pNz(N))

def rw1d_eval(pg, v, Qtm):
    ino = pg.inodes
    o = pg.out
    P = v[TW.pnode(pg).uid]
    P2 = v[o['P2'].uid]
    DY12 = v[o['DY12'].uid]
    if pg.mode == 'U':
        a = [v[ino[f].uid] for f in ('a1', 'a3', 'u', 'u2', 'u3', 'dX12_u', 'dX13_a', 'dX23_ua')]
        return rw1d_test(*TW.lists_U(*a, P, P2, DY12, Qtm))
    a = [v[ino[f].uid] for f in ('a1', 'a3', 'iu', 'iu2', 'iu3', 'dX12', 'dX13_b', 'dX23_b')]
    return rw1d_test(*TW.lists_I(*a, P, P2, DY12, Qtm))

def patch_kill_try(stats, use_rw1=True, use_rw1d=True):
    orig = CV.kill_try

    def kt(pg, pval, Qtm, allow_lam=True):
        k, sens = orig(pg, pval, Qtm, allow_lam)
        if k is not None:
            return (k, sens)
        if use_rw1 and TW.rw1_eval(pg, pval, Qtm):
            stats['rw1'] = stats.get('rw1', 0) + 1
            return ('lu', None)
        if use_rw1d and rw1d_eval(pg, pval, Qtm):
            stats['rw1d'] = stats.get('rw1d', 0) + 1
            return ('lu', None)
        return (None, sens)
    CV.kill_try = kt
    return orig

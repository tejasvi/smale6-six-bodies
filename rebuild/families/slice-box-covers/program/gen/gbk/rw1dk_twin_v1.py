import os, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
TD = _load('rw1d_twin_v2', os.path.join(HERE, 'rw1d_twin_v2.py'))
TW = TD.TW
L = TD.L
TE = TD.TE
CV = TD.CV
SC = CV.SC

def shift_for(m, fuel=120):
    k = 0
    while fuel > 0 and m * (1 << k) < SC // 1024:
        k += 1
        fuel -= 1
    return k

def rw1dk_test(lp, lq, lr):
    if not all((t.ok for t in lp + lq + lr)):
        return False
    P = TD.prodT(lp)
    Q = TD.prodT(lq)
    R = TD.prodT(lr)
    if not (P.ok and Q.ok and R.ok):
        return False
    k = shift_for(max(L.pHi(P), L.pHi(Q), L.pHi(R)))
    n = 1 << k
    P2 = L.pScaleNat(n, P)
    Q2 = L.pScaleNat(n, Q)
    R2 = L.pScaleNat(n, R)
    D = TE.addT(TE.addT(P2, Q2), R2)
    QR = TE.mulT(Q2, R2)
    N = TE.subT(TE.mulT(D, D), TE.addT(TE.addT(QR, QR), TE.addT(QR, QR)))
    return bool(N.ok and L.pNz(N))

def rw1dk_eval(pg, v, Qtm):
    ino = pg.inodes
    o = pg.out
    P = v[TW.pnode(pg).uid]
    P2 = v[o['P2'].uid]
    DY12 = v[o['DY12'].uid]
    if pg.mode == 'U':
        a = [v[ino[f].uid] for f in ('a1', 'a3', 'u', 'u2', 'u3', 'dX12_u', 'dX13_a', 'dX23_ua')]
        return rw1dk_test(*TW.lists_U(*a, P, P2, DY12, Qtm))
    a = [v[ino[f].uid] for f in ('a1', 'a3', 'iu', 'iu2', 'iu3', 'dX12', 'dX13_b', 'dX23_b')]
    return rw1dk_test(*TW.lists_I(*a, P, P2, DY12, Qtm))

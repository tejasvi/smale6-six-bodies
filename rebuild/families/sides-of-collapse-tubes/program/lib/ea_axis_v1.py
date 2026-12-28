import numpy as np
X = None; OLD = None; CNT = [0, 0, 0]
def weights(Pc, sd):
    fl = X.flo(Pc)
    if isinstance(fl, str): return None
    A, ef, ee = Pc.envs(); nm = {n: i for i, n in X.H8.prg(Pc.cls).names.items()}; r = lambda n: fl[nm[n]]; mon = np.array(A.mon, float); deg = np.maximum(mon.sum(axis=1), 1.)
    def ax(f, im):
        c = f.c[0]; z = complex(c[0]); a = abs(z)
        if a < 1e-280: return np.full(3, 9.)
        v = c * (z.conjugate() / a / a); w = np.abs(v.imag) if im else np.abs(v); return np.minimum((w[1:, None] * mon[1:len(c)] / deg[1:len(c), None]).sum(axis=0), 9.)
    F = r('x3') * r('Hk') * r('mY') * X.PH.conj(r('m5') * r('K') * r('Om') * r('Om')); M2 = r('d') * r('mu5') * r('mu5')
    return 3 * ax(F, 1) + 2 * ax(M2, 1) + .5 * ax(r('An'), 0) + .3 * ax(r('Hk'), 0) + ax(fl[67], 1) + ax(fl[85], 1)
def look(T0, box, sd, st):
    Pc = T0 if list(box) == list(T0.box) else st['sub'].get(tuple(box)) or X.P.sub(T0, box); w = weights(Pc, sd)
    if w is None: CNT[2] += 1; return OLD(T0, box, sd, st)
    w = [w[i] if box[2 * i + 1] >= 64 else -1. for i in range(3)]; o = sorted(range(3), key=lambda i: -w[i]); CNT[0] += 1
    if w[o[0]] > 1.7 * w[o[1]]: return o[0]
    best = (-1e9, None); CNT[1] += 1
    for ax in o[:2]:
        if w[ax] <= 0: continue
        c, h = box[2 * ax], box[2 * ax + 1]; r = (h + 1) // 2; e = h - r; v = []
        for s in (-1, 1):
            b = list(box); b[2 * ax], b[2 * ax + 1] = c + s * e, r; k = tuple(b); q = st['sub'].get(k) or X.P.sub(T0, b); st['sub'][k] = q; v.append(X.score(q, sd))
        t = min(v) + .25 * max(v)
        if t > best[0] + 1e-6: best = (t, ax)
    return best[1]
def install(x):
    global X, OLD
    X = x; OLD = x.look; x.look = look

import math, numpy as np
from fractions import Fraction as Q
X = X3 = EH = RP = None; CNT = dict(ref=0, gain=0, tie=0); PH0 = np.linspace(-math.pi, math.pi, 361)
def best2(q, p):
    a, b = abs(q.c0()), abs(p.c0()); f = lambda ph: np.minimum(EH.low(q, ph) / a, EH.low(-p, ph) / b); L = f(PH0); i = int(np.argmax(L)); best = (L[i], PH0[i])
    if not -.03 < best[0] < .03: return best
    CNT['ref'] += 1; tq = np.angle(q.c0()); de = np.angle(p.c0() / q.c0()); m0 = best[0]
    for c in (best[1], -tq + math.pi / 2 - de / 2, -tq - math.pi / 2 - de / 2):
        for st in (2e-2, 5e-4, 1.3e-5): x = c + np.linspace(-st, st, 81); v = f(x); j = int(np.argmax(v)); c = x[j]; best = max(best, (v[j], x[j]))
    CNT['gain'] += m0 <= 1e-9 < best[0]; return best
def cint(phi, s=1024): return int(round(s * math.cos(phi))), int(round(s * math.sin(phi)))
def phase(TT, sd):

    c = TT.__dict__.get('_F')
    if c is None or c['id'] != (tuple(TT.box), id(TT.cen)): c = TT._F = dict(id=(tuple(TT.box), id(TT.cen)))
    pr = X3.H.prg(TT.cls); ins = pr.ins[:pr.n1]
    if 'fl' not in c:
        A, ef, ee = TT.envs()
        try: c['fl'] = X3.E.frun(A, ins, ef)
        except AssertionError as e: c['fl'] = None
        c['ee'] = ee
    fl = c['fl']
    if fl is None: return None
    a, b = 67, 85; m, ph = best2(fl[a], fl[b] if sd else -fl[b])
    if m <= 1e-9: return None
    if 'r' not in c: c['r'], c['D'] = X3.E.exact(ins, c['ee'], fl, TT.TS)
    r, D = c['r'], c['D']
    if r is None: return None
    ci = cint(ph, 1024 if m >= .02 else 1 << 20); q, p = (EH.hp(X3.KR, X3.IR, r[i], fl[i].c0(), ci) for i in (a, b)); lo = lambda h: Q(h[2], 1 << h[3]) - Q(h[4], X3.ONE); hi = lambda h: Q(h[2], 1 << h[3]) + Q(h[4], X3.ONE)
    return dict(kind='F', d=D, q=q, p=p, win=float(m)) if lo(q) > 0 and (hi(p) < 0 if sd else lo(p) > 0) else None
def meas(T0, box):

    q = X.P.sub(T0, box); r = X.with_kit(8, RP.run, q)
    if isinstance(r, str): return 999.
    return sum(min(5., float(d[2]) / max(1e-300, math.hypot(float(d[0]), float(d[1])))) for d in r['D'])
def lookx(T0, box, sd, st):
    P = X.P; bad = []
    for ax in range(3):
        if box[2 * ax + 1] < 32: continue
        b = list(box)
        for j in range(3):
            if j != ax: b[2 * j + 1] = max(2, b[2 * j + 1] // 16)
        q = P.sub(T0, b); d, w = X.xpiece(q, sd) if X.phase(q, sd) is None else (1, None)
        if d is None: bad.append((0 if w.startswith('exact') else -1, X.score(q, sd), ax))
    if len(bad) == 1: return bad[0][2]
    if bad and min(b[0] for b in bad) < 0: return min(bad)[2]
    axs = [b[2] for b in bad] or [ax for ax in range(3) if box[2 * ax + 1] >= 32]
    if not axs: return None
    o = []
    for ax in axs:
        c, r = box[2 * ax], (box[2 * ax + 1] + 1) // 2; e = box[2 * ax + 1] - r; n = 0
        for s in (-1, 1): b = list(box); b[2 * ax], b[2 * ax + 1] = c + s * e, r; k = tuple(b); Pc = st['sub'].get(k) or P.sub(T0, b); st['sub'][k] = Pc; n += X.phase(Pc, sd) is not None or X.xpiece(Pc, sd)[0] is not None
        o.append((n, ax))
    m = max(o)[0]; top = [ax for n, ax in o if n == m]
    if len(top) == 1: return top[0]
    CNT['tie'] += 1; v = []
    for ax in top: b = list(box); b[2 * ax + 1] = max(2, b[2 * ax + 1] // 4); v.append((meas(T0, b), ax))
    return min(v)[1]
def install(x):
    global X, X3, EH, RP
    X, X3, EH, RP = x, x.X3, x.EH, x.RP; EH.best2 = best2; X3.phase = phase; x.lookx = lookx

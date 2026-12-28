import json
import importlib.util as _ilu
import os
import sys
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
import npa_kt4_core_v1 as C4
import kt4_ct4p_v1 as CT
import npa_emit_piece_v3 as E3
import npa_utube_v1 as UTB
import fixed_linear as FL
GA = E3.GA
TM = CT.T2
SC = 2 ** 80
KR = 4
KN = 3
KMARG = 0.02
K3 = os.environ.get('K4K3', '0') == '1'
NOKILL = os.environ.get('K4NOKILL', '0') == '1'
HDR = "set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
SG = [False, False, False, False, True, True, True]
MENU8 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "TKp", "TKm"]
MENU13 = MENU8 + ["TXKp", "TXKm", "T3Xrep", "T3Xrem", "T3Xab"]

TW = None

def twin():
    global TW
    if TW is None:
        import gk_tm2_v1
        import kt43c_twin_v2 as tw_
        TW = tw_
    return TW

def canon_radius(D4, Q, rows):
    import numpy as np
    T = twin()
    n = D4['n']
    m2 = 2 * n
    Qt = [T.tup(q) for q in Q]
    F_ = [T.sh3q(T.tup(row), Qt) for row in rows]
    D3 = {'k': 3, 'n': n, 'F': F_, 'pc': list(D4['pc'][:3]), 'h': list(D4['h'][:3]), 'cR': list(D4['cR']), 'cI': list(D4['cI']),
          'V': [list(row[:3]) for row in D4['V']], 'rR': [1] * n, 'rI': [1] * n, 'Y': D4['Y'], 'Y1': D4['Y1'][:3]}
    slopes = [[T.GA.slope3(F_[i], 3 + j, 3 + n) for j in range(n)] for i in range(n)]
    h = list(D3['h'])
    memo = {}
    Rw = [T.c4eval(f, lambda t: T.envC4(D3, t), h, memo, False) for f in D3['F']]
    frv = [Rw[a][0] if a < n else Rw[a - n][1] for a in range(m2)]
    yfm = []
    for a in range(m2):
        acc = T.t4const(0)
        for c in range(m2):
            y = T.t4ofTM2(D3['Y'][a][c], [D3['Y1'][t][a][c] for t in range(3)], T.zQ(), 0)
            acc = T.t4add(acc, T.t4mul(y, frv[c], h))
        yfm.append(T.t4mag(T.t4canon(acc), h))

    def rowq_at(r):
        D3['rR'], D3['rI'] = r[:n], r[n:]
        _, Mm = T.T2.parts(D3, slopes)
        return [yfm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)], Mm

    def ratio(rq, r):
        return max(min(rq[a] * 10 ** 6 // max(r[a] * SC, 1), 10 ** 30) / 10 ** 6 for a in range(m2))
    ok, best, rq, r = False, None, None, None
    for mg in (1.3, 1.05, 2.0):
        r = [max(2 * yfm[a], 1) for a in range(m2)]
        for it in range(12):
            rq, Mm = rowq_at(r)
            w = ratio(rq, r)
            if best is None or w < best[0]:
                best = (w, list(r), rq)
            if all(rq[a] < r[a] * SC for a in range(m2)):
                ok = True
                break
            Mf = np.array([[Mm[a][b] / SC for b in range(m2)] for a in range(m2)])
            rho = float(np.max(np.abs(np.linalg.eigvals(Mf))))
            if not np.isfinite(rho) or rho >= 0.999:
                break
            try:
                rn = FL.solve(np.eye(m2) - Mf, mg * np.array([yfm[a] / SC for a in range(m2)]) + 1e-30)
            except np.linalg.LinAlgError:
                break
            if not np.all(np.isfinite(rn)) or np.any(rn <= 0):
                break
            r = [max(int(rn[a] * SC) + 1, 1) for a in range(m2)]
        if ok:
            break
    if not ok:
        r = [max(yfm[a], 1) for a in range(m2)]
        r0 = max(r)
        for it in range(80):
            rq, Mm = rowq_at(r)
            w = ratio(rq, r)
            if best is None or w < best[0]:
                best = (w, list(r), rq)
            if all(rq[a] < r[a] * SC for a in range(m2)):
                ok = True
                break
            rn = [max(r[a], (105 * rq[a]) // (100 * SC) + 1) for a in range(m2)]
            if max(rn) > 10 ** 8 * r0 or rn == r:
                break
            r = rn

    def exact(rr):
        D3['rR'], D3['rI'] = rr[:n], rr[n:]
        _, Mm_ = T.T2.parts(D3, slopes)
        ell_ = [T.cdiv(x, SC) for x in T.rowq(D3, Mm_, True, rows_canon=False)]
        return ell_, all(ell_[a] < rr[a] for a in range(m2))
    cands = []
    if ok:
        cands.append(list(r))
    rp = list(D4['rR']) + list(D4['rI'])
    if all(x > 1 for x in rp):
        cands.append(rp)
    bestc = None
    for r0_ in cands:
        rr = list(r0_)
        ell_, okr = exact(rr)
        if not okr:
            for _ in range(3):
                rr = [max(rr[a], ell_[a] + 1) for a in range(m2)]
                ell_, okr = exact(rr)
                if okr:
                    break
        if not okr:
            continue
        for _ in range(6):
            r2 = [max((5 * ell_[a]) // 4 + 1, 1) for a in range(m2)]
            if max(r2) >= max(rr):
                break
            e2_, ok2 = exact(r2)
            if not ok2:
                break
            rr, ell_ = r2, e2_
        w_ = max(ell_[a] / rr[a] for a in range(m2))
        if bestc is None or max(rr) < max(bestc[0]):
            bestc = (rr, ell_, w_)
    if bestc is None:
        return False, (best[1] if best else rp), None, (best[0] if best else 9.99)
    return True, bestc[0], bestc[1], bestc[2]

def d3_of(D4):
    assert D4['k'] == 4 and D4['h'][3] == 0 and D4['pc'][3] == 0, 'not a padded k = 4 record'
    assert all(r_[3] == 0 for r_ in D4['V']) and all(x == 0 for row in D4['Y1'][3] for x in row), 'dummy parameter is used'
    return {'k': 3, 'n': D4['n'], 'pc': list(D4['pc'][:3]), 'h': list(D4['h'][:3]), 'cR': list(D4['cR']), 'cI': list(D4['cI']),
            'V': [list(r_[:3]) for r_ in D4['V']], 'rR': list(D4['rR']), 'rI': list(D4['rI']), 'Y': D4['Y'], 'Y1': D4['Y1'][:3]}

def sh3(t, Q):
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < 3:
            return ('var', v)
        if v < 10:
            return ('add', ('var', v), Q[v - 3])
        return ('cst', 0, 0)
    if op == 'cst':
        return t
    if op in ('add', 'sub', 'mul'):
        return (op, sh3(t[1], Q), sh3(t[2], Q))
    return (op, sh3(t[1], Q))

def rect2_fix(D3, Q, rect, pad=8):
    k, n = 3, D3['n']
    h = list(D3['h'])
    X = TM.Ctx(k, h)
    P_ = X.P

    def par(t):
        return ((D3['pc'][t], [SC if s_ == t else 0 for s_ in range(k)], {p: 0 for p in P_}, 0), TM.tconst(0, k))

    def env(t):
        if t < k:
            return par(t)
        if t < k + n:
            j = t - k
            return ((D3['cR'][j], list(D3['V'][j][:k]), {p: 0 for p in P_}, D3['rR'][j]),
                    (D3['cI'][j], list(D3['V'][n + j][:k]), {p: 0 for p in P_}, D3['rI'][j]))
        return (TM.tconst(0, k), TM.tconst(0, k))
    memo = {}
    nw = 0
    for c in range(n):
        e = sh3(('var', 3 + c), Q)
        tr, ti = TM.ceval(e, env, X, memo)
        dr = TM.linmag(tr, h) + TM.quadmag(tr, h) + tr[3]
        di = TM.linmag(ti, h) + TM.quadmag(ti, h) + ti[3]
        rl, rh, il, ih = rect[c]
        if not rl + dr < tr[0]:
            rl, nw = tr[0] - dr - pad, nw + 1
        if not tr[0] + dr < rh:
            rh, nw = tr[0] + dr + pad, nw + 1
        if not il + di < ti[0]:
            il, nw = ti[0] - di - pad, nw + 1
        if not ti[0] + di < ih:
            ih, nw = ti[0] + di + pad, nw + 1
        rect[c] = [rl, rh, il, ih]
    return nw

EXG_C0F = [(0, 0, 9), (12, 12, 12), (12, 12, 21), (14, 6, 5), (14, 6, 14), (14, 6, 23), (26, 18, 26), (26, 18, 35), (42, 18, 42),
           (48, 24, 48), (48, 24, 57), (54, 30, 54), (54, 30, 63)]
TIEF_C0F = {
    (0, 2): (4, 4, 11, True), (0, 3): (4, 4, 0, False), (0, 4): (4, 4, 0, False), (0, 5): (5, 5, 4, False), (0, 6): (5, 5, 4, False), (0, 7): (5, 5, 5, False),
    (0, 8): (5, 5, 5, False), (0, 9): (4, 4, 1, True), (1, 2): (4, 4, 11, True), (1, 3): (4, 4, 0, False), (1, 4): (4, 4, 0, False), (1, 5): (5, 5, 4, False),
    (1, 6): (5, 5, 4, False), (1, 7): (5, 5, 5, False), (1, 8): (5, 5, 5, False), (1, 9): (4, 4, 1, True), (2, 0): (4, 4, 11, False), (2, 1): (4, 4, 11, False),
    (2, 3): (4, 4, 12, False), (2, 4): (4, 4, 12, False), (2, 5): (4, 4, 9, False), (2, 6): (4, 4, 9, False), (2, 7): (4, 4, 10, False), (2, 8): (4, 4, 10, False),
    (2, 9): (4, 4, 8, False), (3, 0): (4, 4, 0, True), (3, 1): (4, 4, 0, True), (3, 2): (4, 4, 12, True), (3, 5): (5, 5, 3, False), (3, 6): (5, 5, 3, False),
    (3, 7): (5, 5, 4, False), (3, 8): (5, 5, 4, False), (3, 9): (4, 4, 2, True), (4, 0): (4, 4, 0, True), (4, 1): (4, 4, 0, True), (4, 2): (4, 4, 12, True),
    (4, 5): (5, 5, 3, False), (4, 6): (5, 5, 3, False), (4, 7): (5, 5, 4, False), (4, 8): (5, 5, 4, False), (4, 9): (4, 4, 2, True), (5, 0): (5, 5, 4, True),
    (5, 1): (5, 5, 4, True), (5, 2): (4, 4, 9, True), (5, 3): (5, 5, 3, True), (5, 4): (5, 5, 3, True), (5, 7): (4, 4, 0, False), (5, 8): (4, 4, 0, False),
    (5, 9): (5, 5, 6, True), (6, 0): (5, 5, 4, True), (6, 1): (5, 5, 4, True), (6, 2): (4, 4, 9, True), (6, 3): (5, 5, 3, True), (6, 4): (5, 5, 3, True),
    (6, 7): (4, 4, 0, False), (6, 8): (4, 4, 0, False), (6, 9): (5, 5, 6, True), (7, 0): (5, 5, 5, True), (7, 1): (5, 5, 5, True), (7, 2): (4, 4, 10, True),
    (7, 3): (5, 5, 4, True), (7, 4): (5, 5, 4, True), (7, 5): (4, 4, 0, True), (7, 6): (4, 4, 0, True), (7, 9): (5, 5, 7, True), (8, 0): (5, 5, 5, True),
    (8, 1): (5, 5, 5, True), (8, 2): (4, 4, 10, True), (8, 3): (5, 5, 4, True), (8, 4): (5, 5, 4, True), (8, 5): (4, 4, 0, True), (8, 6): (4, 4, 0, True),
    (8, 9): (5, 5, 7, True), (9, 0): (4, 4, 1, False), (9, 1): (4, 4, 1, False), (9, 2): (4, 4, 8, True), (9, 3): (4, 4, 2, False), (9, 4): (4, 4, 2, False),
    (9, 5): (5, 5, 6, False), (9, 6): (5, 5, 6, False), (9, 7): (5, 5, 7, False), (9, 8): (5, 5, 7, False),
}

def commF_C0F(a, b, c):
    p = (a, b)
    if p in ((0, 1), (1, 0)):
        return c < 7 and c != 2
    if p in ((5, 6), (6, 5)):
        return c < 7 and c != 3
    if p in ((3, 4), (4, 3), (7, 8), (8, 7)):
        return c < 7 and c != 2 and c != 3
    return False

def tieAF_C0F(a, b, kC, kCT, kD, kDT):
    p = (a, b)
    if p in ((0, 1), (1, 0)):
        return (2, 2, kC)
    if p in ((3, 4), (4, 3)):
        return (2, 2, kCT)
    if p in ((5, 6), (6, 5)):
        return (3, 3, kD)
    if p in ((7, 8), (8, 7)):
        return (3, 3, kDT)
    return None

def _m(a, b):
    return ('mul', a, b)

V0, V1, V2 = ('var', 0), ('var', 1), ('var', 2)
_V2_3 = _m(V2, _m(V2, V2))
eSrA0 = _m(_m(V1, V1), _m(V0, _m(_V2_3, _V2_3)))
eSrB0 = _m(_m(V1, V1), _m(_m(V0, _m(V0, V0)), _m(_V2_3, _V2_3)))
_V2_8 = _m(_m(_m(V2, V2), _m(V2, V2)), _m(_m(V2, V2), _m(V2, V2)))
eT0 = _m(_m(V2, _V2_8), _m(V2, _V2_8))

eSrA18 = ('mul', ('mul', ('var', 1), ('var', 1)), ('var', 0))
eSrC18 = ('mul', ('mul', ('var', 1), ('var', 1)), ('mul', ('var', 0), ('var', 0)))
eSrB18 = ('mul', ('mul', ('var', 1), ('var', 1)), ('mul', ('var', 0), ('mul', ('var', 0), ('var', 0))))
eSrD18 = ('mul', ('mul', ('var', 1), ('var', 1)), ('mul', ('mul', ('var', 0), ('mul', ('var', 0), ('var', 0))), ('mul', ('var', 0), ('mul', ('var', 0), ('var', 0)))))
eTA18 = ('mul', ('mul', ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2))), ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))), ('mul', ('var', 0), ('mul', ('var', 0), ('var', 0))))
eTC18_ = ('mul', ('mul', ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2))), ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))), ('mul', ('mul', ('var', 0), ('mul', ('var', 0), ('var', 0))), ('mul', ('var', 0), ('mul', ('var', 0), ('var', 0)))))
eTB18 = ('mul', ('mul', ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2))), ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))), ('mul', ('var', 0), ('mul', ('mul', ('mul', ('var', 0), ('var', 0)), ('mul', ('var', 0), ('var', 0))), ('mul', ('mul', ('var', 0), ('var', 0)), ('mul', ('var', 0), ('var', 0))))))
eTD18 = ('mul', ('mul', ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2))), ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))), ('mul', ('mul', ('var', 0), ('mul', ('mul', ('mul', ('var', 0), ('var', 0)), ('mul', ('var', 0), ('var', 0))), ('mul', ('mul', ('var', 0), ('var', 0)), ('mul', ('var', 0), ('var', 0))))), ('mul', ('var', 0), ('mul', ('mul', ('mul', ('var', 0), ('var', 0)), ('mul', ('var', 0), ('var', 0))), ('mul', ('mul', ('var', 0), ('var', 0)), ('mul', ('var', 0), ('var', 0)))))))
EXG_C18F = [(9, 0, 3), (10, 12, 0), (12, 12, 0), (14, 6, 0), (15, 6, 3), (18, -12, 0), (21, 12, 3), (23, 6, 3), (26, 18, 0), (28, 0, 0), (35, 18, 3), (42, 18, 0), (48, 24, 0), (54, 30, 0), (57, 24, 3), (63, 30, 3)]
TIEF_C18F = {(0, 2): (4, 4, 13, True), (0, 3): (4, 4, 0, False), (0, 5): (5, 5, 3, False), (0, 6): (5, 5, 3, False), (0, 7): (5, 5, 7, False), (0, 9): (4, 4, 2, True), (1, 2): (4, 4, 13, True), (1, 3): (4, 4, 0, False), (1, 5): (5, 5, 3, False), (1, 6): (5, 5, 3, False), (1, 7): (5, 5, 7, False), (1, 9): (4, 4, 2, True), (2, 0): (4, 4, 13, False), (2, 1): (4, 4, 13, False), (2, 3): (4, 4, 15, False), (2, 5): (4, 4, 12, False), (2, 6): (4, 4, 12, False), (2, 7): (4, 4, 14, False), (2, 9): (4, 4, 11, False), (3, 0): (4, 4, 0, True), (3, 1): (4, 4, 0, True), (3, 2): (4, 4, 15, True), (3, 5): (4, 4, 4, True), (3, 6): (4, 4, 4, True), (3, 7): (5, 5, 3, False), (3, 9): (4, 4, 6, True), (4, 5): (3, 3, 1, True), (4, 8): (3, 3, 9, True), (5, 0): (5, 5, 3, True), (5, 1): (5, 5, 3, True), (5, 2): (4, 4, 12, True), (5, 3): (4, 4, 4, False), (5, 4): (3, 3, 1, False), (5, 7): (4, 4, 0, False), (5, 8): (3, 3, 5, True), (5, 9): (5, 5, 8, True), (6, 0): (5, 5, 3, True), (6, 1): (5, 5, 3, True), (6, 2): (4, 4, 12, True), (6, 3): (4, 4, 4, False), (6, 7): (4, 4, 0, False), (6, 9): (5, 5, 8, True), (7, 0): (5, 5, 7, True), (7, 1): (5, 5, 7, True), (7, 2): (4, 4, 14, True), (7, 3): (5, 5, 3, True), (7, 5): (4, 4, 0, True), (7, 6): (4, 4, 0, True), (7, 9): (5, 5, 10, True), (8, 4): (3, 3, 9, False), (8, 5): (3, 3, 5, False), (9, 0): (4, 4, 2, False), (9, 1): (4, 4, 2, False), (9, 2): (4, 4, 11, True), (9, 3): (4, 4, 6, False), (9, 5): (5, 5, 8, False), (9, 6): (5, 5, 8, False), (9, 7): (5, 5, 10, False)}

def commF_C18F(a, b, c):
    p = (a, b)
    if p in ((0, 1), (1, 0)):
        return c < 7 and c != 2
    if p in ((5, 6), (6, 5)):
        return c < 7 and c != 3
    return False

def tieA4_C18F(a, b, kC, kD, kW18, kW46, kDq, kS18, kS46):
    p = {(0, 1): (2, kC), (1, 0): (2, kC), (5, 6): (3, kD), (6, 5): (3, kD), (4, 6): (3, kW18), (6, 4): (3, kW18), (8, 6): (3, kDq),
         (6, 8): (3, kDq), (4, 3): (3, kS18), (3, 4): (3, kS18), (8, 3): (3, kS18), (3, 8): (3, kS18), (4, 7): (3, kS18), (7, 4): (3, kS18),
         (8, 7): (3, kS46), (7, 8): (3, kS46)}.get((a, b))
    return None if p is None else (p[0], p[0], p[1])

def tieSM_C18F(a, b, ln18, ld18, ln46, ld46):
    sR = -SC
    if (a, b) in ((0, 4), (1, 4)):
        return (3, 3, sR, ln18, ld18, True)
    if (a, b) in ((4, 0), (4, 1)):
        return (3, 3, sR, ln18, ld18, False)
    if (a, b) in ((0, 8), (1, 8)):
        return (3, 3, sR, ln46, ld46, True)
    if (a, b) in ((8, 0), (8, 1)):
        return (3, 3, sR, ln46, ld46, False)
    return None

def tieRY_C18F(a, b, mF, mE, m18, m46, ldRY):
    return {(2, 4): (3, 1, 3, mF, m18, ldRY, False), (4, 2): (3, 1, 3, mF, m18, ldRY, True),
            (2, 8): (3, 1, 3, mF, m46, ldRY, False), (8, 2): (3, 1, 3, mF, m46, ldRY, True),
            (9, 4): (3, 1, 3, mE, m18, ldRY, False), (4, 9): (3, 1, 3, mE, m18, ldRY, True),
            (9, 8): (3, 1, 3, mE, m46, ldRY, False), (8, 9): (3, 1, 3, mE, m46, ldRY, True)}.get((a, b))

def _bp(x, n):
    if n == 1:
        return x
    if n % 2 == 0:
        h = _bp(x, n // 2)
        return ('mul', h, h)
    return ('mul', x, _bp(x, n - 1))

_V = lambda i: ('var', i)
EXFE_C18F = {4: ('mul', _V(6), ('add', ('cst', SC, 0), ('mul', ('mul', _V(5), _V(6)), ('mul', _bp(_V(1), 4), _bp(_V(0), 10))))),
             8: ('mul', _V(6), ('add', _bp(_V(1), 4), ('mul', ('mul', _V(5), _V(6)), _bp(_V(0), 18))))}
EYFE_C18F = {4: ('add', ('cst', SC, 0), ('mul', _V(6), _bp(_V(0), 6))), 8: ('add', ('cst', SC, 0), ('mul', _V(6), _bp(_V(0), 46)))}

CFGS = {
    'PMC0F': dict(
        pm=True, chart='C0F',
        keys=["PFcP", "PFcM", "PFf", "PFcTPM", "PFcTMP", "PFdP", "PFdM", "PFdTPM", "PFdTMP", "PFe"],
        xkeys={"PFcP", "PFcM", "PFcTPM", "PFcTMP"},
        kk={"PFcP": 6, "PFcM": 6, "PFf": 6, "PFcTPM": 6, "PFcTMP": 6, "PFdP": 2, "PFdM": 2, "PFdTPM": 2, "PFdTMP": 2, "PFe": 6},
        hck={"PFcP": ("TXKpD", "TXKmD"), "PFcM": ("TXKpD", "TXKmD"), "PFcTPM": ("TXKpD", "TXKmD"), "PFcTMP": ("TXKpD", "TXKmD"),
             "PFf": ("TKpD", "TKmD"), "PFe": ("TKpD", "TKmD")},
        exg=EXG_C0F, tief=TIEF_C0F, comm=commF_C0F, tieA=tieAF_C0F,
        imp='NPRLC3.PieceC0FPMK4V1', kf='NPRLC3.PC0FPM4.kf4', hs='NPRLC3.PC0FPM4.HS4', eSr='NPRLC.KC0F.eSrC0F',
        eT='NPRLC.KC0F.eTC0F', ctor='NPRLC3.PC0FPM4.pieceC0FPM4', LK='NPRLC3.PC0FPM4.LK4', HK='NPRLC3.PC0FPM4.HK4',
        tieL='NPRLC.TC0F.tieFg', commL='NPRLC.TC0F.commF', tieAL='NPRLC.TC0F.tieAF', core='D3ASM1.Core.LeadCoreSU 1',
        urow='NPAL1.UT.rowF2 true false', imp3='NPRLC3.PieceC0FPMK43V1', ctor3='NPRLC3.PC0FPM43.pieceC0FPM43'),
}
CFGS['MPC0F'] = dict(CFGS['PMC0F'], pm=False,
                     imp='NPRLC3.PieceC0FMPK4V1', kf='NPRLC3.PC0FMP4.kf4', hs='NPRLC3.PC0FMP4.HS4', eSr='NPRLC.KC0FMP.eSrC0F',
                     eT='NPRLC.KC0FMP.eTC0F', ctor='NPRLC3.PC0FMP4.pieceC0FMP4', LK='NPRLC3.PC0FMP4.LK4', HK='NPRLC3.PC0FMP4.HK4',
                     tieL='NPRLC.TC0FMP.tieFg', commL='NPRLC.TC0FMP.commF', tieAL='NPRLC.TC0FMP.tieAF', core='CHTail.LC.LeadCoreS 1',
                     urow='NPAL1.UT.rowF2 false true', imp3='NPRLC3.PieceC0FMPK43V1', ctor3='NPRLC3.PC0FMP43.pieceC0FMP43')

CFGS['PMC18F'] = dict(
    pm=True, chart='C18F',
    keys=["PFcP", "PFcM", "PFf", "PFcTPM", "PFaEMP", "PFdP", "PFdM", "PFdTPM", "PFbEMP", "PFe"],
    xkeys={"PFcP", "PFcM", "PFcTPM"},
    kk={"PFcP": 6, "PFcM": 6, "PFf": 6, "PFcTPM": 3, "PFaEMP": 3, "PFdP": 2, "PFdM": 2, "PFdTPM": 1, "PFbEMP": 1, "PFe": 6},
    hck={"PFcP": ("TXKpD", "TXKmD"), "PFcM": ("TXKpD", "TXKmD"), "PFcTPM": ("TXKpD", "TXKmD"), "PFf": ("TKpD", "TKmD"),
         "PFe": ("TKpD", "TKmD", "TKpDD", "TKmDD", "T3repD", "T3remD")},
    fe={4: 'A', 8: 'B'}, exfe=EXFE_C18F, eyfe=EYFE_C18F,
    exg=EXG_C18F, tief=TIEF_C18F, comm=commF_C18F, tieA=tieA4_C18F, tieSM=tieSM_C18F, tieRY=tieRY_C18F,
    esr={6: eSrA18, 3: eSrC18, 2: eSrB18, 1: eSrD18}, et={6: eTA18, 3: eTC18_, 2: eTB18, 1: eTD18},
    imp='NPRLC3.PieceC18FPMK4V1', kf='NPRLC3.PC18FPM4.kf4', hs='NPRLC3.PC18FPM4.HS4', eSr='NPRLC.KC18FPMFE2.eSrC18FE',
    eT='NPRLC.KC18FPMFE2.eTC18FE', ctor='NPRLC3.PC18FPM4.pieceC18FPM4', LK='NPRLC3.PC18FPM4.LK4', HK='NPRLC3.PC18FPM4.HK4',
    tieL='NPRLC.TC18FPMFE2.tieFg', commL='NPRLC.TC18FPMFE2.commF', tieAL='NPRLC3.PC18FPM4.tieA4', tieSML='NPRLC.TC18FPMFE2.tieSMFE',
    tieRYL='NPRLC.TC18FPMFE2.tieRYFE', core='D3ASM1.Core.LeadCoreSU 1', urow='NPAL1.UT.rowF2 true false',
    imp3='NPRLC3.PieceC18FPMK43V1', ctor3='NPRLC3.PC18FPM43.pieceC18FPM43')

def to_tuple(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple(to_tuple(x) for x in e[1:])

def tsize(t):
    if t[0] in ('cst', 'var'):
        return 1
    return 1 + sum(tsize(x) for x in t[1:] if isinstance(x, tuple))

def shK(t, Q, K):
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < K:
            return ('var', v)
        if v < K + 7:
            return ('add', ('var', KR + (v - K)), Q[v - K])
        return ('cst', 0, 0)
    if op == 'cst':
        return t
    if op in ('add', 'sub', 'mul'):
        return (op, shK(t[1], Q, K), shK(t[2], Q, K))
    return (op, shK(t[1], Q, K))

def envX(D):
    k, n = D['k'], D['n']

    def env(t):
        if t < k:
            return ((D['pc'][t], [SC if s == t else 0 for s in range(k)], {}, 0), (0, [0] * k, {}, 0))
        if t < k + n:
            j = t - k
            return ((D['cR'][j], list(D['V'][j][:k]), {}, D['rR'][j]), (D['cI'][j], list(D['V'][n + j][:k]), {}, D['rI'][j]))
        return ((0, [0] * k, {}, 0), (0, [0] * k, {}, 0))
    return env

def val4(D, e):
    return CT.cteval4p(D['k'], D['h'], envX(D), e)

def dev(Tm, h):
    return TM.linmag(Tm, h) + TM.quadmag(Tm, h) + Tm[3]

def posT4(D, e):
    h = list(D['h'])
    if not all(x >= 0 for x in h):
        return False, None
    re_, _ = val4(D, e)
    d = dev(re_, h)
    return d < re_[0], (re_[0] - d) / max(abs(re_[0]), 1)

def nzT4(D, e):
    h = list(D['h'])
    if not all(x >= 0 for x in h):
        return False
    re_, im_ = val4(D, e)
    return dev(re_, h) < abs(re_[0]) or dev(im_, h) < abs(im_[0])

def eSi(s):
    return ('cst', 0, SC) if s else ('cst', 0, -SC)

def eRL(K, c, lo):
    return ('sub', ('var', K + c), ('cst', lo, 0))

def eRH(K, c, hi):
    return ('sub', ('cst', hi, 0), ('var', K + c))

def eIL(K, c, lo):
    return ('mul', eSi(False), ('sub', ('var', K + c), ('mul', eSi(True), ('cst', lo, 0))))

def eIH(K, c, hi):
    return ('mul', eSi(False), ('sub', ('mul', eSi(True), ('cst', hi, 0)), ('var', K + c)))

def rect_of(D, Q, pad=8):
    h = list(D['h'])
    rr = []
    for c in range(7):
        e = ('add', ('var', KR + c), Q[c])
        re_, im_ = val4(D, e)
        dr, di = dev(re_, h), dev(im_, h)
        mr, mi = max(pad, dr // 1000), max(pad, di // 1000)
        rr.append([re_[0] - dr - mr, re_[0] + dr + mr, im_[0] - di - mi, im_[0] + di + mi])
    return rr

def rect_ok(D, Q, K, rr):
    for c in range(7):
        lo, hi, il, ih = rr[c]
        for e in (eRL(K, c, lo), eRH(K, c, hi), eIL(K, c, il), eIH(K, c, ih)):
            if not posT4(D, shK(e, Q, K))[0]:
                return False
    return True

def ePh0STk(k, eSr, eT, cR, cI, vSR, vSI, pS, vTR, vTI, pT, a):
    d = ('sub', ('var', k), ('add', ('add', ('cst', cR, cI), ('mul', ('cst', vSR, vSI), ('sub', eSr, ('cst', pS, 0)))),
                                    ('mul', ('cst', vTR, vTI), ('sub', eT, ('cst', pT, 0)))))
    return ('sub', ('cst', a, 0), ('mul', d, ('conj', d)))

def sepC(RA, RB, c, neg):
    a, b = RA[c], RB[c]
    if neg:
        return a[1] < -b[1] or -b[0] < a[0] or a[3] < -b[3] or -b[2] < a[2]
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]

def maxabsR(R, c):
    lo, hi, il, ih = R[c]
    return max(abs(lo), abs(hi)) + max(abs(il), abs(ih))

def abs2R(R, c):
    rl, rh, il, ih = R[c]
    return max(rl, -rh, 0) ** 2 + max(il, -ih, 0) ** 2, max(rl * rl, rh * rh) + max(il * il, ih * ih)

def shR(R, sR):
    return [[x[0] + sR, x[1] + sR, x[2], x[3]] for x in R]

def ivLo(a, b, c, d):
    return min(a * c, a * d, b * c, b * d)

def minabsR(R, c):
    lo, hi, il, ih = R[c]
    return max(max(max(lo, -hi), 0), max(max(il, -ih), 0))

def pairFE4(RA, RB, a, b, C, LNG, LDG, KAP, SMA=None, RYA=None):
    same = a == b
    sgB = [False] * 7 if b in C.get('fe', {}) else SG
    if any((same or C['comm'](a, b, c)) and sepC(RA, RB, c, False) for c in range(7)) and \
            any((same or C['comm'](a, b, c)) and sepC(RA, RB, c, sgB[c]) for c in range(7)):
        return 'same' if same else 'comm'
    t = C['tief'].get((a, b))
    if t is not None:
        c, c2, g, rev = t
        ln, ld = LNG[g], LDG[g]
        if ln >= 0 and ld > 0:
            ok = (ln * ln * abs2R(RB, c2)[1] < ld * ld * abs2R(RA, c)[0]) if rev else (ln * ln * abs2R(RA, c)[1] < ld * ld * abs2R(RB, c2)[0])
            if ok:
                return 'mag'
    u = C['tieA'](a, b, *KAP)
    if u is not None:
        c, c2, kap = u
        if maxabsR(RA, c) + maxabsR(RB, c2) < kap:
            return 'add'
    if SMA is not None and 'tieSM' in C:
        t = C['tieSM'](a, b, *SMA)
        if t is not None:
            c1, c2, sR, ln, ld, rev = t
            if ln >= 0 and ld > 0:
                ok = (ln * ln * abs2R(RB, c2)[1] < ld * ld * abs2R(shR(RA, sR), c1)[0]) if rev else \
                    (ln * ln * abs2R(RA, c1)[1] < ld * ld * abs2R(shR(RB, sR), c2)[0])
                if ok:
                    return 'shift'
    if RYA is not None and 'tieRY' in C:
        t = C['tieRY'](a, b, *RYA)
        if t is not None:
            cA, cB1, cB3, mA, mB, ld, rev = t
            if mA >= 0 and mB >= 0 and ld > 0:
                ok = (mA * SC * maxabsR(RB, cA) + mB * maxabsR(RA, cB3) * maxabsR(RA, cB1) < ld * SC * minabsR(RA, cB1)) if rev else \
                    (mA * SC * maxabsR(RA, cA) + mB * maxabsR(RB, cB3) * maxabsR(RB, cB1) < ld * SC * minabsR(RB, cB1))
                if ok:
                    return 'ratio'
    return None

def ce_lean(t):
    op = t[0]
    if op == 'cst':
        return '(CE.cst (%d) (%d))' % (t[1], t[2])
    if op == 'var':
        return '(CE.var %d)' % t[1]
    if op in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (op, ce_lean(t[1]), ce_lean(t[2]))
    return '(CE.%s %s)' % (op, ce_lean(t[1]))

def ce_lean_shK(t, K):
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < K:
            return '(CE.var %d)' % v
        if v < K + 7:
            return '(CE.add (CE.var %d) Q%d)' % (KR + (v - K), v - K)
        return '(CE.cst 0 0)'
    if op == 'cst':
        return '(CE.cst (%d) (%d))' % (t[1], t[2])
    if op in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (op, ce_lean_shK(t[1], K), ce_lean_shK(t[2], K))
    return '(CE.%s %s)' % (op, ce_lean_shK(t[1], K))

def ilist(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'

def ilist2(xss):
    return '[' + ', '.join(ilist(xs) for xs in xss) + ']'

def ilist3(xsss):
    return '[' + ', '.join(ilist2(xss) for xss in xsss) + ']'

def qlean(x):
    x = Fr(x)
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator

K3FREP = [('import NPTL1.CertO4V1', 'import NPTL1.CertO43EV1\nimport HKD.P43C.KTE'), ('import O3P1.PK4.Row', 'import HKD.RectP2V1'),
          ('rw [NPTL1.CO4.certO4_ok]', 'rw [NPTL1.CO43E.certO43E_ok]'),
          ('exact O3P1.PK4.ellOK4_of_ellOK4PP D ell (by decide +kernel)', 'exact HKD.P43C.ellOK4E_of_ellOK4PPE D ell (by decide +kernel)'),
          ('{ k := 4, n := 7,', '{ k := 3, n := 7,'), ('HRA1.RA.shapeOK D.toKDataA 4 (cenK', 'HRA1.RA.shapeOK D.toKDataA 3 (cenK'),
          ('NPTL1.PT2.rectOK NPTL1.CO4.certO4 D (NPTL1.PT2.shF kfR.k kfR.kd.n 4 Qs)', 'HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs)'),
          ('NPTL1.CO4.certO4', 'NPTL1.CO43E.certO43E'), ('NPTL1.PT2.shF kfR.k kfR.kd.n 4 Qs', 'NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs'),
          ('NPTL1.PT2.shF 3 7 4 Qs', 'NPTL1.PT2.shF 3 7 3 Qs'),
          ('NPRLC3.EK4.RecOKFE4 ', 'NPRLC3.EK42.RecOKFE42 '), (' U aU 4 cenK widK ', ' U aU 3 cenK widK '),
          (' 4 Qs ⟨', ' 3 Qs ⟨')]

def k3ftext(text, C):
    for a_, b_ in K3FREP:
        text = text.replace(a_, b_)
    text = text.replace('import %s\n' % C['imp'], 'import %s\n' % C['imp3']).replace('  %s NPTL1.CO43E.certO43E' % C['ctor'], '  %s NPTL1.CO43E.certO43E' % C['ctor3'])
    for bad in ('CO4.certO4', ' 4 Qs', 'PT2.rectOK ', 'RecOKFE4 ', 'k := 4', C['ctor'] + ' ', 'import %s\n' % C['imp']):
        assert bad not in text, ('k3 F rewrite left %r' % bad, text[max(0, text.find(bad) - 80): text.find(bad) + 80])
    return text

CURC = None

FAST = os.environ.get('K4FAST', '0') == '1'
_FK = None

def _fastify(path, text):
    global _FK
    if _FK is None:
        sp = _ilu.spec_from_file_location('fastk4_v2', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fastk4_v2.py'))
        _FK = _ilu.module_from_spec(sp)
        sp.loader.exec_module(_FK)
    return _FK.fastify(text, is_ud=os.path.basename(path) == 'UD.lean')[0]

def wr(path, text):
    if K3 and CURC is not None:
        text = k3ftext(text, CURC)
    if FAST:
        assert K3, 'K4FAST=1 needs K4K3=1 (native k = 3 records)'
        text = _fastify(path, text)
    tmp = path + '.tmp'
    with open(tmp, 'w') as f:
        f.write(text)
    os.replace(tmp, path)

def keybox(kw, a0, a1, q0, q1, c0, c1):
    E = 1048576

    def fl(x):
        return Fr(max(int(x * E) - 1, 0), E)

    def cl(x):
        return Fr(int(x * E) + 2, E)
    return ",".join("%s:%s" % (fl(x), cl(y)) for x, y in [(a0 ** kw, a1 ** kw), (q0 ** 3, q1 ** 3), (c0, c1)])

def walk(K, p0, z, pc, steps=16, maxjump=0.25):
    import numpy as np
    z, ok = K.newton(p0, z)
    t, dt = 0.0, 1.0 / steps
    while ok and t < 1.0 - 1e-15:
        d = min(dt, 1.0 - t)
        zn, c = K.newton(p0 + (t + d) * (pc - p0), z)
        j = float(np.max(np.abs(zn - z))) if c else float("inf")
        if c and j <= maxjump * max(1.0, float(np.max(np.abs(z)))):
            z, t = zn, t + d
            dt = min(dt * 1.5, 1.0 / steps)
        else:
            dt = d / 2
            if dt < 1.0 / (steps * 4096):
                ok = False
    return z, ok

def mode_recs(a):
    import numpy as np
    import npa_tm2_gen_jit_v1 as GM
    cfg, gen, seeds = a[0], a[1], a[2]
    a0, a1, q0, q1, c0, c1 = [Fr(x) for x in a[3:9]]
    out = a[9]
    C = CFGS[cfg]
    TR = json.load(open(gen))
    S = json.load(open(seeds))['seeds']
    failfast = os.environ.get('FAILFAST', '0') == '1'
    H, HG, kinds, boxes = {}, {}, {}, {}
    KEEP = []
    for key in C['keys']:
        spec = TR['kinds'][key]
        kw = int(spec['kw'])
        assert kw == C['kk'][key], ('kw differs from the Lean kkC0F', key, kw)
        kinds[key] = GM.Kind(dict(spec, kills={}), 3, 7, HG)
        boxes[key] = keybox(kw, a0, a1, q0, q1, c0, c1)
    n = ng = 0
    with open(out + '.tmp', 'w') as fo:
        for s in S:
            key = s.get('key')
            if key not in C['keys']:
                continue
            spec = TR['kinds'][key]
            fe = C.get('fe', {}).get(C['keys'].index(key))
            menu = ['TKmS'] if fe else (list(spec['menu']) if key in C.get('ownmenu', ()) else (MENU13 if key in C['xkeys'] else MENU8))
            assert all(m in spec['kills'] for m in menu), ('generator lacks the Lean menu', key, sorted(spec['kills']))
            n += 1
            t_0 = time.time()
            r = {'key': key, 'idx': s['idx'], 'cell': [str(x) for x in (a0, a1, q0, q1, c0, c1)], 'box': boxes[key],
                 'cfg': cfg}
            try:
                K_ = kinds[key]
                blo, bhi = GM.parse_box(boxes[key])
                pc = np.array([float((x + y) / 2) for x, y in zip(blo, bhi)])
                p0 = np.array([float(Fr(x)) for x in s['pt'][:3]])
                z = np.array([complex(float(u), float(v)) for u, v in s['zeta']])
                if float(np.max(np.abs(p0 - pc))) > 1e-12:
                    z, wok = walk(K_, p0, z, pc)
                else:
                    z, wok = K_.newton(pc, z)
                r['walk_ok'] = bool(wok)
                if not wok:
                    raise RuntimeError('walk failed')
                zs = [[repr(float(v.real)), repr(float(v.imag))] for v in z]
                rec = C4.build(spec, key, zs, boxes[key], H, want_kills=False)
                r['ok'] = bool(rec['ok_ellOK4'])
                r['ell_worst'] = rec['ell_worst']
                if K3:
                    r['ok_plain'], r['ell_worst_plain'] = r['ok'], r['ell_worst']
                    okc, rc_, ellc, wc = canon_radius(rec['D'], rec['Q'], spec['rows'])
                    r['ok'], r['ell_worst'] = bool(okc), wc
                    if okc:
                        n_ = rec['D']['n']
                        rec['D']['rR'], rec['D']['rI'] = rc_[:n_], rc_[n_:]
                        rec['ell'] = ellc
                if r['ok']:
                    D = rec['D']
                    Q = [to_tuple(q) for q in rec['Q']]
                    kt = {m: to_tuple(spec['kills'][m]) for m in menu}
                    KEEP.append(kt)
                    cands = sorted((tsize(shK(kt[m], Q, KN)), i, m) for i, m in enumerate(menu))
                    best = None
                    for sz, i, m in cands:
                        pk, mg = posT4(D, shK(kt[m], Q, KN))
                        if pk:
                            if mg >= KMARG:
                                best = (i, m, mg)
                                break
                            if best is None or mg > best[2]:
                                best = (i, m, mg)
                    r['hc'] = None
                    if best is None and key in C['hck']:
                        for sel, m in enumerate(C['hck'][key]):
                            if m not in spec['kills']:
                                continue
                            e = to_tuple(spec['kills'][m])
                            KEEP.append(e)
                            pk, mg = posT4(D, shK(e, Q, KN))
                            if pk and (best is None or mg > best[2]):
                                best = (0, m, mg)
                                r['hc'] = [sel, 0]
                    if best is None and fe == 'A' and 'TKmSD' in spec['kills']:
                        e = to_tuple(spec['kills']['TKmSD'])
                        KEEP.append(e)
                        pk, mg = posT4(D, shK(e, Q, KN))
                        if pk:
                            best, r['hc'] = (0, 'TKmSD', mg), [0, 0]
                    if best is None and fe == 'B' and 'feB' in spec:
                        r0 = D['pc'][1] - D['h'][1] - 4
                        if r0 > 0:
                            cA = r0 ** 40 // SC ** 39
                            KQ, L0, B = (to_tuple(spec['feB'][x]) for x in ('KQ', 'L0n', 'B'))
                            sq = lambda e_: ('mul', e_, e_)
                            ns = lambda e_: ('mul', e_, ('conj', e_))
                            e1 = ('sub', ('var', 1), ('cst', r0, 0))
                            e2 = ('sub', ('mul', ('mul', ('cst', cA, 0), sq(sq(KQ))), sq(ns(L0))), B)
                            KEEP.append((e1, e2))
                            p1, m1 = posT4(D, shK(e1, Q, KN))
                            p2, m2 = posT4(D, shK(e2, Q, KN))
                            if p1 and p2:
                                best, r['hc'] = (0, 'TKmSD_c', min(m1, m2)), [r0, cA]
                    if best:
                        r['kc'], r['kill'], r['kill_margin'] = best
                    elif NOKILL:
                        r['kc'], r['kill'], r['kill_margin'] = 0, 'NOKILL', 0.0
                    else:
                        r['kc'] = None
                    if fe:
                        ex_, ey_ = C['exfe'][C['keys'].index(key)], C['eyfe'][C['keys'].index(key)]
                        r['nzdom'] = bool(nzT4(D, shK(('var', 7), Q, KN)))
                    else:
                        ex_, ey_ = to_tuple(spec['ex']), to_tuple(spec['ey'])
                        r['nzdom'] = True
                    KEEP.append((ex_, ey_))
                    r['nzx'] = bool(nzT4(D, shK(ex_, Q, KN)))
                    r['nzy'] = bool(nzT4(D, shK(ey_, Q, KN)))
                    rr = rect_of(D, Q)
                    r['rect_ok'] = bool(rect_ok(D, Q, KN, rr))
                    if K3:
                        D3 = d3_of(D)
                        r['rect2_widened'] = rect2_fix(D3, Q, rr)
                        r['D3'] = D3
                    r['rect'] = rr
                    r['D'] = D
                    r['Q'] = rec['Q']
                    r['ell'] = rec['ell']
            except Exception as ex_:
                r['ok'] = False
                r['error'] = repr(ex_)[:300]
            r['good'] = bool(r.get('ok') and r.get('kc') is not None and r.get('nzx') and r.get('nzy') and r.get('nzdom', True) and r.get('rect_ok'))
            ng += r['good']
            r['secs'] = round(time.time() - t_0, 1)
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print('seed %s key %s ok %s worst %s kill %s hc %s margin %s nz %s/%s rect %s good %s secs %s' % (
                s['idx'], key, r.get('ok'), r.get('ell_worst'), r.get('kill'), r.get('hc'), r.get('kill_margin'), r.get('nzx'),
                r.get('nzy'), r.get('rect_ok'), r['good'], r['secs']), flush=True)
            if failfast and not r['good']:
                print('FAILFAST good %d / %d' % (ng, n), flush=True)
                os.replace(out + '.tmp', out)
                sys.exit(3)
    os.replace(out + '.tmp', out)
    print('DONE good %d / %d' % (ng, n), flush=True)

pass
import sys
import os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KIT = ROOT + '/ptmkit'
for p in (ROOT + '/py', KIT + '/ptm/ptmlib', KIT + '/ptm', KIT):
    if p not in sys.path: sys.path.insert(0, p)
import ln_ptm_v2 as LN, ln_ptm_ne_v1 as NE, ne_kill_v1 as NK, rows_ntc_v1 as RC

NAMES = ['U2', 'V3', 'X', 'Yp', 'P12', 'P13', 'C23', 'Wi']

def _start():
    P = LN.Prog(); Bq = NE.base_trace_e(P); Z = [LN.fv(P, j) for j in range(8)]
    return P, Bq, Z

def prog_rows():
    P, Bq, Z = _start(); U2, V3, X, Yp, P12, P13, C23, Wi = Z
    Q, w = LN.u_parts(Bq, U2)
    Brow = Bq['m3'] * Bq['Tp'] * V3 + Bq['Tp'] + U2 * w
    R = [Q, Brow] + RC.rows_c(Bq['e'], Bq['S12'], Bq['m3'], Bq['Pv'], U2, V3, X, Yp, P12, P13, C23, Wi, Bq['iu'])
    nodes, rm = NK.prune(P.nodes, [r.i for r in R])
    return nodes, [rm[r.i] for r in R]

def prog_kill():
    P, Bq, Z = _start(); U2, V3, X, Yp, P12, P13, C23, Wi = Z; e = Bq['e']
    d = RC.common(e, Bq['S12'], Bq['m3'], Bq['Pv'], U2, V3, X, Yp, P12, P13, Bq['iu'])
    L0n, L0d, numn = RC.kills_c(e, Bq['S12'], Bq['m3'], Bq['Pv'], U2, V3, X, Yp, P12, P13, Bq['iu'], d)
    A = Bq['kTn'] * L0n; B_ = Bq['T'] * (numn * L0d); K3P = A - B_; K3fP = -A - B_; rL = NK.rcp(P, L0d, 1)
    U3 = Bq['iu'] * U2 + Bq['G'] * V3; e2 = d['e2']; dom = 1 - ((e2 * e2) * e2) * (d['b'] * X)
    O = [K3P, K3fP, K3P * rL, K3fP * rL, U2, U3, X, d['Yc'], dom, Wi]
    nodes, rm = NK.prune(P.nodes, [o.i for o in O])
    return nodes, [rm[o.i] for o in O], rm[L0d.i]

def link(FP, FO, N0, SC=96):
    nr = sum(1 for nd in FP if nd[0] == 'rcp'); N = N0 + nr; b0 = N + 3; body = []; rc = []
    for m, nd in enumerate(FP):
        t = nd[0]; rg = lambda x: b0 + m - x
        if t == 'pv': assert nd[1] < 3; body.append(('kmul', N + nd[1], 1, 0))
        elif t == 'fv': assert nd[1] < N0; body.append(('kmul', nd[1], 1, 0))
        elif t == 'cst':
            a, b = nd[1], nd[2]; k = SC
            while k > 0 and (a | b) % 2 ** k: k -= 1
            body.append(('cst', a >> SC, b >> SC) if k == SC else ('cstD', a >> k, b >> k, SC - k))
        elif t in ('add', 'sub', 'mul'): body.append((t, rg(nd[1]), rg(nd[2])))
        elif t == 'neg': body.append(('neg', rg(nd[1])))
        elif t == 'smul': body.append(('kmul', rg(nd[2]), nd[1], 0))
        elif t == 'rcp': body.append(('kmul', N0 + len(rc), 1, 0)); rc.append(rg(nd[1]))
        else: raise ValueError(nd)
    outB = [b0 + k for k in FO]
    for j, r in enumerate(rc):
        i = b0 + len(body); body += [('mul', r, N0 + j), ('cst', 1, 0), ('sub', i, i + 1)]; outB.append(i + 2)
    return body, outB, N

def ev(prog, fins, pins, one):
    pass
    r = []
    for nd in prog:
        t = nd[0]; g = lambda x: r[len(r) - x]
        r.append(fins[nd[1]] if t == 'fv' else pins[nd[1]] if t == 'pv' else one(nd[1], nd[2]) if t == 'cst' else g(nd[1]) + g(nd[2]) if t == 'add' else g(nd[1]) - g(nd[2]) if t == 'sub' else g(nd[1]) * g(nd[2]) if t == 'mul'
                 else -g(nd[1]) if t == 'neg' else g(nd[2]) * nd[1] if t == 'smul' else g(nd[1]).inv())
    return r

if __name__ == '__main__':
    import random
    from fractions import Fraction as F
    from collections import Counter
    LN.set_sc(96)

    class Z:
        def __init__(s, r, i=0): s.r, s.i = F(r), F(i)
        def __add__(s, o): return Z(s.r + o.r, s.i + o.i)
        def __sub__(s, o): return Z(s.r - o.r, s.i - o.i)
        def __neg__(s): return Z(-s.r, -s.i)
        def __mul__(s, o): return Z(s.r * o, s.i * o) if isinstance(o, int) else Z(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)
        def inv(s): n = s.r ** 2 + s.i ** 2; return Z(s.r / n, -s.i / n)
        def __eq__(s, o): return s.r == o.r and s.i == o.i
    one = lambda a, b: Z(F(a, 2 ** 96), F(b, 2 ** 96)); rng = random.Random(3); q = lambda: F(rng.randint(-30, 30), rng.randint(1, 20))
    FP, FO = prog_rows(); KP, KO, DK = prog_kill(); FU, OU = NE.prog_U_ne(); FF, OF = NE.prog_F_ne('NTep'); K0, O0, _, _, _ = NK.kill_prog_full('NTep')
    print('rows', len(FP), dict(Counter(n[0] for n in FP)), 'kill', len(KP), dict(Counter(n[0] for n in KP)), '| old rows', len(FU), len(FF), 'old kill', len(K0))
    for t in range(4):
        pins = [Z(q()) for _ in range(3)]; x = [Z(q(), q()) for _ in range(8)]
        r = ev(FP, x, pins, one); A = [r[k] for k in FO]; u = ev(FU, x[:2], pins, one); f = ev(FF, x[2:], pins + x[:2], one); B = [u[k] for k in OU] + [f[k] for k in OF]
        k1 = ev(KP, x, pins, one); k0 = ev(K0, x[2:], pins + x[:2], one)
        print('rows', [a == b for a, b in zip(A, B)], 'kill', [k1[i] == k0[j] for i, j in zip(KO, O0)])
    body, outB, N = link(FP, FO, 8); print('chart body', len(body), 'N', N, 'products', sum(1 for b in body if b[0] == 'mul'))

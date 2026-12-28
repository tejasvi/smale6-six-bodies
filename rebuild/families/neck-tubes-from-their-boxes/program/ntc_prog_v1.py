"""ntc_prog_v1.py: PTM programs of the NT septic chart on the e-pins in COMPACT form (rows_ntc_v1), one kind with 8 unknowns
fv0 .. fv7 = U2, V3, X, Yp, P12, P13, C23, Wi and pins pv0 .. pv2 = e, s, v (base = ln_ptm_ne_v1.base_trace_e, seed 0 = 1/3):
  prog_rows() -> (FP, FO)   rows Q', B', r12, r13, r23, Gc, L1Wi, Kpc (same values as ln_ptm_ne_v1.prog_U_ne / prog_F_ne('NTep'))
  prog_kill() -> (KP, KO)   outputs K3P, K3fP, K3P rcp(DK), K3fP rcp(DK), U2, U3, X, Yc, 1 - e^6 X^3, Wi (as ne_kill_v1.kill_prog_full('NTep')), DK = node of L0d (seed 1)
  link(FP, FO, N0) -> (body, outB, N)   the PK2 chart body of a PTM program: node m = instruction m; every rcp node = one extra unknown r (index N0, N0 + 1, ..) with the row v r - 1 = 0 at the end
The caller sets ln_ptm_v2.set_sc(96) first."""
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
    """exact values of a PTM program (rcp = inverse), ring elements with + - * and .inv()"""
    r = []
    for nd in prog:
        t = nd[0]; g = lambda x: r[len(r) - x]
        r.append(fins[nd[1]] if t == 'fv' else pins[nd[1]] if t == 'pv' else one(nd[1], nd[2]) if t == 'cst' else g(nd[1]) + g(nd[2]) if t == 'add' else g(nd[1]) - g(nd[2]) if t == 'sub' else g(nd[1]) * g(nd[2]) if t == 'mul'
                 else -g(nd[1]) if t == 'neg' else g(nd[2]) * nd[1] if t == 'smul' else g(nd[1]).inv())
    return r



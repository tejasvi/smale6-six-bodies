import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import json
import math
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, ROOT_ + '/program/pairs')
import numpy as np
import fold_cover_v1 as V1
PL, R4, R = (V1.PL, V1.R4, V1.R)
sys.path.append(ROOT_ + '/program/double')
import npmp_pair_prod_v5 as PV
E1, E5, G2, M, C4n = (R.E1, R.E5, PL.G2, PL.M, PL.C4n)
EM = E5.EM
SC = 2 ** 80
KEYS, MENU8 = (E5.KEYS, E5.MENU8)
ALL7 = frozenset(range(7))
ROWS13 = PL.ROWS12 + [G2.eta_row()]
KILLB = PL.KILLS['PNb']

def pair_members(D4, Q, cT, rhoS):
    res = {}
    for sgn, cTs in (('P', cT), ('M', ('neg', cT))):
        Dm = G2.member_tube(D4, rhoS)
        Qm = Q + [cTs]
        sig = G2.sh4(13, Qm)
        kc, kmg = (None, None)
        for kid in PL.KORDER:
            ci = PL.MENU8.index(kid)
            ok, mg = G2.posT4(Dm, M.csubst(sig, M.csubst(M.sigM, KILLB[ci])))
            if ok:
                kc, kmg = (ci, float(mg))
                break
        if kc is None:
            return (None, 'kill' + sgn)
        if not (G2.nzT4(Dm, M.csubst(sig, M.csubst(M.sigM, ('var', 5)))) and G2.nzT4(Dm, M.csubst(sig, M.csubst(M.sigM, ('var', 6))))):
            return (None, 'nz' + sgn)
        rr, rok = G2.rect_member(Dm, Qm)
        if not rok:
            return (None, 'rect' + sgn)
        res[sgn] = {'kc': kc, 'kmg': kmg, 'rect': rr}
    if not G2.self_sep(res['P']['rect'], res['M']['rect']):
        return (None, 'self')
    return (res, None)

def pair(L, box):
    w0, w1, q0, q1, t0, t1 = box
    out = {'box': [str(x) for x in box], 'good': False}
    box3 = PL.EBU.box3_of('PNb', w0, w1, q0, q1, t0, t1)
    rec = C4n.build({'rows': [PL.lst(r) for r in PL.ROWS12]}, 'NRPair12', [[z.real, z.imag] for z in L], box3, {}, want_kills=False, N=12)
    D4, Q = (rec['D'], [PL.tup(q) for q in rec['Q']])
    ell, okE, worst = G2.canon_ell(D4, Q, PL.ROWS12)
    out['ell_worst'] = float(worst)
    if not okE:
        out['why'] = 'ell'
        return out
    pcF = [(Fr(a) + Fr(b)) / 2 for a, b in (p.split(':') for p in box3.split(','))]
    v_c = [complex(D4['cR'][j], D4['cI'][j]) / SC for j in range(12)]
    sigL, hh, cands = (G2.sh4(12, Q), list(D4['h']), [])
    try:
        cT, _ = PV.eta_taylor_k(ROWS13, v_c, 1, pcF, 3)
        d2 = PV.disc_d2(D4, sigL, cT)
    except Exception as ex:
        out['eta_ex'] = repr(ex)[:80]
        d2 = None
    if d2 is not None:
        re2, _ = G2.val4(D4, M.csubst(sigL, ('mul', cT, ('conj', cT))))
        low = re2[0] - G2.dev(re2, hh)
        m2 = int(low * 0.999) if low > 0 else 0
        if m2 > 0 and G2.posT4(D4, M.csubst(sigL, ('sub', ('mul', cT, ('conj', cT)), ('cst', m2, 0))))[0]:
            r = math.isqrt(d2 * SC * SC // m2) + 1
            while d2 * SC * SC > r * r * m2:
                r += 1
            cands.append(('lin', cT, d2, m2, r, 0, 0))
        c0 = M.eval_ce(cT, {s: complex(float(pcF[s])) for s in range(3)})
        a_i, b_i = (int(round(c0.real * SC)), int(round(c0.imag * SC)))
        if a_i != 0 or b_i != 0:
            tF = ('mul', ('cst', a_i, -b_i), cT)
            reF, _ = G2.val4(D4, M.csubst(sigL, ('sub', tF, ('cst', 0, 0))))
            lowF = reF[0] - G2.dev(reF, hh)
            m1 = int(lowF * 0.999) if lowF > 0 else 0
            if m1 > 0 and G2.posT4(D4, M.csubst(sigL, ('sub', tF, ('cst', m1, 0))))[0]:
                num, den = (d2 * SC * (a_i * a_i + b_i * b_i), m1 * m1)
                r = math.isqrt(num // den) + 1
                while num > r * r * den:
                    r += 1
                cands.append(('linf', cT, d2, m1, r, a_i, b_i))
        cands.append(('sqrt', cT, d2, 0, PV.root4(d2), 0, 0))
    d20 = PV.disc_d2(D4, sigL, M.Z0)
    if d20 is not None:
        cands.append(('zero', M.Z0, d20, 0, PV.root4(d20), 0, 0))
    cands.sort(key=lambda c: c[4])
    whys = []
    for nm, cTc, d2c, m2c, rS, ac, bc in cands[:2]:
        res, why = pair_members(D4, Q, cTc, rS)
        if res is None:
            whys.append([nm, why])
            continue
        out.update({'good': True, 'D': D4, 'Q': [G2.to_list(q) for q in Q], 'ell': ell, 'members': res, 'disc': {'mode': nm, 'cT': G2.to_list(cTc), 'd2': d2c, 'm2': m2c, 'rhoS': rS, 'a': ac, 'b': bc}})
        return out
    out['why'] = whys
    return out

def sepC(RA, RB, c, neg):
    a, b = (RA[c], RB[c])
    if neg:
        return a[1] < -b[1] or -b[0] < a[0] or a[3] < -b[3] or (-b[2] < a[2])
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or (b[3] < a[2])

def hull(rs):
    return [[min((r[c][0] for r in rs)), max((r[c][1] for r in rs)), min((r[c][2] for r in rs)), max((r[c][3] for r in rs))] for c in range(7)]

def tree_leaves(t):
    return [t[1]] if t[0] == 'leaf' else tree_leaves(t[3]) + tree_leaves(t[4])

def tree_nodes(t, depth):
    return [t] if t[0] == 'leaf' or depth == 0 else tree_nodes(t[3], depth - 1) + tree_nodes(t[4], depth - 1)

def E5_pairs(cell):
    return R.set_pairs(tuple(cell))

def rects_of(r):
    return [x['rect'] for x in r['S']] if r['kind'] == 'S' else [r['members']['P']['rect'], r['members']['M']['rect']]

import os
import sys
import json
import gzip
import argparse
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
S = os.path.dirname(os.path.dirname(HERE))
for p in (os.path.join(S, 'd3mult', 'esc'), os.path.join(S, 'd3lean', 'd3bulk', 'kq'), os.path.join(S, 'd3mult', 'n3k'), os.path.join(S, 'd3lean', 'ptm'), os.path.join(S, 'b1b2', 'pin'), os.path.join(S, 'b1b2'), HERE):
    if p not in sys.path:
        sys.path.insert(0, p)
import n3bulk_v5 as NB
from ptm_pp_gen_v1 import System
from fractions import Fraction as Fr
import s0_erows_v1 as ER
import s0_epilot_v2 as EPI
import s0_ekillx_v2 as KX
UNK = ['pE', 'uE', 'h1', 'h3', 'K', 'rE']
ROWS = ['E1', 'E3', 'E4', 'E5', 'E6', 'Rr']

def k2(Bd, e):
    return Bd.cst(Bd.ONE << e, 0) if e >= 0 else Bd.cst(Bd.ONE >> -e, 0)

def e_fn(rexp, cexp):

    def fn(Bd):
        G = ER.BAlg(Bd)
        pE, uE, h1, h3, K, rE = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(6)]
        one, two = (G.cst(Fr(1), Fr(0)), G.cst(Fr(2), Fr(0)))
        aE = G.mul(uE, uE)
        E1 = G.add(G.add(G.mul(G.mul(uE, uE), uE), G.mul(pE, uE)), two)
        E3 = G.sub(G.mul(G.mul(h1, h1), G.sub(one, aE)), one)
        E4 = G.sub(G.mul(G.mul(h3, h3), G.add(one, aE)), one)
        rE2 = G.mul(rE, rE)
        E5 = G.sub(G.mul(G.mul(two, G.mul(K, K)), G.add(one, rE2)), one)
        E6 = G.sub(G.sub(G.mul(G.mul(h1, h1), h1), G.mul(rE, G.mul(G.mul(h3, h3), h3))), G.mul(G.mul(G.mul(G.mul(K, K), K), rE), G.sub(rE2, one)))
        Rr = G.add(G.add(rE2, rE), one)
        return [Bd.mul(k2(Bd, rexp[i]), r) for i, r in enumerate([E1, E3, E4, E5, E6, Rr])]
    return fn

def const_pair(ly, pair):
    re_d, im_d = (NB.B1.digits(ly, pair[0]), NB.B1.digits(ly, pair[1]))
    k0 = ly.K.index((0, 0, 0))
    drop = sum((abs(v) for i, v in enumerate(re_d) if i != k0)) + sum((abs(v) for i, v in enumerate(im_d) if i != k0))
    cre = dict(((a, 0) for a in ly.K))
    cim = dict(((a, 0) for a in ly.K))
    cre[0, 0, 0], cim[0, 0, 0] = (re_d[k0], im_d[k0])
    return ((ly.pack(cre), ly.pack(cim)), drop)

def eblock(rec):
    ly = NB.Systems(rec['layout']['d']).ly
    rt = rec['root_tube']
    rexp, cexp = (rt['rexp'], rt['cexp'])
    cenD = NB.pairs_of(ly, rt['cen'])
    rad = [int(r) for r in rt['rad']]
    YD = [NB.pairs_of(ly, r) for r in rt['Y']]
    newc, newr = (list(cenD), list(rad))
    for j in range(6):
        newc[j], drop = const_pair(ly, cenD[j])
        newr[j] = rad[j] + drop + 1
    pins = KX.box_pins_B(ly, rec['box'])
    WT = ER.w_terms()
    rsys = System(ly.ONE, 8, EPI.root_fn(WT, rexp, cexp))
    rchk = NB.Chk(ly.ONE, 8, rsys.Fprog, rsys.Fo)
    ok_root, _, _ = rchk.check(ly, newc, newr, YD, pins)
    if not ok_root:
        ok_root, newr2, _, _, _ = NB.krawczyk_lean(ly, rchk, newc, YD, pins, newr)
        if ok_root and all((a >= b for a, b in zip(newr2, newr))):
            newr = [int(v) for v in newr2]
        else:
            ok_root = False
    esys = System(ly.ONE, 6, e_fn(rexp[:6], cexp[:6]))
    echk = NB.Chk(ly.ONE, 6, esys.Fprog, esys.Fo)
    zc = []
    for j in range(6):
        d0 = NB.B1.digits(ly, newc[j][0])[ly.K.index((0, 0, 0))]
        d1 = NB.B1.digits(ly, newc[j][1])[ly.K.index((0, 0, 0))]
        zc.append(complex(d0, d1) / ly.ONE)
    Jv = esys.Jnum([np.array([z]) for z in zc], [])
    Jc = np.array([[complex(np.ravel(Jv[i][j])[0]) for j in range(6)] for i in range(6)])
    Yn = np.linalg.inv(Jc)
    YE = []
    for i in range(6):
        row = []
        for j in range(6):
            cre = dict(((a, 0) for a in ly.K))
            cim = dict(((a, 0) for a in ly.K))
            cre[0, 0, 0] = int(round(Yn[i, j].real * ly.ONE))
            cim[0, 0, 0] = int(round(Yn[i, j].imag * ly.ONE))
            row.append((ly.pack(cre), ly.pack(cim)))
        YE.append(row)
    cenE = newc[:6]
    okE, radE = (False, None)
    for kk in range(13):
        rr = [r << kk for r in newr[:6]]
        ok, _, _ = echk.check(ly, cenE, rr, YE, [])
        if ok:
            okE, radE = (True, rr)
            break
    out_rt = dict(rt, cen=NB.dig(ly, newc), rad=newr, ok=bool(ok_root))
    blk = dict(unknowns=UNK, rows=ROWS, rexp=rexp[:6], cexp=cexp[:6], nodes=[list(t) for t in esys.Fprog], outs=list(esys.Fo), sha16=echk.sha16, cen=NB.dig(ly, cenE), Y=[NB.dig(ly, r) for r in YE], rad=radE, ok=bool(okE), rule='radE_j >= root rad_j (j = 0..5), same centres and cexp; no pins')
    return (out_rt, blk)

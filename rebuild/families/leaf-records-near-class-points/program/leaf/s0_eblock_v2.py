import os
import sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
S = os.path.dirname(os.path.dirname(HERE))
for p in (os.path.join(S, 'd3mult', 'esc'), os.path.join(S, 'd3lean', 'd3bulk', 'kq'), os.path.join(S, 'd3mult', 'n3k'), os.path.join(S, 'd3lean', 'ptm'), os.path.join(S, 'b1b2', 'pin'), os.path.join(S, 'b1b2'), HERE):
    if p not in sys.path:
        sys.path.insert(0, p)
import n3bulk_v5 as NB
from n3bulk_v3 import PZ
from ptm_pp_gen_v1 import System
import s0_erows_v1 as ER
import s0_epilot_v1 as EPI
import s0_epilotA_v1 as A1
import s0_epilotA_v2 as A2
import s0_epair_v1 as P1
import s0_epair_v2 as P2
import s0_ekillx_v2 as KX
from s0_eblock_v1 import e_fn, const_pair, UNK, ROWS

def is_const(ly, pair):
    k0 = ly.K.index((0, 0, 0))
    re_d, im_d = (NB.B1.digits(ly, pair[0]), NB.B1.digits(ly, pair[1]))
    return all((v == 0 for i, v in enumerate(re_d) if i != k0)) and all((v == 0 for i, v in enumerate(im_d) if i != k0))

def up_check(ly, chk, cenD, rad, YD, pins):
    ok, _, _ = chk.check(ly, cenD, rad, YD, pins)
    if ok:
        return (True, list(rad))
    ok2, rad2, _, _, _ = NB.krawczyk_lean(ly, chk, cenD, YD, pins, rad)
    if ok2 and all((a >= b for a, b in zip(rad2, rad))):
        return (True, [int(v) for v in rad2])
    return (False, list(rad))

def e_block(ly, rexp, cexp, cenE, radmin):
    esys = System(ly.ONE, 6, e_fn(rexp[:6], cexp[:6]))
    echk = NB.Chk(ly.ONE, 6, esys.Fprog, esys.Fo)
    k0 = ly.K.index((0, 0, 0))
    zc = [complex(NB.B1.digits(ly, c[0])[k0], NB.B1.digits(ly, c[1])[k0]) / ly.ONE for c in cenE]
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
    for kk in range(13):
        rr = [int(r) << kk for r in radmin]
        ok, _, _ = echk.check(ly, cenE, rr, YE, [])
        if ok:
            return dict(unknowns=UNK, rows=ROWS, rexp=rexp[:6], cexp=cexp[:6], nodes=[list(t) for t in esys.Fprog], outs=list(esys.Fo), sha16=echk.sha16, cen=NB.dig(ly, cenE), Y=[NB.dig(ly, r) for r in YE], rad=rr, ok=True, rule='radE_j >= root rad_j (j = 0..5), centres = root centres 0..5, no pins')
    return dict(ok=False, sha16=echk.sha16)

def root_prog(kind, ly, rt):
    WT = ER.w_terms()
    fn = A1.root_fn(WT, rt['rexp'], rt['cexp']) if kind == 'n3_E_chartA_tube' else EPI.root_fn(WT, rt['rexp'], rt['cexp'])
    s_ = System(ly.ONE, 8, fn)
    return NB.Chk(ly.ONE, 8, s_.Fprog, s_.Fo)

def pins_of(kind, ly, box):
    return KX.box_pins_A(ly, box) if kind == 'n3_E_chartA_tube' else KX.box_pins_B(ly, box)

def apply(rec):
    kind = rec['kind']
    ly = NB.Systems(rec['layout']['d']).ly
    rt = rec['root_tube']
    pins = pins_of(kind, ly, rec['box'])
    cenD = NB.pairs_of(ly, rt['cen'])
    rad = [int(r) for r in rt['rad']]
    YD = [NB.pairs_of(ly, r) for r in rt['Y']]
    newc, newr = (list(cenD), list(rad))
    for j in range(6):
        newc[j], drop = const_pair(ly, cenD[j])
        newr[j] = rad[j] + drop + 1
    rchk = root_prog(kind, ly, rt)
    if rchk.sha16 != rt['prog_sha16']:
        return (rec, False, 'root program sha16')
    ok, newr = up_check(ly, rchk, newc, newr, YD, pins)
    if not ok:
        return (rec, False, 'root tube with constant E centres')
    blk = e_block(ly, rt['rexp'], rt['cexp'], newc[:6], newr[:6])
    if not blk['ok']:
        return (rec, False, 'E block check')
    rmods = PZ.tube_models(ly, dict(cenD=newc, rad=newr))
    out = dict(rec, version=2, root_tube=dict(rt, cen=NB.dig(ly, newc), rad=newr), E_block=blk)

    def recheck(cl, chk, guard=True):
        cc = NB.pairs_of(ly, cl['cen'])
        okc, r2 = up_check(ly, chk, cc, [int(r) for r in cl['rad']], [NB.pairs_of(ly, r) for r in cl['Y']], pins + rmods)
        if okc and guard:
            okc = NB.nz_ok(ly, cc[0], r2[0])
        return (okc, dict(cl, rad=r2))
    if kind == 'n3_E_chartB_tube':
        new_cls = []
        for cl in rec['classes']:
            s_ = System(ly.ONE, 5, EPI.class_fn(rt['cexp'], cl['rexp'], cl['cexp']))
            okc, cl2 = recheck(cl, NB.Chk(ly.ONE, 5, s_.Fprog, s_.Fo))
            if not okc:
                return (rec, False, 'class c%d with E-block root' % cl['c'])
            new_cls.append(cl2)
        out['classes'] = new_cls
        dj = NB.disj_record('E_chartB', '1', new_cls)
        out['disj'] = dict(n_classes=len(dj['classes']), pairs=len(dj['witness']), unresolved=dj['unresolved'], n_disc=dj['n_disc'], kmax=dj['kmax'])
        if dj['unresolved']:
            return (rec, False, 'disjointness with E-block radii')
    elif kind == 'n3_E_chartA_tube':
        new_cls = []
        for cl in rec['classes']:
            s_ = System(ly.ONE, 5, A1.class_fn(cl['chart'], rt['cexp'], cl['rexp'], cl['cexp']))
            okc, cl2 = recheck(cl, NB.Chk(ly.ONE, 5, s_.Fprog, s_.Fo))
            if not okc:
                return (rec, False, 'class %s c%d with E-block root' % (cl['chart'], cl['c']))
            new_cls.append(cl2)
        out['classes'] = new_cls
        reg = [c for c in new_cls if c['chart'] == 'A_reg']
        lig = [c for c in new_cls if c['chart'] == 'A_light']
        for grp in (reg, lig):
            if NB.disj_record('E', '1', grp)['unresolved']:
                return (rec, False, 'disjointness with E-block radii')
        from fractions import Fraction as Fr
        mb = abs(Fr(rec['box']['mc'][0])) + abs(Fr(rec['box']['mc'][1])) + Fr(rec['box']['mr'])
        for cr in reg:
            for cl in lig:
                if not A2.cross_sep(ly, cr, cl, mb)['ok']:
                    return (rec, False, 'cross separation with E-block radii')
    else:
        pr = rec['pair']
        g = P1.UN.index(pr['g'])
        cs, _ = P1.chart_pair_B(g, pr['c0q'], pr['se'], rt['cexp'], pr['rexp'], ly.ONE)
        LS = P1.LiftSys2(cs, ly.ONE)
        okp, pr2 = recheck(pr, NB.Chk(ly.ONE, LS.n, LS.Fprog, LS.Fo), guard=False)
        if not okp:
            return (rec, False, 'pair tube with E-block root')
        out['pair'] = pr2
        sg2 = []
        for cl in rec['singles']:
            s_ = System(ly.ONE, 5, EPI.class_fn(rt['cexp'], cl['rexp'], cl['cexp']))
            okc, cl2 = recheck(cl, NB.Chk(ly.ONE, 5, s_.Fprog, s_.Fo))
            if not okc:
                return (rec, False, 'single c%d with E-block root' % cl['c'])
            sg2.append(cl2)
        out['singles'] = sg2
        if NB.disj_record('E_chartB_pair_singles', '1', sg2)['unresolved']:
            return (rec, False, 'single disjointness with E-block radii')
        md = P2.member_disc(ly, pr2)
        for cl in sg2:
            if not P2.sep(P2.single_disc(ly, cl, g), md):
                return (rec, False, 'single c%d vs pair with E-block radii' % cl['c'])
    return (out, True, '')

def check_rec(rec):
    ly = NB.Systems(rec['layout']['d']).ly
    rt = rec['root_tube']
    blk = rec.get('E_block') or {}
    if rec.get('version') != 2 or not blk.get('ok'):
        return (False, 'no E block')
    cenD = NB.pairs_of(ly, rt['cen'])
    rad = [int(r) for r in rt['rad']]
    if not all((is_const(ly, cenD[j]) for j in range(6))):
        return (False, 'root centres 0..5 not constant')
    esys = System(ly.ONE, 6, e_fn(rt['rexp'][:6], rt['cexp'][:6]))
    echk = NB.Chk(ly.ONE, 6, esys.Fprog, esys.Fo)
    if echk.sha16 != blk['sha16'] or blk['rexp'] != rt['rexp'][:6] or blk['cexp'] != rt['cexp'][:6]:
        return (False, 'E program')
    cenE = NB.pairs_of(ly, blk['cen'])
    if [tuple(c) for c in cenE] != [tuple(c) for c in cenD[:6]]:
        return (False, 'E centres differ from root centres')
    radE = [int(r) for r in blk['rad']]
    if not all((a >= b for a, b in zip(radE, rad[:6]))):
        return (False, 'E radii below root radii')
    ok, _, _ = echk.check(ly, cenE, radE, [NB.pairs_of(ly, r) for r in blk['Y']], [])
    return (bool(ok), '' if ok else 'E block tube check')

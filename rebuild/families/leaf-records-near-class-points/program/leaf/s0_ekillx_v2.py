import os
import sys
import time
import hashlib
import json
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
S = os.path.dirname(os.path.dirname(HERE))
for p in (os.path.join(S, 'd3mult', 'esc'), os.path.join(S, 'd3lean', 'd3bulk', 'kq'), os.path.join(S, 'd3mult', 'n3k'), os.path.join(S, 'd3lean', 'ptm'), os.path.join(S, 'b1b2', 'pin'), os.path.join(S, 'b1b2'), HERE, os.path.join(S, 'd3lean', 'ptm', 'kill'), os.path.join(S, 'd3np_end', 'adisc')):
    if p not in sys.path:
        sys.path.insert(0, p)
sys.path.append(os.path.join(S, 'n3fold'))
import n3bulk_v5 as NB
from n3bulk_v3 import PZ, R
import ptm_kill_v1 as KL
import ptm_killcx_v1 as KC
import ptm_liftk2r_v1 as K2
import s0_epilot_v1 as EPI
import s0_epilotA_v1 as EPA
import s0_ekill_v1 as EK
import s0_ekillA_v1 as EKA
import s0_epairkill_v1 as PK1
import s0_epairkill_v2 as PK2
UN = ['xi', 't', 'e12', 'e13', 'kap']

def seed_of(ly, L0, N=16):
    try:
        import numpy as np
        re_d, im_d = (NB.B1.digits(ly, L0[0]), NB.B1.digits(ly, L0[1]))
        co = {a: complex(re_d[i], im_d[i]) / ly.ONE for i, a in enumerate(ly.K)}
        T = PZ.torus3(N)
        v = PZ.peval3(co, *T)
        if not np.all(np.isfinite(v)) or np.min(np.abs(v)) == 0:
            return None
        cs, _ = PZ.taylor3(1 / v, N, ly.d)
        return NB.dig(ly, [PZ.to_model(ly, cs)[1]])[0]
    except (AssertionError, ValueError, OverflowError, ZeroDivisionError, FloatingPointError):
        return None

def verdict(ly, ok, A1, M5, L0, Nm, seed=None):
    lN, lL = (KL.lo_best(ly, Nm), KL.lo_best(ly, L0))
    if ok and lL > 0 and KC.kill_test_c(ly, 0, A1, M5, L0, Nm, (0, 0, 0, 0), (4, 0, lL, 0)):
        return ('T4', [4, 0, lL, 0], None)
    sd = seed if seed is not None else seed_of(ly, L0)
    if sd is None:
        return (None, None, None)
    sdm, oks = R.cm_mk(ly, *NB.pairs_of(ly, [sd])[0])
    if ok and oks and KC.kill_test_c(ly, 0, A1, M5, L0, Nm, sdm, (3, 0, lL, lN)):
        return ('T3c', [3, 0, lL, lN], sd)
    return (None, None, None)

def box_pins_B(ly, b):
    e0, e1 = (Fr(v) for v in b['eps'])
    return EPI.EBox((e0 + e1) / 2, (e1 - e0) / 2, Fr(b['Dc'][0]), Fr(b['Dc'][1]), Fr(b['Dr']), Fr(b['Ac']), Fr(b['rA'])).pins(ly)

def box_pins_A(ly, b):
    return EPA.EBoxA(Fr(b['ec'][0]), Fr(b['ec'][1]), Fr(b['er']), Fr(b['mc'][0]), Fr(b['mc'][1]), Fr(b['mr']), Fr(b['Ac']), Fr(b['rA'])).pins(ly)

def root_models(ly, rt):
    return PZ.tube_models(ly, dict(cenD=NB.pairs_of(ly, rt['cen']), rad=[int(r) for r in rt['rad']]))

def kill_single(rec, chart, seeds=None):
    t0 = time.time()
    ly = NB.Systems(rec['layout']['d']).ly
    pins = (box_pins_B if chart == 'B' else box_pins_A)(ly, rec['box'])
    rt = rec['root_tube']
    rmods = root_models(ly, rt)
    out = dict(kind='s0_ekillx', version=1, chart=chart, classes=[])
    for cl in rec['classes']:
        if chart == 'B':
            prog, KO, sha = EK.kill_prog_B(rt['cexp'], cl['cexp'], ly.ONE)
            key = 'c%d' % cl['c']
        else:
            prog, KO, sha = EKA.kill_prog_A(cl['chart'], rt['cexp'], cl['cexp'], ly.ONE)
            key = '%s_c%d' % (cl['chart'], cl['c'])
        ok, (A1, M5, L0, Nm) = KL.kill_eval(ly, prog, KO, NB.pairs_of(ly, cl['cen']), [int(r) for r in cl['rad']], pins + rmods, [])
        kill, test, sd = verdict(ly, bool(ok), A1, M5, L0, Nm, (seeds or {}).get(key))
        out['classes'].append(dict(key=key, prog_sha16=sha, eval_ok=bool(ok), kill=kill, test=test, seed=sd))
    out['summary'] = dict(n=len(out['classes']), killed=sum((1 for o in out['classes'] if o['kill'])), cpu_s=time.time() - t0)
    return out

def kill_pair(rec, seed=None):
    t0 = time.time()
    ly = NB.Systems(6).ly
    ONE = ly.ONE
    pins = box_pins_B(ly, rec['box'])
    rt = rec['root_tube']
    rmods = root_models(ly, rt)
    pr = rec['pair']
    out = dict(kind='s0_ekillx_pair', version=1)
    cenD = NB.pairs_of(ly, pr['cen'])
    rad = [int(r) for r in pr['rad']]
    okD, hD, rho = PK1.disc_rho(ly, cenD, rad)
    g = UN.index(pr['g'])
    prog, pL, pN = PK2.scalar_kill_prog(g, pr['se'], pr['c0q'], rt['cexp'], ONE)
    lp, ents = K2.kill_plain_k2r(prog, 5, 0, ONE)
    fins = [R.cm_adde(R.cm_mk(ly, *cenD[j])[0], rad[j]) for j in range(len(cenD))]
    okm = all((R.cm_mk(ly, *cenD[j])[1] for j in range(len(cenD))))
    res, okp = R.eval_prog(ly, lp, fins, pins + rmods, [])
    zero = R.cm_cst(ly, 0, 0)
    half = R.cm_cst(ly, ONE // 2, 0)
    r1h, ok1 = R.cm_mul(ly, half, fins[1])
    okall = bool(okD and okm and okp and ok1)
    union = {}
    for nm, pos in (('L0', pL), ('Nm', pN)):
        e = ents[pos]
        c0 = R.node_at(res, e[0]) if e[0] is not None else zero
        c1 = R.node_at(res, e[1]) if len(e) > 1 and e[1] is not None else zero
        p1, ok2 = R.cm_mul(ly, c1, r1h)
        okall = okall and ok2
        union[nm] = R.cm_adde(R.cm_add(c0, p1), -(-(KL.hiv(ly, c1) * rho) // ONE) + 1)
    kill, test, sd = verdict(ly, okall, zero, zero, union['L0'], union['Nm'], seed)
    sha = hashlib.sha256(json.dumps([list(t_) for t_ in lp]).encode()).hexdigest()[:16]
    out.update(scalar_nodes=len(prog), lifted_nodes=len(lp), lifted_sha16=sha, pos_L0=pL, pos_Nm=pN, rho=int(rho), eval_ok=okall, kill=kill, test=test, seed=sd, cpu_s=time.time() - t0)
    return out

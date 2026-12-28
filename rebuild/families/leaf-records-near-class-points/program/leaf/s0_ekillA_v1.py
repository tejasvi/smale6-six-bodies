import os
import sys
import json
import gzip
import time
import hashlib
import argparse
from fractions import Fraction as Fr
S = os.environ['LEAF_TREE']
W = S + '/b1b2sub/s0'
for p in (os.path.join(S, 'd3mult', 'esc'), os.path.join(S, 'd3lean', 'd3bulk', 'kq'), os.path.join(S, 'd3mult', 'n3k'), os.path.join(S, 'd3lean', 'ptm'), os.path.join(S, 'b1b2', 'pin'), os.path.join(S, 'b1b2'), W):
    if p not in sys.path:
        sys.path.insert(0, p)
import n3bulk_v5 as NB
from n3bulk_v3 import PZ, R
import ptm_kill_v1 as KL
from ptm_dsl_v1 import B as Builder
import s0_epilotA_v1 as EPA
sys.set_int_max_str_digits(0)

def k2(Bd, e):
    return Bd.cst(Bd.ONE << e, 0) if e >= 0 else Bd.cst(Bd.ONE >> -e, 0)

def kill_prog_A(chart, rcexp, cexp, ONE):
    Bd = Builder(ONE, 5)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    eps, m, Ap = (Bd.pv(0), Bd.pv(1), Bd.pv(2))
    pE, uE, h1, h3, K, rE, v2, v3 = [mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(8)]
    w, t, e12, e13, kap = [mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
    one = Bd.one()
    half = Bd.cst(ONE // 2, 0)
    e2 = mul(eps, eps)
    e4 = mul(e2, e2)
    m2_ = mul(m, m)
    m3_ = mul(m2_, m)
    m1 = mul(mul(e4, eps), m3_)
    h = mul(m1, Ap)
    om = sub(one, m1)
    M2 = mul(mul(om, add(one, h)), half)
    M3 = mul(mul(om, sub(one, h)), half)
    u2 = add(uE, mul(e2, v2))
    u3 = add(mul(Bd.cst(0, -ONE), uE), mul(e2, v3))
    a, b = (mul(u2, u2), mul(u3, u3))
    if chart == 'A_reg':
        rho = add(rE, mul(mul(e2, m3_), t))
        lead = mul(e4, m3_)
        sw2 = mul(w, w)
    else:
        rho = add(rE, mul(e2, t))
        lead = mul(e4, m2_)
        sw2 = mul(m2_, mul(w, w))
    h12 = add(h1, mul(e2, e12))
    h13 = add(h3, mul(e2, e13))
    Nm = mul(mul(a, b), add(lead, mul(w, add(mul(M2, a), mul(mul(M3, b), rho)))))
    h12c, h13c = (mul(mul(h12, h12), h12), mul(mul(h13, h13), h13))
    t1 = mul(mul(mul(M2, b), h12c), sub(mul(a, a), mul(e2, sw2)))
    t2 = mul(mul(mul(mul(M3, a), h13c), rho), sub(mul(b, b), mul(mul(e2, mul(rho, rho)), sw2)))
    L0 = mul(w, add(t1, t2))
    Z = Bd.cst(0, 0)
    outs = [Z, Z, L0, Nm]
    prog, pos = Bd.emit(outs)
    KO = [pos[o] for o in outs]
    sha = hashlib.sha256(json.dumps([list(t_) for t_ in prog]).encode()).hexdigest()[:16]
    return (prog, KO, sha)

def run_rec(path):
    t0 = time.time()
    rec = json.load(gzip.open(path, 'rt'))
    ly = NB.Systems(rec['layout']['d']).ly
    b = rec['box']
    box = EPA.EBoxA(Fr(b['ec'][0]), Fr(b['ec'][1]), Fr(b['er']), Fr(b['mc'][0]), Fr(b['mc'][1]), Fr(b['mr']), Fr(b['Ac']), Fr(b['rA']))
    pins = box.pins(ly)
    rt = rec['root_tube']
    rmods = PZ.tube_models(ly, dict(cenD=NB.pairs_of(ly, rt['cen']), rad=[int(r) for r in rt['rad']]))
    out = dict(kind='s0_ekillA', version=1, record=os.path.basename(path), box=b, classes=[])
    for cl in rec['classes']:
        prog, KO, sha = kill_prog_A(cl['chart'], rt['cexp'], cl['cexp'], ly.ONE)
        ok, (A1, M5, L0, Nm) = KL.kill_eval(ly, prog, KO, NB.pairs_of(ly, cl['cen']), [int(r) for r in cl['rad']], pins + rmods, [])
        lN, lL = (KL.lo_best(ly, Nm), KL.lo_best(ly, L0))
        hN, hL = (KL.hiv(ly, Nm), KL.hiv(ly, L0))
        t3 = bool(ok and KL.kill_test(ly, 0, A1, M5, L0, Nm, (3, 0, lL, lN)))
        t4 = bool(ok and lL > 0 and KL.kill_test(ly, 0, A1, M5, L0, Nm, (4, 0, lL, 0)))
        c0N = complex(KL.dig0(ly, Nm[0]), KL.dig0(ly, Nm[1]))
        c0L = complex(KL.dig0(ly, L0[0]), KL.dig0(ly, L0[1]))
        kc = c0N / c0L if abs(c0L) > 0 else None
        out['classes'].append(dict(chart=cl['chart'], c=cl['c'], prog_sha16=sha, eval_ok=bool(ok), T3=t3, T4=t4, kill='T3' if t3 else 'T4' if t4 else None, kap_centre=[kc.real, kc.imag] if kc is not None else None, kap_lo=lN / hL if hL > 0 else None, kap_hi=hN / lL if lL > 0 else None))
    out['summary'] = dict(n=len(out['classes']), killed=sum((1 for o in out['classes'] if o['kill'])), cpu_s=time.time() - t0)
    return out

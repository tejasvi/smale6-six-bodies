import os
import sys
import json
import gzip
import time
import argparse
from fractions import Fraction as Fr
S = os.environ['LEAF_TREE']
W = S + '/b1b2sub/s0'
for p in (os.path.join(S, 'd3mult', 'esc'), os.path.join(S, 'd3lean', 'd3bulk', 'kq'), os.path.join(S, 'd3mult', 'n3k'), os.path.join(S, 'd3lean', 'ptm'), os.path.join(S, 'b1b2', 'pin'), os.path.join(S, 'b1b2'), W):
    if p not in sys.path:
        sys.path.insert(0, p)
import hashlib
import n3bulk_v5 as NB
from n3bulk_v3 import PZ, R
import ptm_kill_v1 as KL
from ptm_dsl_v1 import B as Builder
import s0_epilot_v1 as EPI
sys.set_int_max_str_digits(0)

def k2(Bd, e):
    return Bd.cst(Bd.ONE << e, 0) if e >= 0 else Bd.cst(Bd.ONE >> -e, 0)

def kill_prog_B(rcexp, cexp, ONE):
    Bd = Builder(ONE, 5)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    eps, Ap = (Bd.pv(0), Bd.pv(2))
    pE, uE, h1, h3, K, rE, v2, v3 = [mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(8)]
    xi, t, e12, e13, kap = [mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
    one = Bd.one()
    half = Bd.cst(Bd.ONE // 2, 0)
    e2 = mul(eps, eps)
    e4 = mul(e2, e2)
    m1 = mul(e4, eps)
    h = mul(m1, Ap)
    om = sub(one, m1)
    m2 = mul(mul(om, add(one, h)), half)
    m3 = mul(mul(om, sub(one, h)), half)
    u2 = add(uE, mul(e2, v2))
    u3 = add(mul(Bd.cst(0, -Bd.ONE), uE), mul(e2, v3))
    a, b = (mul(u2, u2), mul(u3, u3))
    rho = add(rE, mul(e2, t))
    h12 = add(h1, mul(e2, e12))
    h13 = add(h3, mul(e2, e13))
    Nm = mul(mul(a, b), add(e4, mul(xi, add(mul(m2, a), mul(mul(m3, b), rho)))))
    xi2 = mul(xi, xi)
    h12c, h13c = (mul(mul(h12, h12), h12), mul(mul(h13, h13), h13))
    t1 = mul(mul(mul(m2, b), h12c), sub(mul(a, a), mul(e2, xi2)))
    t2 = mul(mul(mul(mul(m3, a), h13c), rho), sub(mul(b, b), mul(mul(e2, mul(rho, rho)), xi2)))
    L0 = mul(xi, add(t1, t2))
    Z = Bd.cst(0, 0)
    outs = [Z, Z, L0, Nm]
    prog, pos = Bd.emit(outs)
    KO = [pos[o] for o in outs]
    sha = hashlib.sha256(json.dumps([list(t_) for t_ in prog]).encode()).hexdigest()[:16]
    return (prog, KO, sha)

def run_rec(path):
    t0 = time.time()
    rec = json.load(gzip.open(path, 'rt'))
    SY = NB.Systems(rec['layout']['d'])
    ly = SY.ly
    ONE = ly.ONE
    b = rec['box']
    e0, e1 = (Fr(v) for v in b['eps'])
    box = EPI.EBox((e0 + e1) / 2, (e1 - e0) / 2, Fr(b['Dc'][0]), Fr(b['Dc'][1]), Fr(b['Dr']), Fr(b['Ac']), Fr(b['rA']))
    pins = box.pins(ly)
    rt = rec['root_tube']
    rmods = PZ.tube_models(ly, dict(cenD=NB.pairs_of(ly, rt['cen']), rad=[int(r) for r in rt['rad']]))
    out = dict(kind='s0_ekill', version=1, record=os.path.basename(path), box=b, classes=[], progs={})
    for cl in rec['classes']:
        prog, KO, sha = kill_prog_B(rt['cexp'], cl['cexp'], ONE)
        out['progs'][sha] = dict(KO=KO, n_nodes=len(prog))
        ok, (A1, M5, L0, Nm) = KL.kill_eval(ly, prog, KO, NB.pairs_of(ly, cl['cen']), [int(r) for r in cl['rad']], pins + rmods, [])
        lN, lL = (KL.lo_best(ly, Nm), KL.lo_best(ly, L0))
        hN, hL = (KL.hiv(ly, Nm), KL.hiv(ly, L0))
        t3 = bool(ok and KL.kill_test(ly, 0, A1, M5, L0, Nm, (3, 0, lL, lN)))
        t4 = bool(ok and lL > 0 and KL.kill_test(ly, 0, A1, M5, L0, Nm, (4, 0, lL, 0)))
        p3, okp = R.cm_mul(ly, Nm, KL.conj_r(L0))
        m3v = None
        if okp:
            i0 = abs(KL.dig0(ly, p3[1]))
            m3v = (i0 - max(KL.l1n(ly, p3[1]) - i0, 0) - p3[3]) / max(KL.hiv(ly, p3), 1)
        c0N = complex(KL.dig0(ly, Nm[0]), KL.dig0(ly, Nm[1]))
        c0L = complex(KL.dig0(ly, L0[0]), KL.dig0(ly, L0[1]))
        kc = c0N / c0L if abs(c0L) > 0 else None
        o = dict(c=cl['c'], prog_sha16=sha, eval_ok=bool(ok), T3=t3, T4=t4, T3_margin=m3v, kap_centre=[kc.real, kc.imag] if kc is not None else None, kap_lo=lN / hL if hL > 0 else None, kap_hi=hN / lL if lL > 0 else None)
        o['kill'] = 'T3' if t3 else 'T4' if t4 else None
        out['classes'].append(o)
    out['summary'] = dict(n=len(out['classes']), killed=sum((1 for o in out['classes'] if o['kill'])), unkilled=[o['c'] for o in out['classes'] if not o['kill']], cpu_s=time.time() - t0)
    return out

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
sys.path.append(os.path.join(S, 'n3fold'))
import n3bulk_v5 as NB
from n3bulk_v3 import PZ, R
import ptm_kill_v1 as KL
import ptm_liftk2r_v1 as K2
from ptm_dsl_v1 import B as Builder
import s0_epilot_v1 as EPI
import s0_epairkill_v1 as PK1
sys.set_int_max_str_digits(0)
UN = ['xi', 't', 'e12', 'e13', 'kap']

def k2(Bd, e):
    return Bd.cst(Bd.ONE << e, 0) if e >= 0 else Bd.cst(Bd.ONE >> -e, 0)

def scalar_kill_prog(g, se, c0q, rcexp, ONE):
    Bd = Builder(ONE, 5)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    others = [k for k in range(5) if k != g]
    z = [None] * 5
    tg = Bd.fv(0)
    if se > 0:
        tg = Bd.smul(1 << se, tg)
    elif se < 0:
        tg = mul(Bd.cst(ONE >> -se, 0), tg)
    z[g] = add(Bd.cst(c0q[0] * (ONE >> 20), c0q[1] * (ONE >> 20)), tg)
    for j, k in enumerate(others):
        z[k] = Bd.fv(1 + j)
    xi, tB, e12, e13, kap = z
    eps, Ap = (Bd.pv(0), Bd.pv(2))
    pE, uE, h1, h3, K, rE, v2, v3 = [mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(8)]
    one = Bd.one()
    half = Bd.cst(ONE // 2, 0)
    e2 = mul(eps, eps)
    e4 = mul(e2, e2)
    m1 = mul(e4, eps)
    h = mul(m1, Ap)
    om = sub(one, m1)
    m2 = mul(mul(om, add(one, h)), half)
    m3 = mul(mul(om, sub(one, h)), half)
    u2 = add(uE, mul(e2, v2))
    u3 = add(mul(Bd.cst(0, -ONE), uE), mul(e2, v3))
    a, b = (mul(u2, u2), mul(u3, u3))
    rho = add(rE, mul(e2, tB))
    h12 = add(h1, mul(e2, e12))
    h13 = add(h3, mul(e2, e13))
    Nm = mul(mul(a, b), add(e4, mul(xi, add(mul(m2, a), mul(mul(m3, b), rho)))))
    xi2 = mul(xi, xi)
    h12c, h13c = (mul(mul(h12, h12), h12), mul(mul(h13, h13), h13))
    t1 = mul(mul(mul(m2, b), h12c), sub(mul(a, a), mul(e2, xi2)))
    t2 = mul(mul(mul(mul(m3, a), h13c), rho), sub(mul(b, b), mul(mul(e2, mul(rho, rho)), xi2)))
    L0 = mul(xi, add(t1, t2))
    prog, pos = Bd.emit([L0, Nm])
    return (prog, pos[L0], pos[Nm])

def run_rec(path):
    t0 = time.time()
    rec = json.load(gzip.open(path, 'rt'))
    ly = NB.Systems(6).ly
    ONE = ly.ONE
    b = rec['box']
    e0, e1 = (Fr(v) for v in b['eps'])
    box = EPI.EBox((e0 + e1) / 2, (e1 - e0) / 2, Fr(b['Dc'][0]), Fr(b['Dc'][1]), Fr(b['Dr']), Fr(b['Ac']), Fr(b['rA']))
    pins = box.pins(ly)
    rt = rec['root_tube']
    rmods = PZ.tube_models(ly, dict(cenD=NB.pairs_of(ly, rt['cen']), rad=[int(r) for r in rt['rad']]))
    pr = rec['pair']
    out = dict(kind='s0_epairkill', version=2, record=os.path.basename(path), box=b)
    if not pr.get('ok'):
        out.update(kill=None, why='pair tube not ok')
        return out
    cenD = NB.pairs_of(ly, pr['cen'])
    rad = [int(r) for r in pr['rad']]
    okD, hD, rho = PK1.disc_rho(ly, cenD, rad)
    g = UN.index(pr['g'])
    prog, pL, pN = scalar_kill_prog(g, pr['se'], pr['c0q'], rt['cexp'], ONE)
    lp, ents = K2.kill_plain_k2r(prog, 5, 0, ONE)
    fins = [R.cm_adde(R.cm_mk(ly, *cenD[j])[0], rad[j]) for j in range(len(cenD))]
    okm = all((R.cm_mk(ly, *cenD[j])[1] for j in range(len(cenD))))
    res, okp = R.eval_prog(ly, lp, fins, pins + rmods, [])
    zero = R.cm_cst(ly, 0, 0)

    def coef(pos):
        e = ents[pos]
        c0 = R.node_at(res, e[0]) if e[0] is not None else zero
        c1 = R.node_at(res, e[1]) if len(e) > 1 and e[1] is not None else zero
        return (c0, c1)
    half = R.cm_cst(ly, ONE // 2, 0)
    r1h, ok1 = R.cm_mul(ly, half, fins[1])
    union = {}
    okall = bool(okD and okm and okp and ok1)
    for nm, pos in (('L0', pL), ('Nm', pN)):
        c0, c1 = coef(pos)
        p1, ok2 = R.cm_mul(ly, c1, r1h)
        okall = okall and ok2
        bar = R.cm_add(c0, p1)
        extra = -(-(KL.hiv(ly, c1) * rho) // ONE) + 1
        union[nm] = R.cm_adde(bar, extra)
        out['hi_c1_' + nm] = KL.hiv(ly, c1) / ONE
    Lu, Nu = (union['L0'], union['Nm'])
    lN, lL = (KL.lo_best(ly, Nu), KL.lo_best(ly, Lu))
    hN, hL = (KL.hiv(ly, Nu), KL.hiv(ly, Lu))
    t3 = bool(okall and KL.kill_test(ly, 0, zero, zero, Lu, Nu, (3, 0, lL, lN)))
    t4 = bool(okall and lL > 0 and KL.kill_test(ly, 0, zero, zero, Lu, Nu, (4, 0, lL, 0)))
    p3, okp3 = R.cm_mul(ly, Nu, KL.conj_r(Lu))
    m3v = None
    if okp3:
        i0 = abs(KL.dig0(ly, p3[1]))
        m3v = (i0 - max(KL.l1n(ly, p3[1]) - i0, 0) - p3[3]) / max(KL.hiv(ly, p3), 1)
    c0N = complex(KL.dig0(ly, Nu[0]), KL.dig0(ly, Nu[1]))
    c0L = complex(KL.dig0(ly, Lu[0]), KL.dig0(ly, Lu[1]))
    kc = c0N / c0L if abs(c0L) > 0 else None
    sha = hashlib.sha256(json.dumps([list(t_) for t_ in lp]).encode()).hexdigest()[:16]
    out.update(scalar_nodes=len(prog), lifted_nodes=len(lp), lifted_sha16=sha, eval_ok=okall, hiD=hD / ONE, rho=rho / ONE, T3q=t3, T4q=t4, T3_margin=m3v, kap_centre=[kc.real, kc.imag] if kc is not None else None, kap_lo=lN / hL if hL > 0 else None, kap_hi=hN / lL if lL > 0 else None, kill='T3q' if t3 else 'T4q' if t4 else None, cpu_s=time.time() - t0)
    return out

pass
import hashlib
import os
import random
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import ln_ptm_v2 as LN2
import fam_ne_v1 as FE
import ne_poly_v1 as CP

with open(FE.__file__, 'rb') as _f:
    FE_SHA16 = hashlib.sha256(_f.read()).hexdigest()[:16]
assert FE_SHA16 == '70e02d49655fcd87', 'frozen e-pin row code changed'
ORDER = {'NT': ['X', 'Yp', 'P12', 'P13', 'C23', 'Wi', 'U2', 'V3', 'S12', 'P', 'm3', 'iu', 'e'],
         'NS': ['X', 'Yp', 'P12', 'P13', 'C23', 'Wi', 'U2', 'V3', 's', 'P', 'm3', 'iu', 'e']}
_SLP = {}

def base_trace_e(P):
    e, s, v = LN2.pv(P, 0), LN2.pv(P, 1), LN2.pv(P, 2)
    three = LN2.cstT(P, 3 * LN2.ONE)
    inv3 = LN2.T(P, P.node1('rcp', three.i, 0))

    def div3(x):
        return x * inv3
    v2 = v * v
    v4 = v2 * v2
    S = (v * (402 - 165 * v2 + 19 * v4)).shr(8)
    C = ((1 - v2) * (256 - 55 * v2)).shr(8)
    Pv = -div3(4 * S)
    Qv = div3(4 * C)
    e2 = e * e
    e3 = e2 * e
    s2 = s * s
    s4 = s2 * s2
    s8 = s4 * s4
    S12 = s8 * s4
    G = (e3 * e2) * S12
    m1 = e * G
    dl = -(G * Pv)
    sh = (1 - m1).shr(1)
    hdl = dl.shr(1)
    m2 = sh + hdl
    m3 = sh - hdl
    tau = -(G * Qv)
    t = tau + 1
    G2 = G * G
    tau3 = 3 * (G * (Qv * Qv)) - 3 * Qv - G2 * (Qv * Qv * Qv)
    Tt = 1 + G * tau3
    sh2 = sh * sh
    dl2 = dl * dl
    Fn_re = (2 * (sh2 * sh) + (3 * (sh * dl2)).shr(1)) * (tau3 * (Tt + 1))
    Fn_im = 2 * (Tt * (Pv * (3 * sh2 + dl2.shr(2))))
    t2 = t * t
    kTn = Tt + (t2 + 1) * (t2 + 1) * (t2 + 1)
    iu = LN2.cstT(P, 0, LN2.ONE)
    Tp = Tt + iu
    Tm = Tt - iu
    Fn = Fn_re + Fn_im.mulI()
    return dict(g=e, e=e, s=s, v=v, S=S, C=C, Pv=Pv, Qv=Qv, e2=e2, e3=e3, S12=S12, G=G, m1=m1, m2=m2, m3=m3, t=t, T=Tt,
                tau3=tau3, Fn=Fn, kTn=kTn, Tp=Tp, Tm=Tm, iu=iu, dl=dl)

def prog_U_ne():
    P = LN2.Prog()
    Bq = base_trace_e(P)
    U2, V3 = LN2.fv(P, 0), LN2.fv(P, 1)
    Q, w = LN2.u_parts(Bq, U2)
    Brow = Bq['m3'] * Bq['Tp'] * V3 + Bq['Tp'] + U2 * w
    return P.nodes, [Q.i, Brow.i]

def _slp(ch):
    if ch not in _SLP:
        polys = CP.rows_poly(ch)
        names = list(CP.VARS)
        for p in polys:
            for c in p.t.values():
                assert c.denominator == 1, (ch, 'non-integer coefficient', c)
        ops, outs = CP.horner_slp(polys, 'order', ORDER['NT' if ch.startswith('NT') else 'NS'])
        rng = random.Random(20261222)
        for _ in range(4):
            env = {n: Fr(rng.randint(-60, 60), rng.randint(1, 40)) for n in names}
            a = CP.eval_slp(ops, outs, env)
            b = list(getattr(FE, 'rows_%s' % ch)(env))
            assert a == b, (ch, 'Horner program differs from the frozen rows')
        _SLP[ch] = (ops, outs)
    return _SLP[ch]

def prog_F_ne(ch):
    P = LN2.Prog()
    Bq = base_trace_e(P)
    U2, V3 = LN2.pv(P, 3), LN2.pv(P, 4)
    Z = [LN2.fv(P, j) for j in range(6)]
    V = dict(e=Bq['e'], S12=Bq['S12'], s=Bq['s'], m3=Bq['m3'], P=Bq['Pv'], U2=U2, V3=V3, X=Z[0], Yp=Z[1], P12=Z[2], P13=Z[3],
             C23=Z[4], Wi=Z[5], iu=Bq['iu'])
    ops, outs = _slp(ch)
    rows = CP.eval_slp(ops, outs, V, mk_const=lambda c: int(c))
    assert len(rows) == 6 and all(hasattr(r, 'i') for r in rows), ch
    return P.nodes, [r.i for r in rows]

def base_outs_ne(names):
    P = LN2.Prog()
    Bq = base_trace_e(P)
    return P.nodes, [Bq[k].i for k in names], P

def box_pins_ne(box):
    (ea, eb, ek), (sa, sb, sk), (vc, vh, vk) = [tuple(int(x) for x in p) for p in box[:3]]
    SC = LN2.SC
    assert ek + 1 <= SC and sk + 1 <= SC and vk <= SC
    cs = [(ea + eb) << (SC - ek - 1), (sa + sb) << (SC - sk - 1), vc << (SC - vk)]
    hs = [(eb - ea) << (SC - ek - 1), (sb - sa) << (SC - sk - 1), vh << (SC - vk)]
    return cs, hs

if __name__ == '__main__':
    LN2.set_sc(96)
    FU, OU = prog_U_ne()
    print('U_NE: FP %d nodes' % len(FU), flush=True)
    for ch in ('NTep', 'NSep'):
        F2, O2 = prog_F_ne(ch)
        print('%s: FP %d nodes (rows %d)' % (ch, len(F2), len(O2)), flush=True)

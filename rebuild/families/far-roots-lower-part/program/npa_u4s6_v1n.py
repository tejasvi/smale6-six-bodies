"""As npa_u4s6_v1; the radius is at least what the files above the box need, if a table of these needs is given."""
import os
import sys
from fractions import Fraction as Fr

SC = 2 ** 80
V = lambda i: ('var', i)
EWQ = ('mul', V(1), V(1))
ERWQ = ('cst', SC, 0)
ET6 = ('mul', ('mul', V(2), ('mul', V(2), V(2))), ('mul', V(2), ('mul', V(2), V(2))))
ETWQ = ('mul', ET6, ('mul', V(1), V(1)))
FQ = 'NPAL1.UT.rowF2 true false'


def cpw(e, k):
    r = ('cst', SC, 0)
    for _ in range(k):
        r = ('mul', e, r)
    return r


def eSWq(m):
    return ('mul', ('mul', ('mul', V(1), V(1)), ('mul', V(1), V(1))), cpw(V(0), 1 if m == 1 else 3))


def devs(pc, m):
    return [('sub', eSWq(m), ('mul', ('cst', pc[0], 0), EWQ)), ('sub', ERWQ, ('mul', ('cst', pc[1], 0), EWQ)),
            ('sub', ETWQ, ('mul', ('cst', pc[2], 0), EWQ))]


def ePcW2(pc, m, cs):
    d = devs(pc, m)
    r = ('cst', 0, 0)
    for (cr, ci, a, b, c) in reversed(cs):
        r = ('add', ('mul', ('cst', cr, ci), ('mul', cpw(EWQ, 3 - (a + b + c)), ('mul', cpw(d[0], a), ('mul', cpw(d[1], b), cpw(d[2], c))))), r)
    return r


def eCWq(D4, m):
    d = devs(D4['pc'], m)
    V_ = D4['V']
    return ('add', ('mul', ('cst', D4['cR'][0], D4['cI'][0]), EWQ),
            ('add', ('add', ('mul', ('cst', V_[0][0], V_[1][0]), d[0]), ('mul', ('cst', V_[0][1], V_[1][1]), d[1])), ('mul', ('cst', V_[0][2], V_[1][2]), d[2])))


def eCW3(D4, cs, m):
    return ('add', ('mul', cpw(EWQ, 2), eCWq(D4, m)), ePcW2(D4['pc'], m, cs))


ETP1 = ('add', ('mul', ET6, ET6), ('cst', SC, 0))
EMF4 = ('mul', cpw(EWQ, 3), ('mul', ('sub', ET6, ('cst', 0, SC)), ('sub', ET6, ('cst', 0, SC))))
EWF4 = ('mul', cpw(EWQ, 3), ETP1)


def eCWF4(D4, cs, m):
    return ('mul', ETP1, eCW3(D4, cs, m))


def ePhGM(eM, eW, eCW, a):
    df = ('sub', ('mul', eM, ('var', 3)), eCW)
    return ('sub', ('mul', ('cst', a, 0), ('mul', eW, eW)), ('mul', df, ('conj', df)))


def ePhU4S(m, D4, cs, aU):
    return ePhGM(EMF4, EWF4, eCWF4(D4, cs, m), aU)


def u4_s6(EM, recs, w0, w1, q0, q1, s0, s1, rmin, rep, rhi=None, need_fn=None):
    import numpy as np
    import npa_tm2_gen_v1 as G2
    import npa_tp_taylor_v1 as TT
    import kt43c_twin_v2 as TWm
    w0, w1, q0, q1, s0, s1 = [Fr(x) for x in (w0, w1, q0, q1, s0, s1)]
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, s0 ** 6]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, s1 ** 6]
    pc = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
    h = []
    for t in range(3):
        c = Fr(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    CFG, UTB, F2 = EM.CFG, EM.UTB, EM.F2
    r0 = next(r for r in recs if r['key'] == CFG['ukey'])
    W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC * F2.phv(CFG["phase"], (r0['D']['pc'][2] / SC) ** 6)
    for _ in range(100):
        f_, df_ = UTB.poly_val(False, sm, rm, Tm, W, *CFG['lab'])
        dW_ = -f_ / df_
        W += dW_
        if abs(dW_) < 1e-18 * max(1, abs(W)):
            break
    row = UTB.rowF2(*CFG['rowflags'])
    pcF, hF = np.array([x / SC for x in pc]), np.array([x / SC for x in h])
    KdU = G2.Kind({'rows': [row], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 3]}, 3, 1, {})
    z0, conv = KdU.newton(pcF, np.array([W]), 40)
    if not (conv and abs(complex(z0[0]) - W) < 1e-9):
        rep['u4try'] = ['centre Newton', str(complex(z0[0])), str(W)]
        return None
    D3U, _ = G2.make_record(KdU, pcF, hF, z0, 1e-6)
    _, Jz0, _ = KdU.jac(pcF, z0)
    rowT = TWm.tup(row)
    zt, mon, _ = TT.taylor([rowT], 3, 1, pcF, z0, 3, Jz0)
    cs = []
    for i, mo in enumerate(mon):
        mo = tuple(int(x) for x in mo)
        if sum(mo) in (2, 3):
            cc = complex(zt.T[i][0])
            cr, ci = int(round(cc.real * SC)), int(round(cc.imag * SC))
            if cr or ci:
                cs.append((cr, ci) + mo)
    dv = lambda t: ('sub', ('var', t), ('cst', pc[t], 0))
    qp = ('cst', 0, 0)
    for (cr, ci, x, y, z) in reversed(cs):
        qp = ('add', ('mul', ('cst', cr, ci), ('mul', cpw(dv(0), x), ('mul', cpw(dv(1), y), cpw(dv(2), z)))), qp)
    D4 = {'k': 3, 'n': 1, 'F': [TWm.sh3q(rowT, [qp])], 'pc': list(pc), 'h': list(h), 'cR': list(D3U['cR']), 'cI': list(D3U['cI']),
          'V': [list(x[:3]) for x in D3U['V']], 'Y': D3U['Y'], 'Y1': D3U['Y1'][:3]}
    sl = [[TWm.GA.slope3(D4['F'][0], 3, 4)]]
    QT = [[EM.to_tuple(q) for q in r['Q']] for r in recs]
    if need_fn is not None:
        nd = float(need_fn({'pc': list(pc), 'cR': D4['cR'][0], 'cI': D4['cI'][0], 'V': D4['V'], 'cs': list(cs)}))
        rep['need'] = round(nd, 6)
        if 1.1 * nd > rmin:
            rmin = 1.1 * nd
            rep['need_raised'] = round(rmin, 6)
    R = float(rhi if rhi is not None else os.environ.get('U4RHI', '.12'))
    tried = []
    while R >= rmin:
        Rr = int(R * SC)
        aU = (Rr * Rr) // SC
        Du = dict(D4, rR=[Rr], rI=[Rr])
        _, Mm = TWm.T2.parts(Du, sl)
        ell = [TWm.cdiv(x, SC) for x in TWm.rowq(Du, Mm, True, rows_canon=False)]
        okU = all(x < Rr for x in ell[:2])
        nf = None
        if okU:
            tr = {mm: ePhU4S(mm, D4, cs, aU) for mm in (1, 3)}
            nf = 0
            for r, q in zip(recs, QT):
                mm = 1 if EM.KW[r['key']] == 6 else 3
                if not EM.posT4(r['D'], EM.shK(tr[mm], q, 3))[0]:
                    nf = '%s:%s' % (r['key'], r['idx'])
                    break
        tried.append([round(R, 5), bool(okU), [round(x / Rr, 3) for x in ell], nf])
        if okU:
            if nf == 0:
                U4 = dict(D4, rR=[Rr], rI=[Rr], ell=ell)
                rep['U'] = {'kind': 'u4', 'W': [W.real, W.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h, 'ncs': len(cs), 'ell': [x / Rr for x in ell]}
                rep['u4try'] = tried[-6:]
                return U4, cs, aU, R
            break
        R *= .9
    rep['u4try'] = tried[-6:]
    return None


def ilist(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'


def ilist2(xss):
    return '[' + ', '.join(ilist(xs) for xs in xss) + ']'


def ilist3(xsss):
    return '[' + ', '.join(ilist2(xss) for xss in xsss) + ']'


HDR = "set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"


def ud_u4s(mod, U4, cs, aU):
    L = ['import NPRLF2.PieceF6XGU4V1', 'import NPTL1.CertO43EV1', 'import HKD.P43C.KTE', 'import NPTL1.CEEqV1', 'import HKD.P43.Row',
         'import O3P1.TM4.U4ProvV1', '', HDR,
         '/-! # %s.UD (npaRLF2 npa_u4s6_v1): the ORDER-4 router tube (deviation form, cubic centre) of the light PM F piece -/' % mod, '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
         'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join('⟨%d, %d, %d, %d, %d⟩' % m for m in cs), 'def cs : List NPAMMF1.CU4.Mono := csL', '',
         'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '',
         'def u4pcL : List Int := %s' % ilist(U4['pc']), 'def u4hL : List Int := %s' % ilist(U4['h']),
         'def u4VL : List (List Int) := %s' % ilist2(U4['V']), 'def u4YL : List (List Int) := %s' % ilist2(U4['Y']),
         'def u4Y1L : List (List (List Int)) := %s' % ilist3(U4['Y1']), '',
         'def D4 : HA1.GK.TM2.KDataT :=',
         '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shQ (NPAMMF1.CU4.qPoly (fun t => u4pcL.getD t 0) cs)) (%s),' % FQ,
         '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,',
         '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (ilist(U4['cR']), ilist(U4['cI'])),
         '    V := fun a t => (u4VL.getD a []).getD t 0,',
         '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (ilist(U4['rR']), ilist(U4['rI'])),
         '    Y := fun a c => (u4YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '',
         'def ellL : List Int := %s' % ilist(U4['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
         'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '',
         'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,',
         '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal2 cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal2 cs q) →',
         '    (%s).eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →' % FQ, '    (%s).eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=' % FQ,
         '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl (%s) (NPAMMF1.CU4.PcVal2 cs)' % FQ,
         '    (NPAMMF1.CU4.hsub2_U4 D4 cs (%s) rfl rfl rfl)' % FQ, '',
         'def aU : Int := %d' % aU, '', 'end %s' % mod, '']
    return '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')

import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import importlib.util
import os
import sys
import re
from fractions import Fraction as Fr

EMV5C2 = (_ROOT + '/cubic/kdag/py/emit/npa_kt4_emit_pm_v5c2.py')
_spec = importlib.util.spec_from_file_location('npa_kt4_emit_pm_v5c2', EMV5C2)
E = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(E)

SC = E.SC
ET3 = E.ET3
G = {}


def cpw(e, k):
    pass
    r = ('cst', SC, 0)
    for _ in range(k):
        r = ('mul', e, r)
    return r


def devK(pc, fb):
    pass
    K_ = E.eKqN(fb)
    return [('sub', E.eKSN(fb), ('mul', ('cst', pc[0], 0), K_)),
            ('sub', ('cst', SC, 0), ('mul', ('cst', pc[1], 0), K_)),
            ('sub', ('mul', K_, ET3), ('mul', ('cst', pc[2], 0), K_))]


def ePcKN(pc, fb, cs):
    pass
    K_, d = E.eKqN(fb), devK(pc, fb)
    e = ('cst', 0, 0)
    for (cr, ci, x, y, z) in reversed(cs):
        e = ('add', ('mul', ('cst', cr, ci), ('mul', cpw(K_, 3 - (x + y + z)), ('mul', cpw(d[0], x), ('mul', cpw(d[1], y), cpw(d[2], z))))), e)
    return e


TP1 = ('add', ('mul', ET3, ET3), ('cst', SC, 0))


def eMN4N(fb):
    pass
    tpi = ('add', ET3, E.eSi(True))
    return ('mul', cpw(E.eKqN(fb), 3), ('mul', tpi, tpi))


def eWN4N(fb):
    pass
    return ('mul', cpw(E.eKqN(fb), 3), TP1)


def eCWN4N(D4, cs, fb):
    pass
    return ('mul', TP1, ('add', ('mul', cpw(E.eKqN(fb), 2), E.eBCN(D4, fb)), ePcKN(D4['pc'], fb, cs)))


def u4_full(recs, w0, w1, q0, q1, t0, t1, rmin, rep):
    pass
    import numpy as np
    for _d in ((_ROOT + '/core/py'), (_ROOT + '/cubic/kdag/py/p43c')):
        if _d not in sys.path:
            sys.path.append(_d)
    import npa_tm2_gen_v1 as G2
    import npa_tp_taylor_v1 as TT
    TWm = E.twin()
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
    h = []
    for t in range(3):
        c = Fr(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    r0 = next(r for r in recs if r['key'] == 'PNb')
    W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC * E.phT((r0['D']['pc'][2] / SC) ** 3)
    for _ in range(100):
        f_, df_ = E.UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
        dW_ = -f_ / df_
        W += dW_
        if abs(dW_) < 1e-18 * max(1, abs(W)):
            break
    row = E.UTB.rowN2(True, False)
    pcF, hF = np.array([x / SC for x in pc]), np.array([x / SC for x in h])
    KdU = G2.Kind({'rows': [row], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 3]}, 3, 1, {})
    z0, conv = KdU.newton(pcF, np.array([W]), 40)
    assert conv and abs(complex(z0[0]) - W) < 1e-9, ('U4 centre Newton', complex(z0[0]), W)
    D3U, _ = G2.make_record(KdU, pcF, hF, z0, 1e-6)
    _, Jz0, _ = KdU.jac(pcF, z0)
    rowT = TWm.tup(row)
    zt, mon, _ = TT.taylor([rowT], 3, 1, pcF, z0, 3, Jz0)
    cs = []
    for i, m in enumerate(mon):
        m = tuple(int(x) for x in m)
        if sum(m) in (2, 3):
            cc = complex(zt.T[i][0])
            cr, ci = int(round(cc.real * SC)), int(round(cc.imag * SC))
            if cr or ci:
                cs.append((cr, ci) + m)
    dv = lambda t: ('sub', ('var', t), ('cst', pc[t], 0))
    qp = ('cst', 0, 0)
    for (cr, ci, x, y, z) in reversed(cs):
        qp = ('add', ('mul', ('cst', cr, ci), ('mul', cpw(dv(0), x), ('mul', cpw(dv(1), y), cpw(dv(2), z)))), qp)
    D4 = {'k': 3, 'n': 1, 'F': [TWm.sh3q(rowT, [qp])], 'pc': list(pc), 'h': list(h), 'cR': list(D3U['cR']), 'cI': list(D3U['cI']),
          'V': [list(x[:3]) for x in D3U['V']], 'Y': D3U['Y'], 'Y1': D3U['Y1'][:3]}
    sl = [[TWm.GA.slope3(D4['F'][0], 3, 4)]]
    BR = sum(abs(m[0]) / SC * hF[0] ** m[2] * hF[1] ** m[3] * hF[2] ** m[4] for m in cs)
    BI = sum(abs(m[1]) / SC * hF[0] ** m[2] * hF[1] ** m[3] * hF[2] ** m[4] for m in cs)
    QT = [[E.to_tuple(q) for q in r['Q']] for r in recs]
    R, tried = float(os.environ.get('U4RHI', '.12')), []
    while R >= rmin:
        Rr = int(R * SC)
        aU = (Rr * Rr) // SC
        Du = dict(D4, rR=[Rr], rI=[Rr])
        _, Mm = TWm.T2.parts(Du, sl)
        ell = [TWm.cdiv(x, SC) for x in TWm.rowq(Du, Mm, True, rows_canon=False)]
        okU = all(x < Rr for x in ell[:2])
        nf = None
        if okU:
            tr = {fb: E.ePhGMN(eMN4N(fb), eWN4N(fb), eCWN4N(Du, cs, fb), aU) for fb in (False, True)}
            nf = 0
            for r, q in zip(recs, QT):
                if not E.posT4(r['D4'], E.sh4(tr[r['key'] == 'PNf'], q))[0]:
                    nf = '%s:%s' % (r['key'], r['idx'])
                    break
        tried.append([round(R, 5), bool(okU), [round(x / Rr, 3) for x in ell], nf])
        if okU and nf == 0:
            U4 = dict(D4, rR=[Rr], rI=[Rr], ell=ell)
            rep['U'] = {'kind': 'u4near', 'W': [W.real, W.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h, 'BR': BR, 'BI': BI, 'ncs': len(cs),
                        'ell': [x / Rr for x in ell], 'tried': tried}
            G.update(U4=U4, cs=cs, aU=aU, R=R)
            print('U4 near tube: R %.4g aU %d ncs %d BR %.4g BI %.4g ell/R %s (tried %d radii)' % (
                R, aU, len(cs), BR, BI, [round(x / Rr, 3) for x in ell], len(tried)), flush=True)
            return U4, aU, R, pc, h, U4['cR'][0], U4['cI'][0], U4['V']
        R *= .9
    raise AssertionError(('no order-4 near U radius passes: BR %.4f BI %.4f' % (BR, BI), tried[-8:]))


def ud_text(mod, U4, cs, aU, invpna):
    ilist, ilist2, ilist3 = E.ilist, E.ilist2, E.ilist3
    FQ = 'NPAL1.FNR.FUQ'
    L = ['import NPAPM1.PieceNRU4V1', 'import NPTL1.CertO43EV1', 'import HKD.P43C.KTE', 'import NPTL1.CEEqV1', 'import HKD.P43.Row',
         'import O3P1.TM4.U4ProvV1', '', E.HDR,
         '/-! # %s.UD (npaPMProd1 emit_u4i_v1 over hpAL2r1e1 npa_kt4_emit_pm_v5c2 --cubic%s): the ORDER-4 near u-tube (deviation form, cubic centre) -/' % (
             mod, ' I2' if invpna else ''), '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
         'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join('⟨%d, %d, %d, %d, %d⟩' % tuple(m) for m in cs),
         'def cs : List NPAMMF1.CU4.Mono := csL', '', 'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '',
         'def u4pcL : List Int := %s' % ilist(U4['pc']), 'def u4hL : List Int := %s' % ilist(U4['h']),
         'def u4VL : List (List Int) := %s' % ilist2(U4['V']), 'def u4YL : List (List Int) := %s' % ilist2(U4['Y']),
         'def u4Y1L : List (List (List Int)) := %s' % ilist3(U4['Y1']), '',
         'def D4 : HA1.GK.TM2.KDataT :=',
         '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shQ (NPAMMF1.CU4.qPoly (fun t => u4pcL.getD t 0) cs)) %s,' % FQ,
         '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,',
         '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (ilist(U4['cR']), ilist(U4['cI'])),
         '    V := fun a t => (u4VL.getD a []).getD t 0,',
         '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (ilist(U4['rR']), ilist(U4['rI'])),
         '    Y := fun a c => (u4YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '',
         'def ellL : List Int := %s' % ilist(U4['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
         'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '',
         'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,',
         '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal2 cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal2 cs q) →',
         '    %s.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →' % FQ, '    %s.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=' % FQ,
         '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl %s (NPAMMF1.CU4.PcVal2 cs)' % FQ, '    (NPAMMF1.CU4.hsub2_U4 D4 cs %s rfl rfl rfl)' % FQ, '',
         'def aU : Int := %d' % aU, '',
         'theorem haU : (0 : Int) ≤ aU := by decide',
         'theorem hrRU : aU * SC ≤ D4.toKDataA.rR 0 * D4.toKDataA.rR 0 := by decide +kernel',
         'theorem hrIU : aU * SC ≤ D4.toKDataA.rI 0 * D4.toKDataA.rI 0 := by decide +kernel',
         'theorem hR0U : 0 ≤ D4.toKDataA.rR 0 := by decide +kernel',
         'theorem hI0U : 0 ≤ D4.toKDataA.rI 0 := by decide +kernel', '',
         'end %s' % mod, '', '#print axioms %s.hUq' % mod, '']
    return '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')


def rewrite(path, pairs, must=True):
    t = open(path).read()
    for a, b in pairs:
        n = t.count(a)
        if must and n == 0:
            raise AssertionError('REWRITE missing in %s: %r' % (path, a[:120]))
        t = t.replace(a, b)
    open(path, 'w').write(t)
    return t


def main():
    m = sys.argv[1]
    fl_ = [x for x in sys.argv[2:] if x.startswith('--')]
    av_ = [x for x in sys.argv[2:] if not x.startswith('--')]
    for f_ in fl_:
        if f_ == '--cubic':
            E.CUBIC = True
        elif f_.startswith('--twin-dir='):
            E.TWIN_DIR = f_.split('=', 1)[1]
        elif f_.startswith('--twin-ext='):
            E.TWIN_EXT = f_.split('=', 1)[1]
        else:
            raise SystemExit('unknown flag %s' % f_)
    if not E.CUBIC:
        raise SystemExit('emit_u4i_v1 needs --cubic (mixed records on HKD.PTM.RecSem)')
    if m == 'emitCRFI':
        E.CANON, E.RECT2, E.FULLU, E.INVPNA = True, True, True, True
    elif m == 'emitCRF':
        E.CANON, E.RECT2, E.FULLU = True, True, True
    else:
        raise SystemExit('mode %s: emitCRF or emitCRFI' % m)
    invpna = E.INVPNA
    E.u_full = u4_full
    E.eMFN = eMN4N
    E.eWFN = eWN4N
    E.eCWFN = lambda U, fb: eCWN4N(U, G['cs'], fb)
    outdir, mod = av_[7], av_[8]
    E.mode_emit(av_)
    base = os.path.join(outdir, *mod.split('.'))
    U4, cs, aU = G['U4'], G['cs'], G['aU']
    open(os.path.join(base, 'UD.lean'), 'w').write(ud_text(mod, U4, cs, aU, invpna))
    TREES = [('(NPAL1.FUV.eMF (NPAL1.FUV.keyFam kfTag))', '(NPAPM1.NU4.eMN4 (NPAL1.FUV.keyFam kfTag))'),
             ('(NPAL1.FUV.eWF (NPAL1.FUV.keyFam kfTag))', '(NPAPM1.NU4.eWN4 (NPAL1.FUV.keyFam kfTag))'),
             ('(NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam kfTag))', '(NPAPM1.NU4.eCWN4 D4.toKDataA cs (NPAL1.FUV.keyFam kfTag))')]
    nb = 0
    for fn in sorted(os.listdir(base)):
        if re.fullmatch(r'B\d+\.lean', fn):
            t = rewrite(os.path.join(base, fn), TREES)
            assert 'NPAL1.FUV.eCWF U' not in t and 'NPAL1.FUV.eMF ' not in t, fn
            nb += 1
    CT_OLD = 'HKD.PMFU.pieceNR5kT43I2T6CRFM' if invpna else 'HKD.PMFU.pieceNR5kT43T6CRFM'
    CT_NEW = 'NPAPM1.NU4.pieceNR5kU43I2T6CRFM' if invpna else 'NPAPM1.NU4.pieceNR5kU43T6CRFM'
    t = rewrite(os.path.join(base, 'Piece.lean'), [
        (CT_OLD + ' ', CT_NEW + ' '),
        ('HKD.PMFU.HinPMFUV ', 'NPAPM1.NU4.HinPMFU4 '),
        (' inBox U (tag i) (mem i)', ' inBox D4.toKDataA cs (tag i) (mem i)'),
        ('    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl\n', '    D4 cs rfl rfl hUq (by decide +kernel)\n'),
        ('mixed-form cubic-centre KT4 PM full-affine piece (`HKD.PiecePMFUV1`)', 'mixed-form cubic-centre KT4 PM piece with the ORDER-4 u-tube (`NPAPM1.PieceNRU4V1`)')])
    t = rewrite(os.path.join(base, 'Piece.lean'), [
        ('HKD.PMFU.HinPMFUV_of_C ', 'NPAPM1.NU4.HinPMFU4_of_C '),
        ('HKD.PMFU.HinPMFUV_of_S ', 'NPAPM1.NU4.HinPMFU4_of_S '),
        (' U aU haU rfl hrRU hrIU hR0U hI0U ', ' D4.toKDataA cs hcs aU haU rfl rfl hrRU hrIU hR0U hI0U ')], must=False)
    assert 'HinPMFUV' not in t and 'U_ok' not in t and CT_OLD not in t, 'full-affine names left in Piece.lean'
    assert t.count('NPAPM1.NU4.HinPMFU4_of_') >= 120, 'per-record U4 facts missing'
    print('EMITTED_U4 %s (%s): order-4 near U R %.4g aU %d ncs %d; UD rewritten, %d B modules and Piece rewritten (%s)' % (
        mod, 'I2' if invpna else 'normal', G['R'], aU, len(cs), nb, CT_NEW), flush=True)


if __name__ == '__main__':
    main()

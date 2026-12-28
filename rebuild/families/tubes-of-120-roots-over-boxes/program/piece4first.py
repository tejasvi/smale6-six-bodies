"""The first form of the texts with fourth order records (24 record files a piece): one tie constant for all monomials, all seven rectangles of every record,
the first test of a fixed order that passes. What does not differ is taken from piece4."""
import os
import sys
from fractions import Fraction as Fr
sys.setrecursionlimit(1000000)
import record4 as C4
import order4box as CT
import pack as E3
from piece4 import to_tuple, sh4, rect_of4, rect_ok4, d3_of, posT4, nzT4, ePh3TN, phT, boxes, sepC, maxabsR, minabsR, commQ, ce_lean, ce_lean_sh3, ilist, ilist2, ilist3, qlean
from length import size
SC = 2 ** 80
TM = CT.T2
GA = E3.GA
UTB = E3.UTB
KEYS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
KORDER = ['S', 'T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'TKp', 'TKm']
SG = [False, False, False, False, True, True, True]
ET3 = ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))
ESIT = ('cst', 0, SC)
D2 = 2 ** 20

def records(TR, key, roots, box):
    w0, w1, q0, q1, t0, t1 = box
    spec = TR['kinds'][key]
    BA, BB = boxes(w0, w1, q0, q1, t0, t1)
    box3 = BB if key == 'PNf' else BA
    kills = {kid: to_tuple(spec['kills'][kid]) for kid in MENU8 if kid in spec['kills']}
    ex, ey = (to_tuple(spec['ex']), to_tuple(spec['ey']))
    H = {}
    res = []
    if True:
        for idx, zeta in roots:
            r = {'key': key, 'idx': idx}
            try:
                rec = C4.build(spec, key, zeta, box3, H, want_kills=False)
                r['ok'] = bool(rec['ok_ellOK4'])
                r['ell_worst'] = rec['ell_worst']
                if r['ok']:
                    D4 = rec['D']
                    D = d3_of(D4)
                    Q = [to_tuple(q) for q in rec['Q']]
                    kc = None
                    for kid in KORDER:
                        if kid not in kills:
                            continue
                        pk, mg = posT4(D4, sh4(kills[kid], Q))
                        if pk:
                            kc, r['kill'], r['kill_margin'] = (MENU8.index(kid), kid, mg)
                            break
                    r['kc'] = kc
                    r['nzx'] = nzT4(D4, sh4(ex, Q))
                    r['nzy'] = nzT4(D4, sh4(ey, Q))
                    rr = rect_of4(D4, Q)
                    r['rect_ok'] = rect_ok4(D4, Q, rr)
                    r['rect'] = rr
                    r['D'] = D
                    r['D4'] = D4
                    r['Q'] = rec['Q']
                    r['ell'] = rec['ell']
            except Exception as ex_:
                r['ok'] = False
                r['error'] = repr(ex_)[:300]
            r['good'] = bool(r.get('ok') and r.get('kc') is not None and r.get('nzx') and r.get('nzy') and r.get('rect_ok'))
            res.append(r)
    return res

def pairM(RA, RB, a, b, ln, ld, kap):
    same = a == b
    p1 = any(((same or commQ(a, b, c)) and sepC(RA, RB, c, False) for c in range(7)))
    p2 = any(((same or commQ(a, b, c)) and sepC(RA, RB, c, SG[c]) for c in range(7)))
    if p1 and p2:
        return 'rect'
    t = E3.tieQ(a, b)
    if t is not None:
        c, c2, rev = t
        if 0 <= ln and 0 < ld:
            if rev and ln * maxabsR(RB, c2) < ld * minabsR(RA, c):
                return 'mag'
            if not rev and ln * maxabsR(RA, c) < ld * minabsR(RB, c2):
                return 'mag'
    if (a, b) in ((2, 3), (3, 2)) and maxabsR(RA, 2) + maxabsR(RB, 2) < kap:
        return 'add'
    return None
HDR = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'

def write_piece(TR, recs, box, outdir, mod, rmin, batch):
    w0, w1, q0, q1, t0, t1 = box
    bad = [(r['key'], r['idx']) for r in recs if not r['good']]
    if bad:
        raise SystemExit('NOT GOOD records: %s' % bad[:10])
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    K = len(recs)
    tags = [KEYS.index(r['key']) for r in recs]
    rep = {'mod': mod, 'box': [str(x) for x in (w0, w1, q0, q1, t0, t1)], 'K': K, 'counts': {k: sum((1 for r in recs if r['key'] == k)) for k in KEYS}, 'version': 'kt4pm1'}
    assert K >= 120, rep
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc = [(x + y) * SC // 2 for x, y in zip(lo, hi)]
    h = []
    for t in range(3):
        c = Fr(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-(-wdt.numerator * SC // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    r0 = next((r for r in recs if r['key'] == 'PNb'))
    W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC * phT((r0['D']['pc'][2] / SC) ** 3)
    for _ in range(80):
        f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
        dW = -f / df
        W += dW
        if size(dW) < 1e-18 * max(1, size(W)):
            break
    f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
    g = 1 / df
    cRU, cIU = (int(round(W.real * SC)), int(round(W.imag * SC)))
    dT = 1e-06
    fp, _ = UTB.poly_val(True, sm, rm, Tm + dT, W, 1, -1)
    fm, _ = UTB.poly_val(True, sm, rm, Tm - dT, W, 1, -1)
    vW = -((fp - fm) / (2 * dT)) / df
    vRU, vIU = (int(round(vW.real * SC)), int(round(vW.imag * SC)))
    spread = 0.0
    for r in recs:
        x = r['rect'][0]
        tcr = r['D']['pc'][2] / SC
        ph = phT(tcr ** 3)
        cen = W + vW * (tcr ** 3 - Tm)
        for zr in (x[0], x[1]):
            for zi in (x[2], x[3]):
                spread = max(spread, size(complex(zr, zi) / SC * ph - cen))
    R = max(spread * 1.5, rmin, 1e-12)
    U, aU = (None, None)
    for it in range(40):
        Rr = int(R * SC)
        aU = Rr * Rr // SC
        Dd = dict(k=3, n=1, F=[UTB.rowN2(True, False)], pc=pc, h=h, cR=[cRU], cI=[cIU], V=[[0, 0, vRU], [0, 0, vIU]], rR=[Rr], rI=[Rr], Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
        e = ePh3TN(cRU, cIU, vRU, vIU, pc[2], aU)
        if all((posT4(r['D4'], sh4(e, [to_tuple(q) for q in r['Q']]))[0] for r in recs)):
            okU, worstU, _ = GA.kcheckA(Dd)
            rep.setdefault('utry', []).append([R, bool(okU), worstU])
            if okU:
                U = Dd
                break
        R *= 1.25
    assert U is not None, ('no U radius passes the shifted phase disc tests + kcheckA', rep.get('utry'))
    rep['U'] = {'W': [W.real, W.imag], 'dWdT': [vW.real, vW.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h, 'spread': spread}
    LN, LD = (1, int(Fr(1) / w1 ** 6))
    assert all((E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0) * LD <= LN for e1, e2 in E3.EXQ))
    KAP = 2 * SC * w1.denominator ** 12 // w1.numerator ** 12
    assert Fr(KAP) * w1 ** 12 <= 2 * SC
    badp, how = ([], {})
    for i in range(K):
        for j in range(i + 1, K):
            m = pairM(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], LN, LD, KAP)
            if m is None:
                badp.append([i, j, recs[i]['key'], recs[j]['key']])
            else:
                how[m] = how.get(m, 0) + 1
    rep['pairs'] = how
    if badp:
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.split('.')[-1]), 'w'), indent=1)
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:5]))
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    L = ['import NPAL1.PieceNR5K4V1', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', '', HDR, '/-! # %s.UD (npaLean1 npa_kt4_emit_pm_v1): the T-affine U tube (slot phase) of the KT4 PM piece -/' % mod, '', 'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '', 'noncomputable def U : HA1.GK.KDataA where', '  k := 3', '  n := 1', '  F := fun _ => NPAL1.FNR.FUQ', '  pc := fun t => (%s : List Int).getD t 0' % ilist(pc), '  h := fun t => (%s : List Int).getD t 0' % ilist(h), '  cR := fun j => (%s : List Int).getD j 0' % ilist([cRU]), '  cI := fun j => (%s : List Int).getD j 0' % ilist([cIU]), '  V := fun a t => ((%s : List (List Int)).getD a []).getD t 0' % ilist2([[0, 0, vRU], [0, 0, vIU]]), '  rR := fun j => (%s : List Int).getD j 0' % ilist([U['rR'][0]]), '  rI := fun j => (%s : List Int).getD j 0' % ilist([U['rI'][0]]), '  Y := fun a c => ((%s : List (List Int)).getD a []).getD c 0' % ilist2(U['Y']), '', 'theorem U_ok : U.kcheckA = true := by decide +kernel', '', 'noncomputable def aU : Int := %d' % aU, '', 'end %s' % mod, '']
    open(os.path.join(base, 'UD.lean'), 'w').write('\n'.join(L))
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import %s.UD' % mod, '', HDR, '/-! # %s.B%d (npaLean1 npa_kt4_emit_pm_v1): KT4 records %d .. %d (PM label, native k = 3, certO43) -/' % (mod, b, b * batch, min(K, (b + 1) * batch) - 1), '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            r = recs[i]
            D = r['D']
            a_ = tags[i]
            kc = r['kc']
            rows = TR['kinds'][r['key']]['rows']
            kill = TR['kinds'][r['key']]['kills'][MENU8[kc]]
            rr = r['rect']
            L += ['namespace %s.R%03d' % (mod, i), '', 'open HA1.GK CHTail.GK %s' % mod, '', 'noncomputable section', '', 'abbrev kfR := NPAL1.FNR.kfQK2 ⟨%d, by decide⟩' % a_, '']
            for j, q in enumerate(r['Q']):
                L.append('def Q%d : CE := %s' % (j, ce_lean(to_tuple(q))))
            L += ['def QL : List CE := [Q0, Q1, Q2, Q3, Q4, Q5, Q6]', 'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)', '', 'def pcL : List Int := %s' % ilist(D['pc']), 'def hL : List Int := %s' % ilist(D['h']), 'def cRL : List Int := %s' % ilist(D['cR']), 'def cIL : List Int := %s' % ilist(D['cI']), 'def VL : List (List Int) := %s' % ilist2(D['V']), 'def rRL : List Int := %s' % ilist(D['rR']), 'def rIL : List Int := %s' % ilist(D['rI']), 'def YL : List (List Int) := %s' % ilist2(D['Y']), 'def Y1L : List (List (List Int)) := %s' % ilist3(D['Y1']), '', 'def FL : List CE := [%s]' % ',\n  '.join((ce_lean_sh3(to_tuple(t)) for t in rows)), '', 'def D : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0),', '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,', '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,', '    V := fun a t => (VL.getD a []).getD t 0,', '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,', '    Y := fun a c => (YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0 }', '', 'def ellL : List Int := %s' % ilist(r['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '', 'def rlL : List Int := %s' % ilist([x[0] for x in rr]), 'def rhL : List Int := %s' % ilist([x[1] for x in rr]), 'def ilL : List Int := %s' % ilist([x[2] for x in rr]), 'def ihL : List Int := %s' % ilist([x[3] for x in rr]), 'def R : NPTL1.PT2.RectZ :=', '  ⟨fun _ => true, fun c => rlL.getD c 0, fun c => rhL.getD c 0, fun c => ilL.getD c 0,', '   fun c => ihL.getD c 0⟩', '', 'def KILL : CE := %s' % ce_lean_sh3(to_tuple(kill)), '', 'theorem kfR_k : kfR.k = 3 := rfl', 'theorem kfR_n : kfR.kd.n = 7 := rfl', '', 'theorem cok : ∃ e : Nat → Int, NPTL1.CO43.certO43.ok D e = true := by', '  refine ⟨ell, ?_⟩', '  rw [NPTL1.CO43.certO43_ok]', '  exact HKD.P43.ellOK4_of_ellOK4PP D ell (by decide +kernel)', '', 'theorem ckR : kfR.k ≤ 3 := le_of_eq kfR_k', '', 'theorem cTs : HRA1.RA.shapeOK D.toKDataA 3 D.pc D.h = true := by', '  decide +kernel', '', 'theorem cTn : D.n = kfR.kd.n := by', '  rw [kfR_n]', '  rfl', '', 'theorem cTF : ∀ r < D.n, D.F r = csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.F r) :=', '  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.F r)) (by decide +kernel)', '', 'theorem cnz : NPTL1.CO43.certO43.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ex) = true ∧', '    NPTL1.CO43.certO43.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ey) = true :=', '  ⟨by decide +kernel, by decide +kernel⟩', '', 'theorem killEq : csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.kill %d) = KILL :=' % kc, '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '', 'theorem kpos : HKD.T43K.posT43 D KILL = true := by', '  decide +kernel', '', 'theorem cP : NPTL1.CO43.certO43.pos D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.kill %d)) = true := by' % kc, '  rw [NPTL1.CO43.certO43_pos, kfR_k, kfR_n, killEq]', '  exact kpos', '', 'theorem ok : NPAMMW1.PR4.RecOK4NG NPTL1.CO43.certO43 kfR 3 Qs D.pc D.h %d D :=' % kc, '  ⟨cok, ckR, cTs, cTn, cTF, cnz, cP⟩', '', 'theorem cPh : NPTL1.CO43.certO43.pos D (csubst (NPTL1.PT2.shF 3 7 3 Qs)', '    (NPAL1.FNR.ePh3T true (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true := by', '  decide +kernel', '', 'theorem rect : NPTL1.PT2.rectOK NPTL1.CO43.certO43 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true := by', '  decide +kernel', '', 'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (NPAL1.FNR4.LKQ %s %s %s %s %s %s ⟨%d, by decide⟩)' % (qlean(w0), qlean(w1), qlean(q0), qlean(q1), qlean(t0), qlean(t1), a_), '    (NPAL1.FNR4.HKQ %s %s %s %s %s ⟨%d, by decide⟩) = true := by' % (qlean(w1), qlean(q0), qlean(q1), qlean(t0), qlean(t1), a_), '  decide +kernel', '', 'end', '', 'end %s.R%03d' % (mod, i), '']
        txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
        open(os.path.join(base, 'B%d.lean' % b), 'w').write(txt)
    W6 = tuple((qlean(x) for x in (w0, w1, q0, q1, t0, t1)))
    W5 = tuple((qlean(x) for x in (w1, q0, q1, t0, t1)))
    L = ['\n'.join(('import %s.B%d' % (mod, b) for b in range(nb))), '', HDR, '/-! # %s.Piece (npaLean1 npa_kt4_emit_pm_v1): the PM NR piece on native k = 3 order-4 records over w [%s, %s], q [%s, %s],' % (mod, w0, w1, q0, q1) + ' t [%s, %s] -/' % (t0, t1), '', 'namespace %s' % mod, '', 'open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', '', 'noncomputable section', '', 'def TL : List KDataT := [%s]' % ', '.join(('R%03d.D' % i for i in range(K))), 'def QsL : List (Nat → CE) := [%s]' % ', '.join(('R%03d.Qs' % i for i in range(K))), 'def RL : List NPTL1.PT2.RectZ := [%s]' % ', '.join(('R%03d.R' % i for i in range(K))), 'def tagL : List (Fin 5) := [%s]' % ', '.join((str(t) for t in tags)), 'def kcL : List Nat := [%s]' % ', '.join((str(r['kc']) for r in recs)), 'def T : Fin %d → KDataT := fun i => TL.getD i.val R000.D' % K, 'def Qs : Fin %d → Nat → CE := fun i => QsL.getD i.val R000.Qs' % K, 'def R : Fin %d → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R' % K, 'def tag : Fin %d → Fin 5 := fun i => tagL.getD i.val 0' % K, 'def kc : Fin %d → Nat := fun i => kcL.getD i.val 0' % K, 'def cenT : Fin %d → Nat → Int := fun i => (T i).pc' % K, 'def widT : Fin %d → Nat → Int := fun i => (T i).h' % K, '', 'theorem okAll : ∀ i : Fin %d, NPAMMW1.PR4.RecOK4NG NPTL1.CO43.certO43 (kfQK2 (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) :=' % K, '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.ok' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '', 'theorem cPhAll : ∀ i : Fin %d, NPTL1.CO43.certO43.pos (T i) (csubst (NPTL1.PT2.shF 3 7 3 (Qs i))' % K, '    (ePh3T true (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true :=', '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.cPh' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '', 'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK NPTL1.CO43.certO43 (T i)' % K, '    (NPTL1.PT2.shF (kfQK2 (tag i)).k (kfQK2 (tag i)).kd.n 3 (Qs i)) (kfQK2 (tag i)).k (kfQK2 (tag i)).kd.n (R i) = true :=', '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.rect' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '', 'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i)' % K, '    (NPAL1.FNR4.LKQ %s %s %s %s %s %s (tag i))' % W6, '    (NPAL1.FNR4.HKQ %s %s %s %s %s (tag i)) = true :=' % W5, '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.qT' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '', 'def check (i j : Nat) : Bool :=', '  NPAMMW1.PR4.pairM (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))', '    (commQ (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (kfQK2 (tagL.getD j 0)).kd.n', '    (tieQ %d %d (tagL.getD i 0) (tagL.getD j 0)) (tieAQ %d (tagL.getD i 0) (tagL.getD j 0))' % (LN, LD, KAP), '', 'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '', '/-- **the KT4 PM piece** (native k = 3 order-4 records, SU form) -/', 'def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=', '  NPAL1.FNR4.pieceNR5kT43 %s %s %s %s %s %s (by decide +kernel)' % W6, '    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)', '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) %d %d (by decide)' % (LN, LD), '    (by decide +kernel) %d (by decide +kernel) %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % (KAP, K), '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '', 'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
    open(os.path.join(base, 'Piece.lean'), 'w').write(txt)

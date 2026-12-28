import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import json
import os
import sys
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.set_int_max_str_digits(0)
sys.path.insert(0, ROOT_ + '/program/double')
import npmp_ce_v1 as M
import npmp_pair_emit_v1 as P1
MH = ROOT_ + '/data/start'
GEN = MH + '/bulk/in/gen_NR_MM_K.json'
INV = MH + '/bulk/trees/INV23LX_PNa_v1.json'
ROWS12 = ROOT_ + '/data/start/rows12_MM_PNb.json'
KEYS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
CERT = 'NPTL1.CO43E.certO43E'
KF = 'NPAMH1.FQI2.kfQI2'
HDR = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.all false\n'
FAST = 'first\n    | exact KT4F.posT43_of_fast _ _ (by decide +kernel)\n    | decide +kernel'
FNZ = '(by first | exact MACX0.nz_of_fast _ _ (by decide +kernel) | decide +kernel)'
FRC = 'by\n  first\n    | exact MACX0.rectOKm_of_fast _ _ _ (by decide +kernel)\n    | decide +kernel'
ilist, ilist2, ilist3 = (P1.ilist, P1.ilist2, P1.ilist3)

def opt(name, default, cast):
    for a in sys.argv[1:]:
        if a.startswith('--%s=' % name):
            return cast(a.split('=', 1)[1])
    return default

def q(x):
    x = Fr(x)
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator

def tup(e):
    return P1.tup(e)

def ce(t):
    return M.to_lean(t)

def ce_sh(t):
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < 3:
            return '(CE.var %d)' % v
        if v < 10:
            return '(CE.add (CE.var %d) Q%d)' % (v, v - 3)
        return '(CE.cst 0 0)'
    if op == 'cst':
        return '(CE.cst (%d) (%d))' % (t[1], t[2])
    if op in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (op, ce_sh(t[1]), ce_sh(t[2]))
    return '(CE.%s %s)' % (op, ce_sh(t[1]))

def data_lines(D, n, ell):
    return ['def pcL : List Int := %s' % ilist(D['pc']), 'def hL : List Int := %s' % ilist(D['h']), 'def cRL : List Int := %s' % ilist(D['cR']), 'def cIL : List Int := %s' % ilist(D['cI']), 'def VL : List (List Int) := %s' % ilist2(D['V']), 'def rRL : List Int := %s' % ilist(D['rR']), 'def rIL : List Int := %s' % ilist(D['rI']), 'def YL : List (List Int) := %s' % ilist2(D['Y']), 'def Y1L : List (List (List Int)) := %s' % ilist3(D['Y1']), '', 'def D : HA1.GK.TM2.KDataT :=', '  { k := 3, n := %d, F := fun r => FL.getD r (CE.cst 0 0),' % n, '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,', '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,', '    V := fun a t => (VL.getD a []).getD t 0,', '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,', '    Y := fun a c => (YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0 }', '', 'def ellL : List Int := %s' % ilist(ell), 'def ell : Nat → Int := fun a => ellL.getD a 0', '']

def single_lines(mod, ns, r, spec, a, tagtxt, bx, hbx, on):
    D = P1.d3_of(r['D'])
    kc = r['kc']
    kill = spec['kills'][MENU8[kc]]
    rr = r['rect']
    L = ['namespace %s.%s' % (mod, ns), '', 'open HA1.GK CHTail.GK %s' % mod, '', 'noncomputable section', '', 'abbrev kfR := %s %s' % (KF, tagtxt), '']
    for j, t in enumerate(r['Q']):
        L.append('def Q%d : CE := %s' % (j, ce(tup(t))))
    L += ['def QL : List CE := [Q0, Q1, Q2, Q3, Q4, Q5, Q6]', 'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)', '', 'def FL : List CE := [%s]' % ',\n  '.join((ce_sh(tup(t)) for t in spec['rows'])), '']
    L += data_lines(D, 7, r['ell'])
    L += ['def rlL : List Int := %s' % ilist([x[0] for x in rr]), 'def rhL : List Int := %s' % ilist([x[1] for x in rr]), 'def ilL : List Int := %s' % ilist([x[2] for x in rr]), 'def ihL : List Int := %s' % ilist([x[3] for x in rr]), 'def onL : List Bool := [%s]' % ', '.join(('true' if c in on else 'false' for c in range(7))), 'def R : NPTL1.PT2.RectZ :=', '  ⟨fun c => onL.getD c false, fun c => rlL.getD c 0, fun c => rhL.getD c 0,', '   fun c => ilL.getD c 0, fun c => ihL.getD c 0⟩', '', 'def KILL : CE := %s' % ce_sh(tup(kill)), '', 'theorem kfR_k : kfR.k = 3 := rfl', 'theorem kfR_n : kfR.kd.n = 7 := rfl', '', 'theorem cok : ∃ e : Nat → Int, %s.ok D e = true := by' % CERT, '  first', '  | exact KT4F.cokS_of_fast D (by decide +kernel)', '  | refine ⟨ell, ?_⟩', '    rw [%s_ok]' % CERT, '    exact HKD.P43C.ellOK4E_of_ellOK4PPE D ell (by decide +kernel)', '', 'theorem ckR : kfR.k ≤ 3 := le_of_eq kfR_k', '', 'theorem cTs : HRA1.RA.shapeOK D.toKDataA 3 D.pc D.h = true := by', '  decide +kernel', '', 'theorem cTn : D.n = kfR.kd.n := by', '  rw [kfR_n]', '  rfl', '', 'theorem cTF : ∀ r < D.n, D.F r = csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.F r) :=', '  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.F r)) (by decide +kernel)', '', 'theorem cnz : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ex) = true ∧' % CERT, '    %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ey) = true :=' % CERT, '  ⟨%s, %s⟩' % (FNZ, FNZ), '', 'theorem cnzL : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.eL) = true :=' % CERT, '  ' + FNZ, '', 'theorem killEq : csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.kill %d) = KILL :=' % kc, '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '', 'theorem kpos : HKD.T43K.posT43 D KILL = true := by', '  ' + FAST, '', 'theorem cP : %s.pos D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.kill %d)) = true := by' % (CERT, kc), '  rw [%s_pos, kfR_k, kfR_n, killEq]' % CERT, '  exact kpos', '', 'theorem ok : NPTL1.PT2.RecOK4 %s kfR 3 Qs D.pc D.h %d D :=' % (CERT, kc), '  ⟨cok, ckR, cTs, cTn, cTF, cnz, cnzL, cP⟩', '', 'theorem cPh : %s.pos D (csubst (NPTL1.PT2.shF 3 7 3 Qs)' % CERT, '    (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K %s) (NPAMH1.UFN4.eCW4K D4.toKDataA cs %s) aU)) = true := by' % (tagtxt, tagtxt), '  rw [%s_pos]' % CERT, '  ' + FAST, '', 'theorem rect : HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true := by', '  decide +kernel', '', 'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (NPAMMW1.FNR4.LKQ %s.w0 %s.w1 %s.q0 %s.q1 %s.t0 %s.t1 %s)' % ((bx,) * 6 + (tagtxt,)), '    (NPAMMW1.FNR4.HKQ %s.w1 %s.q0 %s.q1 %s.t0 %s.t1 %s) = true := by' % ((bx,) * 5 + (tagtxt,)), '  decide +kernel', '', 'theorem ev : MACR1.SE.SubEv D4 cs %s 1 %s [R] :=' % (tagtxt, bx), '  MACR1.SE.subEv_single %s hU %s %s %s %d D Qs D.pc D.h qT ok cPh R rect' % (CERT, tagtxt, bx, hbx, kc), '', 'end', '', 'end %s.%s' % (mod, ns), '']
    return L

def bx_lines(mod, ns, box):
    return ['namespace %s.%s' % (mod, ns), '', 'def bx : NPAMMF1.CVT.Bx := ⟨%s⟩' % ', '.join((q(x) for x in box)), '', 'theorem hbx : NPAMM1.FNR.boxOK2 bx.w0 bx.w1 bx.q0 bx.q1 bx.t0 bx.t1 = true := by decide +kernel', '', 'end %s.%s' % (mod, ns), '']

def pair_lines(mod, ns, p, rows12, on):
    D = P1.d3_of(p['D'])
    n = D['n']
    assert n == 12
    Q = [tup(t) for t in p['Q']]
    FL = [M.csubst(P1.shF_ref(12), f) for f in rows12]
    dd = p['disc']
    cT, rhoS, d2, m2, mode = (tup(dd['cT']), dd['rhoS'], dd['d2'], dd['m2'], dd['mode'])
    mP, mM = (p['members']['P'], p['members']['M'])
    cR13, cI13 = (list(D['cR']) + [0], list(D['cI']) + [0])
    V13 = [list(D['V'][j]) for j in range(n)] + [[0, 0, 0]] + [list(D['V'][n + j]) for j in range(n)] + [[0, 0, 0]]
    rR13, rI13 = (list(D['rR']) + [rhoS], list(D['rI']) + [rhoS])
    L = ['namespace %s.%s' % (mod, ns), '', 'open HA1.GK CHTail.GK NPTL1.PT2 MACR1.LiftB MACR1.MemG %s' % mod, '', 'noncomputable section', '']
    for j in range(n):
        L.append('def Q%d : CE := %s' % (j, ce(Q[j])))
    L += ['def QL : List CE := [%s]' % ', '.join(('Q%d' % j for j in range(n))), 'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)', '', 'def FL : List CE := [%s]' % ',\n  '.join((P1.lean_q(f) for f in FL)), '']
    L += data_lines(D, 12, p['ell'])
    L += ['def cR13L : List Int := %s' % ilist(cR13), 'def cI13L : List Int := %s' % ilist(cI13), 'def V13L : List (List Int) := %s' % ilist2(V13), 'def rR13L : List Int := %s' % ilist(rR13), 'def rI13L : List Int := %s' % ilist(rI13), 'def D13 : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 13, F := fun _ => CE.cst 0 0,', '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,', '    cR := fun j => cR13L.getD j 0, cI := fun j => cI13L.getD j 0,', '    V := fun a t => (V13L.getD a []).getD t 0,', '    rR := fun j => rR13L.getD j 0, rI := fun j => rI13L.getD j 0,', '    Y := fun _ _ => 0, Y1 := fun _ _ _ => 0 }', '', 'def cT : CE := %s' % ce(cT), 'def rhoS : Int := %d' % rhoS, 'def d2 : Int := %d' % d2, 'def m2 : Int := %d' % m2, 'def aC : Int := %d' % dd['a'], 'def bC : Int := %d' % dd['b'], 'def kcP : Nat := %d' % mP['kc'], 'def kcM : Nat := %d' % mM['kc']]
    L.append('def onL : List Bool := [%s]' % ', '.join(('true' if c in on else 'false' for c in range(7))))
    for nm, mm in (('RP', mP), ('RM', mM)):
        rr = mm['rect']
        for s, k in (('rl', 0), ('rh', 1), ('il', 2), ('ih', 3)):
            L.append('def %s%s : List Int := %s' % (nm, s, ilist([x[k] for x in rr])))
        L += ['def %s : RectZ :=' % nm, '  ⟨fun c => onL.getD c false, fun c => %srl.getD c 0, fun c => %srh.getD c 0,' % (nm, nm), '   fun c => %sil.getD c 0, fun c => %sih.getD c 0⟩' % (nm, nm)]
    pos = ['  rw [%s_pos]' % CERT, '  ' + FAST]
    L += ['', 'theorem cok : ∃ e : Nat → Int, %s.ok D e = true := by' % CERT, '  refine ⟨ell, ?_⟩', '  rw [%s_ok]' % CERT, '  exact HKD.P43C.ellOK4E_of_ellOK4PPE D ell (by decide +kernel)', '', 'theorem cTs : HRA1.RA.shapeOK D.toKDataA 3 D.pc D.h = true := by decide +kernel', 'theorem cTs13 : HRA1.RA.shapeOK D13.toKDataA 3 D.pc D.h = true := by decide +kernel', '', 'theorem cTF : ∀ r < D.n, D.F r = csubst (shF 3 12 3 Qs) (FLiftB r) :=', '  NPTL1.CEQ.rows_eq_of_all 12 (fun r => D.F r) (fun r => csubst (shF 3 12 3 Qs) (FLiftB r)) (by decide +kernel)', '', 'theorem cTvb : cT.vb 3 = true := by decide +kernel', 'theorem cDB : %s.pos D (csubst (shF 3 12 3 Qs) (eDB cT d2)) = true := by' % CERT] + pos + ['']
    if mode == 'lin':
        L += ['theorem cSep : %s.pos D (csubst (shF 3 12 3 Qs) (eSep cT m2)) = true := by' % CERT] + pos
    elif mode == 'linf':
        L += ['theorem cSep : %s.pos D (csubst (shF 3 12 3 Qs) (eSepL aC bC cT m2)) = true := by' % CERT] + pos
    L += ['theorem cD : (%s.pos D (csubst (shF 3 12 3 Qs) (eSep cT m2)) = true ∧ 0 ≤ rhoS ∧' % CERT, '      d2 * L8B.F1.Iv.SC ^ 2 ≤ rhoS ^ 2 * m2) ∨ ((0 ≤ rhoS ∧ d2 * L8B.F1.Iv.SC ^ 3 ≤ rhoS ^ 4) ∨', '      (%s.pos D (csubst (shF 3 12 3 Qs) (eSepL aC bC cT m2)) = true ∧ 0 ≤ m2 ∧' % CERT, '        0 < aC ^ 2 + bC ^ 2 ∧ 0 ≤ rhoS ∧ d2 * L8B.F1.Iv.SC * (aC ^ 2 + bC ^ 2) ≤ rhoS ^ 2 * m2 ^ 2)) :=']
    if mode == 'lin':
        L += ['  Or.inl ⟨cSep, by decide +kernel, by decide +kernel⟩']
    elif mode == 'linf':
        L += ['  Or.inr (Or.inr ⟨cSep, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)']
    else:
        L += ['  Or.inr (Or.inl ⟨by decide +kernel, by decide +kernel⟩)']
    L += ['theorem cSub : subTubeB D.toKDataA D13.toKDataA 12 = true := by decide +kernel', 'theorem cEta : etaOK D13.toKDataA 12 rhoS = true := by decide +kernel', '', 'theorem cKP : %s.pos D13 (csubst (shM 3 Qs cT) (csubst sigM (NPAMM1.FNR.KPNbK kcP))) = true := by' % CERT] + pos + ['theorem cKM : %s.pos D13 (csubst (shM 3 Qs (.neg cT)) (csubst sigM (NPAMM1.FNR.KPNbK kcM))) = true := by' % CERT] + pos + ['', 'theorem cnzP : %s.nz D13 (csubst (shM 3 Qs cT) (csubst sigM (.var 5))) = true ∧' % CERT, '    %s.nz D13 (csubst (shM 3 Qs cT) (csubst sigM (.var 6))) = true :=' % CERT, '  ⟨%s, %s⟩' % (FNZ, FNZ), 'theorem cnzM : %s.nz D13 (csubst (shM 3 Qs (.neg cT)) (csubst sigM (.var 5))) = true ∧' % CERT, '    %s.nz D13 (csubst (shM 3 Qs (.neg cT)) (csubst sigM (.var 6))) = true :=' % CERT, '  ⟨%s, %s⟩' % (FNZ, FNZ), 'theorem cRP : rectOKm %s D13 (shM 3 Qs cT) RP = true := %s' % (CERT, FRC), 'theorem cRM : rectOKm %s D13 (shM 3 Qs (.neg cT)) RM = true := %s' % (CERT, FRC), 'theorem cSelf : selfSepB RP RM = true := by decide +kernel', '', 'theorem rec : MACR1.PRB.RecPairB %s 3 Qs D.pc D.h D D13 D13 cT rhoS d2 m2 aC bC kcP kcM RP RM :=' % CERT, '  ⟨cok, le_refl 3, cTs, rfl, cTF, cTvb, cDB, cD, cTs13, cTs13, rfl, rfl, cSub, cSub, cEta, cEta, cKP, cKM, cnzP, cnzM,', '   cRP, cRM, cSelf⟩', '', 'theorem cPh : %s.pos D (csubst (NPTL1.PT2.shF 3 12 3 Qs)' % CERT, '    (NPAMMF1.UFV.ePhG NPAMH1.UFN4.eW4A (NPAMH1.UFN4.eCW4A D4.toKDataA cs) aU)) = true := by'] + pos + ['', 'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (NPAMMW1.FNR4.LKQ bx.w0 bx.w1 bx.q0 bx.q1 bx.t0 bx.t1 1)', '    (NPAMMW1.FNR4.HKQ bx.w1 bx.q0 bx.q1 bx.t0 bx.t1 1) = true := by decide +kernel', '', 'theorem ev : MACR1.SE.SubEv D4 cs 1 2 bx [RP, RM] :=', '  MACR1.SE.subEv_pair %s hU bx hbx D D13 D13 Qs D.pc D.h cT rhoS d2 m2 aC bC kcP kcM RP RM qT rec cPh' % CERT, '', 'end', '', 'end %s.%s' % (mod, ns), '']
    return L

def ud_lines(mod, d):
    u, D = (d['u4'], d['u4']['D'])
    return ['import MACR1.PieceNCovV1', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', 'import NPTL1.CertO43EV1', 'import O3P1.TM4.U4ProvV1', 'import KT4F.CokV1', 'import MACX0.FastV1', '', HDR, '/-! # %s.UD (maCross2, mx_text_v3): order-4 u-tube of the crossed cell %s, radius %.4g -/' % (mod, d['cell'], u['R']), '', 'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '', 'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join(('⟨%d, %d, %d, %d, %d⟩' % tuple(m) for m in u['cs'])), 'def cs : List NPAMMF1.CU4.Mono := csL', '', 'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '', 'def u4pcL : List Int := %s' % ilist(D['pc']), 'def u4hL : List Int := %s' % ilist(D['h']), 'def u4VL : List (List Int) := %s' % ilist2(D['V']), 'def u4YL : List (List Int) := %s' % ilist2(D['Y']), 'def u4Y1L : List (List (List Int)) := %s' % ilist3(D['Y1']), '', 'def D4 : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shU cs) NPAMM1.FNR.FUQ,', '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,', '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (ilist(D['cR']), ilist(D['cI'])), '    V := fun a t => (u4VL.getD a []).getD t 0,', '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (ilist(D['rR']), ilist(D['rI'])), '    Y := fun a c => (u4YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '', 'def ellL : List Int := %s' % ilist(u['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '', 'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '', 'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,', '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal D4.pc cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal D4.pc cs q) →', '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →', '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=', '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl NPAMM1.FNR.FUQ (NPAMMF1.CU4.PcVal D4.pc cs)', '    (NPAMMF1.CU4.hsub_U4 D4 cs NPAMM1.FNR.FUQ rfl rfl rfl)', '', 'def aU : Int := %d' % u['aU'], '', 'theorem hU : MACR1.SE.UOK D4 cs aU :=', '  ⟨hcs, rfl, rfl, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩', '', 'def cell : NPAMMF1.CVT.Bx := ⟨%s⟩' % ', '.join((q(x) for x in d['box'])), '', 'theorem hcell : NPAMM1.FNR.boxOK2 cell.w0 cell.w1 cell.q0 cell.q1 cell.t0 cell.t1 = true := by decide +kernel', '', 'end %s' % mod, '']

def tree(t):
    if t[0] == 'leaf':
        return '(.leaf %d)' % t[1]
    return '(.node %d %s %s %s)' % (t[1], q(t[2]), tree(t[3]), tree(t[4]))

def main():
    pos = [a for a in sys.argv[1:] if not a.startswith('--')]
    d, src, mod = (json.load(open(pos[0])), pos[1], pos[2])
    BW, BS, BP = (opt('bw', 10, int), opt('bs', 4, int), opt('bp', 3, int))
    TR, IT = (json.load(open(GEN)), json.load(open(INV)))
    rows12 = [tup(r) for r in json.load(open(ROWS12))['rows12']]
    spec = {k: IT['kinds'][k] if k == 'PNa' else TR['kinds'][k] for k in KEYS}
    base = os.path.join(src, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    mods = []

    def wr(name, lines):
        with open(os.path.join(base, name + '.lean'), 'w') as f:
            f.write('\n'.join(lines).replace('\ndef ', '\nnoncomputable def '))
        mods.append('%s.%s' % (mod, name))
    wr('UD', ud_lines(mod, d))
    W = d['whole']
    tags = [KEYS.index(r['key']) for r in W]
    nW, nP = (len(W), len(d['pairs']))
    for b in range(0, nW, BW):
        L = ['import %s.UD' % mod, '', HDR, '/-! # %s.B%d (maCross2, mx_text_v3): records %d .. %d on the whole cell %s -/' % (mod, b // BW, b, min(nW, b + BW) - 1, d['cell']), '']
        for i in range(b, min(nW, b + BW)):
            L += single_lines(mod, 'R%03d' % i, W[i], spec[W[i]['key']], tags[i], '⟨%d, by decide⟩' % tags[i], 'cell', 'hcell', d['masks'][str(tags[i])])
        wr('B%d' % (b // BW), L)
    lv = [(p, r) for p in range(nP) for r in range(len(d['leaves'][str(p)]))]
    S = [x for x in lv if d['leaves'][str(x[0])][x[1]]['kind'] == 'S']
    Pp = [x for x in lv if d['leaves'][str(x[0])][x[1]]['kind'] == 'P']
    for b in range(0, len(S), BS):
        L = ['import %s.UD' % mod, '', HDR, '/-! # %s.S%d (maCross2, mx_text_v3): cover leaves with two single PNb records, cell %s -/' % (mod, b // BS, d['cell']), '']
        for p, r in S[b:b + BS]:
            lf, ns = (d['leaves'][str(p)][r], 'L%d_%02d' % (p, r))
            L += bx_lines(mod, ns, lf['box'])
            for s, rec in zip('AB', lf['S']):
                L += single_lines(mod, ns + s, rec, spec['PNb'], 1, '(1 : Fin 5)', ns + '.bx', ns + '.hbx', d['masksub'])
            L += ['namespace %s.%s' % (mod, ns), '', 'theorem ev : MACR1.SE.SubEv D4 cs (1 : Fin 5) 2 bx [%s.%sA.R, %s.%sB.R] :=' % (mod, ns, mod, ns), '  MACR1.PNC.subEv_twoSame %s.%sA.ev %s.%sB.ev (by decide +kernel)' % (mod, ns, mod, ns), '', 'end %s.%s' % (mod, ns), '']
        wr('S%d' % (b // BS), L)
    for b in range(0, len(Pp), BP):
        L = ['import %s.UD' % mod, '', HDR, '/-! # %s.P%d (maCross2, mx_text_v3): cover leaves with one weight-2 pair record, cell %s -/' % (mod, b // BP, d['cell']), '']
        for p, r in Pp[b:b + BP]:
            lf, ns = (d['leaves'][str(p)][r], 'L%d_%02d' % (p, r))
            L += bx_lines(mod, ns, lf['box']) + pair_lines(mod, ns, lf, rows12, d['masksub'])
        wr('P%d' % (b // BP), L)
    K = nW + nP
    tie = d['tie']
    box6 = ' '.join((q(x) for x in d['box']))
    onS = 'def onH : List Bool := [%s]' % ', '.join(('true' if c in d['masksub'] else 'false' for c in range(7)))
    L = ['import %s' % m for m in mods if m.split('.')[-1][0] in 'SP'] + ['import MACX0.CoverV1', '', HDR, '/-! # %s.K (maCross2, mx_text_v3): the two pair classes of the crossed cell %s, each joined to one record of weight 2 on the whole cell -/' % (mod, d['cell']), '', 'namespace %s' % mod, '', 'open HA1.GK', '', 'noncomputable section', '', onS, '']
    for p in range(nP):
        ents, evs = ([], 'MACR1.PNC.ev_nil')
        for r, lf in enumerate(d['leaves'][str(p)]):
            ns = 'L%d_%02d' % (p, r)
            ents.append('(%s.bx, [%s])' % (ns, '%sA.R, %sB.R' % (ns, ns) if lf['kind'] == 'S' else '%s.RP, %s.RM' % (ns, ns)))
        for r in reversed(range(len(d['leaves'][str(p)]))):
            evs = '(MACR1.PNC.ev_cons L%d_%02d.ev %s)' % (p, r, evs)
        hn = ['H%d_%d' % (p, k) for k in range(len(d['hulls'][str(p)]))]
        for nm, h in zip(hn, d['hulls'][str(p)]):
            L += ['def %s : NPTL1.PT2.RectZ :=' % nm, '  ⟨fun c => onH.getD c false, fun c => (%s : List Int).getD c 0, fun c => (%s : List Int).getD c 0,' % (ilist([x[0] for x in h]), ilist([x[1] for x in h])), '   fun c => (%s : List Int).getD c 0, fun c => (%s : List Int).getD c 0⟩' % (ilist([x[2] for x in h]), ilist([x[3] for x in h])), '']
        L += ['def EC%d : List MACR1.PNC.Ent := [%s]' % (p, ',\n  '.join(ents)), '', 'theorem evC%d : ∀ e ∈ EC%d, MACR1.SE.SubEv D4 cs (1 : Fin 5) 2 e.1 e.2 :=' % (p, p), '  ' + evs, '', 'def TC%d : NPAMMF1.CVT.SplitT := %s' % (p, tree(d['trees'][str(p)])), '', 'theorem K%d : MACR1.SE.SubEv D4 cs (1 : Fin 5) 2 cell [%s] :=' % (p, ', '.join(hn)), '  MACX0.subEv_tree EC%d cell [%s] TC%d evC%d (by decide +kernel) (by decide +kernel)' % (p, ', '.join(hn), p, p), '']
    L += ['end', '', 'end %s' % mod, '']
    wr('K', L)
    L = ['import %s' % m for m in mods if m.split('.')[-1][0] in 'BK']
    L += ['', HDR, '/-! # %s.Piece (maCross2, mx_text_v3): the crossed cell %s (slot %s) of NP-A MM: w [%s, %s], q [%s, %s], t [%s, %s];' % ((mod, d['cell'], d['slot']) + tuple(d['box'])), '%d classes on the whole cell and %d pair classes (weight 2) joined from %s sub-boxes -/' % (nW, nP, ' + '.join((str(len(d['leaves'][str(p)])) for p in range(nP)))), '', 'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR', '', 'noncomputable section', '']
    L += ['def EL : List (List MACR1.PNC.Ent) := [%s]' % ', '.join(['[(cell, [R%03d.R])]' % i for i in range(nW)] + ['[(cell, [%s])]' % ', '.join(('H%d_%d' % (p, k) for k in range(len(d['hulls'][str(p)])))) for p in range(nP)]), 'def tagL : List (Fin 5) := [%s]' % ', '.join([str(t) for t in tags] + ['1'] * nP), 'def cL : List Nat := [%s]' % ', '.join(['1'] * nW + ['2'] * nP), 'def TL : List NPAMMF1.CVT.SplitT := [%s]' % ', '.join(['.leaf 0'] * K), 'def E : Fin %d → List MACR1.PNC.Ent := fun i => EL.getD i.val []' % K, 'def tag : Fin %d → Fin 5 := fun i => tagL.getD i.val 0' % K, 'def c : Fin %d → Nat := fun i => cL.getD i.val 0' % K, 'def T : Fin %d → NPAMMF1.CVT.SplitT := fun i => TL.getD i.val (.leaf 0)' % K, '', 'theorem hE : ∀ i, ∀ e ∈ E i, MACR1.SE.SubEv D4 cs (tag i) (c i) e.1 e.2 := fun i => match i with']
    L += ['  | ⟨%d, _⟩ => MACR1.PNC.ev_cons R%03d.ev MACR1.PNC.ev_nil' % (i, i) for i in range(nW)]
    L += ['  | ⟨%d, _⟩ => MACR1.PNC.ev_cons K%d MACR1.PNC.ev_nil' % (nW + p, p) for p in range(nP)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '', 'theorem hcovT : ∀ i : Fin %d, NPAMMF1.CVT.covers (fun r => decide (r < (E i).length)) (MACR1.PNC.boxOf (E i)) (T i) cell = true := by' % K, '  decide +kernel', '', 'theorem hcov : ∀ (i : Fin %d) (P : Nat → ℝ), NPAMMF1.CVT.inBx cell P → ∃ e ∈ E i, NPAMMF1.CVT.inBx e.1 P :=' % K, '  MACR1.PNC.hcov_trees E cell T hcovT', '', 'def LNL : List Int := %s' % ilist(tie['L']), 'def LDL : List Int := %s' % ilist(tie['D']), 'def LN2L : List Int := %s' % ilist(tie['L2']), 'def LD2L : List Int := %s' % ilist(tie['D2']), 'def Lf : Nat → Int := fun k => LNL.getD k 0', 'def Df : Nat → Int := fun k => LDL.getD k 0', 'def L2f : Nat → Int := fun k => LN2L.getD k 0', 'def D2f : Nat → Int := fun k => LD2L.getD k 0', '', 'def check (i j : Nat) : Bool :=', '  MACR1.PNC.entsOK (MACR1.PNC.tst Lf Df L2f D2f %d (tagL.getD i 0) (tagL.getD j 0)) (EL.getD i []) (EL.getD j [])' % tie['kap'], '', 'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '', '/-- **the crossed cell %s as an MM N-slot piece** -/' % d['cell'], 'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=', '  MACR1.PNC.pieceNCov %s hcell (by norm_num) D4 cs aU hU hUq (by decide +kernel)' % box6, '    Lf Df (by decide +kernel) (by decide +kernel) L2f D2f (by decide +kernel) (by decide +kernel) %d (by decide +kernel)' % tie['kap'], '    %d tag c E hE hcov (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by decide +kernel)' % (K, K), '', 'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    wr('Piece', L)
    with open(os.path.join(base, 'MODULES.txt'), 'w') as f:
        f.write('\n'.join(mods) + '\n')
    print('EMITTED', mod, 'cell', d['cell'], 'whole', nW, 'S leaves', len(S), 'P leaves', len(Pp), 'modules', len(mods), 'bytes', sum((os.path.getsize(os.path.join(base, m.split('.')[-1] + '.lean')) for m in mods)), flush=True)

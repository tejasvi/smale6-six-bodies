"""chart_gen_v4"""
import os, subprocess, sys
Q = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

import pkl_emit_v2 as PE, prog_lean_v1 as PL, same_twin_v1 as ST, same_twin_v2 as ST2
HL = ['set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']


SCALE = [96]
def w(out, mod, lines): PE.write_new(os.path.join(out, mod.replace('.', '/') + '.lean'), '\n'.join(lines).replace(' SCALE ', ' %d ' % SCALE[0]) + '\n')


def body(out, mod, B, O, N, what):
    w(out, mod, ['import MixHoTM.V0Core', ''] + HL + ['/-! # %s (pkBridge2, py/chart_gen_v4.py): PK2 chart body of a PTM program (%s), N = %d -/' % (mod, what, N), '', 'namespace ' + mod, 'open MixHoTM.V0', '',
                 'noncomputable def body : List Ins := [%s]' % ', '.join(PE.ins(t) for t in B), '', 'noncomputable def outB : List Nat := [%s]' % ', '.join(map(str, O)), '', 'end ' + mod])
    f = os.path.join(out, mod.replace('.', '/'))
    if not os.path.exists(f + 'J.lean'): subprocess.run([sys.executable, '-I', '-B', Q + '/py/kt4/cse_v1.py', f + '.lean', str(N), mod + 'J', f + 'J.lean', mod], check=True, stdout=subprocess.DEVNULL)


def plan(*a):
    """cut nodes for sameB: as many as possible (short polynomials), fewer when a relation between them is needed"""
    return ST2.best(*a)


def kp(e, J, mU): return (J + '.KP_' + e['var'], J + '.KO_' + e['var']) if e.get('own') or e.get('lit') else ('(shP %d %s.KP)' % (mU, e['leanF']), e['leanF'] + '.KO')


def gen(ch, out, U, J, V):
    SC = getattr(ch, 'SC', 96); SCALE[0] = SC; ST.SC = SC; lo = SC < 64; LL, LV, RP = ('PKBR.LeafRL', 'PKBR.LeafRV1', 'PKBR.R.') if lo else ('PKBR.LeafL', 'PKBR.LeafV1', '')
    DC, DY, LR, LM = ch.st; KR, KM = 'MixTMKitsW192.K%d' % LR, 'MixTMKitsW192.K%d' % LM; ok = lambda N, C, r: 'PKL.Fast.certOKF %s %s 10 6 96 (monos %d) (monos %d) c.pcs [%s] [] c.cenSt c.ySt c.radN c.rinN %d %s.body %s.outB %sJ.prog2 %sJ.out2' % (KR, KM, DC, DY, ', '.join(['[]'] * N), N, r, r, r, r)
    kin = ch.exs[0]['kinds']; kmod = ch.exs[0].get('kmod', kin); assert all(e['kinds'] == kin and e.get('kmod', kin) == kmod for e in ch.exs); lit = any(e.get('lit') for e in ch.exs); assert not lit or all(e.get('lit') for e in ch.exs); ly, mU, mF, NU, NJ = ch.lay, ch.mU, ch.mF, ch.NU, ch.NJ; ru, rj = U + '.RU', J + '.RJ'; par = lambda N: '[%s]' % ', '.join(['[]'] * N); tup = '(cU : CDat) (tU tF : Tube) (oU ru rx o : List Nat)'

    body(out, ru, ch.bU, ch.oU, NU, 'root rows'); body(out, rj, ch.bJ, ch.oJ, NJ, 'short joined rows %s.P' % J)
    w(out, U + '.L', ['import ' + LL, 'import MixTMKitsW192V1', 'import ' + ch.laymod, 'import ' + ru, 'import ' + ru + 'J', ''] + HL + ['/-! # %s.L (pkBridge2, py/chart_gen_v4.py): checks of the root certificate, setting %s -/' % (U, ch.st), '', 'namespace ' + U, 'open MixTM5 PTM PTMCore1 PKBR', '',
        'noncomputable def okU (c : CDat) : Bool := ' + ok(NU, 'c', ru), 'noncomputable def recU (c : CDat) (cs : List Int) (hs : List Nat) (tU : Tube) (rx o : List Nat) : Bool := %srecUB %s %s %d %d %d %s c cs hs tU rx o' % (RP, ly, KR, DC, mU, NU, par(NU)), '', 'end ' + U])
    w(out, U + '.C', ['import ' + LV, 'import PKL.CertFS', 'import PKLF.KitsV1', 'import MixTMKitLok192V1', 'import ' + U + '.L', 'import ' + ru + 'J_ok', ''] + HL + ['/-! # %s.C (pkBridge2, py/chart_gen_v4.py): root chart, once per chart -/' % U, '', 'namespace ' + U, 'open MixTM5 MixTMKitsW192 PTM PTMCore1 PKBR', '',
        'theorem wfU : PK2.wfB (%d + 3) %s.body = true := by decide +kernel' % (NU, ru), 'theorem outU : ∀ i < %d, %s.outB.getD i 0 < %d + 3 + %s.body.length := by decide +kernel' % (NU, ru, NU, ru),
        'theorem certU {c : CDat} (h : okU c = true) : CertZ %s %d 96 (monos %d) (monos %d) c.pcs %s [] c.cenSt c.radN c.rinN %s.body %s.outB :=' % (KR, NU, DC, DY, par(NU), ru, ru),
        '  certZ_of K%d_lok K%d_lok rfl rfl wfU outU (PKL.Fast.certOK_of_F PKL.Fast.kitF_K%d PKL.Fast.kitF_K%d %sJ.cse h)' % (LR, LM, LR, LM, ru), '', 'end ' + U])
    w(out, U + '.LR', ['import PKBR.LeafRL', 'import MixTMKitsW192V1', 'import ' + ch.laymod, ''] + HL + ['/-! # %s.LR (pkBridge2, py/chart_gen_v4.py): root check for leaves whose records use multipliers (PKBR.LeafMV1) -/' % U, '', 'namespace ' + U, 'open MixTM5 PTM PTMCore1 PKBR', '',
        'noncomputable def recUR (c : CDat) (cs : List Int) (hs : List Nat) (tU : Tube) (rx o : List Nat) : Bool := PKBR.R.recUB %s %s %d %d %d %s c cs hs tU rx o' % (ly, KR, DC, mU, NU, par(NU)), '', 'end ' + U])

    if not getattr(ch, 'keepP', False): w(out, J + '.P', ['import PTMCore1.RBCoreV2', ''] + HL + ['/-! # %s.P (pkBridge2, py/chart_gen_v4.py): short joined rows of the chart (root rows, then fibre rows; fv0 .. = root unknowns, then fibre unknowns; pins 0 .. 2) -/' % J, '', 'namespace ' + J, 'open PTM', '', PL.prog('FP', ch.FP), PL.nats('FO', ch.FO)] + sum([[PL.prog('KP_' + e['var'], e['KP']), PL.nats('KO_' + e['var'], e['KO'])] for e in ch.exs if e.get('own') or e.get('lit')], []) + ['', 'end ' + J])
    w(out, J + '.L', ['import ' + LL, 'import MixTMKitsW192V1', 'import ' + rj, 'import ' + rj + 'J', ''] + HL + ['/-! # %s.L (pkBridge2, py/chart_gen_v4.py): check of a certificate of the joined system, setting %s -/' % (J, ch.st), '', 'namespace ' + J, 'open MixTM5 PTM PTMCore1 PKBR', '', 'noncomputable def okJ (c : CDat) : Bool := ' + ok(NJ, 'c', rj), '', 'end ' + J])
    T = ['import PKBR.SameL', 'import PKBR.ShiftL', 'import ' + J + '.P', 'import ' + kmod, ''] + HL + ['/-! # %s.S%s (pkBridge2, py/chart_gen_v4.py): the short rows compute the rows of the kinds of %s -/' % (J, V, kin), '', 'namespace %s.S%s' % (J, V), 'open PKBR PKBR.SM %s' % kin, '']
    N0 = mU + mF; s1, s2, st = plan(ch.FP, 0, N0, ch.FO[:mU], ch.FU, 0, mU, ch.OU, N0); assert st['ok'], 'root rows'
    T += ['noncomputable def su1 : List Nat := %s' % s1, 'noncomputable def su2 : List (Nat × Nat) := %s' % s2, 'theorem su : sameB SCALE %d %s.FP 0 %d su1 (%s.FO.take %d) %s.FP 0 %d su2 %s.FO = true := by decide +kernel' % (N0, J, N0, J, mU, ch.leanU, mU, ch.leanU)]
    s1, s2, st = plan(ch.FP, 0, N0, ch.FO[mU:], ch.FF, mU, mF, ch.OF, N0); assert st['ok'], 'fibre rows'; T += ['noncomputable def sf1 : List Nat := %s' % s1, 'noncomputable def sf2 : List (Nat × Nat) := %s' % s2]
    for i, e in enumerate(ch.exs):
        T += ['theorem sf_%s : sameB SCALE %d %s.FP 0 %d sf1 (%s.FO.drop %d) %s.FP %d %d sf2 %s.FO = true := %s' % (e['var'], N0, J, N0, J, mU, e['leanF'], mU, mF, e['leanF'], 'by decide +kernel' if i == 0 else 'sf_' + ch.exs[0]['var']), 'theorem pv_%s : pvB (3 + %d) %s.KP = true := by decide +kernel' % (e['var'], mU, e['leanF'])]
        if e.get('lit'): T += ['theorem lit_%s : shP %d %s.KP = %s.KP_%s := rfl' % (e['var'], mU, e['leanF'], J, e['var']), 'theorem lio_%s : %s.KO = %s.KO_%s := rfl' % (e['var'], e['leanF'], J, e['var']), 'theorem lin_%s : %s.nzI = %s := rfl' % (e['var'], e['leanF'], ch.nzI)]
        if e.get('own'):
            s1, s2, st = plan(e['KP'], 0, N0, e['KO'], e['K0'], mU, mF, e['O0'], N0); T += ['theorem sk_%s : sameB SCALE %d %s.KP_%s 0 %d %s %s.KO_%s %s.KP %d %d %s %s.KO = true := by decide +kernel' % (e['var'], N0, J, e['var'], N0, s1, J, e['var'], e['leanF'], mU, mF, s2, e['leanF'])]
    w(out, '%s.S%s' % (J, V), T + ['', 'end %s.S%s' % (J, V)])
    w(out, '%s.L%s' % (J, V), ['import ' + LL, 'import PKBR.ShiftL', 'import MixTMKitsW192V1', 'import ' + ch.laymod] + ([] if lit else ['import ' + kmod]) + (['import ' + J + '.P'] if lit or any(e.get('own') for e in ch.exs) else []) + [''] + HL + ['/-! # %s.L%s (pkBridge2, py/chart_gen_v4.py): record check of one zero for the kinds of %s (exclusion = the program of the kind in the joint unknowns) -/' % (J, V, kin), '', 'namespace %s.L%s' % (J, V), 'open MixTM5 PTM PTMCore1 PKBR%s' % ('' if lit else ' ' + kin), ''] +
        ['noncomputable def rec_%s (c : CDat) (cs : List Int) (hs : List Nat) %s : Bool := %srecJB %s %s %s %s %s %d %d %d %d %d %s c cs hs cU tU tF oU ru rx o' % ((e['var'], tup, RP, ly, KR) + kp(e, J, mU) + (str(ch.nzI) if lit else e['leanF'] + '.nzI', DC, mU, mF, NU, NJ, par(NJ))) for e in ch.exs] + ['', 'end %s.L%s' % (J, V)])
    w(out, '%s.LM%s' % (J, V), ['import PKBR.LeafML', 'import PKBR.ShiftL', 'import MixTMKitsW192V1', 'import ' + ch.laymod] + ([] if lit else ['import ' + kmod]) + (['import ' + J + '.P'] if lit or any(e.get('own') for e in ch.exs) else []) + [''] + HL + ['/-! # %s.LM%s (pkBridge2, py/chart_gen_v4.py): record check of one zero with multiplier polynomials (PKBR.LeafMV1.leaf_dep) -/' % (J, V), '', 'namespace %s.LM%s' % (J, V), 'open MixTM5 PTM PTMCore1 PKBR%s' % ('' if lit else ' ' + kin), ''] +
        ['noncomputable def rec_%s (c : CDat) (cs : List Int) (hs : List Nat) %s (mult : List (Int × Int)) (mc : List (Option (Nat × Nat × Nat))) : Bool := PKBR.M.recJB %s %s %s %s %s %d %d %d %d %d %s c cs hs cU tU tF oU ru rx o mult mc' % ((e['var'], tup, ly, KR) + kp(e, J, mU) + (str(ch.nzI) if lit else e['leanF'] + '.nzI', DC, mU, mF, NU, NJ, par(NJ))) for e in ch.exs] + ['', 'end %s.LM%s' % (J, V)])
    H = ['import PKBR.ShiftV1', 'import ' + U + '.C', 'import ' + J + '.L', 'import %s.L%s' % (J, V), 'import %s.S%s' % (J, V), 'import ' + rj + 'J_ok', 'import ' + kmod, ''] + HL + ['/-! # %s.C%s (pkBridge2, py/chart_gen_v4.py): the chart facts, once per chart and table of kinds -/' % (J, V), '', 'namespace %s.C%s' % (J, V), 'open MixTM5 MixTMKitsW192 PTM PTMCore1 PKBR %s' % kin, '',
        'theorem wfJ : PK2.wfB (%d + 3) %s.body = true := by decide +kernel' % (NJ, rj), 'theorem outJ : ∀ i < %d, %s.outB.getD i 0 < %d + 3 + %s.body.length := by decide +kernel' % (NJ, rj, NJ, rj),
        'theorem certJ {c : CDat} (h : %s.okJ c = true) : CertZ %s %d 96 (monos %d) (monos %d) c.pcs %s [] c.cenSt c.radN c.rinN %s.body %s.outB :=' % (J, KR, NJ, DC, DY, par(NJ), rj, rj),
        '  certZ_of K%d_lok K%d_lok rfl rfl wfJ outJ (PKL.Fast.certOK_of_F PKL.Fast.kitF_K%d PKL.Fast.kitF_K%d %sJ.cse h)' % (LR, LM, LR, LM, rj), 'theorem hL : LayOK %s := %s' % (ly, getattr(ch, 'layokT', '⟨%s_ok, by decide, by decide⟩' % ly)), '',
        'theorem lnkU : linkB SCALE %d %d %s.FP %s.FO %s.body %s.outB = true := by decide +kernel' % (mU, NU, ch.leanU, ch.leanU, ru, ru), 'theorem lnkJ : linkB SCALE %d %d %s.FP %s.FO %s.body %s.outB = true := by decide +kernel' % (N0, NJ, J, J, rj, rj),
        'theorem rcU : rcpCstB %s.FP = true := by decide +kernel' % ch.leanU, 'theorem rcJ : rcpCstB %s.FP = true := by decide +kernel' % J, 'theorem raU : rcpAllB %d %d %s.FP %s.body = true := by decide +kernel' % (mU, NU, ch.leanU, ru), 'theorem raJ : rcpAllB %d %d %s.FP %s.body = true := by decide +kernel' % (N0, NJ, J, rj), '']
    for e in ch.exs:
        k, v = e['leanF'], e['var']
        a, b = kp(e, J, mU); how = 'sameD_of (by decide +kernel) S%s.su S%s.sf_%s S%s.sk_%s' % (V, V, v, V, v) if e.get('own') else ('Eq.mp (congrArg₂ (fun a b => SameD SCALE %d %d %s %s %s.FP %s.FO a b) S%s.lit_%s S%s.lio_%s) (sameD_shift (by decide +kernel) S%s.su S%s.sf_%s S%s.pv_%s)' % (mU, mF, ch.leanU, k, J, J, V, v, V, v, V, V, v, V, v)) if e.get('lit') else 'sameD_shift (by decide +kernel) S%s.su S%s.sf_%s S%s.pv_%s' % (V, V, v, V, v)
        H += ['theorem same_%s : SameD SCALE %d %d %s %s %s.FP %s.FO %s %s := %s' % (v, mU, mF, ch.leanU, k, J, J, a, b, how), 'theorem wfK_%s : PTM.progWFb 3 %s = true := by decide +kernel' % (v, a),
              'theorem chart_%s : ChartOK %s %s %s %s %d %d %d %d %s.body %s.outB %s.body %s.outB %s.FP %s.FO %s %s :=' % (v, ly, KR, ch.leanU, k, mU, mF, NU, NJ, ru, ru, rj, rj, J, J, a, b),
              '  ⟨hL, rfl, K%d_lok, same_%s, rfl, rfl, by decide, by decide, %s.wfU, lnkU, rcU, raU, wfJ, lnkJ, rcJ, raJ, wfK_%s⟩' % (LR, v, U, v), '']
    w(out, '%s.C%s' % (J, V), H + ['end %s.C%s' % (J, V), ''] + ['#print axioms %s.C%s.chart_%s' % (J, V, e['var']) for e in ch.exs])
    return ['%sJ' % ru, '%sJ_ok' % ru, U + '.L', U + '.LR', U + '.C', J + '.P', rj, rj + 'J', rj + 'J_ok', J + '.L', '%s.S%s' % (J, V), '%s.L%s' % (J, V), '%s.LM%s' % (J, V), '%s.C%s' % (J, V)]

#!/usr/bin/env python3
"""ea_emit_v5m.py:
Lean module per record: MUPOS1.EP.<BATCH>.M<k> holds recP, ckN, the cell defs, the box checkpoints ckSp<u> / boxOK<u>, every leaf
(hs2 / hl / hlit / cok / s1 / hlk / x / chk / win / ok) and the assembly (cs<j>, slabs, chainS, leavesS, covS, kill), all in namespace
MUPOS1.EP.<BATCH>.R<k> exactly as v5 spreads them over M<k>H / M<k>B<u> / M<k>L<p> / M<k>. Same kill statement and names, so the pair
generators (tools/pair_gen_v2.sh / v3.sh: import MUPOS1.EP.<B>.M<k>, R<k>.recP, R<k>.kill) are unchanged. Why: every Lean module pays a
usage and env: as ea_emit_v5.py (MUPOS_PACK is ignored: no packs)."""
import json
import os
import sys
import time

sys.set_int_max_str_digits(0)
import ea_emit_v5 as EV5  # noqa: E402

EV4, CK = EV5.EV4, EV5.CK
EM = EV4.EM
PV, G2, EH = EM.PV, EM.G2, EM.EH
SLOTS2 = EV5.SLOTS2
SPC = EV5.SPC


def write_module1(outsrc, batch, k, recf, idx, sigma, dd, R, slabs, NM, G, P):
    ep = os.environ.get('MUPOS_EP_PREFIX', 'MUPOS1.EP')
    pfx = '%s.%s' % (ep, batch)
    ns = '%s.R%d' % (pfx, k)
    d_ = os.path.join(outsrc, *ep.split('.'), batch)
    os.makedirs(d_, exist_ok=True)
    dP = '(HVRK.HC.dL recP %s false)' % ('true' if sigma else 'false')
    hg = "true" if R.huge else "false"
    kit, klok = 'MixTMKitsS128W1024.K%d' % G, 'MixTMKitsS128W1024.K%d_lok' % G
    PSL, WFL, EN, FN = NM['psl'], NM['wfl'], NM['E'], NM['F']
    ksl = '(%d, %d, %d)' % tuple(R.ks)
    kargs = '%d %d %d' % tuple(R.ks)
    cells, sl_of = [], []
    for si, S in enumerate(slabs):
        for c in S['cells']:
            cells.append(c)
            sl_of.append(si)
    ubox, u_of = [], []
    for bx, cov in cells:
        kb = (tuple(bx[0]), tuple(bx[1]))
        keys = [(tuple(b[0]), tuple(b[1])) for b in ubox]
        if kb not in keys:
            ubox.append(bx)
            keys.append(kb)
        u_of.append(keys.index(kb))
    sps = []
    for bx in ubox:
        key = (id(R), tuple(bx[0]), tuple(bx[1]), tuple(R.ks))
        if key not in SPC:
            raise RuntimeError('no checkpoint registers for box %s' % (bx,))
        sps.append(SPC[key])
    leaves = [(j, lf) for j, (bx, cov) in enumerate(cells) for lf in cov]
    imps = ['SymTMMonoStage1V4', 'HVRK.HvDeadR5V2', 'MixTMKitsS128W1024V1', 'MixTMKitLokS128W1024V1', 'MUPOS1.WinEmitC2V1',
            'SymTMKProgCkptSpV1', NM['mod']]
    desc = ('piece-L record kill on the CUT program v2 of %s line %d sigma %d (%s chart), %s (%s), kit %s, KG scales %s,\n'
            '%d t-slabs / %d box cells (%d distinct boxes) / %d leaves (py/ea_emit_v5m.py: one module per record, stage-1 checkpoint n = %d)' % (
                os.path.basename(recf), idx, sigma, 'huge' if R.huge else 'plain', PSL, NM['mod'], kit, ksl, len(slabs), len(cells),
                len(ubox), len(leaves), P.ckn))
    tmbs = lambda u: '(SymTM.KC.tmBOfSparse 24 (ckN - 24) ckSp%d)' % u
    L = []
    W = L.append
    for im in imps:
        W('import %s' % im)
    W('')
    W('set_option autoImplicit false')
    W('set_option maxRecDepth 200000')
    W('set_option maxHeartbeats 0')
    W('set_option linter.unusedVariables false')
    W('')
    W('/-! %s.M%d (py/ea_emit_v5m.py): %s. -/' % (pfx, k, desc))
    W('')
    W(G2.OPENS)
    W('')
    W('namespace %s' % ns)
    W('')
    W('noncomputable section')
    W('')
    # head
    PV.rec_lean(W, 'recP', dd)
    W('def ckN : Nat := %d' % P.ckn)
    for u, bx in enumerate(ubox):
        W('noncomputable def cell%d : BoxL := %s' % (u, EH.box_lean(bx)))
    W('')
    # box checkpoints
    for u, bx in enumerate(ubox):
        if not sps[u]:
            W('noncomputable def ckSp%d : List (Nat × SymTM.Aff) := []' % u)
        else:
            W('noncomputable def ckSp%d : List (Nat × SymTM.Aff) := [' % u)
            for q, (r, x) in enumerate(sps[u]):
                W('  ((%d : Nat), (%s : SymTM.Aff))%s' % (r, CK.lean_aff(x), ',' if q + 1 < len(sps[u]) else ']'))
        W('theorem boxOK%d : SymTM.KC.boxCk4 %s %s %s %s %s cell%d %s ckN %s = true := by decide +kernel' % (
            u, kit, klok, PSL, hg, dP, u, ksl, tmbs(u)))
    W('')
    # leaves
    for i, (j, lf) in enumerate(leaves):
        u = u_of[j]
        tc, ht = lf['tc'], lf['ht']
        mn, mk = lf['mhi']
        W('noncomputable def hs2_%d : List MixTMS.HullD := %s' % (i, EH.lst(['(%d, %s, %s, %d, %d, %d)' % (h[0], EH.il(h[1]), EH.il(h[2]), h[3], h[4], h[5])
                                                                         for h in lf['hs2']])))
        W('noncomputable def hl%d : List (Nat × (Int × Int) × (Int × Int)) := %s' % (i, EH.lst(
            ['((%d : Nat), (%s, %s), (%s, %s))' % (s_, EH.il(lf['lits'][s_][1][0]), EH.il(lf['lits'][s_][1][1]), EH.il(lf['lits'][s_][2][0]),
                                                   EH.il(lf['lits'][s_][2][1])) for s_ in SLOTS2])))
        W('theorem hlit%d : ∀ x ∈ hl%d, x.1 < 24 + %s.length ∧ ∃ dd ∈ hs2_%d, dd.1 = JK2KG.KC.regOf %s x.1 ∧' % (i, i, PSL, i, PSL))
        W('    SymTM.MonoS2.LitOfDM2 %s.S dd x := by' % kit)
        W('  unfold SymTM.MonoS2.LitOfDM2; decide +kernel')
        W('theorem cok%d : SymTM.MonoS4.monoStage1B4 %s %s %s %s %s cell%d %s (%d : Int) (%d : Int) [] hs2_%d = true :=' % (
            i, kit, klok, PSL, hg, dP, u, ksl, tc, ht, i))
        W('  SymTM.KC.monoStage1B4_of_ckpt %s %s %s %s %s cell%d %s (%d : Int) (%d : Int) ckN %s hs2_%d boxOK%d (by decide +kernel)' % (
            kit, klok, PSL, hg, dP, u, ksl, tc, ht, tmbs(u), i, u))
        W('theorem s1_%d : SymTM.MonoS4.Stage1SoundT4 %s %s %s cell%d hl%d %s (%d : Int) (%d : Int) :=' % (i, PSL, hg, dP, u, i, ksl, tc, ht))
        W('  SymTM.MonoS4.stage1Sound_aff4 %s %s %s %s %s %s cell%d hl%d %s (%d : Int) (%d : Int) [] hs2_%d cok%d hlit%d' % (
            kit, klok, PSL, WFL, hg, dP, u, i, ksl, tc, ht, i, i, i))
        W('theorem hlk%d : ∀ k ∈ MUPOS1.WPC2.slots2, (hl%d.lookup k).isSome = true := by decide +kernel' % (i, i))
        W('noncomputable def x%d : MUPOS1.WC3.WinTC2 :=' % i)
        W('  ⟨%d, %d, EBLab.HL2.litsX hl%d %s 54, EBLab.HL2.litsX hl%d %s 216, ((%d : ℚ) / (%d : ℚ))⟩' % (tc, ht, i, EN, i, EN, mn, 2 ** mk))
        W('theorem chk%d : MUPOS1.WPC2.chkC2 (EBLab.HL2.litsX hl%d %s) x%d.lw (RCF2.FMC.tloC x%d.tc x%d.ht) (RCF2.FMC.thiC x%d.tc x%d.ht)' % (
            i, i, EN, i, i, i, i, i))
        W('    x%d.mhi (%d : Int) (%d : Nat) = true := by decide +kernel' % (i, lf['Sn'], lf['Sk']))
        W('theorem win%d : MUPOS1.WC3.winOKW2 (1 / 100) x%d = true := by decide +kernel' % (i, i))
        W('theorem ok%d : MUPOS1.WPC2.TCellOKC2 %s %s %s %s cell%d %s x%d hl%d (%d : Int) (%d : Nat) ∧' % (
            i, EN, FN, hg, dP, u, kargs, i, i, lf["Sn"], lf["Sk"]))
        W('    MUPOS1.WC3.winOKW2 (1 / 100) x%d = true :=' % i)
        W('  ⟨⟨s1_%d, hlk%d, rfl, rfl, chk%d⟩, win%d⟩' % (i, i, i, i))
    W('')
    # assembly
    pos, first = 0, []
    for j, (bx, cov) in enumerate(cells):
        first.append(pos)
        W('noncomputable def cs%d : List MUPOS1.WEC2.Ent := [%s]' % (j, ', '.join('(x%d, hl%d, (%d : Int), (%d : Nat))' % (
            pos + q, pos + q, cov[q]['Sn'], cov[q]['Sk']) for q in range(len(cov)))))
        pos += len(cov)
    sl_txt = []
    for si, S in enumerate(slabs):
        js = [j for j in range(len(cells)) if sl_of[j] == si]
        sl_txt.append('⟨%d, %d, %s, [%s]⟩' % (S['lo'] * 2 ** 70, S['hi'] * 2 ** 70, S['tree'], ', '.join('(cell%d, cs%d)' % (u_of[j], j) for j in js)))
    W('noncomputable def slabs : List MUPOS1.WEC2.SlabE := [%s]' % ',\n  '.join(sl_txt))
    W('theorem chainS : MUPOS1.WSL.chainLH (2 ^ 80) (slabs.map fun S => (S.lo, S.hi)) = true := by decide +kernel')
    W('theorem leavesS : ∀ S ∈ slabs, MinkALeaf.leafBoxes S.tr (HVRK.TS.recBox %s) = S.P.map Prod.fst := by decide +kernel' % dP)
    W('theorem covS : ∀ S ∈ slabs, ∀ q ∈ S.P, MUPOS1.WSL.coverLH S.lo S.hi (q.2.map fun e => (e.1.tc, e.1.ht)) = true := by')
    W('  decide +kernel')
    outer = 'MUPOS1.WEM.allP_nil'
    for si in reversed(range(len(slabs))):
        js = [j for j in range(len(cells)) if sl_of[j] == si]
        inner_all = 'MUPOS1.WEM.allP_nil'
        for j in reversed(js):
            n = len(cells[j][1])
            inner = 'MUPOS1.WEM.allP_nil'
            for q in reversed(range(n)):
                inner = 'MUPOS1.WEM.allP_cons ok%d (%s)' % (first[j] + q, inner)
            inner_all = 'MUPOS1.WEM.allP_cons (%s) (%s)' % (inner, inner_all)
        outer = 'MUPOS1.WEM.allP_cons (%s)\n    (%s)' % (inner_all, outer)
    W('/-- **the piece-L window kill of the record** (cut program v2, %d t-slabs, stage-1 checkpoint) -/' % len(slabs))
    W('theorem kill (η0 : ℝ) : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox %s %s ∩ MUPOS1.RRR.Wn η0 (1 / 100)) :=' % (hg, dP))
    W('  MUPOS1.WEC2.recKillC2_slabs %s %s %s %s %s %s %s %s η0 (1 / 100) slabs chainS leavesS covS' % (
        EN, FN, NM["ok"], NM["in"], NM["out"], hg, dP, kargs))
    W('    (%s)' % outer)
    W('')
    W('end')
    W('')
    W('end %s' % ns)
    W('')
    W('#print axioms %s.kill' % ns)
    with open(os.path.join(d_, 'M%d.lean' % k), 'x') as fo:
        fo.write('\n'.join(L) + '\n')
    return ['%s.M%d' % (pfx, k)], ns


EV5.write_modules5 = write_module1   # EV5.main calls write_modules5 by name

if __name__ == '__main__':
    EV5.main()

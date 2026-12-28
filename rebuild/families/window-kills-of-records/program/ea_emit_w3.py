#!/usr/bin/env python3
"""ea_emit_w3.py:
(1) Emit stage-1 checkpoint (ckSp<u> + boxOK<u> + monoStage1B4_of_ckpt) ONLY for distinct boxes that carry >= 2 leaves (e.g. the root
    box with ~30 t-slabs); boxes with only 1 leaf (e.g. the 8 corner-split leaf cells) emit direct `monoStage1B4 ... = true := by decide
    +kernel`, avoiding ~9.5 MB of S256 Aff checkpoint text per 1-leaf box (~10x smaller source / olean on the L6416 pilot: 96 MB -> ~10 MB).
usage: ea_emit_w3.py LIFTS BATCH OUTSRC OUTMAN CUTW.json G WREL TMAXD MAXD MAXEVALS [k/N] [TWIN_ONLY]"""
import json
import os
import sys
import time
from fractions import Fraction as Fr

os.environ.setdefault('MUPOS_CACHE_CAP', '2')
sys.set_int_max_str_digits(0)
import ea_emit_w2 as EW2  # noqa: E402

EV4, EV2, EM, CK = EW2.EV4, EW2.EV2, EW2.EM, EW2.CK
BB, PV, TP, G2, EH = EW2.BB, EW2.PV, EW2.TP, EW2.G2, EW2.EH
KS, SLOTS2W, SPC, CORNER_LO = EW2.KS, EW2.SLOTS2W, EW2.SPC, EW2.CORNER_LO


def write_module_w3(outsrc, batch, k, recf, idx, sigma, dd, R, slabs, G, P):
    ep = os.environ.get('MUPOS_EP_PREFIX', 'MUPOS1.EP')
    pfx = '%s.%s' % (ep, batch)
    ns = '%s.R%d' % (pfx, k)
    d_ = os.path.join(outsrc, *ep.split('.'), batch)
    os.makedirs(d_, exist_ok=True)
    dP = '(HVRK.HC.dL recP %s false)' % ('true' if sigma else 'false')
    kit, klok = 'MixTMKitsS256W1024.K%d' % G, 'MixTMKitsS256W1024.K%d_lok' % G
    SC = '%s.S' % kit
    PSL, WFL = 'C2WS.cutWP', 'C2WS.wf_cutWP'
    ksl = '(%d, %d, %d)' % KS
    kargs = '%d %d %d' % KS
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
    leaves = [(j, lf) for j, (bx, cov) in enumerate(cells) for lf in cov]
    lcnt = [0] * len(ubox)
    for j, _ in leaves:
        lcnt[u_of[j]] += 1
    use_ck = [lcnt[u] >= 2 for u in range(len(ubox))]
    sps = []
    for u, bx in enumerate(ubox):
        if not use_ck[u]:
            sps.append(None)
            continue
        key = (id(R), tuple(bx[0]), tuple(bx[1]), KS)
        if key not in SPC:
            raise RuntimeError('no checkpoint registers for box %s' % (bx,))
        sps.append(SPC[key])
    nck = sum(1 for v in use_ck if v)
    imps = ['SymTMMonoStage1V4', 'MixTMKitsS256W1024V1', 'MixTMKitLokS256W1024V1', 'T0LK.S1RV1', 'C2WS.CutWPV1', 'C2WS.WinProdWV1']
    if nck > 0:
        imps.insert(3, 'SymTMKProgCkptSpV1')
    if CORNER_LO:
        imps.append('MUPOS1.WinCornerV1')
    desc = ('piece-L record kill on the W-SCALED cut-2 program C2WS.cutWP (raw-chart stage 1, kit %s, S = 256) of %s line %d sigma %d '
            '(record chart %s), %d t-slabs / %d box cells (%d distinct boxes, %d checkpointed) / %d leaves (py/ea_emit_w3.py; ckN = %d%s)' % (
                kit, os.path.basename(recf), idx, sigma, 'huge' if R.huge else 'plain', len(slabs), len(cells), len(ubox), nck, len(leaves), P.ckn,
                '; CORNER split, slabs from t = %d/1024' % CORNER_LO if CORNER_LO else ''))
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
    W('/-! %s.M%d (py/ea_emit_w3.py): %s. -/' % (pfx, k, desc))
    W('')
    W(G2.OPENS)
    W('')
    W('namespace %s' % ns)
    W('')
    W('noncomputable section')
    W('')
    PV.rec_lean(W, 'recP', dd)
    if nck > 0:
        W('def ckN : Nat := %d' % P.ckn)
    for u, bx in enumerate(ubox):
        W('noncomputable def cell%d : BoxL := %s' % (u, EH.box_lean(bx)))
    W('')
    for u, bx in enumerate(ubox):
        if not use_ck[u]:
            continue
        if not sps[u]:
            W('noncomputable def ckSp%d : List (Nat × SymTM.Aff) := []' % u)
        else:
            W('noncomputable def ckSp%d : List (Nat × SymTM.Aff) := [' % u)
            for q, (r, x) in enumerate(sps[u]):
                W('  ((%d : Nat), (%s : SymTM.Aff))%s' % (r, CK.lean_aff(x), ',' if q + 1 < len(sps[u]) else ']'))
        W('theorem boxOK%d : SymTM.KC.boxCk4 %s %s %s false %s cell%d %s ckN %s = true := by decide +kernel' % (
            u, kit, klok, PSL, dP, u, ksl, tmbs(u)))
    if nck > 0:
        W('')
    for i, (j, lf) in enumerate(leaves):
        u = u_of[j]
        tc, ht = lf['tc'], lf['ht']
        mn, mk = lf['mhi']
        W('-- leaf %d: box cell%d (leaves=%d), t-cell [%d, %d] / 1024, z0 methods %s' % (i, u, lcnt[u], lf['t'][0], lf['t'][1], lf['meth']))
        W('noncomputable def hs2_%d : List MixTMS.HullD := %s' % (i, EH.lst(['(%d, %s, %s, %d, %d, %d)' % (
            h[0], EH.il(h[1]), EH.il(h[2]), h[3], h[4], h[5]) for h in lf['hs2']])))
        W('noncomputable def hl%d : List (Nat × EBLab.FC2.RL) := %s' % (i, EH.lst(['((%d : Nat), (⟨%s, %s, %d, %d, %d⟩ : EBLab.FC2.RL))' % (
            s_, EH.il(lf['lits'][s_][0]), EH.il(lf['lits'][s_][1]), lf['lits'][s_][2], lf['lits'][s_][3], lf['lits'][s_][4]) for s_ in SLOTS2W])))
        W('theorem hlit%d : ∀ x ∈ hl%d, x.1 < 24 + %s.length ∧ ∃ dd ∈ hs2_%d, dd.1 = JK2KG.KC.regOf %s x.1 ∧' % (i, i, PSL, i, PSL))
        W('    T0LK.S1R.LitRL dd x.2 := by')
        W('  unfold T0LK.S1R.LitRL; decide +kernel')
        if use_ck[u]:
            W('theorem cok%d : SymTM.MonoS4.monoStage1B4 %s %s %s false %s cell%d %s (%d : Int) (%d : Int) [] hs2_%d = true :=' % (
                i, kit, klok, PSL, dP, u, ksl, tc, ht, i))
            W('  SymTM.KC.monoStage1B4_of_ckpt %s %s %s false %s cell%d %s (%d : Int) (%d : Int) ckN %s hs2_%d boxOK%d (by decide +kernel)' % (
                kit, klok, PSL, dP, u, ksl, tc, ht, tmbs(u), i, u))
        else:
            W('theorem cok%d : SymTM.MonoS4.monoStage1B4 %s %s %s false %s cell%d %s (%d : Int) (%d : Int) [] hs2_%d = true := by decide +kernel' % (
                i, kit, klok, PSL, dP, u, ksl, tc, ht, i))
        W('theorem s1_%d : T0LK.S1R.Stage1SoundT4R %s false %s cell%d %s hl%d %s (%d : Int) (%d : Int) :=' % (i, PSL, dP, u, SC, i, ksl, tc, ht))
        W('  T0LK.S1R.stage1SoundR_aff4 %s %s %s %s false %s cell%d hl%d %s (%d : Int) (%d : Int) [] hs2_%d cok%d hlit%d' % (
            kit, klok, PSL, WFL, dP, u, i, ksl, tc, ht, i, i, i))
        W('noncomputable def x%d : MUPOS1.WC3.WinTC2 :=' % i)
        W('  ⟨%d, %d, C2WS.WP.litsW %s hl%d 54, C2WS.WP.litsW %s hl%d 796, ((%d : ℚ) / (%d : ℚ))⟩' % (tc, ht, SC, i, SC, i, mn, 2 ** mk))
        W('theorem ok%d : C2WS.WP.TCellOKW %s cell%d %s %s x%d hl%d ∧ MUPOS1.WC3.winOKW2 (1 / 100) x%d = true :=' % (
            i, dP, u, kargs, SC, i, i, i))
        W('  ⟨⟨s1_%d, by decide +kernel, rfl, rfl, by decide +kernel⟩, by decide +kernel⟩' % i)
    W('')
    pos, first = 0, []
    for j, (bx, cov) in enumerate(cells):
        first.append(pos)
        W('noncomputable def cs%d : List C2WS.WP.EntW := [%s]' % (j, ', '.join('(x%d, hl%d)' % (pos + q, pos + q) for q in range(len(cov)))))
        pos += len(cov)
    sl_txt = []
    for si, S in enumerate(slabs):
        js = [j for j in range(len(cells)) if sl_of[j] == si]
        sl_txt.append('⟨%d, %d, %s, [%s]⟩' % (S['lo'] * 2 ** 70, S['hi'] * 2 ** 70, S['tree'], ', '.join('(cell%d, cs%d)' % (u_of[j], j) for j in js)))
    W('noncomputable def slabs : List C2WS.WP.SlabEW := [%s]' % ',\n  '.join(sl_txt))
    lo0 = '(%d * 2 ^ 70)' % CORNER_LO if CORNER_LO else '(2 ^ 80)'
    W('theorem chainS : MUPOS1.WSL.chainLH %s (slabs.map fun S => (S.lo, S.hi)) = true := by decide +kernel' % lo0)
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
    if not CORNER_LO:
        W('/-- **the piece-L window kill of the record** (w-scaled cut-2 program, %d t-slabs, raw-chart stage 1) -/' % len(slabs))
        W('theorem kill (η0 : ℝ) : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox true %s ∩ MUPOS1.RRR.Wn η0 (1 / 100)) :=' % dP)
        W('  C2WS.WP.recKillW_slabs %s %s %s η0 (1 / 100) slabs chainS leavesS covS' % (dP, kargs, SC))
        W('    (%s)' % outer)
    else:
        LO = '(%d * 2 ^ 70)' % CORNER_LO
        W('/-- **the piece-L window kill of the record above t = %d/1024** (w-scaled cut-2 program) -/' % CORNER_LO)
        W('theorem killUp (η0 : ℝ) : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox true %s ∩ MUPOS1.RRR.Wn η0 (1 / 100) ∩' % dP)
        W('    MUPOS1.WSL.SlabSet %s (5 * 2 ^ 80)) :=' % LO)
        W('  C2WS.WP.recKillW_slabsFrom %s %s %s η0 (1 / 100) %s (5 * 2 ^ 80) slabs chainS leavesS covS' % (dP, kargs, SC, LO))
        W('    (%s)' % outer)
        W('/-- **the record kill given a CORNER kill on t ∈ [1, %d/1024]** (`MUPOS1.WCN.recKill_corner`) -/' % CORNER_LO)
        W('theorem kill (η0 : ℝ)')
        W('    (hC : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox true %s ∩ MUPOS1.RRR.Wn η0 (1 / 100) ∩ MUPOS1.WSL.SlabSet (2 ^ 80) %s)) :' % (dP, LO))
        W('    RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox true %s ∩ MUPOS1.RRR.Wn η0 (1 / 100)) :=' % dP)
        W('  MUPOS1.WCN.recKill_corner true %s η0 (1 / 100) %s (5 * 2 ^ 80) (by norm_num) (by norm_num) hC (killUp η0)' % (dP, LO))
    W('')
    W('end')
    W('')
    W('end %s' % ns)
    W('')
    W('#print axioms %s.kill' % ns)
    with open(os.path.join(d_, 'M%d.lean' % k), 'x') as fo:
        fo.write('\n'.join(L) + '\n')
    return ['%s.M%d' % (pfx, k)], ns


EW2.write_module_w = write_module_w3

if __name__ == '__main__':
    EW2.main()

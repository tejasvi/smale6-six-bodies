#!/usr/bin/env python3
"""ea_emit_w2.py:
(1) eval_need pruning: skip instructions of C2WS.cutWP that do not feed SLOTS2W, any inv / sqrt instruction, or any checkpoint register
    (CK.need_regs); the dead E_B arithmetic in T1asm_v2_wsc has no inv / sqrt and no effect on flags, literals or checkpoints.
(2) t-dependency set {8, 13, 14} (= Lean SymTM.KC's dirty set: t and the two label roots; all other stage-2 inputs depend only on the box).
All emitted Lean text (boxOK, ckSp, hs2, hl, hlit, cok, s1, x, ok, slabs, kill / killUp) is identical to ea_emit_w1.
usage: ea_emit_w2.py LIFTS BATCH OUTSRC OUTMAN CUTW.json G WREL TMAXD MAXD MAXEVALS [k/N] [TWIN_ONLY]"""
import json
import os
import sys
import time
from fractions import Fraction as Fr

sys.set_int_max_str_digits(0)
import ea_emit_v4 as EV4  # noqa: E402
import ckpt_tmb_v1 as CK  # noqa: E402

EV3, EV2, EM = EV4.EV3, EV4.EV2, EV4.EM
BB, PV, TP, T, X, M1, M2, G2, EH = EM.BB, EM.PV, EM.TP, EM.T, EM.X, EM.M1, EM.M2, EM.G2, EM.EH
KS = (2 ** 80, 2 ** 80, 2 ** 80)
SLOTS2W = [804, 815, 828, 839, 852, 863, 808, 813, 819, 824, 832, 837, 843, 848, 856, 861, 867, 872, 54, 796, 898, 899, 900, 901, 895]
DIRTY = {8, 13, 14}
SPC = {}
CORNER_LO = int(os.environ.get('MUPOS_CORNER_LO', '0'))
ETA1 = Fr(1, 100)


class Obj:
    pass


# ---------------------------------------------------------------- exact mirrors of the Lean checks (EBLab.FC4.RLx, C2WS.WP)
def rhi(r):
    cr, ci, e, rr, ri, f = r
    return Fr(abs(cr) + abs(ci), 2 ** e) + Fr(rr + ri, 2 ** f)


def rlo(r):
    cr, ci, e, rr, ri, f = r
    return max(Fr(abs(cr), 2 ** e) - Fr(rr, 2 ** f), Fr(abs(ci), 2 ** e) - Fr(ri, 2 ** f))


def cone_ok(sig, r):
    cr, ci, e, rr, ri, f = r
    return ri * 2 ** e < abs(ci) * 2 ** f or rr * 2 ** e < sig * cr * 2 ** f


def lo_true(LN, Lc):
    h = rhi(Lc)
    return rlo(LN) / (h / 1024) ** 2 if h != 0 else Fr(0)


def ea_bw(L, lw, thi, mhi, kN, kD):
    if not rhi(L[895]) > 0:
        return False
    lt = lo_true(L[kN], L[895])
    if not (lt > 0 and rlo(L[kD]) > 0):
        return False
    return rhi(L[kD]) ** 3 * rhi(lw) ** 4 * ((1 + thi ** 2) ** 3 * mhi ** 3 + (thi ** 3 + thi ** 5) * mhi ** 4) < lt ** 3


def z0_okw(L, lw, tlo, thi, mhi, kD, kP, sig):
    return rlo(L[kD]) > 0 and rlo(lw) > 0 and mhi * thi ** 3 < (1 + tlo ** 2) ** 2 and 1 <= tlo and cone_ok(sig, L[kP])


def chk_c2w(L, lw, tlo, thi, mhi):
    if not rlo(L[895]) > 0:
        return False, 'cw'
    meth = []
    for kN, kD, kP, sig in ((804, 808, 898, 1), (804, 813, 899, 1), (815, 819, 900, -1), (815, 824, 901, -1)):
        if ea_bw(L, lw, thi, mhi, kN, kD):
            meth.append('e')
        elif z0_okw(L, lw, tlo, thi, mhi, kD, kP, sig):
            meth.append('c')
        else:
            return False, 'z0 %d' % kD
    for kN, kD in ((828, 832), (828, 837), (839, 843), (839, 848), (852, 856), (852, 861), (863, 867), (863, 872)):
        if not ea_bw(L, lw, thi, mhi, kN, kD):
            return False, 'eaB %d' % kD
    return True, ''.join(meth)


def win_okw2(tc, ht, lw, lms, tlo, mhi):
    return 0 <= ht <= tc and rlo(lw) > 0 and ETA1 * rhi(lms) <= mhi * ((1 + tlo ** 2) * rlo(lw))


# ---------------------------------------------------------------- program, pruned evaluator, leaf check
def load_w(pj, G):
    pr = json.load(open(pj))
    P = Obj()
    P.K = T.mk_kit(G, 256, 1024)
    P.prog, P.regOf = EM.GC.kc_compile([(s['kind'], s['x']) for s in pr['steps']])
    depF = EV3.tdep_of(M1.frontM(False), DIRTY)
    tin = set(j for j, r in enumerate(M1.outsM(False)[:24]) if isinstance(r, int) and 0 <= r < len(depF) and depF[r])
    P.deps = EV3.tdep_of(P.prog, tin)
    P.ckn = CK.n_split(P.prog)
    P.need = CK.need_regs(P.prog, P.ckn, [P.regOf[s] for s in SLOTS2W])
    # eval_need: transitive closure of SLOTS2W, every inv / sqrt, and every checkpoint register P.need
    en = [False] * len(P.prog)
    stack = [P.regOf[s] for s in SLOTS2W] + [i for i, ins in enumerate(P.prog) if ins[0] in ('i', 'r')] + list(P.need)
    while stack:
        i = stack.pop()
        if en[i]:
            continue
        en[i] = True
        stack.extend(CK.ins_reads(P.prog[i]))
    P.eval_need = en
    ntd = sum(1 for i in range(len(en)) if en[i] and P.deps[i])
    print('W2 program: %d instr, %d eval_need (%d t-dep), tin %s, checkpoint n %d need %d' % (
        len(P.prog), sum(en), ntd, sorted(tin), P.ckn, len(P.need)), flush=True)
    return P


def akvalues_need(O, env, prog, dep, need, base):
    """= EV4.akvalues_split restricted to need[i] = True (bit-identical flags, SLOTS2W literals and checkpoint registers)"""
    regs = []
    fb = True if base is None else base[1]
    ft = True
    for i, ins in enumerate(prog):
        if not need[i]:
            regs.append(None)
            continue
        if base is not None and not dep[i]:
            regs.append(base[0][i])
            continue
        t = ins[0]
        g = lambda j: X.tget(O, regs, j)
        if t == 'v':
            r = env[ins[1]] if 0 <= ins[1] < len(env) else O.zero
        elif t == 'c':
            r = O.cst(ins[1], ins[2])
        elif t == 'd':
            r = O.cstD(ins[1], ins[2], ins[3])
        elif t == 'a':
            r = O.add(g(ins[1]), g(ins[2]))
        elif t == 's':
            r = O.sub(g(ins[1]), g(ins[2]))
        elif t == 'm':
            r = O.mul(g(ins[1]), g(ins[2]))
        elif t == 'n':
            r = O.neg(g(ins[1]))
        elif t == 'k':
            r = O.kmul(g(ins[1]), ins[2], ins[3])
        elif t == 'p':
            A = g(ins[1])
            Pw = A
            for _ in range(max(ins[2] - 2, 0)):
                Pw = O.mul(Pw, A)
            r = O.mul(Pw, A)
        elif t == 'i':
            a_ = g(ins[1])
            ok = O.invOK(a_)
            if dep[i]:
                ft = ft and ok
            else:
                fb = fb and ok
            r = O.inv(a_)
        elif t == 'j':
            r = O.cnj(g(ins[1]))
        elif t == 'r':
            a_ = g(ins[1])
            ok = O.sqrtOK(a_)
            if dep[i]:
                ft = ft and ok
            else:
                fb = fb and ok
            r = O.sqrt(a_)
        else:
            raise ValueError(t)
        regs.append(r)
    return regs, fb, ft


def eval_leaf_w(P, R, box, tcell):
    a, b = tcell
    tc, ht = (a + b) * EM.SC69, (b - a) * EM.SC69
    o = [box[0][0] - R.D['pc'][0], box[0][1] - R.D['pc'][1]]
    key = (id(R), tuple(box[0]), tuple(box[1]), KS)
    base = EV4.CACHE.get(key)
    if base is not None:
        EV4.CACHE.move_to_end(key)
        if not base[1]:
            return None, 'flags base False'
    O = X.AffOps(P.K, M2.radM2(P.K, R.d))
    env = BB.env3(P.K, R.d, o, [box[1][0], box[1][1]], KS, tcell)
    if env is None:
        return None, 'noenv'
    regs1, f1 = X.akvalues(O, env, M1.frontM(False))
    env2 = [X.tget(O, regs1, r) for r in M1.outsM(False)[:24]]
    regs2, fb, ft = akvalues_need(O, env2, P.prog, P.deps, P.eval_need, base)
    if base is None:
        EV4.CACHE[key] = (regs2, fb)
        while len(EV4.CACHE) > EV4.CAP[0]:
            EV4.CACHE.popitem(last=False)
        if fb and key not in SPC:
            SPC[key] = [(r, regs2[r]) for r in P.need]
    if not (f1 and fb and ft):
        return None, 'flags %s base %s t %s' % (f1, fb, ft)
    hs2, lits, L = [], {}, {}
    S = P.K.S
    for s_ in SLOTS2W:
        r = P.regOf[s_]
        hd = (r,) + tuple(BB.F.hull_data(P.K, O.collapse(X.tget(O, regs2, r))))
        hs2.append(hd)
        lits[s_] = tuple(hd[1:])
        L[s_] = tuple(hd[1:]) + (S,)
    tlo, thi = Fr(a, 1024), Fr(b, 1024)
    lw, lms = L[54], L[796]
    if not rlo(lw) > 0:
        return None, 'lo(m5) <= 0'
    mhi, mn, mk = EM.dyadic_up(ETA1 * rhi(lms) / ((1 + tlo ** 2) * rlo(lw)))
    if not (Fr(mn, 2 ** mk) == mhi and win_okw2(tc, ht, lw, lms, tlo, mhi)):
        return None, 'winOKW2 false'
    ok, meth = chk_c2w(L, lw, tlo, thi, mhi)
    if not ok:
        return None, 'chk ' + meth
    return dict(box=box, t=(a, b), tc=tc, ht=ht, mhi=(mn, mk), meth=meth, hs2=hs2, lits=lits), 'ok ' + meth


EV4.eval_leaf4 = eval_leaf_w

if CORNER_LO:
    _tcells = EV2.tcells

    def tcells_corner(wrel):
        cells = [c for c in _tcells(wrel) if c[0] >= CORNER_LO]
        assert cells and cells[0][0] == CORNER_LO, ('no top-level t-cell starts at', CORNER_LO)
        return cells

    EV2.tcells = tcells_corner


# ---------------------------------------------------------------- module writer
def write_module_w(outsrc, batch, k, recf, idx, sigma, dd, R, slabs, G, P):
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
    sps = []
    for bx in ubox:
        key = (id(R), tuple(bx[0]), tuple(bx[1]), KS)
        if key not in SPC:
            raise RuntimeError('no checkpoint registers for box %s' % (bx,))
        sps.append(SPC[key])
    leaves = [(j, lf) for j, (bx, cov) in enumerate(cells) for lf in cov]
    imps = ['SymTMMonoStage1V4', 'MixTMKitsS256W1024V1', 'MixTMKitLokS256W1024V1', 'SymTMKProgCkptSpV1', 'T0LK.S1RV1', 'C2WS.CutWPV1',
            'C2WS.WinProdWV1']
    if CORNER_LO:
        imps.append('MUPOS1.WinCornerV1')
    desc = ('piece-L record kill on the W-SCALED cut-2 program C2WS.cutWP (raw-chart stage 1, kit %s, S = 256) of %s line %d sigma %d '
            '(record chart %s), %d t-slabs / %d box cells (%d distinct boxes) / %d leaves (py/ea_emit_w2.py; stage-1 checkpoint n = %d%s)' % (
                kit, os.path.basename(recf), idx, sigma, 'huge' if R.huge else 'plain', len(slabs), len(cells), len(ubox), len(leaves), P.ckn,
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
    W('/-! %s.M%d (py/ea_emit_w2.py): %s. -/' % (pfx, k, desc))
    W('')
    W(G2.OPENS)
    W('')
    W('namespace %s' % ns)
    W('')
    W('noncomputable section')
    W('')
    PV.rec_lean(W, 'recP', dd)
    W('def ckN : Nat := %d' % P.ckn)
    for u, bx in enumerate(ubox):
        W('noncomputable def cell%d : BoxL := %s' % (u, EH.box_lean(bx)))
    W('')
    for u, bx in enumerate(ubox):
        if not sps[u]:
            W('noncomputable def ckSp%d : List (Nat × SymTM.Aff) := []' % u)
        else:
            W('noncomputable def ckSp%d : List (Nat × SymTM.Aff) := [' % u)
            for q, (r, x) in enumerate(sps[u]):
                W('  ((%d : Nat), (%s : SymTM.Aff))%s' % (r, CK.lean_aff(x), ',' if q + 1 < len(sps[u]) else ']'))
        W('theorem boxOK%d : SymTM.KC.boxCk4 %s %s %s false %s cell%d %s ckN %s = true := by decide +kernel' % (
            u, kit, klok, PSL, dP, u, ksl, tmbs(u)))
    W('')
    for i, (j, lf) in enumerate(leaves):
        u = u_of[j]
        tc, ht = lf['tc'], lf['ht']
        mn, mk = lf['mhi']
        W('-- leaf %d: box cell%d, t-cell [%d, %d] / 1024, z0 methods %s' % (i, u, lf['t'][0], lf['t'][1], lf['meth']))
        W('noncomputable def hs2_%d : List MixTMS.HullD := %s' % (i, EH.lst(['(%d, %s, %s, %d, %d, %d)' % (
            h[0], EH.il(h[1]), EH.il(h[2]), h[3], h[4], h[5]) for h in lf['hs2']])))
        W('noncomputable def hl%d : List (Nat × EBLab.FC2.RL) := %s' % (i, EH.lst(['((%d : Nat), (⟨%s, %s, %d, %d, %d⟩ : EBLab.FC2.RL))' % (
            s_, EH.il(lf['lits'][s_][0]), EH.il(lf['lits'][s_][1]), lf['lits'][s_][2], lf['lits'][s_][3], lf['lits'][s_][4]) for s_ in SLOTS2W])))
        W('theorem hlit%d : ∀ x ∈ hl%d, x.1 < 24 + %s.length ∧ ∃ dd ∈ hs2_%d, dd.1 = JK2KG.KC.regOf %s x.1 ∧' % (i, i, PSL, i, PSL))
        W('    T0LK.S1R.LitRL dd x.2 := by')
        W('  unfold T0LK.S1R.LitRL; decide +kernel')
        W('theorem cok%d : SymTM.MonoS4.monoStage1B4 %s %s %s false %s cell%d %s (%d : Int) (%d : Int) [] hs2_%d = true :=' % (
            i, kit, klok, PSL, dP, u, ksl, tc, ht, i))
        W('  SymTM.KC.monoStage1B4_of_ckpt %s %s %s false %s cell%d %s (%d : Int) (%d : Int) ckN %s hs2_%d boxOK%d (by decide +kernel)' % (
            kit, klok, PSL, dP, u, ksl, tc, ht, tmbs(u), i, u))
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
        W('/-- **the piece-L window kill of the record** (w-scaled cut-2 program, %d t-slabs, raw-chart stage 1 with checkpoint) -/' % len(slabs))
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


def main():
    a = sys.argv[1:]
    lifts, batch, outsrc, outman, pj = a[:5]
    G, wrel, tmaxd, maxd, maxevals = (int(v) for v in a[5:10])
    shard, nsh = (int(a[10].split('/')[0]), int(a[10].split('/')[1])) if len(a) > 10 and '/' in a[10] else (0, 1)
    twin_only = 'TWIN_ONLY' in a[10:]
    BB.LABELS[0] = True
    BB.HT_PLUS[0] = 0
    P = load_w(pj, G)
    man = open(outman, 'a')
    k = int(os.environ.get('MUPOS_K0', '0')) - 1
    for ln in open(lifts):
        f = ln.rstrip('\n').split('\t')
        if len(f) < 3 or not f[1].isdigit():
            continue
        k += 1
        if k % nsh != shard:
            continue
        path, idx, sigma = f[0], int(f[1]), int(f[2])
        t0 = time.time()
        dd = json.loads(open(path).read().split('\n')[idx])
        row = dict(path=path, idx=idx, sigma=sigma, tag=f[3:], batch=batch, k=k, prog=os.path.basename(pj), G=G, emitter='ea_emit_w2',
                   ckn=P.ckn, corner_lo=CORNER_LO)
        if dd.get('rot') == 1:
            row.update(status='skip_chart')
            man.write(json.dumps(row) + '\n')
            man.flush()
            continue
        R = EM.Rec()
        R.huge = dd.get('chart', 'plain') == 'huge'
        D = TP.record(dd, bool(sigma), False)
        R.D = D
        R.d = dict(pc=list(D['pc']), h=list(D['h']), rR=list(D['rR']), rI=list(D['rI']),
                   P=[[(p_, q_, v) for (p_, q_), v in D['P'][j].items()] for j in range(12)])
        R.ks = KS
        st = dict(evals=0, secs=0.0)
        root = ([int(x) for x in D['pc'][:2]], [int(x) for x in D['h'][:2]])
        slabs = EV4.slab_cover(P, R, root, wrel, tmaxd, maxd, st, maxevals)
        nl = sum(len(c[1]) for S in (slabs or []) for c in S['cells'])
        row.update(status='pass' if slabs is not None else 'fail', huge=R.huge, evals=st['evals'], twin_secs=round(st['secs'], 1),
                   nslabs=len(slabs or []), ncells=sum(len(S['cells']) for S in (slabs or [])), nleaves=nl,
                   slabs=[[S['lo'], S['hi'], len(S['cells']), sum(len(c[1]) for c in S['cells']), S['tree']] for S in (slabs or [])],
                   root_fail_tops=st.get('root_fail_tops', []), slab_fail=st.get('slab_fail'), fails=st.get('fails', [])[-6:])
        if slabs is not None and not twin_only:
            files, ns = write_module_w(outsrc, batch, k, path, idx, sigma, dd, R, slabs, G, P)
            row.update(modules=files, kill='%s.kill' % ns)
        EV4.CACHE.clear()
        SPC.clear()
        row['secs'] = round(time.time() - t0, 1)
        man.write(json.dumps(row) + '\n')
        man.flush()
        print('%s:%d:%d %s slabs %d leaves %d evals %d (%.1f s)' % (os.path.basename(path), idx, sigma, row['status'], row['nslabs'], nl,
                                                                    st['evals'], row['secs']), flush=True)
    man.close()


if __name__ == '__main__':
    main()

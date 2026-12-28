#!/usr/bin/env python3
"""ea_emit_v4.py:
modules) with
  * PER-SLAB BOX TREES: pass 1 covers every top-level t-cell (NARROW near t = 1, then relative width 1 / WREL) on the WHOLE record box
    (t-bisection up to TMAXD); consecutive passing top cells form one slab with the whole box as its only cell; each top cell that fails
    on the whole box becomes its own slab whose box tree splits (quad, up to MAXD) for that t-range only. (v3 split the whole record for
    every t when one t-cell failed: ~4x the leaves.)  Lean: the slab list of MUPOS1.WEC2.recKillC2_slabs (chainLH from 2^80 to
    sqrt 19, per-slab leafBoxes / coverLH), unchanged.
  * BASE CACHE as an LRU over boxes (CAP entries, default 24 = all boxes of depth <= 2), with the base flag (t-independent inv / sqrt
    checks) kept apart from the t-dependent flag, so a box whose first t-cell fails a t-dependent check is still cached; a box whose
    BASE flag fails is reported once ('flags base False') and split.
N01 diagnosis (20261214, data/diag_n01_v1): the z0pp / z0pm failures of v3 on the whole box pass with eaB / cone on the depth-1 sub-boxes
at the same t (looseness, not zeros).
usage: ea_emit_v4.py LIFTS.tsv BATCH OUTSRC OUTMAN PROGJSON PMOD PSUF G WREL TMAXD MAXD MAXEVALS [SHARD/NSH] [TWIN_ONLY]"""
import json
import os
import sys
import time
from collections import OrderedDict
from fractions import Fraction as Fr

sys.set_int_max_str_digits(0)
import ea_emit_v3 as EV3  # noqa: E402

EV2 = EV3.EV2
EM = EV2.EM
BB, PV, TP, T, X, M1, M2, GC, R5, HM, G2, EH = EM.BB, EM.PV, EM.TP, EM.T, EM.X, EM.M1, EM.M2, EM.GC, EM.R5, EM.HM, EM.G2, EM.EH
SLOTS2 = EV3.SLOTS2
CACHE = OrderedDict()
CAP = [int(os.environ.get('MUPOS_CACHE_CAP', '128'))]
SPLIT = [os.environ.get('MUPOS_SPLIT', 'bin')]
PACK = [int(os.environ.get('MUPOS_PACK', '8'))]   # leaves per Lean leaf module (one import load per pack)   # 'bin' (longer side, one level per depth) or 'quad' (v3 style)


def akvalues_split(O, env, prog, dep, base):
    """= symtm_exact_v1.akvalues with the flag split: (regs, base flag over the instructions with dep False, t flag over dep True);
    base = (regs, base flag) of an earlier run on the SAME box and KG scales: its non-dep registers are reused"""
    regs = []
    fb = True if base is None else base[1]
    ft = True
    for i, ins in enumerate(prog):
        if base is not None and not dep[i]:
            regs.append(base[0][i])
            continue
        t = ins[0]
        g = lambda j: X.tget(O, regs, j)
        if t == "v":
            r = env[ins[1]] if 0 <= ins[1] < len(env) else O.zero
        elif t == "c":
            r = O.cst(ins[1], ins[2])
        elif t == "d":
            r = O.cstD(ins[1], ins[2], ins[3])
        elif t == "a":
            r = O.add(g(ins[1]), g(ins[2]))
        elif t == "s":
            r = O.sub(g(ins[1]), g(ins[2]))
        elif t == "m":
            r = O.mul(g(ins[1]), g(ins[2]))
        elif t == "n":
            r = O.neg(g(ins[1]))
        elif t == "k":
            r = O.kmul(g(ins[1]), ins[2], ins[3])
        elif t == "p":
            A = g(ins[1])
            Pw = A
            for _ in range(max(ins[2] - 2, 0)):
                Pw = O.mul(Pw, A)
            r = O.mul(Pw, A)
        elif t == "i":
            a_ = g(ins[1])
            ok = O.invOK(a_)
            if dep[i]:
                ft = ft and ok
            else:
                fb = fb and ok
            r = O.inv(a_)
        elif t == "j":
            r = O.cnj(g(ins[1]))
        elif t == "r":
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


def eval_leaf4(P, R, box, tcell):
    """= EV3.eval_leaf3 with the LRU base cache and the split flags; returns (leaf, msg)"""
    a, b = tcell
    tc, ht = (a + b) * EM.SC69, (b - a) * EM.SC69
    o = [box[0][0] - R.D['pc'][0], box[0][1] - R.D['pc'][1]]
    key = (id(R), tuple(box[0]), tuple(box[1]), tuple(R.ks))
    base = CACHE.get(key)
    if base is not None:
        CACHE.move_to_end(key)
        if not base[1]:
            return None, 'flags base False'
    O = X.AffOps(P.K, M2.radM2(P.K, R.d))
    env = BB.env3(P.K, R.d, o, [box[1][0], box[1][1]], R.ks, tcell)
    if env is None:
        return None, 'noenv'
    regs1, f1 = X.akvalues(O, env, M1.frontM(R.huge))
    env2 = [X.tget(O, regs1, r) for r in M1.outsM(R.huge)[:24]]
    if not hasattr(P, "deps"):
        P.deps = {}
    if R.huge not in P.deps:
        depF = EV3.tdep_of(M1.frontM(R.huge))
        tin = set(j for j, r in enumerate(M1.outsM(R.huge)[:24]) if isinstance(r, int) and 0 <= r < len(depF) and depF[r])
        P.deps[R.huge] = EV3.tdep_of(P.prog, tin)
        print("base cache: program inputs depending on t / labels:", sorted(tin), "cached instructions", P.deps[R.huge].count(False),
              "of", len(P.deps[R.huge]), "huge", R.huge, flush=True)
    regs2, fb, ft = akvalues_split(O, env2, P.prog, P.deps[R.huge], base)
    if base is None:
        CACHE[key] = (regs2, fb)
        while len(CACHE) > CAP[0]:
            CACHE.popitem(last=False)
    if not (f1 and fb and ft):
        return None, 'flags %s base %s t %s' % (f1, fb, ft)
    lits, hs2 = {}, []
    for s_ in SLOTS2:
        hd = (P.regOf[s_],) + tuple(M2.hull_data2(P.K, O.collapse(X.tget(O, regs2, P.regOf[s_]))))
        hs2.append(hd)
        lits[s_] = M2.lit_of2(P.K.S, s_, hd)
    L = {s: EM.rlx(P.Es.get(s, 0), (v[1], v[2])) for s, v in lits.items()}
    lw, lms = L[54], L[216]
    tlo, thi = Fr(a, 1024), Fr(b, 1024)
    if not EM.rlo(lw) > 0:
        return None, 'lo(m5) <= 0'
    mhi, mn, mk = EM.dyadic_up(EM.ETA1 * EM.rhi(lms) / ((1 + tlo ** 2) * EM.rlo(lw)))
    if not EM.win_ok(tc, ht, lw, lms, mhi):
        return None, 'winOKW2 false'
    hw4 = EM.rhi(lw) ** 4
    pm = (1 + thi ** 2) ** 3 * mhi ** 3 + (thi ** 3 + thi ** 5) * mhi ** 4
    if a > 1024:
        S, Sn, Sk = EV3.s_dyadic(tlo, thi, mhi)
    else:
        S, Sn, Sk = None, 0, 0
    corner_ok = tlo >= 1 and mhi * thi ** 3 < (1 + tlo ** 2) ** 2 and EM.rlo(lw) > 0
    meth, worst = [], 0.0
    for nm, kN, kD, kV in P.br:
        loN, loD = EM.rlo(L[kN]), EM.rlo(L[kD])
        if loN > 0 and loD > 0 and EM.rhi(L[kD]) ** 3 * hw4 * pm < loN ** 3:
            meth.append('ea')
            worst = max(worst, float(EM.rhi(L[kD]) ** 3 * hw4 * pm / loN ** 3))
            continue
        if kV is not None and nm in EV2.SIG and loD > 0 and corner_ok and EV2.seg_ok(L[kV], EV2.SIG[nm], S):
            meth.append('cone' if (S is None or EV2.seg_ok(L[kV], EV2.SIG[nm], None)) else 'seg')
            continue
        return None, 'fail %s' % nm
    return dict(box=box, t=(a, b), tc=tc, ht=ht, mhi=(mn, mk), Sn=Sn, Sk=Sk, meth=meth, worst=worst, hs2=hs2, lits=lits), \
        'ok %s' % ''.join(m[0] for m in meth)


def tcover_cells(P, R, box, tops, tmaxd, st, maxevals):
    """t-cover of the top cells `tops` on one box (bisection up to tmaxd); list of leaves or None"""
    out = []

    def rec(tc_, td):
        if st['evals'] >= maxevals:
            return False
        st['evals'] += 1
        t0 = time.time()
        lf, msg = eval_leaf4(P, R, box, tc_)
        st['secs'] += time.time() - t0
        print('    box %s t %d:%d td %d %s (%.1f s)' % (box[1], tc_[0], tc_[1], td, msg, time.time() - t0), flush=True)
        if lf is not None:
            out.append(lf)
            return True
        if msg == 'flags base False':
            return False
        if td < tmaxd and tc_[1] - tc_[0] >= 2:
            m = (tc_[0] + tc_[1]) // 2
            return rec((tc_[0], m), td + 1) and rec((m, tc_[1]), td + 1)
        st.setdefault('fails', []).append([tc_[0], tc_[1], msg])
        return False
    for c in tops:
        if not rec(c, 0):
            return None
    return out


def box_rec_cells(P, R, box, bd, maxd, tops, tmaxd, st, maxevals, cells, skip=False):
    """box tree over the t-range of `tops` (skip: the box itself already failed); Lean tree string or None"""
    if not skip:
        cov = tcover_cells(P, R, box, tops, tmaxd, st, maxevals)
        if cov is not None:
            cells.append((box, cov))
            return 'MinkALeaf.Tr.lf'
    if bd >= maxd:
        return None
    if SPLIT[0] == 'quad':
        Lh, Rh = EM.halves(box, 0)
        sub = []
        for bx in [b2 for b1 in (Lh, Rh) for b2 in EM.halves(b1, 1)]:
            s = box_rec_cells(P, R, bx, bd + 1, maxd, tops, tmaxd, st, maxevals, cells)
            if s is None:
                return None
            sub.append(s)
        return '(MinkALeaf.Tr.nd 0 (MinkALeaf.Tr.nd 1 %s %s) (MinkALeaf.Tr.nd 1 %s %s))' % tuple(sub)
    # 'bin': halve the LONGER side only (one binary level per depth step; MinkALeaf.Tr.nd ax)
    ax = 1 if box[1][1] > box[1][0] else 0
    Lh, Rh = EM.halves(box, ax)
    sub = []
    for bx in (Lh, Rh):
        s = box_rec_cells(P, R, bx, bd + 1, maxd, tops, tmaxd, st, maxevals, cells)
        if s is None:
            return None
        sub.append(s)
    return '(MinkALeaf.Tr.nd %d %s %s)' % (ax, sub[0], sub[1])


def slab_cover(P, R, root, wrel, tmaxd, maxd, st, maxevals):
    """list of slabs dict(lo, hi (t in 1/1024), tree, cells = [(box, leaves)]) or None"""
    tops = EV2.tcells(wrel)
    res = [tcover_cells(P, R, root, [c], tmaxd, st, maxevals) for c in tops]
    st['root_fail_tops'] = [list(tops[i]) for i in range(len(tops)) if res[i] is None]
    slabs, i = [], 0
    while i < len(tops):
        if res[i] is not None:
            j, lv = i, []
            while j < len(tops) and res[j] is not None:
                lv.extend(res[j])
                j += 1
            slabs.append(dict(lo=tops[i][0], hi=tops[j - 1][1], tree='MinkALeaf.Tr.lf', cells=[(root, lv)]))
            i = j
            continue
        cells = []
        tree = box_rec_cells(P, R, root, 0, maxd, [tops[i]], tmaxd, st, maxevals, cells, skip=True)
        if tree is None:
            st['slab_fail'] = list(tops[i])
            return None
        slabs.append(dict(lo=tops[i][0], hi=tops[i][1], tree=tree, cells=cells))
        i += 1
    return slabs


def write_modules4(outsrc, batch, k, recf, idx, sigma, dd, R, slabs, NM, G):
    pfx = 'MUPOS1.EP.%s' % batch
    ns = '%s.R%d' % (pfx, k)
    d_ = os.path.join(outsrc, 'MUPOS1', 'EP', batch)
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
    leaves = [(j, lf) for j, (bx, cov) in enumerate(cells) for lf in cov]
    imps = ['SymTMMonoStage1V4', 'HVRK.HvDeadR5V2', 'MixTMKitsS128W1024V1', 'MixTMKitLokS128W1024V1', 'MUPOS1.WinEmitC2V1', NM['mod']]
    desc = ('piece-L record kill on the CUT program v2 of %s line %d sigma %d (%s chart), %s (%s), kit %s, KG scales %s,\n'
            '%d t-slabs / %d box cells / %d leaves (py/ea_emit_v4.py: per-slab box trees)' % (
                os.path.basename(recf), idx, sigma, 'huge' if R.huge else 'plain', PSL, NM['mod'], kit, ksl, len(slabs), len(cells),
                len(leaves)))
    files = []

    def pre(w, imports, doc):
        for im in imports:
            w('import %s' % im)
        w('')
        w('set_option autoImplicit false')
        w('set_option maxRecDepth 200000')
        w('set_option maxHeartbeats 0')
        w('set_option linter.unusedVariables false')
        w('')
        w(doc)
        w('')
        w(G2.OPENS)
        w('')
        w('namespace %s' % ns)
        w('')
        w('noncomputable section')
        w('')

    def post(w, axs):
        w('')
        w('end')
        w('')
        w('end %s' % ns)
        w('')
        for a_ in axs:
            w('#print axioms %s' % a_)

    def put(name, lines):
        with open(os.path.join(d_, name + '.lean'), 'x') as fo:
            fo.write('\n'.join(lines) + '\n')
        files.append('%s.%s' % (pfx, name))

    H = []
    pre(H.append, imps, '/-! %s.M%dH (py/ea_emit_v4.py): head of %s.M%d = recP and the box cells. %s. -/' % (pfx, k, pfx, k, desc))
    PV.rec_lean(H.append, 'recP', dd)
    for j, (bx, cov) in enumerate(cells):
        H.append('noncomputable def cell%d : BoxL := %s' % (j, EH.box_lean(bx)))
    post(H.append, [])
    put('M%dH' % k, H)
    packs = [list(range(q, min(q + PACK[0], len(leaves)))) for q in range(0, len(leaves), PACK[0])]
    for pk, idxs in enumerate(packs):
      w = []
      pre(w.append, ['%s.M%dH' % (pfx, k)], '/-! %s.M%dL%d (py/ea_emit_v4.py): leaf pack %d of %d of %s.M%d = leaves %d..%d of %d\n(%s). -/' % (
          pfx, k, pk, pk, len(packs), pfx, k, idxs[0], idxs[-1], len(leaves), '; '.join(
              'leaf %d: slab %d, cell %d, t [%d, %d] / 1024, %s' % (i, sl_of[leaves[i][0]], leaves[i][0], leaves[i][1]['t'][0], leaves[i][1]['t'][1],
                                                               ''.join(m[0] for m in leaves[i][1]['meth'])) for i in idxs)))
      W = w.append
      for i in idxs:
        j, lf = leaves[i]
        a, b = lf['t']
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
        W('theorem cok%d : SymTM.MonoS4.monoStage1B4 %s %s %s %s %s cell%d %s (%d : Int) (%d : Int) [] hs2_%d = true := by decide +kernel'
          % (i, kit, klok, PSL, hg, dP, j, ksl, tc, ht, i))
        W('theorem s1_%d : SymTM.MonoS4.Stage1SoundT4 %s %s %s cell%d hl%d %s (%d : Int) (%d : Int) :=' % (i, PSL, hg, dP, j, i, ksl, tc, ht))
        W('  SymTM.MonoS4.stage1Sound_aff4 %s %s %s %s %s %s cell%d hl%d %s (%d : Int) (%d : Int) [] hs2_%d cok%d hlit%d' % (
            kit, klok, PSL, WFL, hg, dP, j, i, ksl, tc, ht, i, i, i))
        W('theorem hlk%d : ∀ k ∈ MUPOS1.WPC2.slots2, (hl%d.lookup k).isSome = true := by decide +kernel' % (i, i))
        W('noncomputable def x%d : MUPOS1.WC3.WinTC2 :=' % i)
        W('  ⟨%d, %d, EBLab.HL2.litsX hl%d %s 54, EBLab.HL2.litsX hl%d %s 216, ((%d : ℚ) / (%d : ℚ))⟩' % (tc, ht, i, EN, i, EN, mn, 2 ** mk))
        W('theorem chk%d : MUPOS1.WPC2.chkC2 (EBLab.HL2.litsX hl%d %s) x%d.lw (RCF2.FMC.tloC x%d.tc x%d.ht) (RCF2.FMC.thiC x%d.tc x%d.ht)' % (
            i, i, EN, i, i, i, i, i))
        W('    x%d.mhi (%d : Int) (%d : Nat) = true := by decide +kernel' % (i, lf['Sn'], lf['Sk']))
        W('theorem win%d : MUPOS1.WC3.winOKW2 (1 / 100) x%d = true := by decide +kernel' % (i, i))
        W('theorem ok%d : MUPOS1.WPC2.TCellOKC2 %s %s %s %s cell%d %s x%d hl%d (%d : Int) (%d : Nat) ∧' % (
            i, EN, FN, hg, dP, j, kargs, i, i, lf["Sn"], lf["Sk"]))
        W('    MUPOS1.WC3.winOKW2 (1 / 100) x%d = true :=' % i)
        W('  ⟨⟨s1_%d, hlk%d, rfl, rfl, chk%d⟩, win%d⟩' % (i, i, i, i))
      post(W, ['%s.ok%d' % (ns, i) for i in idxs])
      put('M%dL%d' % (k, pk), w)
    A = []
    pre(A.append, ['%s.M%dL%d' % (pfx, k, pk) for pk in range(len(packs))], '/-! %s.M%d (py/ea_emit_v4.py; head M%dH, leaf packs M%dL*): %s. -/' % (
        pfx, k, k, k, desc))
    W = A.append
    pos, first = 0, []
    for j, (bx, cov) in enumerate(cells):
        first.append(pos)
        W('noncomputable def cs%d : List MUPOS1.WEC2.Ent := [%s]' % (j, ', '.join('(x%d, hl%d, (%d : Int), (%d : Nat))' % (
            pos + q, pos + q, cov[q]['Sn'], cov[q]['Sk']) for q in range(len(cov)))))
        pos += len(cov)
    sl_txt = []
    for si, S in enumerate(slabs):
        js = [j for j in range(len(cells)) if sl_of[j] == si]
        sl_txt.append('⟨%d, %d, %s, [%s]⟩' % (S['lo'] * 2 ** 70, S['hi'] * 2 ** 70, S['tree'], ', '.join('(cell%d, cs%d)' % (j, j) for j in js)))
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
    W('/-- **the piece-L window kill of the record** (cut program v2, %d t-slabs) -/' % len(slabs))
    W('theorem kill (η0 : ℝ) : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox %s %s ∩ MUPOS1.RRR.Wn η0 (1 / 100)) :=' % (hg, dP))
    W('  MUPOS1.WEC2.recKillC2_slabs %s %s %s %s %s %s %s %s η0 (1 / 100) slabs chainS leavesS covS' % (
        EN, FN, NM["ok"], NM["in"], NM["out"], hg, dP, kargs))
    W('    (%s)' % outer)
    post(W, ['%s.kill' % ns])
    put('M%d' % k, A)
    return files, ns


def main():
    a = sys.argv[1:]
    lifts, batch, outsrc, outman, pj, pmod, psuf = a[:7]
    G, wrel, tmaxd, maxd, maxevals = (int(v) for v in a[7:12])
    shard, nsh = (int(a[12].split('/')[0]), int(a[12].split('/')[1])) if len(a) > 12 and '/' in a[12] else (0, 1)
    twin_only = 'TWIN_ONLY' in a[12:]
    NM = dict(mod=pmod, psl='MUPOS1.PT.progR_%s' % psuf, wfl='MUPOS1.PT.wf_%s' % psuf, E='MUPOS1.PT.E_%s' % psuf, F='MUPOS1.PT.F_%s' % psuf,
              ok='MUPOS1.PT.ok_%s' % psuf, **{'in': 'MUPOS1.PT.in_%s' % psuf, 'out': 'MUPOS1.PT.out_%s' % psuf})
    BB.LABELS[0] = True
    BB.HT_PLUS[0] = 0
    P = EV2.load_prog(pj, G)
    R5.use_prog(EM.JK + 'r5hkprog_V1.json', R5.LAY5, 94)
    HM.RCP2 = True
    steps_hk = HM.r3_steps()
    man = open(outman, 'a')
    k = int(os.environ.get('MUPOS_K0', '0')) - 1   # record index offset (per-record programs: one-row LIFTS, unique M<k> names)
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
        row = dict(path=path, idx=idx, sigma=sigma, tag=f[3:], batch=batch, k=k, prog=os.path.basename(pj), G=G, emitter='ea_emit_v4')
        if dd.get("rot") == 1:
            row.update(status='skip_chart')
            man.write(json.dumps(row) + '\n')
            man.flush()
            continue
        R = EM.Rec()
        R.huge = dd.get("chart", "plain") == "huge"
        D = TP.record(dd, bool(sigma), False)
        R.D = D
        R.d = dict(pc=list(D['pc']), h=list(D['h']), rR=list(D['rR']), rI=list(D['rI']),
                   P=[[(p_, q_, v) for (p_, q_), v in D['P'][j].items()] for j in range(12)])
        per = PV.rec_stage1(D, R.huge, steps_hk, 4)
        if per is None:
            row.update(status='nostage1')
            man.write(json.dumps(row) + '\n')
            man.flush()
            continue
        R.ks = per[3]
        st = dict(evals=0, secs=0.0)
        root = ([int(x) for x in D['pc'][:2]], [int(x) for x in D['h'][:2]])
        slabs = slab_cover(P, R, root, wrel, tmaxd, maxd, st, maxevals)
        CACHE.clear()
        nl = sum(len(c[1]) for S in (slabs or []) for c in S['cells'])
        row.update(status='pass' if slabs is not None else 'fail', huge=R.huge, ks=list(R.ks), evals=st['evals'],
                   twin_secs=round(st['secs'], 1), nslabs=len(slabs or []), ncells=sum(len(S['cells']) for S in (slabs or [])),
                   nleaves=nl, slabs=[[S['lo'], S['hi'], len(S['cells']), sum(len(c[1]) for c in S['cells']), S['tree']] for S in (slabs or [])],
                   root_fail_tops=st.get('root_fail_tops', []), slab_fail=st.get('slab_fail'), fails=st.get('fails', [])[-6:])
        if slabs is not None and not twin_only:
            files, ns = write_modules4(outsrc, batch, k, path, idx, sigma, dd, R, slabs, NM, G)
            row.update(modules=files, kill='%s.kill' % ns)
        row['secs'] = round(time.time() - t0, 1)
        man.write(json.dumps(row) + '\n')
        man.flush()
        print('%s:%d:%d %s slabs %d leaves %d evals %d (%.1f s)' % (os.path.basename(path), idx, sigma, row['status'], row['nslabs'], nl,
                                                                    st['evals'], row['secs']), flush=True)
    man.close()


if __name__ == '__main__':
    main()

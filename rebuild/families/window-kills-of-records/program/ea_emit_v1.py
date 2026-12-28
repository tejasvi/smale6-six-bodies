#!/usr/bin/env python3
"""ea_emit_v1.py:
MUPOS1.WinProdEAV1 / WinEmitV1): per record a box tree (whole box first, quad split on failure), per box cell a t-cover of
[1, sqrt 19] (t-cells of relative width 1 / WREL from t = 1, bisected up to TMAXD times on failure), per (cell, t-cell) one leaf:
    X.akvalues of frontM then of the RESCALED program JSON) with hull slots = MUPOS1.WPE.eaSlots;
  * leaf test = EXACT twin of MUPOS1.WPE.eaAll (EBLab.HL2.litsX hl E) lw (thiC tc ht) mhi (Fractions on HL2.rlxOf literals) and of
    MUPOS1.WC3.winOKW2 (1/100) x, with mhi = (1/100) hi(msum) / ((1 + tlo^2) lo(m5)) rounded UP to a dyadic (2^-k, ~60 bits);
  * Lean (SPLIT): head module (recP, cells), one module per leaf (hs2 / hl / hlit / cok monoStage1B4 decide / s1 stage1Sound_aff4 /
    hlk / x WinTC2 / chk eaAll decide / win winOKW2 decide / ok = TCellOKEA and winOKW2), assembly module (cs per cell, covAll,
    pairsP, leavesP, kill = MUPOS1.WEM.recKillEA_pairs): RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox false dP ∩ MUPOS1.RRR.Wn η0 (1/100)).
usage: ea_emit_v1.py RECS.jsonl SPEC BATCH OUTSRC OUTMAN PROGJSON PMOD PSUF G WREL TMAXD MAXD [MAXEVALS] [TWIN_ONLY]
SPEC = comma list idx:sigma (0-based lines of RECS); PMOD / PSUF = program-table module of py/ea_progmod_v1.py (MUPOS1.PT.progR_<PSUF>,
E_ / F_ / ok_ / in_ / out_ / wf_<PSUF>). Plain chart records only (FRAME plain)."""
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr

sys.set_int_max_str_digits(0)
import gen_ebcell_v1 as GC  # noqa: E402
import gen_ebcell_v2 as G2  # noqa: E402
import ebaff_batch_v1 as BB  # noqa: E402

PV, TP, EH, T, X, M1, M2 = BB.PV, BB.TP, BB.EH, BB.T, BB.X, BB.M1, BB.M2
R5, HM = PV.R5, PV.HM
JK = (__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/')
SC69 = 2 ** 69
ETA1 = Fr(1, 100)
TLO0, THI0 = int(os.environ.get("EA_TLO", "1024")), int(os.environ.get("EA_THI", "4464"))   # t in [1, 4464/1024], 4464^2 >= 19 * 1024^2
PARTIAL = os.environ.get("EA_PARTIAL", "0") == "1"   # TEST ONLY: t-range [EA_TLO, EA_THI], head + leaf modules, NO assembly
EATAB = [(277, 303), (277, 332), (346, 372), (346, 401), (419, 445), (419, 474), (488, 514), (488, 543), (561, 587), (561, 616),
         (630, 656), (630, 685)]
EASLOTS = [277, 346, 419, 488, 561, 630, 303, 332, 372, 401, 445, 474, 514, 543, 587, 616, 656, 685, 54, 251]
BRN = ['z0pp', 'z0pm', 'z0mp', 'z0mm', 'z1pp', 'z1pm', 'z1mp', 'z1mm', 'z2pp', 'z2pm', 'z2mp', 'z2mm']
INF = float('inf')


def rlx(E, x):
    """EBLab.HL2.rlxOf E x, x = ((cr, rr), (ci, ri)) at 2^80 of P' -> (cr, ci, e, rr, ri, f)"""
    (cr, rr), (ci, ri) = x
    rr, ri = max(rr, 0), max(ri, 0)
    if E <= 80:
        return (cr, ci, 80 - E, rr, ri, 80 - E)
    m = 2 ** (E - 80)
    return (cr * m, ci * m, 0, rr * m, ri * m, 0)


def rhi(r):
    """EBLab.FC4.RLx.hi"""
    return Fr(abs(r[0]) + abs(r[1]), 2 ** r[2]) + Fr(r[3] + r[4], 2 ** r[5])


def rlo(r):
    """EBLab.FC4.RLx.lo"""
    return max(Fr(abs(r[0]), 2 ** r[2]) - Fr(r[3], 2 ** r[5]), Fr(abs(r[1]), 2 ** r[2]) - Fr(r[4], 2 ** r[5]))


def dyadic_up(m, bits=60):
    """smallest n / 2^k >= m with k = max(0, bits - floor(log2 m))"""
    assert m > 0
    k = max(0, bits - (m.numerator.bit_length() - m.denominator.bit_length()))
    n = -((-m.numerator * 2 ** k) // m.denominator)
    return Fr(n, 2 ** k), n, k


def ea_all(L, lw, thi, mhi):
    """exact twin of MUPOS1.WPE.eaAll L lw thi mhi -> (pass, worst ratio lhs / lo(BN)^3, per-branch ratios)"""
    hw4 = rhi(lw) ** 4
    pm = (1 + thi ** 2) ** 3 * mhi ** 3 + (thi ** 3 + thi ** 5) * mhi ** 4
    ok, worst, rs = True, 0.0, []
    for kN, kD in EATAB:
        loN, loD = rlo(L[kN]), rlo(L[kD])
        if not (loN > 0 and loD > 0):
            ok = False
            rs.append(INF)
            continue
        lhs = rhi(L[kD]) ** 3 * hw4 * pm
        r = lhs / loN ** 3
        rs.append(float(r))
        if not lhs < loN ** 3:
            ok = False
        worst = max(worst, float(r))
    return ok, (worst if ok else INF), rs


def win_ok(tc, ht, lw, lms, mhi):
    """exact twin of MUPOS1.WC3.winOKW2 (1/100) x"""
    tlo = Fr(tc - ht, 2 ** 80)
    return 0 <= ht <= tc and rlo(lw) > 0 and ETA1 * rhi(lms) <= mhi * ((1 + tlo ** 2) * rlo(lw))


class Rec:
    pass


def eval_leaf(R, box, tcell):
    a, b = tcell
    tc, ht = (a + b) * SC69, (b - a) * SC69
    assert tc == (a + b) * BB.SC80 // 2048 and ht == (b - a) * BB.SC80 // 2048
    o = [box[0][0] - R.D['pc'][0], box[0][1] - R.D['pc'][1]]
    hb = [box[1][0], box[1][1]]
    O = X.AffOps(R.K, M2.radM2(R.K, R.d))
    env = BB.env3(R.K, R.d, o, hb, R.ks, tcell)
    if env is None:
        return None, 'noenv'
    regs1, f1 = X.akvalues(O, env, M1.frontM(False))
    env2 = [X.tget(O, regs1, r) for r in M1.outsM(False)[:24]]
    regs2, f2 = X.akvalues(O, env2, R.prog)
    if not (f1 and f2):
        return None, 'flags %s %s' % (f1, f2)
    hs2, lits = [], {}
    for s_ in EASLOTS:
        r = R.regOf[s_]
        hd = (r,) + tuple(M2.hull_data2(R.K, O.collapse(X.tget(O, regs2, r))))
        hs2.append(hd)
        lits[s_] = M2.lit_of2(R.K.S, s_, hd)
    L = {s: rlx(R.Es.get(s, 0), (v[1], v[2])) for s, v in lits.items()}
    lw, lms = L[54], L[251]
    tlo = Fr(a, 1024)
    if not rlo(lw) > 0:
        return None, 'lo(m5) <= 0'
    mhi, mn, mk = dyadic_up(ETA1 * rhi(lms) / ((1 + tlo ** 2) * rlo(lw)))
    if not win_ok(tc, ht, lw, lms, mhi):
        return None, 'winOKW2 twin false'
    ok, worst, rs = ea_all(L, lw, Fr(b, 1024), mhi)
    lf = dict(box=box, t=(a, b), tc=tc, ht=ht, hs2=hs2, lits=lits, mhi=(mn, mk), worst=worst, rs=rs)
    return (lf if ok else None), ('ok %.3e' % worst if ok else 'fail ' + ' '.join('%.2g' % x for x in rs))


def tcover(R, box, wrel, tmaxd, st, maxevals):
    """t-cover of [TLO0, THI0] for one box: list of leaves or None"""
    cells = []
    a = TLO0
    while a < THI0:
        b = min(THI0, a + max(1, a // wrel))
        cells.append((a, b))
        a = b
    out = []

    def rec(tcell, td):
        if st['evals'] >= maxevals:
            return False
        st['evals'] += 1
        t0 = time.time()
        lf, msg = eval_leaf(R, box, tcell)
        st['secs'] += time.time() - t0
        print('    box %s t %d:%d td %d %s (%.1f s, evals %d)' % (box[1], tcell[0], tcell[1], td, msg, time.time() - t0, st['evals']),
              flush=True)
        if lf is not None:
            out.append(lf)
            return True
        if td < tmaxd and tcell[1] - tcell[0] >= 2:
            m = (tcell[0] + tcell[1]) // 2
            return rec((tcell[0], m), td + 1) and rec((m, tcell[1]), td + 1)
        return False
    for c in cells:
        if not rec(c, 0):
            return None
    return out


def halves(box, dd):
    """ea_emit_v1.py: part of the program"""
    c, w = list(box[0]), list(box[1])
    hl = w[dd] // 2
    lc, lw, rc, rw = list(c), list(w), list(c), list(w)
    lc[dd], lw[dd] = c[dd] - w[dd] + hl, hl
    rc[dd], rw[dd] = c[dd] + hl, w[dd] - hl
    return (lc, lw), (rc, rw)


def box_rec(R, box, bd, maxd, wrel, tmaxd, st, maxevals, cells):
    """box-outer tree: returns the Lean tree string or None; cells gets (box, leaves) in leafBoxes order"""
    cov = tcover(R, box, wrel, tmaxd, st, maxevals)
    if cov is not None:
        cells.append((box, cov))
        return 'MinkALeaf.Tr.lf'
    if bd >= maxd:
        return None
    L, Rr = halves(box, 0)
    LL, LR = halves(L, 1)
    RL, RR = halves(Rr, 1)
    sub = []
    for bx in (LL, LR, RL, RR):
        s = box_rec(R, bx, bd + 1, maxd, wrel, tmaxd, st, maxevals, cells)
        if s is None:
            return None
        sub.append(s)
    return '(MinkALeaf.Tr.nd 0 (MinkALeaf.Tr.nd 1 %s %s) (MinkALeaf.Tr.nd 1 %s %s))' % tuple(sub)


def write_modules(outsrc, batch, k, recf, idx, sigma, dd, R, tree, cells, NM):
    pfx = 'MUPOS1.EP.%s' % batch
    ns = '%s.R%d' % (pfx, k)
    d_ = os.path.join(outsrc, 'MUPOS1', 'EP', batch)
    os.makedirs(d_, exist_ok=True)
    sig = 'true' if sigma else 'false'
    dP = '(HVRK.HC.dL recP %s false)' % sig
    kit, klok = 'MixTMKitsS128W1024.K%d' % R.G, 'MixTMKitsS128W1024.K%d_lok' % R.G
    PSL, WFL, EN, FN = NM['psl'], NM['wfl'], NM['E'], NM['F']
    ksl = '(%d, %d, %d)' % tuple(R.ks)
    kargs = '%d %d %d' % tuple(R.ks)
    leaves = [(j, lf) for j, (bx, cov) in enumerate(cells) for lf in cov]
    imps = ['SymTMMonoStage1V4', 'HVRK.HvDeadR5V2', 'MixTMKitsS128W1024V1', 'MixTMKitLokS128W1024V1', 'MUPOS1.WinEmitV1', NM['mod']]
    desc = ('piece-L record kill (small-M0 E_A bound) of %s line %d sigma %d (plain chart), rescaled monoI program %s (%s), kit %s,\n'
            'KG scales %s, %d box cells / %d leaves' % (os.path.basename(recf), idx, sigma, PSL, NM['mod'], kit, ksl, len(cells), len(leaves)))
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
        fn = os.path.join(d_, name + '.lean')
        with open(fn, 'x') as fo:
            fo.write('\n'.join(lines) + '\n')
        files.append('%s.%s' % (pfx, name))

    H = []
    pre(H.append, imps, '/-! %s.M%dH (generated by py/ea_emit_v1.py): head of %s.M%d = the record certificate `recP` and\nthe box cells. %s. -/' % (
        pfx, k, pfx, k, desc))
    PV.rec_lean(H.append, 'recP', dd)
    for j, (bx, cov) in enumerate(cells):
        H.append('noncomputable def cell%d : BoxL := %s' % (j, EH.box_lean(bx)))
    post(H.append, [])
    put('M%dH' % k, H)
    for i, (j, lf) in enumerate(leaves):
        a, b = lf['t']
        tc, ht = lf['tc'], lf['ht']
        mn, mk = lf['mhi']
        w = []
        pre(w.append, ['%s.M%dH' % (pfx, k)], '/-! %s.M%dL%d (generated by py/ea_emit_v1.py): leaf %d of %d of %s.M%d: cell %d, t-cell\n[%d, %d] / 1024, twin worst E_A ratio %.3e. -/' % (
            pfx, k, i, i, len(leaves), pfx, k, j, a, b, lf['worst']))
        W = w.append
        W('noncomputable def hs2_%d : List MixTMS.HullD := %s' % (i, EH.lst(['(%d, %s, %s, %d, %d, %d)' % (h[0], EH.il(h[1]), EH.il(h[2]), h[3], h[4], h[5])
                                                                         for h in lf['hs2']])))
        W('noncomputable def hl%d : List (Nat × (Int × Int) × (Int × Int)) := %s' % (i, EH.lst(
            ['((%d : Nat), (%s, %s), (%s, %s))' % (s_, EH.il(lf['lits'][s_][1][0]), EH.il(lf['lits'][s_][1][1]), EH.il(lf['lits'][s_][2][0]),
                                                   EH.il(lf['lits'][s_][2][1])) for s_ in EASLOTS])))
        W('theorem hlit%d : ∀ x ∈ hl%d, x.1 < 24 + %s.length ∧ ∃ dd ∈ hs2_%d, dd.1 = JK2KG.KC.regOf %s x.1 ∧' % (i, i, PSL, i, PSL))
        W('    SymTM.MonoS2.LitOfDM2 %s.S dd x := by' % kit)
        W('  unfold SymTM.MonoS2.LitOfDM2; decide +kernel')
        W('theorem cok%d : SymTM.MonoS4.monoStage1B4 %s %s %s false %s cell%d %s (%d : Int) (%d : Int) [] hs2_%d = true := by decide +kernel'
          % (i, kit, klok, PSL, dP, j, ksl, tc, ht, i))
        W('theorem s1_%d : SymTM.MonoS4.Stage1SoundT4 %s false %s cell%d hl%d %s (%d : Int) (%d : Int) :=' % (i, PSL, dP, j, i, ksl, tc, ht))
        W('  SymTM.MonoS4.stage1Sound_aff4 %s %s %s %s false %s cell%d hl%d %s (%d : Int) (%d : Int) [] hs2_%d cok%d hlit%d' % (
            kit, klok, PSL, WFL, dP, j, i, ksl, tc, ht, i, i, i))
        W('theorem hlk%d : ∀ k ∈ MUPOS1.WPE.eaSlots, (hl%d.lookup k).isSome = true := by decide +kernel' % (i, i))
        W('noncomputable def x%d : MUPOS1.WC3.WinTC2 :=' % i)
        W('  ⟨%d, %d, EBLab.HL2.litsX hl%d %s 54, EBLab.HL2.litsX hl%d %s 251, ((%d : ℚ) / (%d : ℚ))⟩' % (tc, ht, i, EN, i, EN, mn, 2 ** mk))
        W('theorem chk%d : MUPOS1.WPE.eaAll (EBLab.HL2.litsX hl%d %s) x%d.lw (RCF2.FMC.thiC x%d.tc x%d.ht) x%d.mhi = true := by' % (
            i, i, EN, i, i, i, i))
        W('  decide +kernel')
        W('theorem win%d : MUPOS1.WC3.winOKW2 (1 / 100) x%d = true := by decide +kernel' % (i, i))
        W('theorem ok%d : MUPOS1.WPE.TCellOKEA JK2KG.EBT2V1.rootProg %s %s false %s cell%d %s x%d hl%d ∧' % (i, EN, FN, dP, j, kargs, i, i))
        W('    MUPOS1.WC3.winOKW2 (1 / 100) x%d = true :=' % i)
        W('  ⟨⟨s1_%d, hlk%d, rfl, rfl, chk%d⟩, win%d⟩' % (i, i, i, i))
        post(W, ['%s.ok%d' % (ns, i)])
        put('M%dL%d' % (k, i), w)
    if PARTIAL:
        return files, ns
    A = []
    pre(A.append, ['%s.M%dL%d' % (pfx, k, i) for i in range(len(leaves))], '/-! %s.M%d (generated by py/ea_emit_v1.py; head M%dH, leaves\nM%dL0 .. M%dL%d): %s. -/' % (
        pfx, k, k, k, k, len(leaves) - 1, desc))
    W = A.append
    pos = 0
    for j, (bx, cov) in enumerate(cells):
        W('noncomputable def cs%d : List (MUPOS1.WC3.WinTC2 × HVRK.TS.HullLit) := [%s]' % (j, ', '.join('(x%d, hl%d)' % (pos + q, pos + q) for q in range(len(cov)))))
        pos += len(cov)
    W('noncomputable def pairsP : List (BoxL × List (MUPOS1.WC3.WinTC2 × HVRK.TS.HullLit)) := [%s]' % ', '.join(
        '(cell%d, cs%d)' % (j, j) for j in range(len(cells))))
    W('theorem leavesP : MinkALeaf.leafBoxes %s (HVRK.TS.recBox %s) = pairsP.map Prod.fst := by decide +kernel' % (tree, dP))
    W('theorem covAll : ∀ q ∈ pairsP, MUPOS1.LC.coverFromL (2 ^ 80) ((q.2.map Prod.fst).map fun x => (x.tc, x.ht)) = true := by')
    W('  decide +kernel')
    hc = 'MUPOS1.WEM.allP_nil'
    pos = len(leaves)
    for j in reversed(range(len(cells))):
        n = len(cells[j][1])
        pos -= n
        inner = 'MUPOS1.WEM.allP_nil'
        for q in reversed(range(n)):
            inner = 'MUPOS1.WEM.allP_cons ok%d (%s)' % (pos + q, inner)
        hc = 'MUPOS1.WEM.allP_cons (%s) (%s)' % (inner, hc)
    W('/-- **the piece-L window kill of the record** (small-M0 E_A bound on the rescaled monoI stage 1) -/')
    W('theorem kill (η0 : ℝ) : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox false %s ∩ MUPOS1.RRR.Wn η0 (1 / 100)) :=' % dP)
    W('  MUPOS1.WEM.recKillEA_pairs %s %s %s %s %s false %s %s η0 (1 / 100) %s pairsP leavesP covAll' % (
        EN, FN, NM['ok'], NM['in'], NM['out'], dP, kargs, tree))
    W('    (%s)' % hc)
    post(W, ['%s.kill' % ns])
    put('M%d' % k, A)
    return files, ns


def main():
    a = sys.argv[1:]
    recf, spec, batch, outsrc, outman, pj, pmod, psuf = a[:8]
    G, wrel, tmaxd, maxd = int(a[8]), int(a[9]), int(a[10]), int(a[11])
    maxevals = int(a[12]) if len(a) > 12 else 400
    twin_only = len(a) > 13 and a[13] == 'TWIN_ONLY'
    NM = dict(mod=pmod, psl='MUPOS1.PT.progR_%s' % psuf, wfl='MUPOS1.PT.wf_%s' % psuf, E='MUPOS1.PT.E_%s' % psuf, F='MUPOS1.PT.F_%s' % psuf,
              ok='MUPOS1.PT.ok_%s' % psuf, **{'in': 'MUPOS1.PT.in_%s' % psuf, 'out': 'MUPOS1.PT.out_%s' % psuf})
    BB.LABELS[0] = True
    BB.HT_PLUS[0] = 0
    pr = json.load(open(pj))
    outs = {k_: int(v) for k_, v in pr['outputs'].items()}
    assert outs['m5'] == 54 and outs['msum'] == 251, (outs.get('m5'), outs.get('msum'))
    for (kN, kD), nm in zip(EATAB, BRN):
        assert outs['BD_' + nm] == kD, (nm, outs['BD_' + nm], kD)
    names = {int(s['slot']): s['name'] for s in pr['steps']}
    for kN, kD in EATAB:
        assert names[kN].endswith('_BN'), (kN, names[kN])
    R = Rec()
    R.G = G
    R.K = T.mk_kit(G, 128, 1024)
    R.prog, R.regOf = GC.kc_compile([(s['kind'], s['x']) for s in pr['steps']])
    R.Es = {int(s): int(v) for s, v in pr['slot_exponents'].items()}
    R5.use_prog(JK + 'r5hkprog_V1.json', R5.LAY5, 94)
    HM.RCP2 = True
    steps_hk = HM.r3_steps()
    recs = open(recf).read().split('\n')
    man = open(outman, 'a')
    for k, sp in enumerate(spec.split(',')):
        idx, sigma = (int(v) for v in sp.split(':'))
        t0 = time.time()
        dd = json.loads(recs[idx])
        huge = dd.get('chart', 'plain') == 'huge'
        row = dict(recs=recf, idx=idx, sigma=sigma, batch=batch, k=k, prog=os.path.basename(pj), G=G, wrel=wrel, tmaxd=tmaxd, maxd=maxd)
        if huge:
            row.update(status='skip_huge')
            man.write(json.dumps(row) + '\n')
            man.flush()
            continue
        D = TP.record(dd, bool(sigma), False)
        R.D = D
        R.d = dict(pc=list(D['pc']), h=list(D['h']), rR=list(D['rR']), rI=list(D['rI']),
                   P=[[(p_, q_, v) for (p_, q_), v in D['P'][j].items()] for j in range(12)])
        per = PV.rec_stage1(D, False, steps_hk, 4)
        kslist = ([per[3]] if per is not None else []) + [[2 ** (80 - e) for e in esc] for esc in PV.ESC]
        print('rec %d:%d start (own stage 1 %s)' % (idx, sigma, per is not None), flush=True)
        best = None
        for ks in kslist[:2]:
            R.ks = ks
            st = dict(evals=0, secs=0.0)
            cells = []
            root = ([int(x) for x in D['pc'][:2]], [int(x) for x in D['h'][:2]])
            tree = box_rec(R, root, 0, maxd, wrel, tmaxd, st, maxevals, cells)
            cand = dict(ok=tree is not None, ks=list(ks), tree=tree, cells=cells, st=dict(st))
            if best is None or (cand['ok'] and not best['ok']):
                best = cand
            if cand['ok']:
                break
        R.ks = best['ks']
        nl = sum(len(c[1]) for c in best['cells'])
        row.update(status='pass' if best['ok'] else 'fail', ks=best['ks'], evals=best['st']['evals'], twin_eval_secs=round(best['st']['secs'], 1),
                   ncells=len(best['cells']), nleaves=nl, tree=best['tree'],
                   leaves=[dict(box=[list(map(str, c[0][0])), list(map(str, c[0][1]))], t=list(lf['t']), worst=lf['worst'], mhi=[str(lf['mhi'][0]), lf['mhi'][1]])
                           for c in best['cells'] for lf in c[1]])
        if best['ok'] and not twin_only:
            files, ns = write_modules(outsrc, batch, k, recf, idx, sigma, dd, R, best['tree'], best['cells'], NM)
            row.update(modules=files, kill='%s.kill' % ns)
        row['secs'] = round(time.time() - t0, 1)
        man.write(json.dumps(row) + '\n')
        man.flush()
        print('rec %d:%d %s cells %d leaves %d evals %d (%.1f s)' % (idx, sigma, row['status'], row['ncells'], nl, row['evals'], row['secs']),
              flush=True)
    man.close()


if __name__ == '__main__':
    main()

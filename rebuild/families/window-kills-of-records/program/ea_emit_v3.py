#!/usr/bin/env python3
"""ea_emit_v3.py:
frame, = ea_emit_v2's twin (per-branch eaB, zeta = 1 cone on t-cells touching 1, segment test above with a DYADIC S = Sn / 2^Sk) plus
the Lean emission (SPLIT modules):
  head  MUPOS1.EP.<BATCH>.M<k>H : recP, cells;
  leaf  MUPOS1.EP.<BATCH>.M<k>L<i> : hs2 / hl / hlit / cok (monoStage1B4 on MUPOS1.PT.progR_<PSUF>) / s1 (stage1Sound_aff4) /
        hlk (slots2) / x (WinTC2) / chk (MUPOS1.WPC2.chkC2 ... Sn Sk) / win (winOKW2 1/100) / ok (TCellOKC2 ∧ winOKW2);
  asm   MUPOS1.EP.<BATCH>.M<k> : one slab [2^80, 4464 * 2^70] (MUPOS1.WEC2.SlabE: tree + (cell, entries) table), chain / leaves /
        cover by decide +kernel, kill := MUPOS1.WEC2.recKillC2_slabs : RestBoxKillAll (F2FRecBox false dP ∩ Wn η0 (1/100)).
usage: ea_emit_v3.py LIFTS.tsv BATCH OUTSRC OUTMAN PROGJSON PMOD PSUF G WREL TMAXD MAXD MAXEVALS [SHARD/NSH] [TWIN_ONLY]"""
import json
import os
import sys
import time
from fractions import Fraction as Fr

sys.set_int_max_str_digits(0)
import ea_emit_v2 as EV2  # noqa: E402

EM = EV2.EM
BB, PV, TP, T, X, M1, M2, GC, R5, HM, G2, EH = EM.BB, EM.PV, EM.TP, EM.T, EM.X, EM.M1, EM.M2, EM.GC, EM.R5, EM.HM, EM.G2, EM.EH
SLOTS2 = [224, 235, 248, 259, 272, 283, 228, 233, 239, 244, 252, 257, 263, 268, 276, 281, 287, 292, 54, 216, 302, 306, 310, 314]


def s_dyadic(tlo, thi, mhi, bits=60):
    """dyadic upper bound Sn / 2^Sk of S = mhi^3 (1+thi^2)((1+thi^2)^2 + thi^3 mhi) / (tlo^4 - 1)^3 (tlo > 1)"""
    S = (mhi ** 3 * (1 + thi ** 2) * ((1 + thi ** 2) ** 2 + thi ** 3 * mhi)) / (tlo ** 4 - 1) ** 3
    _, n, k = EM.dyadic_up(S, bits)
    return Fr(n, 2 ** k), n, k


TSET = set(range(8, 20))   # t (8) and label / rest inputs (11..19): the base never reads them (checked on the JSON)
CACHE = {}


def tdep_of(prog, tset=None):
    """per compiled instruction: does it depend (transitively) on an env input in tset (default TSET)?"""
    tset = TSET if tset is None else tset
    dep = []
    for ins in prog:
        t = ins[0]
        if t == "v":
            dep.append(ins[1] in tset)
        elif t in ("c", "d"):
            dep.append(False)
        elif t in ("a", "s", "m"):
            dep.append(dep[ins[1]] or dep[ins[2]])
        else:
            dep.append(dep[ins[1]])
    return dep


def akvalues_cached(O, env, prog, dep, base):
    """= symtm_exact_v1.akvalues, reusing base[0][i] for every instruction i that does not depend on TSET (base = (regs, flag) of
    an earlier run on the SAME box and KG scales); returns (regs, flag)"""
    if base is None:
        return X.akvalues(O, env, prog)
    bregs, bflag = base
    regs, flag = [], bflag
    for i, ins in enumerate(prog):
        if not dep[i]:
            regs.append(bregs[i])
            continue
        t = ins[0]
        g = lambda j: X.tget(O, regs, j)
        if t == "v":
            r = env[ins[1]] if 0 <= ins[1] < len(env) else O.zero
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
            flag = flag and O.invOK(a_)
            r = O.inv(a_)
        elif t == "j":
            r = O.cnj(g(ins[1]))
        elif t == "r":
            a_ = g(ins[1])
            flag = flag and O.sqrtOK(a_)
            r = O.sqrt(a_)
        else:
            raise ValueError(t)
        regs.append(r)
    return regs, flag


def eval_leaf3(P, R, box, tcell):
    """= EV2.eval_leaf with the segment bound replaced by the dyadic Sn / 2^Sk the Lean check uses; returns (leaf, msg)"""
    a, b = tcell
    tc, ht = (a + b) * EM.SC69, (b - a) * EM.SC69
    o = [box[0][0] - R.D['pc'][0], box[0][1] - R.D['pc'][1]]
    O = X.AffOps(P.K, M2.radM2(P.K, R.d))
    env = BB.env3(P.K, R.d, o, [box[1][0], box[1][1]], R.ks, tcell)
    if env is None:
        return None, 'noenv'
    regs1, f1 = X.akvalues(O, env, M1.frontM(R.huge))
    env2 = [X.tget(O, regs1, r) for r in M1.outsM(R.huge)[:24]]
    if not hasattr(P, "deps"):
        P.deps = {}
    if R.huge not in P.deps:
        depF = tdep_of(M1.frontM(R.huge))
        tin = set(j for j, r in enumerate(M1.outsM(R.huge)[:24]) if isinstance(r, int) and 0 <= r < len(depF) and depF[r])
        P.deps[R.huge] = tdep_of(P.prog, tin)
        print("base cache: program inputs depending on t / labels:", sorted(tin), "cached instructions", P.deps[R.huge].count(False), "of", len(P.deps[R.huge]), "huge", R.huge, flush=True)
    key = (id(R), tuple(box[0]), tuple(box[1]), tuple(R.ks))
    base = CACHE.get(key)
    regs2, f2 = akvalues_cached(O, env2, P.prog, P.deps[R.huge], base)
    if base is None:
        CACHE.clear()
        CACHE[key] = (regs2, f2) if f2 else None
    if not (f1 and f2):
        return None, 'flags %s %s' % (f1, f2)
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
        S, Sn, Sk = s_dyadic(tlo, thi, mhi)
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


def write_modules(outsrc, batch, k, recf, idx, sigma, dd, R, tree, cells, NM, G):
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
    leaves = [(j, lf) for j, (bx, cov) in enumerate(cells) for lf in cov]
    imps = ['SymTMMonoStage1V4', 'HVRK.HvDeadR5V2', 'MixTMKitsS128W1024V1', 'MixTMKitLokS128W1024V1', 'MUPOS1.WinEmitC2V1', NM['mod']]
    desc = ('piece-L record kill on the CUT program v2 of %s line %d sigma %d (plain chart), %s (%s), kit %s, KG scales %s,\n'
            '%d box cells / %d leaves (one t-slab)' % (os.path.basename(recf), idx, sigma, PSL, NM['mod'], kit, ksl, len(cells), len(leaves)))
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
    pre(H.append, imps, '/-! %s.M%dH (py/ea_emit_v3.py): head of %s.M%d = recP and the box cells. %s. -/' % (pfx, k, pfx, k, desc))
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
        pre(w.append, ['%s.M%dH' % (pfx, k)], '/-! %s.M%dL%d (py/ea_emit_v3.py): leaf %d of %d of %s.M%d: cell %d, t-cell [%d, %d] / 1024,\nmethods %s. -/' % (
            pfx, k, i, i, len(leaves), pfx, k, j, a, b, ''.join(m[0] for m in lf['meth'])))
        W = w.append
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
        post(W, ['%s.ok%d' % (ns, i)])
        put('M%dL%d' % (k, i), w)
    A = []
    pre(A.append, ['%s.M%dL%d' % (pfx, k, i) for i in range(len(leaves))], '/-! %s.M%d (py/ea_emit_v3.py; head M%dH, leaves M%dL*): %s. -/' % (
        pfx, k, k, k, desc))
    W = A.append
    pos = 0
    for j, (bx, cov) in enumerate(cells):
        W('noncomputable def cs%d : List MUPOS1.WEC2.Ent := [%s]' % (j, ', '.join('(x%d, hl%d, (%d : Int), (%d : Nat))' % (
            pos + q, pos + q, cov[q]['Sn'], cov[q]['Sk']) for q in range(len(cov)))))
        pos += len(cov)
    W('noncomputable def slabs : List MUPOS1.WEC2.SlabE := [⟨2 ^ 80, %d, %s, [%s]⟩]' % (
        4464 * 2 ** 70, tree, ', '.join('(cell%d, cs%d)' % (j, j) for j in range(len(cells)))))
    W('theorem chainS : MUPOS1.WSL.chainLH (2 ^ 80) (slabs.map fun S => (S.lo, S.hi)) = true := by decide +kernel')
    W('theorem leavesS : ∀ S ∈ slabs, MinkALeaf.leafBoxes S.tr (HVRK.TS.recBox %s) = S.P.map Prod.fst := by decide +kernel' % dP)
    W('theorem covS : ∀ S ∈ slabs, ∀ q ∈ S.P, MUPOS1.WSL.coverLH S.lo S.hi (q.2.map fun e => (e.1.tc, e.1.ht)) = true := by')
    W('  decide +kernel')
    inner_all = 'MUPOS1.WEM.allP_nil'
    pos = len(leaves)
    for j in reversed(range(len(cells))):
        n = len(cells[j][1])
        pos -= n
        inner = 'MUPOS1.WEM.allP_nil'
        for q in reversed(range(n)):
            inner = 'MUPOS1.WEM.allP_cons ok%d (%s)' % (pos + q, inner)
        inner_all = 'MUPOS1.WEM.allP_cons (%s) (%s)' % (inner, inner_all)
    W('/-- **the piece-L window kill of the record** (cut program v2, one t-slab) -/')
    W('theorem kill (η0 : ℝ) : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox %s %s ∩ MUPOS1.RRR.Wn η0 (1 / 100)) :=' % (hg, dP))
    W('  MUPOS1.WEC2.recKillC2_slabs %s %s %s %s %s %s %s %s η0 (1 / 100) slabs chainS leavesS covS' % (
        EN, FN, NM["ok"], NM["in"], NM["out"], hg, dP, kargs))
    W('    (MUPOS1.WEM.allP_cons (%s) MUPOS1.WEM.allP_nil)' % inner_all)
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
    EV2.eval_leaf = eval_leaf3   # the dyadic-S twin
    R5.use_prog(EM.JK + 'r5hkprog_V1.json', R5.LAY5, 94)
    HM.RCP2 = True
    steps_hk = HM.r3_steps()
    man = open(outman, 'a')
    k = -1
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
        row = dict(path=path, idx=idx, sigma=sigma, tag=f[3:], batch=batch, k=k, prog=os.path.basename(pj), G=G)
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
        cells = []
        root = ([int(x) for x in D['pc'][:2]], [int(x) for x in D['h'][:2]])
        tree = EV2.box_rec(P, R, root, 0, maxd, wrel, tmaxd, st, maxevals, cells)
        nl = sum(len(c[1]) for c in cells)
        row.update(status='pass' if tree is not None else 'fail', ks=list(R.ks), evals=st['evals'], twin_secs=round(st['secs'], 1),
                   ncells=len(cells), nleaves=nl, tree=tree, fails=st.get('fails', [])[:6])
        if tree is not None and not twin_only:
            files, ns = write_modules(outsrc, batch, k, path, idx, sigma, dd, R, tree, cells, NM, G)
            row.update(modules=files, kill='%s.kill' % ns)
        row['secs'] = round(time.time() - t0, 1)
        man.write(json.dumps(row) + '\n')
        man.flush()
        print('%s:%d:%d %s leaves %d evals %d (%.1f s)' % (os.path.basename(path), idx, sigma, row['status'], nl, st['evals'], row['secs']),
              flush=True)
    man.close()


if __name__ == '__main__':
    main()

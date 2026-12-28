#!/usr/bin/env python3
"""ea_emit_v5.py:
  head  M<k>H     : recP, ckN (= n, the first compiled instruction reading the dirty inputs 8 / 13 / 14), one cell def per DISTINCT box;
  box   M<k>B<u>  : ckSp<u> (the base registers the tail or the hull list reads, from the twin's base run on box u) and
                    boxOK<u> : SymTM.KC.boxCk4 K hK PSL huge dP cell<u> ks ckN (SymTM.KC.tmBOfSparse 24 (ckN - 24) ckSp<u>) = true;
  packs M<k>L<p>  : PACK leaves each (default 16), cok_i := SymTM.KC.monoStage1B4_of_ckpt .. cell<u> .. ckN (tmBOfSparse ..) hs2_i boxOK<u>
                    (by decide +kernel), the rest of the leaf as in v4 (s1 = stage1Sound_aff4 .. cok_i hlit_i; ok_i = TCellOKC2 ∧ winOKW2);
  asm   M<k>      : slabs / chainS / leavesS / covS / kill = MUPOS1.WEC2.recKillC2_slabs (unchanged).
Measured on the pilot (ckt181): box module 276 cpu_s; 4 leaves through the checkpoint 293 cpu_s in one module (old single leaf 280).
usage: ea_emit_v5.py LIFTS.tsv BATCH OUTSRC OUTMAN PROGJSON PMOD PSUF G WREL TMAXD MAXD MAXEVALS [SHARD/NSH] [TWIN_ONLY]
env: MUPOS_PACK (16), MUPOS_SPLIT (bin), MUPOS_CACHE_CAP (128), MUPOS_K0 (0), MUPOS_EP_PREFIX (MUPOS1.EP; module prefix + path under OUTSRC)."""
import json
import os
import sys
import time

sys.set_int_max_str_digits(0)
os.environ.setdefault('MUPOS_PACK', '16')
import ea_emit_v4 as EV4  # noqa: E402
import ckpt_tmb_v1 as CK  # noqa: E402

EV3, EV2, EM = EV4.EV3, EV4.EV2, EV4.EM
BB, PV, TP, T, X, M1, M2, GC, R5, HM, G2, EH = EM.BB, EM.PV, EM.TP, EM.T, EM.X, EM.M1, EM.M2, EM.GC, EM.R5, EM.HM, EM.G2, EM.EH
SLOTS2 = EV3.SLOTS2
SPC = {}   # (id(R), box centre, box half, ks) -> sparse base registers [(r, Aff)] for the checkpoint
_orig_eval = EV4.eval_leaf4


def eval_leaf5(P, R, box, tcell):
    """= EV4.eval_leaf4; after the call, record the checkpoint registers of the box from the LRU base entry (registers < ckn do not
    read the dirty inputs, so any t-cell's run gives them)"""
    res = _orig_eval(P, R, box, tcell)
    key = (id(R), tuple(box[0]), tuple(box[1]), tuple(R.ks))
    if key not in SPC:
        ent = EV4.CACHE.get(key)
        if ent is not None and ent[1]:
            regs2 = ent[0]
            SPC[key] = [(r, regs2[r]) for r in P.need]
    return res


EV4.eval_leaf4 = eval_leaf5   # tcover_cells calls eval_leaf4 by name


def write_modules5(outsrc, batch, k, recf, idx, sigma, dd, R, slabs, NM, G, P):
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
        if kb not in [tuple(map(tuple, b)) for b in ubox]:
            ubox.append(bx)
        u_of.append([tuple(map(tuple, b)) for b in ubox].index(kb))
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
            '%d t-slabs / %d box cells (%d distinct boxes) / %d leaves (py/ea_emit_v5.py: per-slab box trees, stage-1 checkpoint n = %d)' % (
                os.path.basename(recf), idx, sigma, 'huge' if R.huge else 'plain', PSL, NM['mod'], kit, ksl, len(slabs), len(cells),
                len(ubox), len(leaves), P.ckn))
    files = []
    tmbs = lambda u: '(SymTM.KC.tmBOfSparse 24 (ckN - 24) ckSp%d)' % u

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
    pre(H.append, imps, '/-! %s.M%dH (py/ea_emit_v5.py): head of %s.M%d = recP, ckN and the distinct box cells. %s. -/' % (
        pfx, k, pfx, k, desc))
    PV.rec_lean(H.append, 'recP', dd)
    H.append('def ckN : Nat := %d' % P.ckn)
    for u, bx in enumerate(ubox):
        H.append('noncomputable def cell%d : BoxL := %s' % (u, EH.box_lean(bx)))
    post(H.append, [])
    put('M%dH' % k, H)
    for u, bx in enumerate(ubox):
        B = []
        pre(B.append, ['%s.M%dH' % (pfx, k)], '/-! %s.M%dB%d (py/ea_emit_v5.py): stage-1 checkpoint of box cell%d of %s.M%d (%d base registers). -/' % (
            pfx, k, u, u, pfx, k, len(sps[u])))
        if not sps[u]:
            B.append('noncomputable def ckSp%d : List (Nat × SymTM.Aff) := []' % u)
        else:
            B.append('noncomputable def ckSp%d : List (Nat × SymTM.Aff) := [' % u)
            for q, (r, x) in enumerate(sps[u]):
                B.append('  ((%d : Nat), (%s : SymTM.Aff))%s' % (r, CK.lean_aff(x), ',' if q + 1 < len(sps[u]) else ']'))
        B.append('theorem boxOK%d : SymTM.KC.boxCk4 %s %s %s %s %s cell%d %s ckN %s = true := by decide +kernel' % (
            u, kit, klok, PSL, hg, dP, u, ksl, tmbs(u)))
        post(B.append, ['%s.boxOK%d' % (ns, u)])
        put('M%dB%d' % (k, u), B)
    PK = EV4.PACK[0]
    packs = [list(range(q, min(q + PK, len(leaves)))) for q in range(0, len(leaves), PK)]
    for pk, idxs in enumerate(packs):
        us = sorted(set(u_of[leaves[i][0]] for i in idxs))
        w = []
        pre(w.append, ['%s.M%dH' % (pfx, k)] + ['%s.M%dB%d' % (pfx, k, u) for u in us],
            '/-! %s.M%dL%d (py/ea_emit_v5.py): leaf pack %d of %d of %s.M%d = leaves %d..%d of %d (checkpoint boxes %s). -/' % (
                pfx, k, pk, pk, len(packs), pfx, k, idxs[0], idxs[-1], len(leaves), ', '.join('B%d' % u for u in us)))
        W = w.append
        for i in idxs:
            j, lf = leaves[i]
            u = u_of[j]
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
        post(W, ['%s.ok%d' % (ns, i) for i in idxs])
        put('M%dL%d' % (k, pk), w)
    A = []
    pre(A.append, ['%s.M%dL%d' % (pfx, k, pk) for pk in range(len(packs))], '/-! %s.M%d (py/ea_emit_v5.py; head M%dH, boxes M%dB*, leaf packs M%dL*): %s. -/' % (
        pfx, k, k, k, k, desc))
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
    P.ckn = CK.n_split(P.prog)
    P.need = CK.need_regs(P.prog, P.ckn, [P.regOf[s] for s in SLOTS2])
    print('checkpoint: n', P.ckn, 'need', len(P.need), P.need, flush=True)
    R5.use_prog(EM.JK + 'r5hkprog_V1.json', R5.LAY5, 94)
    HM.RCP2 = True
    steps_hk = HM.r3_steps()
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
        row = dict(path=path, idx=idx, sigma=sigma, tag=f[3:], batch=batch, k=k, prog=os.path.basename(pj), G=G, emitter='ea_emit_v5',
                   ckn=P.ckn)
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
        slabs = EV4.slab_cover(P, R, root, wrel, tmaxd, maxd, st, maxevals)
        nl = sum(len(c[1]) for S in (slabs or []) for c in S['cells'])
        row.update(status='pass' if slabs is not None else 'fail', huge=R.huge, ks=list(R.ks), evals=st['evals'],
                   twin_secs=round(st['secs'], 1), nslabs=len(slabs or []), ncells=sum(len(S['cells']) for S in (slabs or [])),
                   nleaves=nl, slabs=[[S['lo'], S['hi'], len(S['cells']), sum(len(c[1]) for c in S['cells']), S['tree']] for S in (slabs or [])],
                   root_fail_tops=st.get('root_fail_tops', []), slab_fail=st.get('slab_fail'), fails=st.get('fails', [])[-6:])
        if slabs is not None and not twin_only:
            files, ns = write_modules5(outsrc, batch, k, path, idx, sigma, dd, R, slabs, NM, G, P)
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

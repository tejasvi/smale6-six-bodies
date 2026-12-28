pass
import chart_gen_v4 as G
LAYN, LAYOK, LAYMOD = 'FRS1C5P.LAY_n3d6sc96s256', 'FRS1C5P.lay_ok6', 'FRS1C5P.LayP1d6V1'

def UNS(kk): return 'FRS1C5G.KindsUS%sV2' % kk if kk in ('00', '06', '18') else 'FRS1C5P.FactUS%s' % kk

def consts(kk, sub):
    if sub == 'K0':
        k = 'FRS1C5P.FactSingK0S%s' % kk
        return dict(kns=k, nko=10, n='F', su=k + '.sU', sf='FRS1C5P.FactSemK0S%s.sF' % kk, sk='FRS1C5P.FactSemK0S%s.sK' % kk, pin='pinK0', kind='c5K0KindRUP', kp='FRS1.Cell.CongrC5K0.hKPcK0RUP', dom='FRS1.Cell.CongrC5K0.hdomcK0RUP', gl='FRS1.Cell.GlueC5K0 FRS1C5P.GlueC5K0F', outs='outsK0', kval='kvalK0', fu='FP_U', fo='FO_U')
    if sub in ('Lb', 'Ls'):
        k = 'FRS1C5P.FactSingLS%s' % kk
        return dict(kns=k, nko=9, n=sub, su=k + '.sU_' + sub, sf='FRS1C5P.FactSemLS%s.sF_%s' % (kk, sub), sk='FRS1C5P.FactSemLS%s.sK_%s' % (kk, sub), pin='pinL', kind='c5%sKindRUP' % sub, kp='FRS1.Cell.CongrC5L.hKPc%sRUP' % sub, dom='FRS1.Cell.CongrC5L.hdomc%sRUP' % sub, gl='FRS1.Cell.GlueC5%s FRS1C5P.GlueC5%sF' % (sub, sub), outs='outs' + sub, kval='kval' + sub, fu='FP_U', fo='FO_U')
    return dict(kns='FRS1C5P.FactKS%s FRS1C5P.FactSingUS%s' % (kk, kk), nko=9, n='F', su='FRS1.Cell.InstC5U4S%s.sU' % kk if kk in ('00', '06', '18') else 'FRS1C5P.FactUS%s.sU' % kk, sf='FRS1C5P.FactSemS%s.sF' % kk, sk='FRS1C5P.FactSemS%s.sK' % kk, pin='pinU', kind='c5UKindRUP', kp='FRS1.Cell.CongrC5U.hKPcRUP', dom='FRS1.Cell.CongrC5U.hdomcRUP', gl='FRS1.Cell.GlueC5U', outs='outsU', kval='kvalU', fu=UNS(kk) + '.FP_U', fo=UNS(kk) + '.FO_U')

IMP = {'K0': ['FRS1C5P.FactSingK0S%sV1', 'FRS1C5P.FactSemK0S%sV1', 'FRS1C5P.GlueFactKLV1', 'FRS1CellC5G.CongrK0V1', 'FRS1C5.KillK0V1'],
       'L': ['FRS1C5P.FactSingLS%sV1', 'FRS1C5P.FactSemLS%sV1', 'FRS1C5P.GlueFactKLV1', 'FRS1CellC5G.CongrLV1', 'FRS1C5.KillLbV1', 'FRS1C5.KillLsV1']}

def imports(fam, kk):
    if fam == 'T2': return imports('U', kk) + ['C5SubK.FactKT2S%sV1' % kk, 'C5SubK.FactSemT2S%sV1' % kk, 'C5SubK.GlueUT2SV1', 'PKBR.C5T2V1']
    if fam == 'U': return ['FRS1C5P.FactSingUS%sV1' % kk, 'FRS1C5P.FactSemS%sV1' % kk, 'FRS1CellC5G.InstUS%sV4' % kk if kk in ('00', '06', '18') else 'FRS1C5P.FactUS%sV1' % kk, 'FRS1CellC5G.GlueUV1', 'FRS1CellC5G.CongrUV1', 'FRS1C5.KillUV1']
    return [m % kk if '%s' in m else m for m in IMP[fam]]

def ns(fam, tag, i): return 'FRS1.Cell.RecFact%s.%s.F%d' % (fam, tag, i)

def rec(out, mod, kk, leaves, facts):
    pass
    im = []
    for _, _, fam, _ in leaves:
        for m in imports(fam, kk):
            if m not in im: im.append(m)
    L = ['import ' + m for m in im + ['FRS1Cell.InstS%sAV1' % kk, LAYMOD, 'NECK1F.KitFV1', 'NECK1F.KitFZkV1', 'NECK1H.GlueOV1'] + facts[0]] + ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 1000000', 'set_option linter.all false', '',
         '/-! # %s (pkBridge2, py/c5_rec_v2.py): facts (`<leaf>F.dep_facts`) and record blocks in the signature of the C5 farms for the leaves %s (%d records).  Standard axioms only. -/' % (mod, ' '.join(q[1] for q in leaves), sum(len(q[3]) for q in leaves)), ''] + facts[1]
    pr = []
    for leafmod, tag, fam, recs in leaves: a, b = recs1(leafmod, tag, kk, fam, recs); L += a; pr += b
    G.w(out, mod, L + ['#print axioms %sF.dep_facts' % q[0] for q in leaves] + pr); return mod

def recs1_t2(leafmod, tag, kk, recs):
    pass
    L, pr = [], []; su = consts(kk, 'U')['su']
    for i, (cname, _, lv, sign) in enumerate(recs, 1):
        n = ns('U', tag, i); w = 'KE.mul (KE.out 11) (KE.conj (KE.out 12))'; at = 'KA.imNe (%s)' % w if sign > 0 else 'KA.imNe (KE.conj (%s))' % w
        L += ['section', 'namespace ' + n, '', '-- class %s (route T2)' % cname, 'open PTM PTMCore1 FRS1.Up FRS1.C5 FRS1C5P.FactKS%s FRS1C5P.FactSingUS%s FRS1C5P.FactKT2S%s %s FRS1.Cell.GlueE FRS1.Cell.GlueC5U FRS1.Cell.GlueC5UT2 PKBR.C5T2' % (kk, kk, kk, leafmod), '',
              'abbrev ly : Lay := ' + LAYN, 'noncomputable abbrev cS : UpSec := FRS1.Cell.InstS%sA.cS' % kk, 'noncomputable abbrev KU : Kind := KT2.getD (TS.getD 0 default).kind default', 'noncomputable abbrev tU : Tube := decTubeS ly (TS.getD 0 default)',
              'noncomputable abbrev KF : Kind := KT2.getD (TS.getD %d default).kind default' % i, 'noncomputable abbrev tF : Tube := decTubeS ly (TS.getD %d default)' % i, '',
              'theorem hD : TubeFactsDC ly CS HS KU tU KF tF :=', '  %sF.dep_facts %s (i := %d) (j := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)' % (leafmod, LAYOK, i),
              'theorem hm : KF.m = 6 := rfl', 'theorem hFPU : KU.FP = %s.FP_U := rfl' % UNS(kk), 'theorem hFOU : KU.FO = %s.FO_U := rfl' % UNS(kk), 'theorem hFPF : KF.FP = FP_F := rfl', 'theorem hFOF : KF.FO = FO_F := rfl', 'theorem hKPF : KF.KP = KP_FT2 := rfl',
              'theorem hKOF : KF.KO = KO_FT2 := rfl', 'theorem hKOlen : KO_FT2.length = 13 := rfl', 'theorem hG2 : tU.cen.length = 2 := by decide +kernel', 'theorem hcs : CS.length = 3 := rfl', 'theorem hmF : tF.cen.length = 6 := by decide +kernel']
        L += ['theorem at%d : KA.ge (KE.out %d) %d ∈ tF.atoms := by decide +kernel' % (k, k, lv[k]) for k in range(2, 11)] + ['theorem atT : %s ∈ tF.atoms := by decide +kernel' % at,
              'theorem hAT : ∀ i, 2 ≤ i → i < 11 → (∃ l, 0 < l ∧ KA.ge (KE.out i) l ∈ tF.atoms) ∨ SubNZ ly CS HS KU tU KF tF i := by', '  intro i h2 hi; interval_cases i'] + ['  · exact Or.inl ⟨_, by norm_num, at%d⟩' % k for k in range(2, 11)]
        L += ['theorem hTex1 {inBase : (ℕ → ℝ) → Prop} (hbox : ∀ P, inBase P → InBox ly.SC CS HS (pinU P)) :', '    ∀ P, inBase P → ∃ z, memTLq ly CS HS KU tU KF tF (pinU P) z ∧ (c5UKindRUP cS).zero P z :=',
              '  hTexRUP rfl hcs hm hG2 hFPU hFOU hFPF hFOF %s FRS1C5P.FactSemS%s.sF hD hbox' % (su, kk), 'noncomputable def recFZk (inBase : (ℕ → ℝ) → Prop) (memU : (ℕ → ℝ) → ℂ × ℂ → Prop)', '    (hLeaf : ∀ P, inBase P → InBox 96 CS HS (pinU P) ∧ 0 < pinU P 0 ∧ 0 < pinU P 1)',
              '    (hTin : ∀ P, inBase P → ∀ z, NECK1H.GlueOP.memTL ly CS HS KU tU KF tF (pinU P) z → memU P (ucInv_UP P (z 0, z 1))) :', '    NECK1F.RecFZk inBase (Rel_UP cS) ucInv_UP memU :=',
              '  %s cS inBase memU rfl hm hcs hG2 hmF hKPF hKOF hKOlen FRS1C5P.FactSemT2S%s.sKT hD hAT atT' % ('recFZkT2' if sign > 0 else 'recFZkT2n', kk), '    (hTex1 (fun P hP => (hLeaf P hP).1)) (fun P hP => (hLeaf P hP).2) hTin rfl',
              'noncomputable def recFZk0 (inBase : (ℕ → ℝ) → Prop)', '    (hLeaf : ∀ P, inBase P → InBox 96 CS HS (pinU P) ∧ 0 < pinU P 0 ∧ 0 < pinU P 1) :', '    NECK1F.RecFZk inBase (Rel_UP cS) ucInv_UP (fun _ _ => True) :=', '  recFZk inBase (fun _ _ => True) hLeaf (fun _ _ _ _ => trivial)', 'end ' + n, 'end', '']
        pr.append('#print axioms %s.recFZk0' % n)
    return L, pr

def recs1(leafmod, tag, kk, fam, recs):
    if fam == 'T2': return recs1_t2(leafmod, tag, kk, recs)
    L = []
    pr = []
    for i, (cname, sub, lv) in enumerate(recs, 1):
        c = consts(kk, sub); n = ns(fam, tag, i); assert len(lv) == c['nko']; pin, no = c['pin'], c['nko']
        L += ['section', 'namespace ' + n, '', '-- class %s (%s)' % (cname, sub), 'open PTM PTMCore1 FRS1.Up FRS1.C5 %s %s FRS1.Cell.GlueE %s' % (c['kns'], leafmod, c['gl']), '',
              'abbrev ly : Lay := ' + LAYN, 'noncomputable abbrev cS : UpSec := FRS1.Cell.InstS%sA.cS' % kk, 'noncomputable abbrev KU : Kind := KT.getD (TS.getD 0 default).kind default', 'noncomputable abbrev tU : Tube := decTubeS ly (TS.getD 0 default)',
              'noncomputable abbrev KF : Kind := KT.getD (TS.getD %d default).kind default' % i, 'noncomputable abbrev tF : Tube := decTubeS ly (TS.getD %d default)' % i, '',
              'theorem hD : TubeFactsDC ly CS HS KU tU KF tF :=', '  %sF.dep_facts %s (i := %d) (j := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)' % (leafmod, LAYOK, i),
              'theorem hm : KF.m = 6 := rfl', 'theorem hFPU : KU.FP = %s := rfl' % c['fu'], 'theorem hFOU : KU.FO = %s := rfl' % c['fo'], 'theorem hFPF : KF.FP = FP_%s := rfl' % c['n'], 'theorem hFOF : KF.FO = FO_%s := rfl' % c['n'],
              'theorem hKPF : KF.KP = KP_%s := rfl' % c['n'], 'theorem hKOF : KF.KO = KO_%s := rfl' % c['n'], 'theorem hKOlen : KO_%s.length = %d := rfl' % (c['n'], no), 'theorem hG2 : tU.cen.length = 2 := by decide +kernel', 'theorem hcs : CS.length = 3 := rfl']
        L += ['theorem at%d : KA.ge (KE.out %d) %d ∈ tF.atoms := by decide +kernel' % (k, k, v) for k, v in enumerate(lv)]
        L += ['theorem hA : ∀ i, i < %d → ∃ l, 0 < l ∧ KA.ge (KE.out i) l ∈ tF.atoms := by' % no, '  intro i hi; interval_cases i'] + ['  · exact ⟨_, by norm_num, at%d⟩' % k for k in range(no)]
        L += ['theorem hTex1 {inBase : (ℕ → ℝ) → Prop} (hbox : ∀ P, inBase P → InBox ly.SC CS HS (%s P)) :' % pin, '    ∀ P, inBase P → ∃ z, memTLq ly CS HS KU tU KF tF (%s P) z ∧ (%s cS).zero P z :=' % (pin, c['kind']),
              '  hTexRUP rfl hcs hm hG2 hFPU hFOU hFPF hFOF %s %s hD hbox' % (c['su'], c['sf']), 'theorem outs1 {Q : ℕ → ℝ} {z : ℕ → ℂ} (hz : memTLq ly CS HS KU tU KF tF Q z) : ∀ i, i < %d → %s cS Q z i ≠ 0 :=' % (no, c['kval']),
              '  %s rfl hm hcs hG2 hKPF hKOF hKOlen %s hD hA hz' % (c['outs'], c['sk']), 'noncomputable def recF (inBase : (ℕ → ℝ) → Prop) (memU : (ℕ → ℝ) → ℂ × ℂ → Prop)', '    (hLeaf : ∀ P, inBase P → InBox 96 CS HS (%s P) ∧ 0 < %s P 0 ∧ 0 < %s P 1)' % (pin, pin, pin),
              '    (hTin : ∀ P, inBase P → ∀ z, NECK1H.GlueOP.memTL ly CS HS KU tU KF tF (%s P) z → memU P (ucInv_UP P (z 0, z 1))) :' % pin, '    NECK1F.RecF inBase (Rel_UP cS) ucInv_UP memU where', '  ly := ly', '  φ := %s' % pin, '  kind := %s cS' % c['kind'],
              '  okLU := fun delta => %s_okLU cS (delta := delta) (mu0 := 0)' % c['kind'], '  CS := CS', '  HS := HS', '  KU := KU', '  tU := tU', '  KF := KF', '  tF := tF', '  hn := rfl', '  hTex := hTex1 (fun P hP => (hLeaf P hP).1)', '  hTin := hTin',
              '  hTnz := fun P hP u2 u3 X hz => hTnzRUP (outs1 hz)', '  hkill := fun P hP z hz => hkillRUP (outs1 hz)', '  hdom := fun P hP z hz => hdomRUP (hLeaf P hP).2.1 (hLeaf P hP).2.2 (outs1 hz)',
              'noncomputable def recFZk (inBase : (ℕ → ℝ) → Prop) (memU : (ℕ → ℝ) → ℂ × ℂ → Prop)', '    (hLeaf : ∀ P, inBase P → InBox 96 CS HS (%s P) ∧ 0 < %s P 0 ∧ 0 < %s P 1)' % (pin, pin, pin),
              '    (hTin : ∀ P, inBase P → ∀ z, NECK1H.GlueOP.memTL ly CS HS KU tU KF tF (%s P) z → memU P (ucInv_UP P (z 0, z 1))) :' % pin, '    NECK1F.RecFZk inBase (Rel_UP cS) ucInv_UP memU :=', '  NECK1F.RecFZk.ofRecF (recF inBase memU hLeaf hTin) (%s cS) (%s cS)' % (c['kp'], c['dom']),
              'noncomputable def recFZk0 (inBase : (ℕ → ℝ) → Prop)', '    (hLeaf : ∀ P, inBase P → InBox 96 CS HS (%s P) ∧ 0 < %s P 0 ∧ 0 < %s P 1) :' % (pin, pin, pin), '    NECK1F.RecFZk inBase (Rel_UP cS) ucInv_UP (fun _ _ => True) :=', '  recFZk inBase (fun _ _ => True) hLeaf (fun _ _ _ _ => trivial)', 'end ' + n, 'end', '']
        pr.append('#print axioms %s.recFZk0' % n)
    return L, pr

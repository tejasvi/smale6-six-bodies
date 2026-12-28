import os
import re
import sys

celldir, mod, lsrc, lbase, fam, new, out = sys.argv[1:8]
piece_kind = sys.argv[8] if len(sys.argv) > 8 else 'copy'
lname = lbase.split('.')[-1]
START = re.compile(r'^(noncomputable def |def |theorem |abbrev |namespace |end|open |noncomputable section|set_option |import |/-!|/--|#print )')
CERTS = ['NPTL1.CO43E.certO43E']


def items(text):
    cur, res = [], []
    for line in text.split('\n'):
        if START.match(line) and cur:
            res.append('\n'.join(cur))
            cur = []
        cur.append(line)
    if cur:
        res.append('\n'.join(cur))
    return res


SFORM = {'n': 0, 'twins': [], 'kept': []}


def piece_copy_renamed(celldir, mod, new):
    pass
    t = open(os.path.join(celldir, 'Piece.lean')).read().replace(mod, new)
    tw = set(SFORM['twins'])
    out = []
    for ln in t.split('\n'):
        m = re.search(r'\bR(\d{3})\.(ok|cPh|rect|R|D|Qs)\b', ln)
        if m and ('R' + m.group(1)) in tw:
            for c in CERTS:
                ln = ln.replace(c, 'NPASUB.certAny')
            ln = ln.replace('HKD.PTM.RectFact_of_rectOK2 NPASUB.certAny', 'HKD.PTM.RectFact_of_rectOK NPASUB.certAny')
        out.append(ln)
    return '\n'.join(out)


PIECES = {'copy': piece_copy_renamed}


def qual_es(es, a, lm):
    inner = es[1:-1]
    head, ph = inner.split(', ', 1)
    head = head.replace(' k%d ' % a, ' %sK.k%d ' % (lbase, a))
    if not ph.startswith('(') and '.' not in ph:
        ph = '%s.%s' % (lm, ph)
    return '[%s, %s]' % (head, ph)


lrec, chk = {}, {}
kftag = {}
for f in sorted(os.listdir(lsrc)):
    m = re.match(r'^%sR(\d+)\.lean$' % re.escape(lname), f)
    if not m:
        continue
    lm = '%sR%s' % (lbase, m.group(1))
    txt = open(os.path.join(lsrc, f)).read()
    for d, ns, a, kc, i in re.findall(r'/-- (\S+)\.(R\d+) \(key (\d+), kill (\d+)\) -/\n(?:noncomputable )?def r(\d+) : ', txt):
        assert d == mod, (d, mod)
        mo = re.search(r'^theorem ok%s : KT4X\.c([AB])(2?) k%s r%s (\[.*?\]) = true' % (i, a, i), txt, re.M)
        assert mo, ('no ok line in the v3 form', f, i)
        es = mo.group(3)
        mk = re.match(r'^\[KT4X\.kill k%s %s, (.+)\]$' % (a, kc), es)
        assert mk, ('list is not [kill, phase]', f, i, es[:120])
        assert mo.group(1) == 'B', ('384-bit record (cA): not in this version', f, i)
        lrec[ns] = (lm, int(i), int(a), int(kc), es, mk.group(1).strip())
        chk[ns] = mo.group(2)
print('light records', len(lrec), 'cB2', sum(1 for x in chk.values() if x == '2'))
base = os.path.join(out, *new.split('.'))
os.makedirs(base, exist_ok=True)
DROP_DEF = {'pcL', 'hL', 'cRL', 'cIL', 'VL', 'rRL', 'rIL', 'YL', 'Y1L', 'WL', 'C3L', 'FL', 'D', 'ellL', 'ell', 'KILL', 'rlL', 'rhL', 'ilL', 'ihL', 'onL', 'R',
            'Q0', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5', 'Q6', 'QL', 'Qs'}
DROP_THM = {'kfR_k', 'kfR_n', 'cok', 'cT3', 'ckR', 'cTs', 'cTn', 'cTF', 'cnz', 'cnzL', 'killEq', 'kpos', 'cP', 'ok', 'cPh', 'rect'}
used, usedS, phase = set(), set(), {}
nb = 0
outB = {}
for f in sorted(os.listdir(celldir)):
    m = re.match(r'^B(\d+)\.lean$', f)
    if not m:
        continue
    nb += 1
    out_items, ns, lmods, any2, anyS = [], None, set(), False, False
    keep = set()
    form = {}
    for it in items(open(os.path.join(celldir, f)).read()):
        first = it.split('\n')[0]
        mm = re.match(r'^namespace \S+\.(R\d+)$', first)
        if mm:
            ns = mm.group(1)
            if ns not in lrec:
                keep.add(ns)
            form[ns] = 'C'
        if ns in keep:
            if re.match(r'^(?:noncomputable def|def) (Q0|Qs|QL)\b', first):
                form[ns] = 'S'
            out_items.append(it.replace(mod, new))
            continue
        md = re.match(r'^(?:noncomputable def|def) (\S+)', first)
        mt = re.match(r'^theorem (\S+)', first)
        mk_ = re.match(r'^noncomputable def kfTag : Fin (\d+) := (.+)$', first)
        if mk_:
            kftag[ns] = '(%s : Fin %s)' % (mk_.group(2).strip(), mk_.group(1))
        if md and md.group(1) in ('Q0', 'Qs', 'QL'):
            form[ns] = 'S'
        if md and md.group(1) in DROP_DEF:
            lm, i, a, kc, es, ph = lrec[ns]
            if md.group(1) == 'D':
                lmods.add(lm)
                fx = 'KT4Y.cB%s_facts %sK.ok%d %s.ok%d' % (chk[ns], lbase, a, lm, i)
                any2 = any2 or chk[ns] == '2'
                if form[ns] == 'S':
                    anyS = True
                    out_items.append('noncomputable def D0 : O3P1.TM4.KDataTC := KT4B.toD %sK.k%d (KT4X.ofC %s.r%d)\n' % (lbase, a, lm, i))
                    out_items.append('noncomputable def D : HA1.GK.TM2.KDataT := NPASUB.SC.twin D0\n')
                    out_items.append('noncomputable def Qs : Nat → CE := NPASUB.SC.QsC D0\n')
                    out_items.append('noncomputable def R : NPTL1.PT2.RectZ := NPAP1L.LF.rectOf (fun _ => true) (KT4X.rcC %s.r%d)\n' % (lm, i))
                else:
                    out_items.append('noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD %sK.k%d (KT4X.ofC %s.r%d)\n' % (lbase, a, lm, i))
                    out_items.append('noncomputable def R : NPTL1.PT2.RectZ := %s.E.rcZ (KT4X.rcC %s.r%d)\n' % (new, lm, i))
                out_items.append('theorem F : KT4Y.FactsB %sK.k%d (KT4X.ofC %s.r%d) %s (KT4X.rcC %s.r%d) :=\n  %s\n' % (
                    lbase, a, lm, i, qual_es(es, a, lm), lm, i, fx))
            continue
        if mt and mt.group(1) in DROP_THM:
            lm, i, a, kc, es, ph = lrec[ns]
            S = form[ns] == 'S'
            if mt.group(1) == 'ok':
                mk = re.search(r'RecOK4 \S+ kfR 3 Qs D\.pc D\.h (\d+) D' if S else r'RecOK4C kfR D\.pc D\.h (\d+) D', it)
                assert mk and int(mk.group(1)) == kc, ('kill index or form differs', ns, form[ns], kc, it[:160])
                if S:
                    usedS.add((a, kc))
                    out_items.append('theorem ok : NPTL1.PT2.RecOK4 NPASUB.certAny kfR 3 Qs D.pc D.h %d D :=\n  NPAP1L.LF.recOK kfR %s.E.KE%d F.toA %d _ (List.Mem.head _) %s.E.KX%d_%d\n' % (
                        kc, new, a, kc, new, a, kc))
                else:
                    used.add((a, kc))
                    out_items.append('theorem ok : HKD.PTC.RecOK4C kfR D.pc D.h %d D :=\n  %s.E.recOK4C %s.E.E%d %s.E.K%d_%d (F.facts (List.Mem.head _))\n' % (
                        kc, new, new, a, new, a, kc))
            elif mt.group(1) == 'cPh':
                if S:
                    mp = re.match(r'^theorem cPh : \S+\.pos D \(csubst \(NPTL1\.PT2\.shF 3 7 3 Qs\)\s*(.*?)\)\s*= true := by', it, re.S)
                else:
                    mp = re.match(r'^theorem cPh : HKD\.T43KC\.posT43C D\s*(.*?)\s*= true := by', it, re.S)
                assert mp, ('cPh form', ns, form[ns], it[:200])
                pexpr = mp.group(1).strip()
                key = (a, lm)
                if key in phase:
                    assert phase[key][0] == pexpr, ('phase expression differs', a, lm, ns)
                else:
                    phase[key] = (pexpr, ph, lm, re.sub(r'\bkfTag\b', kftag[ns], pexpr) if ns in kftag else pexpr)
                lmi = int(lm[len(lbase) + 1:])
                if S:
                    out_items.append('theorem cPh : NPASUB.certAny.pos D (csubst (NPTL1.PT2.shF 3 7 3 Qs)\n    %s) = true :=\n  NPAP1L.LF.posOf F.toA _ (List.Mem.tail _ (List.Mem.head _)) _ %s.E.PH%d_%d\n' % (
                        pexpr, new, a, lmi))
                else:
                    out_items.append('theorem cPh : HKD.T43KC.posT43C D\n    %s = true := by\n  have h := F.pos _ (List.Mem.tail _ (List.Mem.head _))\n  rw [%s.E.PH%d_%d] at h\n  exact h\n' % (
                        pexpr, new, a, lmi))
            elif mt.group(1) == 'rect':
                if S:
                    out_items.append('theorem rect : NPTL1.PT2.rectOK NPASUB.certAny D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true :=\n  NPAP1L.LF.rectOKK kfR %s.E.KE%d F.toA _\n' % (new, a))
                else:
                    out_items.append('theorem rect : HKD.PTC.rectOKC D kfR.kd.n R = true :=\n  %s.E.rect_of_slots %s.E.E%d.n F.slots\n' % (new, new, a))
            continue
        ka = re.match(r'^abbrev kfR := (\S+) ⟨(\d+), by decide⟩', first)
        if ka:
            assert ka.group(1) == fam and int(ka.group(2)) == lrec[ns][2], ('family / key differs', ns, first, lrec[ns])
        out_items.append(it.replace(mod, new))
    text = '\n'.join(out_items)
    imp = 'import %s.UD' % new
    assert imp in text, f
    extra = ['import KT4Y.CokL2'] if any2 else []
    extra += ['import NPAP1L.LightFV1'] if anyS else []
    text = text.replace(imp, '\n'.join([imp, 'import %s.E' % new, 'import KT4Y.AllX1'] + extra + ['import %s' % x for x in sorted(lmods)]), 1)
    outB[f] = text
    for k in keep:
        pass
    SFORM['kept'] += sorted(keep)
    SFORM['twins'] += sorted(k for k, v in form.items() if v == 'S' and k not in keep)
    SFORM['n'] += sum(1 for v in form.values() if v == 'S')
for f, text in outB.items():
    open(os.path.join(base, f), 'w').write(text)
open(os.path.join(base, 'UD.lean'), 'w').write(open(os.path.join(celldir, 'UD.lean')).read().replace(mod, new))
open(os.path.join(base, 'Piece.lean'), 'w').write(PIECES[piece_kind](celldir, mod, new))
keys = sorted({a for a, _ in used} | {a for a, _ in usedS})
keysS = sorted({a for a, _ in usedS})
assert set(keys) == {a for (a, _) in phase}, ('phase expressions missing for keys', keys, sorted(phase))
lkeys = sorted({lm for (a, lm) in phase})
L = ['import %s.UD' % new, 'import %sK' % lbase] + ['import %s' % x for x in lkeys] + ['import KT4Y.AllX1', 'import KT4B.LightV1'] + (
    ['import NPAP1L.LightFV1'] if keysS else []) + ['',
     'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
     '/-! # %s.E (npaP1Prod1 hjoin_v5): the light keys of %sK are the kinds of %s, kills and phase tests (once per cell) -/' % (new, lbase, fam), '',
     'namespace %s.E' % new, '',
     'open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK HRA1.RA NPAL1.RA HAL1.LP1 NPTL1.TU',
     '  NPTL1.TRQ NPTL1.RGE2 NPTL1.PT NPTL1.PT2', 'open KT4B (toCE toD Facts vf)', 'open %s' % new, '',
     '/-- the light key is the kind (copy of KT4B.RecV1.KeyEq) -/',
     'structure KeyEq {base : (Nat → ℝ) → Prop} {OKp : ℝ → ChartKindB → Prop} (Kd : KindNGE base OKp) (K : KT4L.Key) : Prop where',
     '  k : Kd.k = 3', '  n : Kd.kd.n = 7', '  F : ∀ r < 7, toCE (KT4L.acc (KT4L.LE.cst 0 0) K.F r) = Kd.F r',
     '  ex : toCE K.ex = Kd.ex', '  ey : toCE K.ey = Kd.ey', '  eL : toCE K.eL = Kd.eL', '',
     'theorem shape_toD (K : KT4L.Key) (R : KT4L.Rec) : shapeOK (toD K R).toKDataT.toKDataA 3 (toD K R).pc (toD K R).h = true := by',
     '  have k3 : (toD K R).toKDataT.toKDataA.k = 3 := rfl', '  unfold shapeOK', '  simp [k3, KT4F.allB_intro]', '',
     '/-- RecOK4C from the light check (copy of KT4B.RecV1.recOK4C) -/',
     'theorem recOK4C {base : (Nat → ℝ) → Prop} {OKp : ℝ → ChartKindB → Prop} {Kd : KindNGE base OKp} {K : KT4L.Key} {R : KT4L.Rec} {c kc : Nat} (E : KeyEq Kd K)',
     '    (hc : toCE (KT4L.acc (KT4L.LE.cst 0 0) K.K c) = Kd.kill kc) (h : Facts K R c) : HKD.PTC.RecOK4C Kd (toD K R).pc (toD K R).h kc (toD K R) := by',
     '  obtain ⟨h1, h2, h3, h4, h5⟩ := h', '  rw [E.ex] at h2', '  rw [E.ey] at h3', '  rw [E.eL] at h4', '  rw [hc] at h5',
     '  exact ⟨h1, E.k, rfl, shape_toD K R, E.n.symm, fun r hr => E.F r hr, ⟨h2, h3⟩, h4, h5⟩', '',
     '/-- the packed rectangle, all seven unknowns on (copy of KT4Y.RecA1.rcZ) -/',
     'noncomputable def rcZ (rc : Nat) : RectZ := ⟨fun _ => true, fun c => vf rc c, fun c => vf rc (7 + c), fun c => vf rc (14 + c), fun c => vf rc (21 + c)⟩', '',
     '/-- copy of KT4Y.RecA1.rect_of_slots -/',
     'theorem rect_of_slots {base : (Nat → ℝ) → Prop} {OKp : ℝ → ChartKindB → Prop} {Kd : KindNGE base OKp} {K : KT4L.Key} {R : KT4L.Rec} {rc : Nat}',
     '    (hn : Kd.kd.n = 7) (h : KT4Y.Slots (toD K R) rc) : HKD.PTC.rectOKC (toD K R) Kd.kd.n (rcZ rc) = true := by',
     '  rw [hn]', '  unfold HKD.PTC.rectOKC', '  refine KT4F.allB_intro 7 _ fun c hc => ?_',
     '  show (!true || HKD.T43KC.slotOKC (toD K R) c (vf rc c) (vf rc (7 + c)) (vf rc (14 + c)) (vf rc (21 + c))) = true',
     '  rw [h c hc]; rfl', '']
for a in keys:
    K = '%sK.k%d' % (lbase, a)
    Kd = '(%s ⟨%d, by decide⟩)' % (fam, a)
    L += ['theorem E%d : KeyEq %s %s :=' % (a, Kd, K),
          '  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r)) (fun r => %s.F r) (by decide +kernel),' % (K, Kd),
          '   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩', '']
    if a in keysS:
        L += ['theorem KE%d : NPAP1L.LF.KeyE %s %s := ⟨E%d.k, E%d.n, E%d.F, E%d.ex, E%d.ey, E%d.eL⟩' % (a, Kd, K, a, a, a, a, a, a), '']
for (a, lm) in sorted(phase):
    pexpr, ph, _, pexpr = phase[(a, lm)]
    lmi = int(lm[len(lbase) + 1:])
    L += ['theorem PH%d_%d : KT4B.toCE %s = %s :=' % (a, lmi, ph if '.' in ph else '%s.%s' % (lm, ph), pexpr), '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '']
for a, kc in sorted(used):
    L += ['theorem K%d_%d : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %sK.k%d.K %d) = (%s ⟨%d, by decide⟩).kill %d :=' % (a, kc, lbase, a, kc, fam, a, kc),
          '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '']
for a, kc in sorted(usedS):
    L += ['theorem KX%d_%d : KT4B.toCE (KT4X.kill %sK.k%d %d) = (%s ⟨%d, by decide⟩).kill %d :=' % (a, kc, lbase, a, kc, fam, a, kc),
          '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '']
L += ['end %s.E' % new, '']
open(os.path.join(base, 'E.lean'), 'w').write('\n'.join(L))
mods = ['%s.UD' % new, '%s.E' % new] + ['%s.B%d' % (new, k) for k in range(nb)] + ['%s.Piece' % new]
open(os.path.join(base, 'MODULES.txt'), 'w').write('\n'.join(mods) + '\n')
print('HJOIN8', new, 'B modules', nb, 'keys', keys, 'cubic kills', sorted(used), 'shifted records', SFORM['n'], 'shifted kills', sorted(usedS),
      'phase equations', len(phase), 'modules', len(mods))

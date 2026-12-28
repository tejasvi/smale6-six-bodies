import os
import re
import sys
celldir, mod, lsrc, lbase, fam, new, out = sys.argv[1:8]
piece_kind = sys.argv[8] if len(sys.argv) > 8 else 'copy'
lname = lbase.split('.')[-1]
START = re.compile('^(noncomputable def |def |theorem |abbrev |namespace |end|open |noncomputable section|set_option |import |/-!|/--|#print )')

def items(text):
    cur, res = ([], [])
    for line in text.split('\n'):
        if START.match(line) and cur:
            res.append('\n'.join(cur))
            cur = []
        cur.append(line)
    if cur:
        res.append('\n'.join(cur))
    return res

def piece_copy_renamed(celldir, mod, new):
    return open(os.path.join(celldir, 'Piece.lean')).read().replace(mod, new)
PIECES = {'copy': piece_copy_renamed}

def qual_es(es, a, lm):
    inner = es[1:-1]
    head, ph = inner.split(', ', 1)
    head = head.replace(' k%d ' % a, ' %sK.k%d ' % (lbase, a))
    if not ph.startswith('(') and '.' not in ph:
        ph = '%s.%s' % (lm, ph)
    return '[%s, %s]' % (head, ph)
lrec = {}
for f in sorted(os.listdir(lsrc)):
    m = re.match('^%sR(\\d+)\\.lean$' % re.escape(lname), f)
    if not m:
        continue
    lm = '%sR%s' % (lbase, m.group(1))
    txt = open(os.path.join(lsrc, f)).read()
    for d, ns, a, kc, i in re.findall('/-- (\\S+)\\.(R\\d+) \\(key (\\d+), kill (\\d+)\\) -/\\n(?:noncomputable )?def r(\\d+) : ', txt):
        assert d == mod, (d, mod)
        mo = re.search('^theorem ok%s : KT4X\\.c([AB]) k%s r%s (\\[.*?\\]) = true' % (i, a, i), txt, re.M)
        assert mo, ('no ok line in the v3 form', f, i)
        es = mo.group(2)
        mk = re.match('^\\[KT4X\\.kill k%s %s, (.+)\\]$' % (a, kc), es)
        assert mk, ('list is not [kill, phase]', f, i, es[:120])
        assert mo.group(1) == 'B', ('384-bit record (cA): not in this version', f, i)
        lrec[ns] = (lm, int(i), int(a), int(kc), es, mk.group(1).strip())
print('light records', len(lrec))
base = os.path.join(out, *new.split('.'))
os.makedirs(base, exist_ok=True)
DROP_DEF = {'pcL', 'hL', 'cRL', 'cIL', 'VL', 'rRL', 'rIL', 'YL', 'Y1L', 'WL', 'C3L', 'FL', 'D', 'ellL', 'ell', 'KILL', 'rlL', 'rhL', 'ilL', 'ihL', 'onL', 'R'}
DROP_THM = {'kfR_k', 'kfR_n', 'cok', 'cT3', 'cTs', 'cTn', 'cTF', 'cnz', 'cnzL', 'killEq', 'kpos', 'cP', 'ok', 'cPh', 'rect'}
used, phase = (set(), {})
open(os.path.join(base, 'UD.lean'), 'w').write(open(os.path.join(celldir, 'UD.lean')).read().replace(mod, new))
open(os.path.join(base, 'Piece.lean'), 'w').write(PIECES[piece_kind](celldir, mod, new))
nb = 0
for f in sorted(os.listdir(celldir)):
    m = re.match('^B(\\d+)\\.lean$', f)
    if not m:
        continue
    nb += 1
    out_items, ns, lmods = ([], None, set())
    for it in items(open(os.path.join(celldir, f)).read()):
        first = it.split('\n')[0]
        mm = re.match('^namespace \\S+\\.(R\\d+)$', first)
        if mm:
            ns = mm.group(1)
            assert ns in lrec, ('no light record for', ns)
        md = re.match('^(?:noncomputable def|def) (\\S+)', first)
        mt = re.match('^theorem (\\S+)', first)
        if md and md.group(1) in DROP_DEF:
            lm, i, a, kc, es, ph = lrec[ns]
            if md.group(1) == 'D':
                lmods.add(lm)
                out_items.append('noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD %sK.k%d (KT4X.ofC %s.r%d)\n' % (lbase, a, lm, i))
                out_items.append('noncomputable def R : NPTL1.PT2.RectZ := %s.E.rcZ (KT4X.rcC %s.r%d)\n' % (new, lm, i))
                out_items.append('theorem F : KT4Y.FactsB %sK.k%d (KT4X.ofC %s.r%d) %s (KT4X.rcC %s.r%d) :=\n  KT4Y.cB_facts %sK.ok%d %s.ok%d\n' % (lbase, a, lm, i, qual_es(es, a, lm), lm, i, lbase, a, lm, i))
            continue
        if mt and mt.group(1) in DROP_THM:
            lm, i, a, kc, es, ph = lrec[ns]
            if mt.group(1) == 'ok':
                mk = re.search('RecOK4C kfR D\\.pc D\\.h (\\d+) D', it)
                assert mk and int(mk.group(1)) == kc, ('kill index differs', ns, kc)
                used.add((a, kc))
                out_items.append('theorem ok : HKD.PTC.RecOK4C kfR D.pc D.h %d D :=\n  %s.E.recOK4C %s.E.E%d %s.E.K%d_%d (F.facts (List.Mem.head _))\n' % (kc, new, new, a, new, a, kc))
            elif mt.group(1) == 'cPh':
                mp = re.match('^theorem cPh : HKD\\.T43KC\\.posT43C D\\s*(.*?)\\s*= true := by', it, re.S)
                assert mp, ('cPh form', ns, it[:200])
                pexpr = mp.group(1)
                key = (a, lm)
                if key in phase:
                    assert phase[key][0] == pexpr, ('phase expression differs', a, lm, ns)
                else:
                    phase[key] = (pexpr, ph, lm)
                lmi = int(lm[len(lbase) + 1:])
                out_items.append('theorem cPh : HKD.T43KC.posT43C D\n    %s = true := by\n  rw [← %s.E.PH%d_%d]\n  exact F.pos _ (List.Mem.tail _ (List.Mem.head _))\n' % (pexpr, new, a, lmi))
            elif mt.group(1) == 'rect':
                out_items.append('theorem rect : HKD.PTC.rectOKC D kfR.kd.n R = true :=\n  %s.E.rect_of_slots %s.E.E%d.n F.slots\n' % (new, new, a))
            continue
        ka = re.match('^abbrev kfR := (\\S+) ⟨(\\d+), by decide⟩', first)
        if ka:
            assert ka.group(1) == fam and int(ka.group(2)) == lrec[ns][2], ('family / key differs', ns, first, lrec[ns])
        out_items.append(it.replace(mod, new))
    text = '\n'.join(out_items)
    imp = 'import %s.UD' % new
    assert imp in text, f
    text = text.replace(imp, '\n'.join([imp, 'import %s.E' % new, 'import KT4Y.AllX1'] + ['import %s' % x for x in sorted(lmods)]), 1)
    open(os.path.join(base, f), 'w').write(text)
keys = sorted({a for a, _ in used})
assert set(keys) == {a for a, _ in phase}, ('phase expressions missing for keys', keys, sorted(phase))
lkeys = sorted({lm for a, lm in phase})
L = ['import %s.UD' % new, 'import %sK' % lbase] + ['import %s' % x for x in lkeys] + ['import KT4Y.AllX1', 'import KT4B.LightV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '', '/-! # %s.E (npaP1Prod1 hjoin_v3): the light keys of %sK are the kinds of %s, kills and phase tests (once per cell) -/' % (new, lbase, fam), '', 'namespace %s.E' % new, '', 'open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK HRA1.RA NPAL1.RA HAL1.LP1 NPTL1.TU', '  NPTL1.TRQ NPTL1.RGE2 NPTL1.PT NPTL1.PT2', 'open KT4B (toCE toD Facts vf)', 'open %s' % new, '', '/-- the light key is the kind (copy of KT4B.RecV1.KeyEq) -/', 'structure KeyEq {base : (Nat → ℝ) → Prop} {OKp : ℝ → ChartKindB → Prop} (Kd : KindNGE base OKp) (K : KT4L.Key) : Prop where', '  k : Kd.k = 3', '  n : Kd.kd.n = 7', '  F : ∀ r < 7, toCE (KT4L.acc (KT4L.LE.cst 0 0) K.F r) = Kd.F r', '  ex : toCE K.ex = Kd.ex', '  ey : toCE K.ey = Kd.ey', '  eL : toCE K.eL = Kd.eL', '', 'theorem shape_toD (K : KT4L.Key) (R : KT4L.Rec) : shapeOK (toD K R).toKDataT.toKDataA 3 (toD K R).pc (toD K R).h = true := by', '  have k3 : (toD K R).toKDataT.toKDataA.k = 3 := rfl', '  unfold shapeOK', '  simp [k3, KT4F.allB_intro]', '', '/-- RecOK4C from the light check (copy of KT4B.RecV1.recOK4C) -/', 'theorem recOK4C {base : (Nat → ℝ) → Prop} {OKp : ℝ → ChartKindB → Prop} {Kd : KindNGE base OKp} {K : KT4L.Key} {R : KT4L.Rec} {c kc : Nat} (E : KeyEq Kd K)', '    (hc : toCE (KT4L.acc (KT4L.LE.cst 0 0) K.K c) = Kd.kill kc) (h : Facts K R c) : HKD.PTC.RecOK4C Kd (toD K R).pc (toD K R).h kc (toD K R) := by', '  obtain ⟨h1, h2, h3, h4, h5⟩ := h', '  rw [E.ex] at h2', '  rw [E.ey] at h3', '  rw [E.eL] at h4', '  rw [hc] at h5', '  exact ⟨h1, E.k, rfl, shape_toD K R, E.n.symm, fun r hr => E.F r hr, ⟨h2, h3⟩, h4, h5⟩', '', '/-- the packed rectangle, all seven unknowns on (copy of KT4Y.RecA1.rcZ) -/', 'noncomputable def rcZ (rc : Nat) : RectZ := ⟨fun _ => true, fun c => vf rc c, fun c => vf rc (7 + c), fun c => vf rc (14 + c), fun c => vf rc (21 + c)⟩', '', '/-- copy of KT4Y.RecA1.rect_of_slots -/', 'theorem rect_of_slots {base : (Nat → ℝ) → Prop} {OKp : ℝ → ChartKindB → Prop} {Kd : KindNGE base OKp} {K : KT4L.Key} {R : KT4L.Rec} {rc : Nat}', '    (hn : Kd.kd.n = 7) (h : KT4Y.Slots (toD K R) rc) : HKD.PTC.rectOKC (toD K R) Kd.kd.n (rcZ rc) = true := by', '  rw [hn]', '  unfold HKD.PTC.rectOKC', '  refine KT4F.allB_intro 7 _ fun c hc => ?_', '  show (!true || HKD.T43KC.slotOKC (toD K R) c (vf rc c) (vf rc (7 + c)) (vf rc (14 + c)) (vf rc (21 + c))) = true', '  rw [h c hc]; rfl', '']
for a in keys:
    K = '%sK.k%d' % (lbase, a)
    Kd = '(%s ⟨%d, by decide⟩)' % (fam, a)
    L += ['theorem E%d : KeyEq %s %s :=' % (a, Kd, K), '  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r)) (fun r => %s.F r) (by decide +kernel),' % (K, Kd), '   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩', '']
for a, lm in sorted(phase):
    pexpr, ph, _ = phase[a, lm]
    lmi = int(lm[len(lbase) + 1:])
    L += ['theorem PH%d_%d : KT4B.toCE %s = %s :=' % (a, lmi, ph if '.' in ph else '%s.%s' % (lm, ph), pexpr), '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '']
for a, kc in sorted(used):
    L += ['theorem K%d_%d : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %sK.k%d.K %d) = (%s ⟨%d, by decide⟩).kill %d :=' % (a, kc, lbase, a, kc, fam, a, kc), '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '']
L += ['end %s.E' % new, '']
open(os.path.join(base, 'E.lean'), 'w').write('\n'.join(L))
mods = ['%s.UD' % new, '%s.E' % new] + ['%s.B%d' % (new, k) for k in range(nb)] + ['%s.Piece' % new]
open(os.path.join(base, 'MODULES.txt'), 'w').write('\n'.join(mods) + '\n')
print('HJOIN3', new, 'B modules', nb, 'keys', keys, 'kills', sorted(used), 'phase equations', len(phase), 'modules', len(mods))

import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, json, pickle, subprocess
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import kind10_v1 as K10
import kind11_v1 as K11
import kind12_v1 as K12
import maw_emit_v1 as M1
import maw_emit_v4 as M4
import macw1_trees_v1 as MT
import maw_emit_v6 as V6
import tubes_text_v1 as TT
P9, PR, PE, LR, WC, PK, B5, SC, HD, W, LV = (M1.P9, M1.PR, M1.PE, M1.LR, M1.WC, M4.PK, M1.B5, M1.SC, M1.HD, M1.W, M1.LV)
KEYS9, E5, EM, kd = (P9.KEYS9, M1.E5, M1.EM, M1.kd)
OPT = ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 1000000', '']

def Q(a):
    return {9: 'MACW1Q', 10: 'MACW1R', 11: 'MACW1S', 12: 'MACW1T'}.get(a, 'MACW1K')

def ch(a, pair=False):
    return 'MACW1R.Ch10' if a in (10, 12) else 'MACW1S.Ch11' if a == 11 else 'MACW1Q.%s9' % ('Pa' if pair else 'Ch') if a == 9 else ('MACW1P.Pa%d' if pair else 'MACW1K.Ch%d') % a

def key(a, k='k'):
    return '%s.K.%s%d' % (Q(a), k, a)

def cp(a):
    return ('MACW1Q.CP%d' if a == 9 else 'MACW1P.CP%d') % a

def tg(a):
    return 7 if a == 9 else a

def mode_kit9(out, single, pair):
    S = M1.specs()
    a = 9
    r, ex, ey, eL, names, ks = S[a]
    mods = ['L MACW1Q.K']
    le = LV.le
    s = 'import KT4L.Defs\n\n' + HD + '\n/-! # MACW1Q.K (maw_emit_v5): light key of the U-chart kind with short rows (MACW1.KPX.kfInfX), menu %s -/\n\nnamespace MACW1Q.K\nopen KT4L\n\nnoncomputable section\n\n' % ' '.join(names)
    s += 'def k9 : Key where\n  F := [%s]\n  ex := %s\n  ey := %s\n  eL := %s\n  K := [%s]\n\n' % (',\n    '.join((le(t) for t in r)), le(ex), le(ey), le(eL), ',\n    '.join((le(t) for t in ks)))
    s += '/-- rows without factors 1 and summands 0, constant factors on the left -/\ndef j9 : Key where\n  F := [%s]\n  ex := .cst 0 0\n  ey := .cst 0 0\n  eL := .cst 0 0\n  K := []\n\nend\n\nend MACW1Q.K\n' % ',\n    '.join((le(M1.fold(t)) for t in r))
    W(out, 'MACW1Q.K', s)
    for nm, f in (('Ch9', single), ('Pa9', pair)):
        subprocess.run([sys.executable, '-I', '-B', H + 'ext_kt4f/pkl_emit_v2.py', out, 'MACW1Q', nm, 'Tst' + nm, f], check=True)
        mods += ['L MACW1Q.%s' % nm, 'L MACW1Q.%sJ' % nm, 'L MACW1Q.%sJ_ok' % nm, 'H MACW1Q.%sH' % nm]
    K, Kd, n = ('MACW1Q.K.k9', kd(9), len(ks))
    s = '\n'.join(['import MACW1.PairRV1', 'import MACW1.FoldV1', 'import MACW1.KeyIXV1', 'import NPTL1.CEEqV1', 'import MACW1Q.K', 'import MACW1Q.Ch9']) + '\n\n' + HD + '\n/-! # MACW1Q.CE (maw_emit_v5): k9 is the kind MACW1.KPX.kfInfX; chart rows; kill equations -/\n\nnamespace MACW1Q.CE\n\nopen HA1.GK L8B.F1.Iv\n\n'
    s += 'theorem E9 : KT4B.KeyEq %s %s :=\n  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r)) (fun r => %s.F r) (by decide +kernel),\n   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩\n\n' % (Kd, K, K, Kd)
    s += 'theorem rows9 : NPAPK.rowsOK 7 MACW1Q.Ch9.body MACW1Q.Ch9.outB ((List.range 7).map (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1Q.K.j9.F r))) = true := by decide +kernel\n\n'
    s += 'theorem FD9 : ∀ r < 7, MACW1.FD.fold (KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r)) = KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1Q.K.j9.F r) :=\n  NPTL1.CEQ.rows_eq_of_all 7 (fun r => MACW1.FD.fold (KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r))) (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1Q.K.j9.F r)) (by decide +kernel)\n\n' % (K, K)
    s += 'theorem KX9 : ∀ c < %d, KT4B.toCE (KT4X.kill %s c) = %s.kill c :=\n  NPTL1.CEQ.rows_eq_of_all %d (fun c => KT4B.toCE (KT4X.kill %s c)) (fun c => %s.kill c) (by decide +kernel)\n\nend MACW1Q.CE\n\n#print axioms MACW1Q.CE.E9\n#print axioms MACW1Q.CE.rows9\n#print axioms MACW1Q.CE.FD9\n#print axioms MACW1Q.CE.KX9\n' % (n, K, Kd, n, K, Kd)
    W(out, 'MACW1Q.CE', s)
    W(out, 'MACW1Q.CP', 'import NPNP.Pair12V1\nimport MACW1Q.K\nimport MACW1Q.Pa9\n\n' + HD + '\n/-! # MACW1Q.CP: the pair program is the twelve pinned pair rows of k9 -/\n\nnamespace MACW1Q.CP9\n%s\nend MACW1Q.CP9\n\n#print axioms MACW1Q.CP9.rows12\n' % '\n'.join(PK.heavy_link('MACW1Q.Pa9', K)))
    mods += ['H MACW1Q.CE', 'H MACW1Q.CP']
    open(out + '/KIT9_MODULES.txt', 'w').write('\n'.join(mods) + '\n')
    print('KIT9', len(mods), 'modules')

def rec_lines(e, i, ph, cv):
    return M4.rec_lines(e, i, key(e['a']), ph, cv)

def light(out, q, MN, a, es, p):
    c, ph = (ch(a, bool(p)), '%s.P.ph%d' % (MN, B5[a]))
    s = ['import PKL.CertF', 'import PKL.RecL', 'import KT4S.SplitL'] + (['import NPNP.TwoL'] if p else []) + ['import %s' % c, 'import %sJ' % c, 'import %s.K' % Q(a), 'import %s.P' % MN, '', HD, '/-! # %s (maw_emit_v5): kind %s, %s -/' % (q, KEYS9[a], 'pair certificate of %s and %s' % (es[0]['lab'], es[1]['lab']) if p else 'certificates and light records'), '', 'namespace %s' % q, 'open MixTM5 MixTMKitsW192', '']
    if p:
        C = p['C']
        s += PE.cert_lean(C, 0, MN, c) + PK.light_two(0, q, C, p['R'])
        for i, e in enumerate(es):
            x = 'P' if e['s'] > 0 else 'M'
            s += rec_lines(e, i, ph, 'theorem cv : PKL.convOK K%d %d %d C0.pcs (List.replicate 7 []) Q0.st%s Q0.rd%s r = true := by decide +kernel' % (C['LR'], C['DC'], C['wd'], x, x))
    else:
        for i, e in enumerate(es):
            C = e['C']
            s += ['/-! class %s -/' % e['lab']] + PE.cert_lean(C, i, MN, c) + rec_lines(e, i, ph, 'theorem cv : PKL.convOK K%d %d %d C%d.pcs C%d.parSt C%d.cenSt C%d.rinN r = true := by decide +kernel' % (C['LR'], C['DC'], C['wd'], i, i, i, i))
    W(out, q, '\n'.join(s + ['end %s' % q]) + '\n')

def heavy(out, g, MN, grp):
    im = ['PKL.CertFS', 'MixTMKitLok192V1', 'MACW1K.CE', MN + '.UD']
    for q, a, es, p in grp:
        im += [ch(a, bool(p)) + 'H', ch(a, bool(p)) + 'J_ok', q] + (['MACW1Q.CE'] if a == 9 else ['MACW1R.CE'] if a == 10 else ['MACW1S.CE'] if a == 11 else ['MACW1T.CE'] if a == 12 else []) + (['NPNP.Pair12V1', 'NPNP.KitsV1', 'MACW1Q.CP' if a == 9 else 'MACW1P.CP'] if p else [])
    L = ['import %s' % m for m in dict.fromkeys(im)] + OPT + ['namespace %s' % g, 'open MixTM5 MixTMS MixTMKitsW192 MixHoTM.Sem MixHoTM.KG MixHoTM.Chk', '']
    for q, a, es, p in grp:
        n = q.split('.')[-1]
        k, Kd, b, ce = (key(a), kd(a), B5[a], Q(a) + '.CE')
        L += ['namespace %s' % n, '']
        if p:
            L += PK.heavy_tube(0, ch(a, True), q, p['C']) + PK.heavy_ex(0, p['C'], k, cp(a), q, q + '.R0', q + '.R1')
        for i, e in enumerate(es):
            r, kl = ('%s.R%d' % (q, i), e['kl'])
            one = kl[0] == 'whole'
            esl = '[KT4X.kill %s %d, %s.P.ph%d]' % (k, kl[1], MN, b) if one else '[%s.P.ph%d]' % (MN, b)
            mem = '(List.Mem.tail _ (List.Mem.head _))' if one else '(List.Mem.head _)'
            L += ['/-! class %s in kind %s -/' % (e['lab'], KEYS9[a])] + ([] if p else PE.heavy_lean(e['C'], i, q, ch(a))) + ['namespace R%d' % i, 'noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD %s %s.r' % (k, r), 'theorem tst : PKL.Tst %s %s.r %s %s.b := PKL.tstA_facts %s.ts' % (k, r, esl, r, r)]
            L.append('theorem ex : PKL.EncS %s %s.r := exs0.%d' % (k, r, 1 if e['s'] > 0 else 2) if p else 'theorem ex : PKL.EncS %s %s.r := MACW1.FD.encS_fold %s.FD%d (PKL.exS_of_cert %s %s.r K%d_lok %s.rows%d htube%d %s.cv)' % (k, r, ce, a, key(a, 'j'), r, e['C']['LR'], ce, a, i, r))
            L.append('theorem ga : MACW1.RK.RecGA %s D.pc D.h D := MACW1.GL.recGA_of_tst %s.E%d (List.Mem.head _) (%s.KX%d %d (by decide)) ex tst' % (Kd, ce, a, ce, a, kl[1]) if one else 'theorem ga : MACW1.RK.RecGA %s D.pc D.h D := MACW1.GL.recGA_of_parts %s.E%d ex tst %s.pt (fun c hc => %s.KX%d c ((by decide : ∀ c ∈ KT4S.labs %s.tr, c < %d) c hc))' % (Kd, ce, a, r, ce, a, r, len(kl[2])))
            L += ['theorem phPos : KT4Y.PosP D (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K %d) (NPAMH1.UFN4.eCW4K %s.D4.toKDataA %s.cs %d) %s.aU) := by rw [← %s.PH%d]; exact tst.pos _ %s' % (b, MN, MN, b, MN, MN, b, mem), 'theorem rect : HKD.PTC.rectOKC D 7 (KT4Y.rcZ %s.b) = true := PKL.rect_X %s.E%d tst' % (r, ce, a), 'end R%d' % i, '']
        L += ['end %s' % n, '']
    W(out, g, '\n'.join(L + ['end %s' % g]) + '\n')
CHUNK = 6

def pair_modules(out, MN, w2, box, kn, mods):
    chp, k1, ph, link, xe = (ch(1, True), key(1), MN + '.P.ph1', cp(1), [])
    for k, p in enumerate(w2):
        C, T = (p['C'], p['T'])
        n = len(T['tubes'])
        cm, wm, xm = ['%s.X%d%s' % (MN, k, x) for x in 'CRE']
        tmn = lambda i: '%s.X%dT%d.T%d' % (MN, k, i // CHUNK, i)
        lab = '%s_%d and %s_%d' % (p['cls'][0] + p['cls'][1])
        W(out, cm, '\n'.join(['import PKL.CertF', 'import %s' % chp, 'import %sJ' % chp, '', HD, '/-! # %s (maw_emit_w2_v1): pair certificate of %s over the whole root, degrees %s -/' % (cm, lab, p['degs']), '', 'namespace %s' % cm, 'open MixTM5 MixTMKitsW192', ''] + PE.cert_lean(C, 0, MN, chp) + ['end %s' % cm]) + '\n')
        mods.append('L ' + cm)
        W(out, wm, '\n'.join(['import NPNP.TubesL', 'import %s' % cm, '', HD, 'namespace %s' % wm, 'open MixTM5 MixTMKitsW192', ''] + TT.light_region(cm, C, T) + ['end %s' % wm]) + '\n')
        mods.append('L ' + wm)
        tms = []
        for c in range(0, n, CHUNK):
            tm = '%s.X%dT%d' % (MN, k, c // CHUNK)
            tms.append(tm)
            W(out, tm, '\n'.join(['import PKL.RecL', 'import NPNP.TubesL', 'import KT4S.SplitL', 'import MACW1K.K', 'import %s.P' % MN, 'import %s' % cm, 'import %s' % wm, '', HD, 'namespace %s' % tm, 'open MixTM5 MixTMKitsW192', ''] + TT.light_tubes(cm, wm, C, T, c, min(n, c + CHUNK), k1, ph, kn) + ['end %s' % tm]) + '\n')
            mods.append('L ' + tm)
        L = ['import %s' % x for x in PK.IMP_HEAVY + ['NPNP.EvTV1', 'NPNP.TstV1', 'KT4S.SplitPKL', chp + 'H', chp + 'J_ok', 'MACW1K.CE', 'MACW1P.CP', MN + '.UD', cm, wm] + tms] + OPT + ['namespace %s' % xm, PK.OPENS, ''] + TT.heavy_pair(cm, wm, tmn, C, T, k1, link, chp, ph, kn)
        L += ['theorem hkA : ∀ i : Fin %d, KT4B.toCE (KT4X.kill %s (kcF i)) = (NPAMH1.FQI2.kfQI2 1).kill (kcF i) :=' % (n, k1), '  fun i => match i with'] + TT.cases(n, lambda i: 'MACW1K.CE.KX1 %d (by decide)' % kn.index(T['tubes'][i]['kill']))
        L += ['', 'theorem hbx : ∀ i : Fin %d, (rec i).P = %s.r.P ∧ (rec i).h = %s.r.h :=' % (n, tmn(0), tmn(0)), '  fun i => match i with'] + TT.cases(n, lambda i: '⟨rfl, rfl⟩')
        L += ['', '/-- the root box -/', 'abbrev bx : NPAMMF1.CVT.Bx := ⟨%s⟩' % ', '.join((EM.qlean(x) for x in box)), '', '/-- **the pair %s as one entry of weight 2 over the whole root** -/' % lab, 'theorem ev : MACR1.SE.SubEv %s.ud.D4 %s.ud.cs 1 2 bx (rcL.map KT4Y.rcZ) :=' % (MN, MN), '  NPNW.EVT.subEv_tubesL (aU := %s.ud.aU) ⟨%s⟩ bx MACW1K.CE.E1 %s.pin12 rec hpair rcL rfl TA (fun _ => List.Mem.head _) hkA (fun _ => List.Mem.tail _ (List.Mem.head _)) %s.PH1' % (MN, ', '.join(('%s.ud.%s' % (MN, x) for x in ('hcs', 'hk4', 'hn4', 'haU', 'hrR', 'hrI', 'hR0', 'hI0'))), link, MN), '    (NPNW.EVT.hq_all hbx (by decide +kernel) (by decide +kernel)) (by decide +kernel)', '', 'end %s' % xm, '', '#print axioms %s.ev' % xm, '']
        W(out, xm, '\n'.join(L))
        xe.append(xm)
    return xe

def w2_text(xe, K, uds):
    if not xe:
        return []
    n = len(xe)
    L = ['/-- the pairs that meet inside, each one entry of weight 2 -/'] + ['def w%d : MACW1.PW.Ent2 %s := ⟨%s.rcL.map KT4Y.rcZ, %s.ev⟩' % (k, uds, x, x) for k, x in enumerate(xe)]
    L += ['def EW : Fin %d → MACW1.PW.Ent2 %s := fun j => match j with' % (n, uds)] + ['  | ⟨%d, _⟩ => w%d' % (k, k) for k in range(n)] + ['  | ⟨m + %d, h⟩ => absurd h (by omega)' % n, '']
    for k, x in enumerate(xe):
        L += ['theorem spB%d : (List.range %d).all (fun i => (%s.rcL.map KT4Y.rcZ).all (fun r => MACW1.PX.chkXR pc (EL.getD i x0) r)) = true := by decide +kernel' % (k, K, x)]
    L += ['theorem spOK : ∀ (i : Fin %d) (j : Fin %d), (EW j).Rs.all (fun r => MACW1.PX.chkXR pc (ent i) r) = true := fun i j => match j with' % (K, n)] + ['  | ⟨%d, _⟩ => List.all_eq_true.mp spB%d i.val (List.mem_range.mpr i.isLt)' % (k, k) for k in range(n)] + ['  | ⟨m + %d, h⟩ => absurd h (by omega)' % n, '']
    pp = [(a, b) for a in range(n) for b in range(a + 1, n)]
    for a, b in pp:
        L.append('theorem pp%d_%d : (%s.rcL.map KT4Y.rcZ).all (fun r => (%s.rcL.map KT4Y.rcZ).all (fun s => MACW1.PR.chk2 pc 1 1 r s)) = true := by decide +kernel' % (a, b, xe[a], xe[b]))
    L += ['theorem ppOK : ∀ i j : Fin %d, i.val < j.val → (EW i).Rs.all (fun r => (EW j).Rs.all (fun s => MACW1.PR.chk2 pc 1 1 r s)) = true := fun i j hij => match i, j, hij with' % n] + ['  | ⟨%d, _⟩, ⟨%d, _⟩, _ => pp%d_%d' % (a, b, a, b) for a, b in pp]
    L += ['  | ⟨%d, _⟩, ⟨%d, _⟩, h => absurd (show (%d : ℕ) < %d from h) (by omega)' % (a, b, a, b) for a in range(n) for b in range(n) if b <= a] + ['  | ⟨m + %d, h⟩, _, _ => absurd h (by omega)' % n, '  | _, ⟨m + %d, h⟩, _ => absurd h (by omega)' % n, '']
    return L

def b_text(KB, K, uds):
    if not KB:
        return []
    return ['def BL : List (MACW1.PB.EntB %s) := [%s]' % (uds, ', '.join(('b%d' % i for i in range(KB)))), 'def bent : Fin %d → MACW1.PB.EntB %s := fun i => BL.getD i.val b0' % (KB, uds), '', 'def checkB (i j : Nat) : Bool := MACW1.PB.chkB5 pc 0 (BL.getD i b0).R (BL.getD j b0).R', '', 'theorem pairsBOK : pairsB %d checkB = true := by decide +kernel' % KB, '', 'theorem beB : (List.range %d).all (fun i => (List.range %d).all (fun j => MACW1.PB.chkBE pc (BL.getD i b0).R (EL.getD j e0).tg (EL.getD j e0).R)) = true := by decide +kernel' % (KB, K), '', 'theorem beOK : ∀ (i : Fin %d) (j : Fin %d), MACW1.PB.chkBE pc (bent i).R (ent j).tg (ent j).R = true := fun i j =>' % (KB, K), '  List.all_eq_true.mp (List.all_eq_true.mp beB i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)', '']

def bw_text(xe, KB):
    if not xe or not KB:
        return []
    n = len(xe)
    L = ['theorem bpB%d : (List.range %d).all (fun i => (%s.rcL.map KT4Y.rcZ).all (fun r => MACW1.PB.chkB5 pc 1 (BL.getD i b0).R r)) = true := by decide +kernel' % (k, KB, x) for k, x in enumerate(xe)]
    return L + ['theorem bpOK : ∀ (i : Fin %d) (j : Fin %d), (EW j).Rs.all (fun r => MACW1.PB.chkB5 pc 1 (bent i).R r) = true := fun i j => match j with' % (KB, n)] + ['  | ⟨%d, _⟩ => List.all_eq_true.mp bpB%d i.val (List.mem_range.mpr i.isLt)' % (k, k) for k in range(n)] + ['  | ⟨m + %d, h⟩ => absurd h (by omega)' % n, '']

def o_text(xe, K, KO, uds):
    if not KO:
        return []
    n = len(xe)
    L = ['/-- the escape entries -/', 'def OL : List (MACW1.PO.EntO %s) := [%s]' % (uds, ', '.join(('o%d' % i for i in range(KO)))), 'def esc : Fin %d → MACW1.PO.EntO %s := fun j => OL.getD j.val o0' % (KO, uds), '', 'theorem xoB : (List.range %d).all (fun i => (List.range %d).all (fun j => MACW1.PO.chkXO pc (EL.getD i x0) (OL.getD j o0).R)) = true := by decide +kernel' % (K, KO), 'theorem xoOK : ∀ (i : Fin %d) (j : Fin %d), MACW1.PO.chkXO pc (ent i) (esc j).R = true := fun i j =>' % (K, KO), '  List.all_eq_true.mp (List.all_eq_true.mp xoB i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)', '', 'def checkO (i j : Nat) : Bool := MACW1.PO.chkOO (OL.getD i o0).R (OL.getD j o0).R', 'theorem pairsOOK : pairsB %d checkO = true := by decide +kernel' % KO, '']
    for k, x in enumerate(xe):
        L.append('theorem poB%d : (List.range %d).all (fun j => (%s.rcL.map KT4Y.rcZ).all (fun r => MACW1.PB.chkB5 pc 1 (OL.getD j o0).R r)) = true := by decide +kernel' % (k, KO, x))
    if n:
        L += ['theorem poOK : ∀ (i : Fin %d) (j : Fin %d), (EW i).Rs.all (fun r => MACW1.PB.chkB5 pc 1 (esc j).R r) = true := fun i j => match i with' % (n, KO)] + ['  | ⟨%d, _⟩ => List.all_eq_true.mp poB%d j.val (List.mem_range.mpr j.isLt)' % (k, k) for k in range(n)] + ['  | ⟨m + %d, h⟩ => absurd h (by omega)' % n, '']
    return L

def mode_kit12(out):
    S = M1.specs()
    a = 12
    r, ex, ey, eL, names, ks = S[a]
    le = LV.le
    mods = ['L MACW1T.K']
    s = 'import KT4L.Defs\n\n' + HD + '\n/-! # MACW1T.K (maw_emit_o_v1): light key of an escape entry (MACW1.PO.kfE = blown-up PNa chart, condition r3 r6), menu %s -/\n\nnamespace MACW1T.K\nopen KT4L\n\nnoncomputable section\n\n' % ' '.join(names)
    s += 'def k12 : Key where\n  F := [%s]\n  ex := %s\n  ey := %s\n  eL := %s\n  K := [%s]\n\n' % (',\n    '.join((le(t) for t in r)), le(ex), le(ey), le(eL), ',\n    '.join((le(t) for t in ks)))
    s += '/-- rows without factors 1 and summands 0, constant factors on the left -/\ndef j12 : Key where\n  F := [%s]\n  ex := .cst 0 0\n  ey := .cst 0 0\n  eL := .cst 0 0\n  K := []\n\nend\n\nend MACW1T.K\n' % ',\n    '.join((le(M1.fold(t)) for t in r))
    W(out, 'MACW1T.K', s)
    K, Kd, n = ('MACW1T.K.k12', kd(12), len(ks))
    acc = lambda k: '(fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r))' % k
    s = '\n'.join(['import MACW1.PieceOV1', 'import MACW1.FoldV1', 'import NPTL1.CEEqV1', 'import MACW1T.K', 'import MACW1R.Ch10']) + '\n\n' + HD + '\n/-! # MACW1T.CE (maw_emit_o_v1): k12 is the key MACW1.PO.kfE; chart rows (program of kind 10); kill equations -/\n\nnamespace MACW1T.CE\n\nopen HA1.GK L8B.F1.Iv\n\n'
    s += 'theorem E12 : KT4B.KeyEq %s %s :=\n  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 %s (fun r => %s.F r) (by decide +kernel),\n   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩\n\n' % (Kd, K, acc(K), Kd)
    s += 'theorem rows12 : NPAPK.rowsOK 7 MACW1R.Ch10.body MACW1R.Ch10.outB ((List.range 7).map (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1T.K.j12.F r))) = true := by decide +kernel\n\n'
    s += 'theorem FD12 : ∀ r < 7, MACW1.FD.fold (KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r)) = KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1T.K.j12.F r) :=\n  NPTL1.CEQ.rows_eq_of_all 7 (fun r => MACW1.FD.fold (KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r))) (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1T.K.j12.F r)) (by decide +kernel)\n\n' % (K, K)
    s += 'theorem KX12 : ∀ c < %d, KT4B.toCE (KT4X.kill %s c) = %s.kill c :=\n  NPTL1.CEQ.rows_eq_of_all %d (fun c => KT4B.toCE (KT4X.kill %s c)) (fun c => %s.kill c) (by decide +kernel)\n\nend MACW1T.CE\n\n#print axioms MACW1T.CE.E12\n#print axioms MACW1T.CE.rows12\n#print axioms MACW1T.CE.FD12\n#print axioms MACW1T.CE.KX12\n' % (n, K, Kd, n, K, Kd)
    W(out, 'MACW1T.CE', s)
    mods.append('H MACW1T.CE')
    open(out + '/KIT12_MODULES.txt', 'w').write('\n'.join(mods) + '\n')
    print('KIT12', len(mods), 'modules')

def mode_kit11(out, single):
    S = M1.specs()
    a = 11
    r, ex, ey, eL, names, ks = S[a]
    le = LV.le
    mods = ['L MACW1S.K']
    s = 'import KT4L.Defs\n\n' + HD + '\n/-! # MACW1S.K (maw_emit_x_v1): light key of the U-chart of PNeM (MACW1.KMN.kfMN), menu %s -/\n\nnamespace MACW1S.K\nopen KT4L\n\nnoncomputable section\n\n' % ' '.join(names)
    s += 'def k11 : Key where\n  F := [%s]\n  ex := %s\n  ey := %s\n  eL := %s\n  K := [%s]\n\n' % (',\n    '.join((le(t) for t in r)), le(ex), le(ey), le(eL), ',\n    '.join((le(t) for t in ks)))
    s += '/-- rows without factors 1 and summands 0, constant factors on the left -/\ndef j11 : Key where\n  F := [%s]\n  ex := .cst 0 0\n  ey := .cst 0 0\n  eL := .cst 0 0\n  K := []\n\nend\n\nend MACW1S.K\n' % ',\n    '.join((le(M1.fold(t)) for t in r))
    W(out, 'MACW1S.K', s)
    subprocess.run([sys.executable, '-I', '-B', H + 'ext_kt4f/pkl_emit_v2.py', out, 'MACW1S', 'Ch11', 'TstCh11', single], check=True)
    mods += ['L MACW1S.Ch11', 'L MACW1S.Ch11J', 'L MACW1S.Ch11J_ok', 'H MACW1S.Ch11H']
    K, Kd, n = ('MACW1S.K.k11', kd(11), len(ks))
    acc = lambda k: '(fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r))' % k
    s = '\n'.join(['import MACW1.PieceXV1', 'import MACW1.FoldV1', 'import NPTL1.CEEqV1', 'import MACW1S.K', 'import MACW1S.Ch11']) + '\n\n' + HD + '\n/-! # MACW1S.CE (maw_emit_x_v1): k11 is the key MACW1.KMN.kfMN; chart rows; kill equations -/\n\nnamespace MACW1S.CE\n\nopen HA1.GK L8B.F1.Iv\n\n'
    s += 'theorem E11 : KT4B.KeyEq %s %s :=\n  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 %s (fun r => %s.F r) (by decide +kernel),\n   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩\n\n' % (Kd, K, acc(K), Kd)
    s += 'theorem rows11 : NPAPK.rowsOK 7 MACW1S.Ch11.body MACW1S.Ch11.outB ((List.range 7).map (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1S.K.j11.F r))) = true := by decide +kernel\n\n'
    s += 'theorem FD11 : ∀ r < 7, MACW1.FD.fold (KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r)) = KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1S.K.j11.F r) :=\n  NPTL1.CEQ.rows_eq_of_all 7 (fun r => MACW1.FD.fold (KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r))) (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1S.K.j11.F r)) (by decide +kernel)\n\n' % (K, K)
    s += 'theorem KX11 : ∀ c < %d, KT4B.toCE (KT4X.kill %s c) = %s.kill c :=\n  NPTL1.CEQ.rows_eq_of_all %d (fun c => KT4B.toCE (KT4X.kill %s c)) (fun c => %s.kill c) (by decide +kernel)\n\nend MACW1S.CE\n\n#print axioms MACW1S.CE.E11\n#print axioms MACW1S.CE.rows11\n#print axioms MACW1S.CE.FD11\n#print axioms MACW1S.CE.KX11\n' % (n, K, Kd, n, K, Kd)
    W(out, 'MACW1S.CE', s)
    mods.append('H MACW1S.CE')
    open(out + '/KIT11_MODULES.txt', 'w').write('\n'.join(mods) + '\n')
    print('KIT11', len(mods), 'modules')

def mode_root(out, jd, name, rmin, per=10):
    d = pickle.load(open(jd + '/job.pkl', 'rb'))
    assert (d['job']['ok'] or os.environ.get('SUB_PARTIAL')) and (d['boxes'] or d.get('w2')), (d['job']['left'][:3], d['job']['badbase'][:3])
    S = M1.specs()
    MN = 'MACWR.' + name
    mods = []
    ql = EM.qlean
    box = d['box']
    whole = d['job']['whole']
    P9.setup(*box)
    base = [M4.entry(c, a, e, d['basepairs'], S) for c, a, e in d['base']]
    bx = [dict(box=tuple(b['box']), pairs=b['pairs'], es=[M4.entry(c, a, e, b['pairs'], S) for c, a, e in b['near']]) for b in d['boxes']]
    w2 = d.get('w2') or []
    KP = len(w2)
    kn = S[1][4]
    assert whole or not d['job']['left'] or KP
    bx = [dict(box=box, pairs=[], es=[])] if KP else bx
    whole = whole or KP > 0
    assert all((len(base) + len(b['es']) + 2 * KP == 120 for b in bx)), [len(base) + len(b['es']) for b in bx]
    w0, w1, q0, q1, t0, t1 = box
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc, h = ([], [])
    for t in range(3):
        a_, b_ = (lo[t].numerator * SC // lo[t].denominator, (hi[t].numerator * SC + hi[t].denominator - 1) // hi[t].denominator)
        pc.append((a_ + b_) // 2)
        h.append((b_ - a_ + 1) // 2 + 4)
    al = base + [e for b in bx for e in b['es']]
    recs = [{'key': KEYS9[e['a']], 'idx': e['lab'], 'D': e['DC'], 'Q': [], 'rect': e['rect']} for e in al] + [{'key': 'PNb', 'idx': 'X%d_%d' % (k, i), 'D': t['DC'], 'Q': [], 'rect': t['rect']} for k, p in enumerate(w2) for i, t in enumerate(p['T']['tubes'])]
    E5.FAMB = {'PNf', 'PNf_B2QR', 'PNf_B2U'}
    E5.sh_tree = lambda e, Q: e
    E5.posT4 = lambda DC, e: (lambda dc: (dc[1] > 0 and dc[0] < 0.998 * dc[1], 0))(WC.killval(DC, e, WC.envX4W))
    D4U, CS4, ELL4, aU, info = E5.u4_record(lo, hi, pc, h, complex(base[0]['DC']['cR'][0], base[0]['DC']['cI'][0]) / SC, recs, [B5[e['a']] for e in al] + [1] * (len(recs) - len(al)), rmin)
    PH = [E5.ePhG(E5.e4W(b), E5.e4CW(b, D4U, CS4), aU) for b in range(5)]
    W(out, MN + '.P', 'import KT4L.Defs\n\n' + HD + '\nnamespace %s.P\nopen KT4L\n\n' % MN + ''.join(('/-- phase expression of the root for the base kind %d -/\nnoncomputable def ph%d : LE := %s\n\n' % (b, b, LR.le(WC.KO.tup(PH[b]))) for b in range(5))) + 'end %s.P\n' % MN)
    mods.append('L %s.P' % MN)
    at, hv, n = ({}, [], 0)
    for who, es, prs in [(None, base, d['basepairs'])] + [(k, b['es'], b['pairs']) for k, b in enumerate(bx)]:
        for a in (0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12):
            x = [e for e in es if e['a'] == a and 'pair' not in e]
            for s in range(0, len(x), per):
                y = x[s:s + per]
                q = '%s.L%d' % (MN, n)
                light(out, q, MN, a, y, None)
                mods.append('L ' + q)
                hv.append((q, a, y, None))
                at.update({(who, e['c']): (n, i) for i, e in enumerate(y)})
                n += 1
        for k, p in enumerate(prs):
            y = sorted([e for e in es if e.get('pair') == k], key=lambda e: -e['s'])
            if not y:
                continue
            assert len(y) == 2
            q = '%s.L%d' % (MN, n)
            light(out, q, MN, p['a'], y, p)
            mods.append('L ' + q)
            hv.append((q, p['a'], y, p))
            at.update({(who, e['c']): (n, i) for i, e in enumerate(y)})
            n += 1
    xe = pair_modules(out, MN, w2, box, kn, mods)
    G, cur, c = ({}, [], 0)
    for j, x in enumerate(hv):
        cur.append(x)
        G[j] = c
        if sum((len(y[2]) for y in cur)) >= 40 or j == len(hv) - 1:
            heavy(out, '%s.G%d' % (MN, c), MN, cur)
            cur = []
            c += 1
    il, il2, il3 = (EM.ilist, EM.ilist2, EM.ilist3)
    b6 = tuple((ql(x) for x in box))
    ud = lambda src: ['  D4 := %sD4' % src, '  cs := %scs' % src, '  hcs := %shcs' % src, '  hk4 := rfl', '  hn4 := rfl', '  hUq := %shUq' % src, '  hqUc := by decide +kernel', '  aU := %saU' % src, '  haU := by decide', '  hrR := by decide +kernel', '  hrI := by decide +kernel', '  hR0 := by decide +kernel', '  hI0 := by decide +kernel', '']
    L = ['import MACW1.PairRV1', 'import MACW1.KeyIXV1', 'import MACW1.FoldV1', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', 'import NPTL1.CertO43EV1', 'import O3P1.TM4.U4ProvV1', 'import %s.P' % MN, '', HD, '/-! # %s.UD (maw_emit_v5): order-4 u-tube, radius %.4g , of the root w [%s, %s], q [%s, %s], t [%s, %s] -/' % ((MN, info['R']) + tuple(box)), '', 'namespace %s' % MN, '', 'open HA1.GK L8B.F1.Iv', '', 'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join(('⟨%d, %d, %d, %d, %d⟩' % m for m in CS4)), 'def cs : List NPAMMF1.CU4.Mono := csL', '', 'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '', 'def u4pcL : List Int := %s' % il(D4U['pc']), 'def u4hL : List Int := %s' % il(D4U['h']), 'def u4VL : List (List Int) := %s' % il2(D4U['V']), 'def u4YL : List (List Int) := %s' % il2(D4U['Y']), 'def u4Y1L : List (List (List Int)) := %s' % il3(D4U['Y1']), '', 'def D4 : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shU cs) NPAMM1.FNR.FUQ,', '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,', '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (il(D4U['cR']), il(D4U['cI'])), '    V := fun a t => (u4VL.getD a []).getD t 0,', '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (il(D4U['rR']), il(D4U['rI'])), '    Y := fun a c => (u4YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '', 'def ellL : List Int := %s' % il(ELL4), 'def ell : Nat → Int := fun a => ellL.getD a 0', '', 'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '', 'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,', '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal D4.pc cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal D4.pc cs q) →', '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →', '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=', '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl NPAMM1.FNR.FUQ (NPAMMF1.CU4.PcVal D4.pc cs)', '    (NPAMMF1.CU4.hsub_U4 D4 cs NPAMM1.FNR.FUQ rfl rfl rfl)', '', 'def aU : Int := %d' % aU, '', '/-- the u-tube with its facts, whole root -/', 'def ud : MACW1.GL.UT %s %s %s %s %s %s where' % b6, '  hB := by decide +kernel', '  hw0 := by norm_num'] + ud('')
    L += ['theorem PH%d : KT4B.toCE %s.P.ph%d = NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K %d) (NPAMH1.UFN4.eCW4K D4.toKDataA cs %d) aU := NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)' % (b, MN, b, b, b) for b in range(5)] + ['', 'end %s' % MN, '']
    W(out, MN + '.UD', '\n'.join(L).replace('\ndef ', '\nnoncomputable def '))
    mods.append('H %s.UD' % MN)
    mods += ['H %s.G%d' % (MN, j) for j in range(c)] + ['H %s' % x for x in xe]
    for k, b in enumerate(bx):
        NS = MN if whole else '%s.S%d' % (MN, k)
        g = P9.setup(*b['box'])
        s6 = tuple((ql(x) for x in b['box']))
        inb = {id(z) for z in base}
        cl = sorted([(tg(e['a']), e['lab'], None if id(e) in inb else k, e) for e in base + b['es']], key=lambda y: (y[0], y[1]))
        im = sorted({'%s.G%d' % (MN, G[at[wh, e['c']][0]]) for _, _, wh, e in cl})
        ol = [y for y in cl if y[3]['a'] == 12]
        cl = [y for y in cl if y[3]['a'] != 12]
        KO = len(ol)
        c4 = (E5._TC, E5._TC2)
        K = len(cl)
        uds = '%s.ud' % MN if whole else 'ud'
        L = ['import %s' % m for m in im + ['MACW1.PieceXV1'] + (['MACW1.PieceOV1'] if KO else []) + xe] + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 1000000', '', '/-! # %s.Piece (maw_emit_x_v1, maCross2): near piece of MM on the %s w [%s, %s], q [%s, %s], t [%s, %s]%s -/' % ((NS, 'whole root' if whole else 'box') + b['box'] + ('' if whole else ' of the root ' + name,)), '', 'namespace %s' % NS, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR NPAMH1.BNR NPAMH1.BNRU NPAMH1.PBL NPAMH1.PBLU', '', 'noncomputable section', '']
        if not whole:
            L += ['/-- the u-tube of the root on this box -/', 'def ud : MACW1.GL.UT %s %s %s %s %s %s where' % s6, '  hB := by decide +kernel', '  hw0 := by norm_num'] + ud(MN + '.')
        for i, (_, lab, wh, e) in enumerate(cl):
            m, j = at[wh, e['c']]
            X = '%s.G%d.L%d.R%d' % (MN, G[m], m, j)
            a = e['a']
            tail = '%s.ga (by show KT4Y.PosP %s.D (%s.ph %d); exact %s.phPos) (KT4Y.rcZ %s.L%d.R%d.b) %s.rect (by decide +kernel)' % (X, X, uds, B5[a], X, MN, m, j, X)
            L += ['/-- class %s%s -/' % (lab, {10: ', blown-up PNa chart', 11: ', U-chart of PNeM'}.get(a, '')), 'def x%d : MACW1.PX.EntX %s := ' % (i, uds) + ('.b (MACW1.PB.EntB.ofGA %s NPAMC1D.PB4.kfPNaB4 rfl rfl MACW1.PB.kd4 MACW1.PB.par4 %s)' % (uds, tail) if a == 10 else '.m (MACW1.PX.EntM.ofGA %s %s)' % (uds, tail) if a == 11 else '.e (MACW1.GL.Ent.ofGA %s ⟨%d, by decide⟩ %s rfl rfl rfl rfl %s)' % (uds, tg(a), kd(a), tail))]
        for i, (_, lab, wh, e) in enumerate(ol):
            m, j = at[wh, e['c']]
            X = '%s.G%d.L%d.R%d' % (MN, G[m], m, j)
            L += ['/-- escape entry %s, blown-up PNa chart, may be at infinity for some masses -/' % lab, 'def o%d : MACW1.PO.EntO %s := MACW1.PO.EntO.ofGA %s %s.ga (by show KT4Y.PosP %s.D (%s.ph 0); exact %s.phPos) (KT4Y.rcZ %s.L%d.R%d.b) %s.rect (by decide +kernel)' % (i, uds, uds, X, X, uds, X, MN, m, j, X)]
        L += ['', 'def LNL : List Int := %s' % il(c4[0][0]), 'def LDL : List Int := %s' % il(c4[0][1]), 'def LN2L : List Int := %s' % il(c4[1][0]), 'def LD2L : List Int := %s' % il(c4[1][1]), '', 'def pc : MACW1.GL.PC %s %s %s %s %s %s where' % s6, '  L := fun k => LNL.getD k 0', '  D := fun k => LDL.getD k 0', '  hD := by decide +kernel', '  hBt := by decide +kernel', '  ln56 := %d' % g['ln56'], '  ld56 := %d' % g['ld56'], '  hld56 := by decide', '  hB56 := by decide +kernel', '  L2 := fun k => LN2L.getD k 0', '  D2 := fun k => LD2L.getD k 0', '  hD2 := by decide +kernel', '  hBt2 := by decide +kernel', '  kap := %d' % g['KAP'], '  hkap := by decide +kernel', '  hn1 := %d' % g['hn1'], '  hd1 := %d' % g['hd1'], '  hn0 := %d' % g['hn0'], '  hd0 := %d' % g['hd0'], '  hhd1 := by decide', '  hhn1 := by decide', '  hBp1 := by decide +kernel', '  hhd0 := by decide', '  hhn0 := by decide', '  hBp0 := by decide +kernel', '', 'def EL : List (MACW1.PX.EntX %s) := [%s]' % (uds, ', '.join(('x%d' % i for i in range(K)))), 'def ent : Fin %d → MACW1.PX.EntX %s := fun i => EL.getD i.val x0' % (K, uds), '', 'def check (i j : Nat) : Bool := MACW1.PX.chkX pc (EL.getD i x0) (EL.getD j x0)', '', 'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, ''] + w2_text(xe, K, uds) + o_text(xe, K, KO, uds) + ['/-- **the near piece** -/', 'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=', '  MACW1.PO.pieceXO0 %s pc %d ent %d esc (fun i j h => pairs_of_pairsB %d check pairsOK i j h) xoOK (fun i j h => pairs_of_pairsB %d checkO pairsOOK i j h) (by norm_num)' % (uds, K, KO, K, KO) if KO and (not KP) else '  MACW1.PO.pieceXO %s pc %d ent %d EW %d esc (fun i j h => pairs_of_pairsB %d check pairsOK i j h) spOK ppOK xoOK poOK (fun i j h => pairs_of_pairsB %d checkO pairsOOK i j h) (by norm_num)' % (uds, K, KP, KO, K, KO) if KO else '  MACW1.PX.pieceX0 %s pc %d ent (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % (uds, K, K) if not KP else '  MACW1.PX.pieceX %s pc %d ent %d EW (fun i j h => pairs_of_pairsB %d check pairsOK i j h) spOK ppOK (by norm_num)' % (uds, K, KP, K), '', 'end', '', 'end %s' % NS, '', '#print axioms %s.piece' % NS, '']
        W(out, NS + '.Piece', '\n'.join(L))
        mods.append('H %s.Piece' % NS)
    open(os.path.join(out, 'MACWR', name, 'MODULES.txt'), 'w').write('\n'.join(mods) + '\n')
    json.dump([[str(v) for v in b['box']] for b in bx], open(os.path.join(out, 'MACWR', name, 'BOXES.json'), 'w'))
    print('EMIT5', name, 'escape', sum((1 for e in al if e['a'] == 12)), 'whole' if whole else 'boxes %d' % len(bx), 'left', 0 if KP else len(d['job']['left']), 'weight2', [len(p['T']['tubes']) for p in w2], 'u radius', info['R'], 'spread', round(info['spread'], 5), 'modules', len(mods))
if __name__ == '__main__':
    if sys.argv[1] == 'kit11':
        mode_kit11(sys.argv[2], sys.argv[3])
    elif sys.argv[1] == 'kit12':
        mode_kit12(sys.argv[2])
    else:
        mode_root(sys.argv[2], sys.argv[3], sys.argv[4], float(sys.argv[5]) if len(sys.argv) > 5 else 0.12)

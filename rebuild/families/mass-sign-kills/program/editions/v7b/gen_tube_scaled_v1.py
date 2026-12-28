"""Writes the two chart modules of a scaled chart (unknown j = X_j s^EX_j 2^E2_j)."""
import os
import sys
sys.path.insert(0, sys.argv[1])
import pk2_gen_v7 as G
import tube_forms_v2 as TF

def ins(t):
    o = t[0]
    i = lambda v: '(%d)' % v if v < 0 else str(v)
    if o in ('var', 'neg'):
        return '.%s %d' % (o, t[1])
    if o in ('add', 'sub', 'mul', 'pow'):
        return '.%s %d %d' % (o, t[1], t[2])
    if o == 'cst':
        return '.cst %s %s' % (i(t[1]), i(t[2]))
    if o == 'kmul':
        return '.kmul %d %s %s' % (t[1], i(t[2]), i(t[3]))
    return '.cstD %s %s %d' % (i(t[1]), i(t[2]), t[3])

def text(P, r):
    g = lambda a, b: '(((%d : ℤ) : ℂ) + ((%d : ℤ) : ℂ) * Complex.I)' % (a, b)
    t = P[r]
    o = t[0]
    if o == 'var':
        return 'v %d' % t[1]
    if o == 'cst':
        return g(t[1], t[2])
    if o == 'kmul':
        return '(%s * %s)' % (g(t[2], t[3]), text(P, t[1]))
    assert o in ('add', 'sub', 'mul'), t
    return '(%s %s %s)' % (text(P, t[1]), {'add': '+', 'sub': '-', 'mul': '*'}[o], text(P, t[2]))

def prog_scaled(K, f, pat):

    P = G.Prog()
    v = [G.Reg(P, P.var(a)) for a in range(19)]
    N, D = TF.forms_scaled(v[13:], v[:3], K, f, *pat)
    L = dict(TF.LAST)
    o = []
    for side in (0, 1):
        gr, gi, h, r1, r2 = v[3 + 5 * side:8 + 5 * side]
        g_ = gr + gi * 1j
        hg = (h * h) * g_
        o += [r1 * 1j - g_ * D, (r2 * 1j + hg * N) if side == 0 else (r2 * 1j - hg * N)]
    return P.ins, [z.i for z in o], (L['P'].v.i, L['P'].o, L['P'].b), (L['Cq'].v.i, L['Cq'].o, L['Cq'].b), (L['no'], L['nb'], L['do'], L['db'])

def main():
    out, name, cls = sys.argv[2:5]
    EX = [int(v) for v in sys.argv[5].split(',')]
    MU, MC, MT = map(int, sys.argv[6:9])
    E2 = [int(v) for v in sys.argv[9].split(',')]
    K = {'mix1': 0, 'mx2': 1, 'mix2': 1, 'mix3': 2}[cls]
    cl = ('mix1', 'mix2', 'mix3')[K]
    pat = (EX, MU, MC, MT, E2)
    pos, neg = (lambda v: '[%s]' % ', '.join(str(max(x, 0)) for x in v)), (lambda v: '[%s]' % ', '.join(str(max(-x, 0)) for x in v))
    pe = '%s %s %s %s' % (pos(EX), neg(EX), pos(E2), neg(E2))
    HD = '\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.all false\n\n/-! %s (seHv1 py/gen_tube_scaled_v1.py): scaled own chart, class ' + cl + \
        ', EX = %s, MU = %d, MC = %d, MT = %d, E2 = %s -/\n' % (EX, MU, MC, MT, E2)
    A = 'import SEHV.TubeProgHV1\n' + HD % ('SEHV.CSP.' + name) + '\nnamespace SEHV.CSP.%s\n\nopen MixHoTM.V0\n\n' % name
    B = 'import SEHV.TubeKillGV1\nimport SEHV.CSP.%s\n' % name + HD % ('SEHV.CSG.' + name) + '''
namespace SEHV.CSG.%s

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixTM5 MixTMS MixTMKitsW192 PK2 EKSL.TC SEHV.TubeProg2 SEHV.TubeTest2 SEHV.TubeProgH SEHV.TubeKill4 SEHV.TubeKillH
open SEHV.TubeKillG SEHV.CSP.%s

noncomputable section

''' % (name, name)
    mono = lambda o, b: '(v 0 ^ %d * 2 ^ %d / (v 0 ^ %d * 2 ^ %d))' % (max(o, 0), max(b, 0), max(-o, 0), max(-b, 0))
    for j in range(6):
        B += '''theorem fs%d (v : ℕ → ℂ) : EKSL.TSc.Fs %s (v 0) (fun j => v (13 + j)) %d = v %d * v 0 ^ %d * 2 ^ %d / (v 0 ^ %d * 2 ^ %d) := by
  simp [EKSL.TSc.Fs]
''' % (j, pe, j, 13 + j, max(EX[j], 0), max(E2[j], 0), max(-EX[j], 0), max(-E2[j], 0))
    B += '''theorem ps0 (v : ℕ → ℂ) : EKSL.TSc.pS %d %d %d v 0 = v 0 ^ %d := by simp [EKSL.TSc.pS]
theorem ps1 (v : ℕ → ℂ) : EKSL.TSc.pS %d %d %d v 1 = %s := by simp [EKSL.TSc.pS]
theorem ps2 (v : ℕ → ℂ) : EKSL.TSc.pS %d %d %d v 2 = v 2 * v 0 ^ %d := by simp [EKSL.TSc.pS]
''' % (MU, MC, MT, MU, MU, MC, MT, 'v 1' if MC == 0 else '1 + v 1 * v 0 ^ %d' % MC, MU, MC, MT, MT)
    ln = []
    for f in range(4):
        P, o, (pr, po, pb), (cr, co, cb), (no, nb, do, db) = prog_scaled(K, f, pat)
        ln.append(len(P))
        A += 'noncomputable def prog%d : List Ins := [%s]\nnoncomputable def out%d : List ℕ := [%s]\n' % (f, ', '.join(map(ins, P)), f, ', '.join(map(str, o)))
        mn = lambda o, b: '(s ^ %d * 2 ^ %d / (s ^ %d * 2 ^ %d))' % (max(-o, 0), max(-b, 0), max(o, 0), max(b, 0))
        l, lN = mn(do, db), mn(no, nb)
        ro, rb = do - no, db - nb
        B += '''def ln%d : ℂ → ℂ := fun s => %s
def l%d : ℂ → ℂ := fun s => %s
theorem hl%d : ∀ s : ℝ, 0 < s → ∃ ρ : ℝ, 0 < ρ ∧ ln%d (s : ℂ) = (ρ : ℂ) * l%d (s : ℂ) := by
  intro s hs
  have hC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  refine ⟨s ^ %d * 2 ^ %d / (s ^ %d * 2 ^ %d), by positivity, ?_⟩
  simp only [ln%d, l%d]; push_cast; field_simp
theorem hP%d (v : ℕ → ℂ) (h : v 0 ≠ 0) : PP %d (EKSL.TSc.pS %d %d %d v 0) (EKSL.TSc.pS %d %d %d v 2) (EKSL.TSc.Fs %s (v 0) (fun j => v (13 + j)) 0) = %s * %s := by
  rw [ps0, ps2, fs0]
  simp (config := { decide := true }) only [PP, ↓reduceIte]; push_cast; field_simp; try ring
theorem hC%d (v : ℕ → ℂ) (h : v 0 ≠ 0) : EKSL.TSc.pS %d %d %d v 1 * qq %d (EKSL.TSc.pS %d %d %d v 2) = %s * %s := by
  rw [ps1, ps2]
  simp (config := { decide := true }) only [qq, ↓reduceIte]; push_cast; field_simp; try ring
theorem val%d (v : ℕ → ℂ) (h : v 0 ≠ 0) : ∀ i < 4, rget (ceval v prog%d) (out%d.getD i 0) =
    outN (ln%d (v 0) * NF %d %d (EKSL.TSc.pS %d %d %d v 0) (EKSL.TSc.pS %d %d %d v 1) (EKSL.TSc.pS %d %d %d v 2) (EKSL.TSc.Fs %s (v 0) (fun j => v (13 + j))))
      (l%d (v 0) * DF %d %d (EKSL.TSc.pS %d %d %d v 0) (EKSL.TSc.pS %d %d %d v 1) (EKSL.TSc.pS %d %d %d v 2) (EKSL.TSc.Fs %s (v 0) (fun j => v (13 + j)))) v i := by
  intro i hi
  generalize hR : ceval v prog%d = R
  simp (config := { maxSteps := 200000000 }) only [prog%d, ceval, List.foldl_cons, List.foldl_nil, cstep, rget, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, zero_add, tsub_zero, List.getD_cons_zero, List.getD_cons_succ] at hR
  subst hR
  interval_cases i <;>
    simp (config := { maxSteps := 200000000 }) only [out%d, rget, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      List.getD_cons_zero, List.getD_cons_succ, zero_add, tsub_zero] <;>
    simp (config := { failIfUnchanged := false }) only [gmk] <;>
    simp only [outN, NF, DF, NN, DD, AA, BB, WW, gg, ln%d, l%d] <;>
    simp (config := { failIfUnchanged := false }) only [hP%d v h, hC%d v h] <;>
    simp (config := { failIfUnchanged := false }) only [fs0, fs1, fs2, fs3, fs4, fs5] <;>
    generalize %s = P <;>
    generalize %s = c <;>
    push_cast <;>
    field_simp <;>
    try ring
theorem ok%d : ProgOK prog%d := progOK_of _ (by decide +kernel)

''' % (f, lN, f, l, f, f, f, max(ro, 0), max(rb, 0), max(-ro, 0), max(-rb, 0), f, f, f, K, MU, MC, MT, MU, MC, MT, pe, mono(po, pb), text(P, pr), f, MU, MC, MT, K, MU, MC, MT, mono(co, cb), text(P, cr),
       f, f, f, f, f, K, MU, MC, MT, MU, MC, MT, MU, MC, MT, pe, f, f, K, MU, MC, MT, MU, MC, MT, MU, MC, MT, pe, f, f, f, f, f, f, f, text(P, pr), text(P, cr), f, f)
    A += '\n/-- the program and the registers of form `f` -/\nnoncomputable def progF (f : ℕ) : List Ins := match f with | 0 => prog0 | 1 => prog1 | 2 => prog2 | _ => prog3\n' \
         'noncomputable def outF (f : ℕ) : List ℕ := match f with | 0 => out0 | 1 => out1 | 2 => out2 | _ => out3\n\nend SEHV.CSP.%s\n' % name
    maps = '(uS %d) (CS %d) (tS %d) gS (oS %s)' % (MU, MC, MT, pe)
    B += '''section
variable (Kt : PK) (hK : LOK Kt) (hS : Kt.S = 64) (hsub : ∀ e ∈ M4, e ∈ MF Kt) (wd : ℕ) (ts6 tsY : List (ℕ × ℕ × ℕ))
  (c0 h0 c1 h1 c2 h2 : ℤ) (st : List (List ((ℕ × ℕ × ℕ) × ℤ))) (cenSt : List (List (ℕ × ℕ))) (radN : List ℕ) (body : List Ins) (outB : List ℕ)
  (cs : List (ℤ × ℤ × ℕ × ℕ)) (hside : sideOK h0 h1 h2 st = true)
include hK hS hsub hside
theorem killS (f : ℕ) (neg : Bool) (h : testP (progF f) (outF f) (if neg then 1 else 0) Kt hK wd ts6 c0 h0 c1 h1 c2 h2 st cenSt radN cs = true) :
    RG.RestBoxKillAll {g | g.1 ∈ sideSetG .%s %s neg Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB} := by
  match f with
  | 0 => exact killGenG 0 .%s _ _ _ _ (gS_u %d) _ _ _ (scaleG_of 0 .%s %s %d %d %d ln0 l0 hl0) prog0 out0 ok0 val0 gS_0 Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB neg cs hside h
  | 1 => exact killGenG 1 .%s _ _ _ _ (gS_u %d) _ _ _ (scaleG_of 1 .%s %s %d %d %d ln1 l1 hl1) prog1 out1 ok1 val1 gS_0 Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB neg cs hside h
  | 2 => exact killGenG 2 .%s _ _ _ _ (gS_u %d) _ _ _ (scaleG_of 2 .%s %s %d %d %d ln2 l2 hl2) prog2 out2 ok2 val2 gS_0 Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB neg cs hside h
  | (n + 3) => exact killGenG 3 .%s _ _ _ _ (gS_u %d) _ _ _ (scaleG_of 3 .%s %s %d %d %d ln3 l3 hl3) prog3 out3 ok3 val3 gS_0 Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB neg cs hside h
/-- the kill set of ekChart1's mapped link: `phi = EKSL.TSc.phiS`, `W = wCan (Fs ..)`, `0 < s` -/
theorem killTube (fA fB : ℕ) (hA : testP (progF fA) (outF fA) 0 Kt hK wd ts6 c0 h0 c1 h1 c2 h2 st cenSt radN cs = true)
    (hB : testP (progF fB) (outF fB) 1 Kt hK wd ts6 c0 h0 c1 h1 c2 h2 st cenSt radN cs = true) :
    RG.RestBoxKillAll {g | g.1 ∈ EKSL.TM.tubeSetG (C1PD.canCls .%s) (EKSL.TSc.phiS %d %d %d) (fun s _ _ y => C1PD.wCan (EKSL.TSc.Fs %s (s : ℂ) y)) (fun s _ _ => 0 < s)
      Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB} :=
  tubeSetG_of .%s %s Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB
    (killS Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB cs hside fA false hA)
    (killS Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB cs hside fB true hB)
''' % ((cl, maps) + (cl, MU, cl, pe, MU, MC, MT) * 4 + (cl, MU, MC, MT, pe, cl, maps))
    if not any(EX) and (MU, MC, MT) == (1, 0, 0):
        B += '''/-- plain type: the kill set of the unmapped link -/
theorem killTubeP (fA fB : ℕ) (hA : testP (progF fA) (outF fA) 0 Kt hK wd ts6 c0 h0 c1 h1 c2 h2 st cenSt radN cs = true)
    (hB : testP (progF fB) (outF fB) 1 Kt hK wd ts6 c0 h0 c1 h1 c2 h2 st cenSt radN cs = true) :
    RG.RestBoxKillAll {g | g.1 ∈ EKSL.TC.tubeSet .%s (fun u _ _ y => EKSL.TSc.Fs %s (u : ℂ) y) Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB} := by
  have k := killTube Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB cs hside fA fB hA hB
  intro m0 m1 m2 m3 m4 m5 Eend i1 i2 i3 hB'
  refine k m0 m1 m2 m3 m4 m5 Eend i1 i2 i3 ?_
  obtain ⟨u, C, t, y, hb, hu, hy, h⟩ := hB'
  refine ⟨u, C, t, y, hb, hu, hy, ?_⟩
  simpa [EKSL.TSc.phiS, EKSL.TSc.uR, EKSL.TSc.CR, EKSL.TSc.tR] using h
''' % (cl, pe)
    B += 'end\n\nend\n\nend SEHV.CSG.%s\n\n#print axioms SEHV.CSG.%s.killTube\n' % (name, name)
    for d, t in (('CSP', A), ('CSG', B)):
        os.makedirs('%s/SEHV/%s' % (out, d), exist_ok=True)
        fn = '%s/SEHV/%s/%s.lean' % (out, d, name)
        with open('%s.tmp%d' % (fn, os.getpid()), 'w') as fh:
            fh.write(t)
        os.replace('%s.tmp%d' % (fn, os.getpid()), fn)
    print('wrote', name, 'instructions', ln)

if __name__ == '__main__':
    main()

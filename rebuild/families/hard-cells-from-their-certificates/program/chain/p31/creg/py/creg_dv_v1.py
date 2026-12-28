v=lambda k:('v',k)
M=lambda a,b:('*',a if isinstance(a,tuple) else v(a),b if isinstance(b,tuple) else v(b)); A=lambda a,b:('+',a if isinstance(a,tuple) else v(a),b if isinstance(b,tuple) else v(b)); S=lambda a,b:('-',a if isinstance(a,tuple) else v(a),b if isinstance(b,tuple) else v(b)); C=lambda n:('c',n)
TAIL=[(196,'ih0',('r',180)),(197,'ix2',('r',185)),(198,'im5',('r',152)),(199,'g',M(181,196)),(200,'S',M(M(169,166),196)),(201,'x0',A(M(154,149),M(M(C(3),164),113))),(202,'xm',M(152,150)),
 (203,'X3p',A(M(202,S(C(1),171)),201)),(204,'X3m',A(M(202,A(C(1),171)),201)),(205,'fp',M(M(S(161,M(171,153)),113),197)),(206,'fm',M(M(A(161,M(171,153)),113),197)),(207,'ifp',('r',205)),(208,'ifm',('r',206)),
 (209,'mh',M(167,196)),(210,'Ap',M(209,M(203,207))),(211,'Am',M(209,M(204,208))),(212,'yp',M(168,205)),(213,'ym',M(168,206)),(214,'y2p',M(212,212)),(215,'y2m',M(213,213)),(216,'b0',M(M(C(3),152),200)),
 (217,'Bp',M(216,214)),(218,'Bm',M(216,215)),(219,'kp',M(214,M(212,198))),(220,'km',M(215,M(213,198))),(221,'o2',M(38,38)),(222,'o6',M(221,M(221,221))),(223,'m55',M(M(167,167),152)),(224,'d',M(222,223)),(225,'L',('r',224))]
assert [t[0] for t in TAIL]==list(range(196,226))
ROWSD=[38,39,58,83,89,122,152,171,180,185,199,200,205,206,210,211,217,218,219,220,225]
def ce(t):
    o=t[0]
    if o=='v': return '(.var %d)'%t[1]
    if o=='c': return '(.cst SCi 0)' if t[1]==1 else '(.cst (%d * SCi) 0)'%t[1]
    return '(.%s %s %s)'%({'+':'add','-':'sub','*':'mul'}[o],ce(t[1]),ce(t[2]))
def ex(t):
    o=t[0]
    if o=='v': return 'S %d'%t[1]
    if o=='c': return '%d'%t[1]
    return '(%s %s %s)'%(ex(t[1]),o,ex(t[2]))
def js(t,SC):
    o=t[0]
    if o=='v': return ['var',t[1]]
    if o=='c': return ['cst',t[1]*SC,0]
    return [{'+':'add','-':'sub','*':'mul'}[o],js(t[1],SC),js(t[2],SC)]
if __name__=='__main__':
    OPT='set_option autoImplicit false\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 200000\n\n'
    L=['import PHSZ.LetV1\nimport PHZ1.CovV1\n',OPT+'''/-! # PHZ1.DvProgV1 (maker, 2026-12-23): **THE DIVIDED SYSTEM AT `zeta = 1`**: at `s = 1`, `alpha = -2`, `t = 4` the two end relations have a common zero for every block; with `h = 1 - r^2` divided out they read
`A t^3 - g t - 1 - B / t = 0`, `t^3 (a3 + o t) = (h f)^3 / m5`. `pD` = the slots 14 .. 195 of `PHSZ.pG` and 30 steps for these numbers (both signs of `alpha`); `D_eqs`, `pD_low`; `dv_rel` = the algebra. Written by creg/py/creg_dv_v1.py. Standard axioms only. -/

namespace PHZ1

open PHSZ
open MixTM5 MixTMS MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr
open MIXC T85BP1 MixFact MixSE C1PL MixHoTM.Chk
open CBL1.DeadNoDc HA1.GK MinkALeaf DQ1bBK.DF DQ1bBK.DFU DQ1bBK.WC
open KGP1.PB RKOMX

noncomputable section

/-- slots 196 .. 225 -/
def tailN : List Step :=
  [''']
    for i,(k,n,t) in enumerate(TAIL): L.append('   %s%s  -- %d %s'%('.rcp %d'%t[1] if t[0]=='r' else '.ce '+ce(t),']' if i==len(TAIL)-1 else ',',k,n))
    L.append('''
def pD (c : ℤ) : List Step := (pG c).take 182 ++ tailN

theorem tailN_length : tailN.length = 30 := rfl
theorem take_len (c : ℤ) : ((pG c).take 182).length = 182 := by rw [List.length_take, pG_length]; rfl
theorem pD_length (c : ℤ) : (pD c).length = 212 := by unfold pD; rw [List.length_append, take_len, tailN_length]

structure DEq (S : ℕ → ℂ) : Prop where''')
    for k,n,t in TAIL: L.append('  e%d : S %d = %s'%(k,k,'1 / S %d'%t[1] if t[0]=='r' else ex(t)))
    L.append('''
theorem D_eqs (E0 : ℕ → ℂ) : DEq (MinkALeaf.sem tailN 196 E0) := by
  have c1 : cval SCi 0 = (1 : ℂ) := DQ1bBK.DF.cval_one
  have c3 : cval (3 * SCi) 0 = (3 : ℂ) := by rw [PHCR.cval_n]; norm_num
  have ce : ∀ (j m : ℕ) (hm : 196 + j = m) (hj : j < tailN.length) (e : CE) (hs : tailN[j] = Step.ce e) (hv : e.vb m = true), MinkALeaf.sem tailN 196 E0 m = e.eval (MinkALeaf.sem tailN 196 E0) :=
    fun j m hm hj e hs hv => JK2KG.R5.getce _ 196 E0 j m hm hj e hs hv
  have rc : ∀ (j m : ℕ) (hm : 196 + j = m) (hj : j < tailN.length) (i : ℕ) (hs : tailN[j] = Step.rcp i) (hi : i < m), MinkALeaf.sem tailN 196 E0 m = 1 / MinkALeaf.sem tailN 196 E0 i :=
    fun j m hm hj i hs hi => JK2KG.R5.getrcp _ 196 E0 j m hm hj i hs hi
  constructor''')
    for i,(k,n,t) in enumerate(TAIL):
        if t[0]=='r': L.append('  · exact rc %d %d rfl (by rw [tailN_length]; norm_num) %d rfl (by norm_num)'%(i,k,t[1]))
        else:
            e=ex(t); cs=[c for c,n_ in (('c1','(1 '),('c3','(3 ')) if n_ in e]; L.append('  · rw [ce %d %d rfl (by rw [tailN_length]; norm_num) _ rfl rfl]; simp only [%s]'%(i,k,', '.join(['CE.eval']+cs)))
    L.append('''
theorem pD_eqs (c : ℤ) (v : ℕ → ℂ) : DEq (MinkALeaf.sem (pD c) 14 v) := by
  have e1 : MinkALeaf.sem (pD c) 14 v = MinkALeaf.sem tailN 196 (MinkALeaf.sem ((pG c).take 182) 14 v) := by
    unfold pD; rw [DQ1bBK.WR.sem_app, take_len]
  rw [e1]; exact D_eqs _

/-- below slot 196 both programs agree -/
theorem pD_low (c : ℤ) (v : ℕ → ℂ) (k : ℕ) (hk : k < 196) : MinkALeaf.sem (pD c) 14 v k = MinkALeaf.sem (pG c) 14 v k := by
  have e1 : MinkALeaf.sem (pD c) 14 v = MinkALeaf.sem tailN 196 (MinkALeaf.sem ((pG c).take 182) 14 v) := by
    unfold pD; rw [DQ1bBK.WR.sem_app, take_len]
  have e2 : MinkALeaf.sem (pG c) 14 v = MinkALeaf.sem ((pG c).drop 182) 196 (MinkALeaf.sem ((pG c).take 182) 14 v) := by
    conv_lhs => rw [← List.take_append_drop 182 (pG c)]
    rw [DQ1bBK.WR.sem_app, take_len]
  rw [e1, e2, DQ1bBK.WR.sem_low _ _ _ k hk, DQ1bBK.WR.sem_low _ _ _ k hk]

/-! ## the algebra -/

/-- **the divided system** from the slot, relation 1 and relation 2 with `G3' = h X - 3 o FS k2` -/
theorem dv_alg {h m5 o t c X2 H0 H1 F X FS k2 a3 : ℂ} (hh : h ≠ 0) (h5 : m5 ≠ 0) (h2 : X2 ≠ 0) (h0 : H0 ≠ 0) (hF : F ≠ 0) (ht : t ≠ 0) (ho : o ≠ 0)
    (hc : c ^ 3 = m5 * (a3 + o * t)) (hA : h * F = X2 * t * c)
    (hII : m5 ^ 2 * (h * X - 3 * o * FS * k2) * t ^ 2 - 3 * m5 ^ 2 * FS * a3 * k2 * t = c * (H0 + H1 * t)) :
    -1 + -(H1 / H0) * t + m5 ^ 2 / H0 * (X / (F / X2)) * t ^ 3 + -(3 * m5 * (FS * k2 / H0) * (h * (F / X2)) ^ 2) / t = 0 ∧
      t ^ 3 * (a3 + o * t) = (h * (F / X2)) ^ 3 / m5 ∧
      (-(3 * m5 * (FS * k2 / H0) * (h * (F / X2)) ^ 2) / t) ^ 3 * (o ^ 6 * (1 / (o ^ 6 * m5 ^ 5))) = (3 * (-(FS * k2 / H0))) ^ 3 * (t ^ 3 * (a3 + o * t) ^ 2) := by
  have hf0 : F / X2 ≠ 0 := div_ne_zero hF h2
  have hF' : F = F / X2 * X2 := (div_mul_cancel₀ F h2).symm
  generalize F / X2 = f at hf0 hF' ⊢
  have hct : c * t = h * f := by
    apply mul_left_cancel₀ h2
    rw [hF'] at hA
    linear_combination -hA
  have hQ : m5 * (t ^ 3 * (a3 + o * t)) = (h * f) ^ 3 := by
    rw [← hct]; linear_combination (-(t ^ 3)) * hc
  have key : m5 ^ 2 * X * h * t ^ 4 - 3 * m5 * (FS * k2) * (h * f) ^ 3 = h * f * t * (H0 + H1 * t) := by
    linear_combination t ^ 2 * hII + (3 * m5 * FS * k2) * hQ + (t * (H0 + H1 * t)) * hct
  refine ⟨?_, ?_, ?_⟩
  · have e : -1 + -(H1 / H0) * t + m5 ^ 2 / H0 * (X / f) * t ^ 3 + -(3 * m5 * (FS * k2 / H0) * (h * f) ^ 2) / t =
        (m5 ^ 2 * X * h * t ^ 4 - 3 * m5 * (FS * k2) * (h * f) ^ 3 - h * f * t * (H0 + H1 * t)) / (h * f * t * H0) := by
      field_simp
      ring
    rw [e, key, sub_self, zero_div]
  · rw [eq_div_iff h5, ← hQ]; ring
  · have e6 : o ^ 6 * (1 / (o ^ 6 * m5 ^ 5)) = 1 / m5 ^ 5 := by field_simp
    rw [e6]
    have e2 : (h * f) ^ 6 = (m5 * (t ^ 3 * (a3 + o * t))) ^ 2 := by rw [hQ]; ring
    have e3 : (-(3 * m5 * (FS * k2 / H0) * (h * f) ^ 2) / t) ^ 3 * (1 / m5 ^ 5) = -(27 * m5 ^ 3 * (FS * k2 / H0) ^ 3 * (h * f) ^ 6) / (t ^ 3 * m5 ^ 5) := by
      field_simp
      ring
    rw [e3, e2, div_eq_iff (mul_ne_zero (pow_ne_zero 3 ht) (pow_ne_zero 5 h5))]
    ring

/-- the same with the numbers of the program -/
theorem dv_rel {h m5 o t c X2 H0 H1 F X FS k2 a3 : ℂ} {ih0 ix2 im5 g S f iff mh A y y2 b0 B kk L : ℂ} (hh : h ≠ 0) (h5 : m5 ≠ 0) (h2 : X2 ≠ 0) (h0 : H0 ≠ 0) (hf : f ≠ 0) (ht : t ≠ 0) (ho : o ≠ 0)
    (hc : c ^ 3 = m5 * (a3 + o * t)) (hA : h * F = X2 * t * c)
    (hII : m5 ^ 2 * (h * X - 3 * o * FS * k2) * t ^ 2 - 3 * m5 ^ 2 * FS * a3 * k2 * t = c * (H0 + H1 * t))
    (e1 : ih0 = 1 / H0) (e2 : ix2 = 1 / X2) (e3 : im5 = 1 / m5) (e4 : g = H1 * ih0) (e5 : S = FS * k2 * ih0) (e6 : f = F * ix2) (e7 : iff = 1 / f) (e8 : mh = m5 * m5 * ih0)
    (e9 : A = mh * (X * iff)) (e10 : y = h * f) (e11 : y2 = y * y) (e12 : b0 = 3 * m5 * S) (e13 : B = b0 * y2) (e14 : kk = y2 * (y * im5))
    (e15 : L = 1 / (o * o * (o * o * (o * o)) * (m5 * m5 * (m5 * m5) * m5))) :
    -1 + -g * t + A * t ^ 3 + -B / t = 0 ∧ t ^ 3 * (a3 + o * t) = kk ∧ (-B / t) ^ 3 * (o ^ 6 * L) = (3 * (-S)) ^ 3 * (t ^ 3 * (a3 + o * t) ^ 2) := by
  have hF : F ≠ 0 := by intro h'; apply hf; rw [e6, h', zero_mul]
  have ff : f = F / X2 := by rw [e6, e2, mul_one_div]
  obtain ⟨r1, r2, r3⟩ := dv_alg hh h5 h2 h0 hF ht ho hc hA hII
  rw [← ff] at r1 r2 r3
  have gg : g = H1 / H0 := by rw [e4, e1, mul_one_div]
  have ss : S = FS * k2 / H0 := by rw [e5, e1, mul_one_div]
  have aa : A = m5 ^ 2 / H0 * (X / f) := by rw [e9, e8, e7, e1, mul_one_div, mul_one_div]; ring
  have bb : B = 3 * m5 * (FS * k2 / H0) * (h * f) ^ 2 := by rw [e13, e12, e11, e10, ss]; ring
  have kc : kk = (h * f) ^ 3 / m5 := by rw [e14, e11, e10, e3, mul_one_div]; ring
  have ll : L = 1 / (o ^ 6 * m5 ^ 5) := by rw [e15]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [gg, aa, bb]; exact r1
  · rw [kc]; exact r2
  · rw [bb, ll, ss]; exact r3

end

end PHZ1

#print axioms PHZ1.pD_eqs
#print axioms PHZ1.pD_low
#print axioms PHZ1.dv_rel''')
    open('@ROOT@/p31/creg/lean/PHZ1/DvProgV1.lean','w').write('\n'.join(L)+'\n'); print('written',len(TAIL))

import PosBox
import SemR
import SemX
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000

/-!
# RspBox: the second tile of a box

`second`: the first 15 unknowns of the second tile are the letters of the configuration. `lin_zero`: the linear part of a zero is unique.
`boxC_sound`: a passed box of a complex class: the linear layer has one solution, and `H` is not zero.
`boxX_sound`: a passed box of the cut: `nhv > 0`. -/

namespace P32T
open GK F7W PTM PT WT Complex P32L

/-- all classes at once are in the unit ball -/
theorem inB_all {q : TL ℝ} (h2 : |q.s2c| ≤ 1) (h3 : |q.s3c| ≤ 1) (h4 : |q.t2c| ≤ 1) (h5 : |q.t3c| ≤ 1) : InB allB (cls q) := by
  have key : ∀ x : ℝ, |x| ≤ 1 → ‖(x : ℂ) - ((0 : ℤ) : ℂ) / 2 ^ 40‖ ≤ ((1099511627776 : ℕ) : ℝ) / 2 ^ 40 := by
    intro x hx
    rw [abs_le] at hx
    refine ball_real (le_trans ?_ hx.1) (hx.2.trans ?_) <;> norm_num
  exact InB.cons (key _ h2) (InB.cons (key _ h3) (InB.cons (key _ h4) (InB.cons (key _ h5) InB.nil)))

/-- one class -/
theorem inB_cl {q : TL ℝ} (s2 s3 t2 t3 : ℤ) (h2 : q.s2c = s2) (h3 : q.s3c = s3) (h4 : q.t2c = t2) (h5 : q.t3c = t3) :
    InB (clB s2 s3 t2 t3) (cls q) := by
  have key : ∀ (x : ℝ) (s : ℤ), x = s → ‖(x : ℂ) - ((PT.imul s 1099511627776 : ℤ) : ℂ) / 2 ^ 40‖ ≤ ((0 : ℕ) : ℝ) / 2 ^ 40 := by
    intro x s hx
    rw [imul_eq, hx]
    push_cast
    rw [show (1099511627776 : ℂ) = 2 ^ 40 from by norm_num, mul_div_assoc, div_self (pow_ne_zero _ two_ne_zero), mul_one, sub_self, norm_zero, zero_div]
  exact InB.cons (key _ _ h2) (InB.cons (key _ _ h3) (InB.cons (key _ _ h4) (InB.cons (key _ _ h5) InB.nil)))

/-! ## Uniqueness of a linear part -/

theorem lin_zero {X : Type*} [TopologicalSpace X] {m : ℕ} {A : ATile X m} {Z : Set (Pt X m)} (hA : A.Good Z) {p : X} (hp : p ∈ A.box)
    {z : Fin m → ℂ} (hz : A.Inner p z) (hzZ : (p, z) ∈ Z) {d : Fin m → ℂ} (h : ∀ e : ℂ, (p, fun i => z i + e * d i) ∈ Z) : ∀ i, d i = 0 := by
  have h1 : ∀ i, ∀ᶠ e : ℂ in nhds 0, ‖z i + e * d i - A.c p i‖ ≤ A.r i := by
    intro i
    have hc : Continuous fun e : ℂ => ‖z i + e * d i - A.c p i‖ := by fun_prop
    have h0 : ‖z i + 0 * d i - A.c p i‖ < A.r i := by
      rw [zero_mul, add_zero]
      exact lt_of_le_of_lt (hz i) (hA.qr i)
    exact (hc.continuousAt.eventually_lt continuousAt_const h0).mono fun e he => he.le
  have h2 : ∀ᶠ e : ℂ in nhds 0, ∀ i, ‖z i + e * d i - A.c p i‖ ≤ A.r i := Filter.eventually_all.mpr h1
  obtain ⟨e, he, hne⟩ := ((h2.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have h3 := hA.uniq p hp _ _ (h e) hzZ he (hz.inTube hA)
  intro i
  have h4 : z i + e * d i = z i := congrFun h3 i
  have h5 : e * d i = 0 := by linear_combination h4
  exact (mul_eq_zero.mp h5).resolve_left hne

/-! ## The first 15 unknowns of the second tile -/

theorem tlR_congr {l l' : List ℂ} (w : List ℂ) (h : ∀ j < 15, l.getD j 0 = l'.getD j 0) : tlR l w = tlR l' w := by
  simp only [tlR, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), h 5 (by norm_num),
    h 6 (by norm_num), h 7 (by norm_num), h 8 (by norm_num), h 9 (by norm_num), h 10 (by norm_num), h 11 (by norm_num), h 12 (by norm_num),
    h 13 (by norm_num), h 14 (by norm_num)]

/-- the values of the pins of the second tile -/
noncomputable def pvR (q : TL ℝ) (p : Fin 2 → ℝ) : List ℂ := pvB (oP q ++ cls q) p

theorem tlR_eq {q : TL ℝ} (hq : Act q) {l : List ℂ} (hc : l.getD 1 0 = (q.c : ℂ)) : tlR l (pvR q (pt2 q)) = tlP l (pvB (sP q ++ cls q) (pt2 q)) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := hq.outs
  have key : ∀ (x y : ℝ), x = 1 + q.c^3 * y → (1 : ℂ) + (q.c : ℂ)^3 * (y : ℂ) = (x : ℂ) := by
    intro x y h
    rw [h]
    push_cast
    ring
  have key2 : (2 : ℂ) + (q.c : ℂ)^3 * ((outF q 7 : ℝ) : ℂ) = (q.Mp : ℂ) := by
    rw [o7]
    push_cast
    ring
  have e : tlR l (pvR q (pt2 q)) = { tlP l (pvB (sP q ++ cls q) (pt2 q)) with
      L := 1 + (l.getD 1 0)^3 * ((outF q 0 : ℝ) : ℂ), R := 1 + (l.getD 1 0)^3 * ((outF q 1 : ℝ) : ℂ)
      mu := 1 + (l.getD 1 0)^3 * ((outF q 2 : ℝ) : ℂ), y0 := 1 + (l.getD 1 0)^3 * ((outF q 3 : ℝ) : ℂ)
      y1 := 1 + (l.getD 1 0)^3 * ((outF q 4 : ℝ) : ℂ), eJ := 1 + (l.getD 1 0)^3 * ((outF q 5 : ℝ) : ℂ)
      N1 := 1 + (l.getD 1 0)^3 * ((outF q 6 : ℝ) : ℂ), Mp := 2 + (l.getD 1 0)^3 * ((outF q 7 : ℝ) : ℂ)
      Y1S := 1 + (l.getD 1 0)^3 * ((outF q 8 : ℝ) : ℂ) } := rfl
  rw [e, hc, key _ _ o0, key _ _ o1, key _ _ o2, key _ _ o3, key _ _ o4, key _ _ o5, key _ _ o6, key2, key _ _ o8]
  rfl

theorem second {cb : Bl} {B : BoxD} (h : posOk cb B = true) {q : TL ℝ} (hq : Act q) (hc : InB cb (cls q)) {m : ℕ} (hm : 15 ≤ m)
    (hT : pt2 q ∈ (tG LAY 2 m B.tR).box) (hcen : (mkAll LAY B.R.cen).2 = true) (hnear : nearOk LAY 15 B.R B.P = true) {z : Fin m → ℂ}
    (hin : (tG LAY 2 m B.tR).Inner (pt2 q) z) (hz : ∀ i < 15, posF (tlR (List.ofFn z) (pvR q (pt2 q))) i = 0) :
    (∀ j < 15, (List.ofFn z).getD j 0 = (lP q).getD j 0) ∧ tlR (List.ofFn z) (pvR q (pt2 q)) = tlMap Complex.ofRealHom q := by
  have hT' : pt2 q ∈ (tG LAY 2 15 B.tP).box := hT
  obtain ⟨hgood, hinP, hzP, hout⟩ := pos_box h hq hc hT'
  have hbox : boxOk 2 B.tP = true := by
    simp only [posOk, Bool.and_eq_true] at h
    exact h.1
  have hcenP : (mkAll LAY B.P.cen).2 = true := by
    simp only [posOk, Bool.and_eq_true] at h
    exact (tubeOkG_len h.2.2.1).1
  have hb := toBn_mem hbox hT'
  -- the slope letter `c`
  have hT0 : ((pvR q (pt2 q)).getD 0 0) = (q.T : ℂ) := rfl
  have hc1 : (List.ofFn z).getD 1 0 = (q.c : ℂ) := by
    have h1 : (1 + ((pvR q (pt2 q)).getD 0 0)^2) * (List.ofFn z).getD 1 0 - (1 - ((pvR q (pt2 q)).getD 0 0)^2) = 0 := hz 1 (by norm_num)
    have h2 : (1 + q.T^2) * q.c - (1 - q.T^2) = 0 := hq.pos 1 (by norm_num)
    have h2' : (1 + (q.T : ℂ)^2) * (q.c : ℂ) - (1 - (q.T : ℂ)^2) = 0 := by exact_mod_cast h2
    have h3 : (1 + (q.T : ℂ)^2) ≠ 0 := by
      have : (1 + q.T^2 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    rw [hT0] at h1
    exact mul_left_cancel₀ h3 (by linear_combination h1 - h2')
  -- the first 15 unknowns as a zero of the position tile
  set y : Fin 15 → ℂ := fun i => z ⟨i, lt_of_lt_of_le i.isLt hm⟩ with hy
  have hyl : ∀ j < 15, (List.ofFn z).getD j 0 = (List.ofFn y).getD j 0 := by
    intro j hj
    rw [getD_ofFn_lt z (lt_of_lt_of_le hj hm), getD_ofFn_lt y hj]
  have e1 : tlR (List.ofFn z) (pvR q (pt2 q)) = tlP (List.ofFn y) (pvB (sP q ++ cls q) (pt2 q)) :=
    (tlR_eq hq hc1).trans (tlP_congr _ hyl)
  have hyZ : (pt2 q, y) ∈ ZF 15 (FP q) := by
    intro i hi
    show posF (tlP (List.ofFn y) (pvB (sP q ++ cls q) (pt2 q))) i = 0
    rw [← e1]
    exact hz i hi
  have hyT : (tG LAY 2 15 B.tP).InTube (pt2 q) y := fun i =>
    nearOk_sound facts hcen hcenP hnear hb i.isLt (hin ⟨i, lt_of_lt_of_le i.isLt hm⟩)
  have hyv : y = vP q := hgood.uniq _ hT' _ _ hyZ hzP hyT (hinP.inTube hgood)
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hyl j hj, hyv, ofFn_vP]
  · rw [e1, hyv, ofFn_vP, tlP_lP]

/-! ## The complex classes -/

/-- the equations of the second tile -/
noncomputable def FR (q : TL ℝ) (p : Fin 2 → ℝ) (z : Fin 24 → ℂ) (i : ℕ) : ℂ :=
  if i < 15 then posF (tlR (List.ofFn z) (pvR q p)) i
  else linF (tlR (List.ofFn z) (pvR q p)).toPt (xn (List.ofFn z)) (PH2 (tlR (List.ofFn z) (pvR q p)) (lt3 (List.ofFn z) (pvR q p)))
    (PH3 (tlR (List.ofFn z) (pvR q p)) (lt2 (List.ofFn z) (pvR q p))) (PH0 (tlR (List.ofFn z) (pvR q p))) (i - 15)

theorem meansR (q : TL ℝ) : Means RspS 24 (pvR q) (FR q) := by
  intro SC one h1 b p z i hi
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_mul]
  interval_cases i
  · exact Rsp_out0 h1 b _ _
  · exact Rsp_out1 h1 b _ _
  · exact Rsp_out2 h1 b _ _
  · exact Rsp_out3 h1 b _ _
  · exact Rsp_out4 h1 b _ _
  · exact Rsp_out5 h1 b _ _
  · exact Rsp_out6 h1 b _ _
  · exact Rsp_out7 h1 b _ _
  · exact Rsp_out8 h1 b _ _
  · exact Rsp_out9 h1 b _ _
  · exact Rsp_out10 h1 b _ _
  · exact Rsp_out11 h1 b _ _
  · exact Rsp_out12 h1 b _ _
  · exact Rsp_out13 h1 b _ _
  · exact Rsp_out14 h1 b _ _
  · exact Rsp_out15 h1 b _ _
  · exact Rsp_out16 h1 b _ _
  · exact Rsp_out17 h1 b _ _
  · exact Rsp_out18 h1 b _ _
  · exact Rsp_out19 h1 b _ _
  · exact Rsp_out20 h1 b _ _
  · exact Rsp_out21 h1 b _ _
  · exact Rsp_out22 h1 b _ _
  · exact Rsp_out23 h1 b _ _

/-- the vector `(0, .., 0, d)` -/
def dvec (d : Xn ℂ) : Fin 24 → ℂ := fun i =>
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, d.U1, d.U2, d.L1, d.L2, d.W, d.G, d.Q, d.oA, d.oB] : List ℂ).getD i 0

theorem dvec_first (z : Fin 24 → ℂ) (d : Xn ℂ) (e : ℂ) (j : ℕ) (hj : j < 15) :
    (List.ofFn fun i => z i + e * dvec d i).getD j 0 = (List.ofFn z).getD j 0 := by
  rw [getD_ofFn_lt _ (show j < 24 by omega), getD_ofFn_lt z (show j < 24 by omega)]
  have h : dvec d ⟨j, by omega⟩ = 0 := by interval_cases j <;> rfl
  rw [h, mul_zero, add_zero]

theorem xn_dvec (z : Fin 24 → ℂ) (d : Xn ℂ) (e : ℂ) : xn (List.ofFn fun i => z i + e * dvec d i) = xL (xn (List.ofFn z)) d e := by
  simp only [xn, xL, getD_ofFn_lt z (show 15 < 24 by norm_num), getD_ofFn_lt z (show 16 < 24 by norm_num), getD_ofFn_lt z (show 17 < 24 by norm_num),
    getD_ofFn_lt z (show 18 < 24 by norm_num), getD_ofFn_lt z (show 19 < 24 by norm_num), getD_ofFn_lt z (show 20 < 24 by norm_num),
    getD_ofFn_lt z (show 21 < 24 by norm_num), getD_ofFn_lt z (show 22 < 24 by norm_num), getD_ofFn_lt z (show 23 < 24 by norm_num),
    getD_ofFn_lt (fun i => z i + e * dvec d i) (show 15 < 24 by norm_num), getD_ofFn_lt (fun i => z i + e * dvec d i) (show 16 < 24 by norm_num),
    getD_ofFn_lt (fun i => z i + e * dvec d i) (show 17 < 24 by norm_num), getD_ofFn_lt (fun i => z i + e * dvec d i) (show 18 < 24 by norm_num),
    getD_ofFn_lt (fun i => z i + e * dvec d i) (show 19 < 24 by norm_num), getD_ofFn_lt (fun i => z i + e * dvec d i) (show 20 < 24 by norm_num),
    getD_ofFn_lt (fun i => z i + e * dvec d i) (show 21 < 24 by norm_num), getD_ofFn_lt (fun i => z i + e * dvec d i) (show 22 < 24 by norm_num),
    getD_ofFn_lt (fun i => z i + e * dvec d i) (show 23 < 24 by norm_num)]
  rfl

/-- the light masses of the configuration -/
noncomputable def m2C (q : TL ℝ) : ℂ := (q.c : ℂ)^3 * ((outF q 9 : ℝ) : ℂ)
noncomputable def m3C (q : TL ℝ) : ℂ := (q.c : ℂ)^3 * ((outF q 10 : ℝ) : ℂ)
/-- the letters as complex numbers -/
noncomputable def qC (q : TL ℝ) : TL ℂ := tlMap Complex.ofRealHom q

theorem boxC_sound {cb : Bl} {B : BoxD} (h : posOk cb B = true) (hR : rspOk cb B = true) {q : TL ℝ} (hq : Act q) (hc : InB cb (cls q))
    (hv : 0 < q.v) (hT : pt2 q ∈ (tG LAY 2 15 B.tP).box) :
    (∀ z : Un ℂ, Lin (qC q).toPt ⟨0, 0, 0, 0, 0⟩ z → z = ⟨0, 0, 0, 0, 0⟩) ∧
    ∀ z : Un ℂ, Lin (qC q).toPt (rhsH (PH2 (qC q) (m3C q)) (PH3 (qC q) (m2C q)) (PH0 (qC q))) z →
      HH (qC q).toPt z ((qC q).toPt.om * PH0 (qC q)) (PH2 (qC q) (m3C q)) (PH3 (qC q) (m2C q)) ≠ 0 := by
  have hT' : pt2 q ∈ (tG LAY 2 24 B.tR).box := hT
  obtain ⟨-, -, -, hout⟩ := pos_box h hq hc hT
  have hbox : boxOk 2 B.tR = true := by
    simp only [posOk, Bool.and_eq_true] at h
    exact h.1
  simp only [rspOk, Bool.and_eq_true] at hR
  obtain ⟨hg, htube, hnear, hex⟩ := hR
  have hpv : Pins 2 (pinsB (B.bl ++ cb)) (pvR q) := pinsB_ok (hout.append hc)
  have hgood : (tG LAY 2 24 B.tR).Good (ZF 24 (FR q)) := gt_good (T := B.tR) facts RspS_ok hpv (meansR q) hbox hg htube
  obtain ⟨hcen, hlen, hrad⟩ := tubeOkG_len htube
  obtain ⟨z, hz, hin⟩ := hgood.ex _ hT'
  obtain ⟨hl, htl⟩ := second h hq hc (by norm_num) hT' hcen hnear hin (fun i hi => by
    have h1 : FR q (pt2 q) z i = 0 := hz i (by omega)
    rwa [FR, ite_eq_left hi] at h1)
  have hc1 : (List.ofFn z).getD 1 0 = (q.c : ℂ) := hl 1 (by norm_num)
  have hl2 : lt2 (List.ofFn z) (pvR q (pt2 q)) = m2C q := by
    show ((List.ofFn z).getD 1 0)^3 * ((outF q 9 : ℝ) : ℂ) = _
    rw [hc1]
    rfl
  have hl3 : lt3 (List.ofFn z) (pvR q (pt2 q)) = m3C q := by
    show ((List.ofFn z).getD 1 0)^3 * ((outF q 10 : ℝ) : ℂ) = _
    rw [hc1]
    rfl
  set x : Xn ℂ := xn (List.ofFn z) with hx
  set p : Pt ℂ := (qC q).toPt with hp
  set k2 : ℂ := PH2 (qC q) (m3C q) with hk2
  set k3 : ℂ := PH3 (qC q) (m2C q) with hk3
  set k0 : ℂ := PH0 (qC q) with hk0
  have hlin : ∀ i < 9, linF p x k2 k3 k0 i = 0 := by
    intro i hi
    have h1 : FR q (pt2 q) z (i + 15) = 0 := hz (i + 15) (by omega)
    rw [FR, ite_eq_right (by omega), Nat.add_sub_cancel, htl, hl2, hl3] at h1
    exact h1
  -- the linear part is unique
  have huniq : ∀ d : Xn ℂ, (∀ i < 9, linH p d k2 k3 k0 i = 0) → d = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    intro d hd
    have h1 := lin_zero hgood hT' hin hz (d := dvec d) (fun e i hi => by
      show FR q (pt2 q) (fun i => z i + e * dvec d i) i = 0
      have e1 : tlR (List.ofFn fun i => z i + e * dvec d i) (pvR q (pt2 q)) = tlMap Complex.ofRealHom q :=
        (tlR_congr _ (dvec_first z d e)).trans htl
      have e2 : lt2 (List.ofFn fun i => z i + e * dvec d i) (pvR q (pt2 q)) = m2C q := by
        rw [← hl2]
        simp only [lt2, dvec_first z d e 1 (by norm_num)]
      have e3 : lt3 (List.ofFn fun i => z i + e * dvec d i) (pvR q (pt2 q)) = m3C q := by
        rw [← hl3]
        simp only [lt3, dvec_first z d e 1 (by norm_num)]
      by_cases hi' : i < 15
      · rw [FR, ite_eq_left hi', e1, ← htl]
        have h2 : FR q (pt2 q) z i = 0 := hz i hi
        rwa [FR, ite_eq_left hi'] at h2
      · rw [FR, ite_eq_right hi', e1, e2, e3, xn_dvec]
        show linF p (xL x d e) k2 k3 k0 (i - 15) = 0
        rw [linF_line p x d e k2 k3 k0 (by omega), hlin _ (by omega), hd _ (by omega), mul_zero, add_zero])
    have g : ∀ (j : ℕ) (hj : j < 24), dvec d ⟨j, hj⟩ = 0 := fun j hj => h1 ⟨j, hj⟩
    cases d
    simp only [Xn.mk.injEq]
    exact ⟨g 15 (by norm_num), g 16 (by norm_num), g 17 (by norm_num), g 18 (by norm_num), g 19 (by norm_num), g 20 (by norm_num),
      g 21 (by norm_num), g 22 (by norm_num), g 23 (by norm_num)⟩
  -- the exclusion
  have hvC : p.v ≠ 0 := by
    show Complex.ofRealHom q.v ≠ 0
    exact Complex.ofReal_ne_zero.mpr hv.ne'
  have htC : 1 + p.t ≠ 0 := by
    have h1 : (1 + q.t : ℝ) ≠ 0 := by have := hq.t0; positivity
    show (1 : ℂ) + (q.t : ℂ) ≠ 0
    exact_mod_cast h1
  have hsem : ∀ j, semAt LAY.SC (toBn LAY B.tR.xc B.tR.hw (pt2 q)) (List.ofFn z) (pvR q (pt2 q)) (RspOutP one40) (RspOutO.getD j 0) =
      ([x.oA, x.oB, p.v * x.oA + p.S * p.S * x.oB, dA p * dD p - dB p * dC p, 1, -1] : List ℂ).getD j (semAt LAY.SC (toBn LAY B.tR.xc B.tR.hw (pt2 q)) (List.ofFn z) (pvR q (pt2 q)) (RspOutP one40) (RspOutO.getD j 0)) := by
    intro j
    rcases j with _ | _ | _ | _ | _ | _ | j
    · exact RspOut_out0 one40_eq _ _ _
    · exact RspOut_out1 one40_eq _ _ _
    · refine (RspOut_out2 one40_eq _ _ _).trans ?_
      rw [htl]
      rfl
    · refine (RspOut_out3 one40_eq _ _ _).trans ?_
      rw [htl]
      rfl
    · exact RspOut_out4 one40_eq _ _ _
    · exact RspOut_out5 one40_eq _ _ _
    · rfl
  obtain ⟨hdet, dd, -, hdir⟩ := exOk_sound (T := B.tR) (m := 24) facts hpv hbox hg hcen hlen hrad (progWF_of_b rfl) hex hT' (hin.inTube hgood) hsem
  have hdet' : dA p * dD p - dB p * dC p ≠ 0 := hdet
  have hdir' : ((dd * x.oA).re < 0 ∧ (dd * x.oB).re < 0) ∨ (dd * (p.v * x.oA + p.S * p.S * x.oB)).re < 0 := hdir
  refine ⟨fun y hy => ?_, fun y hy h0 => ?_⟩
  · obtain ⟨w, hw, r0, r2, r7, r8⟩ := split p y hvC hdet' 0 0 0 k2 k3 k0
    have hL : Lin p (rhsH 0 0 0) (un p w) := by
      rw [hw]
      have e : (rhsH 0 0 0 : Rhs ℂ) = ⟨0, 0, 0, 0, 0⟩ := by simp only [rhsH, neg_zero, zero_div]
      rw [e]
      exact hy
    have h1 := huniq w (fun i hi => by
      by_cases h7 : i < 7
      · rw [linH, ite_eq_left h7]
        exact linF_of_Lin p w hvC htC 0 0 0 hL r0 r2 h7
      · rw [linH, ite_eq_right h7]
        obtain rfl | rfl : i = 7 ∨ i = 8 := by omega
        · exact r7
        · exact r8)
    rw [← hw, h1]
    simp only [un, mul_zero, add_zero]
  · obtain ⟨w, hw, r0, r2, r7, r8⟩ := split p y hvC hdet' k2 k3 k0 k2 k3 k0
    have hL : Lin p (rhsH k2 k3 k0) (un p w) := by
      rw [hw]
      exact hy
    have hwl : ∀ i < 9, linF p w k2 k3 k0 i = 0 := by
      intro i hi
      by_cases h7 : i < 7
      · exact linF_of_Lin p w hvC htC k2 k3 k0 hL r0 r2 h7
      · obtain rfl | rfl : i = 7 ∨ i = 8 := by omega
        · exact r7
        · exact r8
    set d : Xn ℂ := ⟨w.U1 - x.U1, w.U2 - x.U2, w.L1 - x.L1, w.L2 - x.L2, w.W - x.W, w.G - x.G, w.Q - x.Q, w.oA - x.oA, w.oB - x.oB⟩ with hd
    have hxd : xL x d 1 = w := by
      cases w
      simp only [xL, hd, one_mul, add_sub_cancel]
    have h1 := huniq d (fun i hi => by
      have h2 := linF_line p x d 1 k2 k3 k0 hi
      rw [hxd, hwl i hi, hlin i hi] at h2
      linear_combination -h2)
    have hA : w.oA = x.oA := by
      have h2 : d.oA = 0 := by rw [h1]
      exact sub_eq_zero.mp h2
    have hB : w.oB = x.oB := by
      have h2 : d.oB = 0 := by rw [h1]
      exact sub_eq_zero.mp h2
    rw [← hw, HH_eq p w k2 k3 k0 r7 r8, hA, hB] at h0
    have hvr : p.v = ((q.v : ℝ) : ℂ) := rfl
    have hSr : p.S = ((q.S : ℝ) : ℂ) := rfl
    have h0' : (dd * (p.v * x.oA + p.S * p.S * x.oB)).re = 0 := by
      have : p.v * x.oA + p.S * p.S * x.oB = 0 := by linear_combination h0
      rw [this, mul_zero, Complex.zero_re]
    rcases hdir' with ⟨a1, a2⟩ | a3
    · have e : (dd * (p.v * x.oA + p.S * p.S * x.oB)).re = q.v * (dd * x.oA).re + q.S^2 * (dd * x.oB).re := by
        rw [hvr, hSr, show dd * ((q.v : ℂ) * x.oA + (q.S : ℂ) * (q.S : ℂ) * x.oB) = ((q.v : ℝ) : ℂ) * (dd * x.oA) + ((q.S^2 : ℝ) : ℂ) * (dd * x.oB) by
          push_cast; ring, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [e] at h0'
      nlinarith [mul_neg_of_pos_of_neg hv a1, mul_nonneg (sq_nonneg q.S) (neg_nonneg.mpr a2.le)]
    · linarith

/-! ## The cut by HoldR -/

noncomputable def FX (q : TL ℝ) (p : Fin 2 → ℝ) (z : Fin 16 → ℂ) (i : ℕ) : ℂ :=
  if i < 15 then posF (tlR (List.ofFn z) (pvR q p)) i else nhv (tlR (List.ofFn z) (pvR q p)).toPt - (List.ofFn z).getD 15 0

theorem meansX (q : TL ℝ) : Means CtrS 16 (pvR q) (FX q) := by
  intro SC one h1 b p z i hi
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_mul]
  interval_cases i
  · exact Ctr_out0 h1 b _ _
  · exact Ctr_out1 h1 b _ _
  · exact Ctr_out2 h1 b _ _
  · exact Ctr_out3 h1 b _ _
  · exact Ctr_out4 h1 b _ _
  · exact Ctr_out5 h1 b _ _
  · exact Ctr_out6 h1 b _ _
  · exact Ctr_out7 h1 b _ _
  · exact Ctr_out8 h1 b _ _
  · exact Ctr_out9 h1 b _ _
  · exact Ctr_out10 h1 b _ _
  · exact Ctr_out11 h1 b _ _
  · exact Ctr_out12 h1 b _ _
  · exact Ctr_out13 h1 b _ _
  · exact Ctr_out14 h1 b _ _
  · exact Ctr_out15 h1 b _ _

theorem boxX_sound {cb : Bl} {B : BoxD} (h : posOk cb B = true) (hR : ctrOk cb B = true) {q : TL ℝ} (hq : Act q) (hc : InB cb (cls q))
    (hT : pt2 q ∈ (tG LAY 2 15 B.tP).box) : 0 < nhv q.toPt := by
  have hT' : pt2 q ∈ (tG LAY 2 16 B.tR).box := hT
  obtain ⟨-, -, -, hout⟩ := pos_box h hq hc hT
  have hbox : boxOk 2 B.tR = true := by
    simp only [posOk, Bool.and_eq_true] at h
    exact h.1
  simp only [ctrOk, Bool.and_eq_true] at hR
  obtain ⟨hg, htube, hnear, hex⟩ := hR
  have hpv : Pins 2 (pinsB (B.bl ++ cb)) (pvR q) := pinsB_ok (hout.append hc)
  have hgood : (tG LAY 2 16 B.tR).Good (ZF 16 (FX q)) := gt_good (T := B.tR) facts CtrS_ok hpv (meansX q) hbox hg htube
  obtain ⟨hcen, hlen, hrad⟩ := tubeOkG_len htube
  obtain ⟨z, hz, hin⟩ := hgood.ex _ hT'
  obtain ⟨hl, htl⟩ := second h hq hc (by norm_num) hT' hcen hnear hin (fun i hi => by
    have h1 : FX q (pt2 q) z i = 0 := hz i (by omega)
    rwa [FX, ite_eq_left hi] at h1)
  have h1 : FX q (pt2 q) z 15 = 0 := hz 15 (by norm_num)
  rw [FX, ite_eq_right (by norm_num), htl] at h1
  have h2 : (List.ofFn z).getD 15 0 = ((nhv q.toPt : ℝ) : ℂ) := by
    have e : nhv (tlMap Complex.ofRealHom q).toPt = Complex.ofRealHom (nhv q.toPt) := nhv_map Complex.ofRealHom q.toPt
    rw [e] at h1
    exact (sub_eq_zero.mp h1).symm
  have h3 := gt_dir (T := B.tR) (m := 16) facts hpv hbox hg hcen hlen hrad (progWF_of_b rfl) hex hT' (hin.inTube hgood)
  have o0 : semAt LAY.SC (toBn LAY B.tR.xc B.tR.hw (pt2 q)) (List.ofFn z) (pvR q (pt2 q)) (CtrOutP one40)
      (([CtrOutO.getD 0 0, CtrOutO.getD 2 0] : List ℕ).getD 0 0) = (List.ofFn z).getD 15 0 := CtrOut_out0 one40_eq _ _ _
  have o1 : semAt LAY.SC (toBn LAY B.tR.xc B.tR.hw (pt2 q)) (List.ofFn z) (pvR q (pt2 q)) (CtrOutP one40)
      (([CtrOutO.getD 0 0, CtrOutO.getD 2 0] : List ℕ).getD 1 0) = -1 := CtrOut_out2 one40_eq _ _ _
  rw [o0, o1, h2] at h3
  have e : (((1 : ℕ) : ℂ) + ((0 : ℤ) : ℂ) * I) * (((nhv q.toPt : ℝ) : ℂ) * (starRingEnd ℂ) (-1)) = ((-(nhv q.toPt) : ℝ) : ℂ) := by
    rw [map_neg, map_one]
    push_cast
    ring
  rw [e, Complex.ofReal_re] at h3
  linarith

end P32T

#print axioms P32T.boxC_sound
#print axioms P32T.boxX_sound

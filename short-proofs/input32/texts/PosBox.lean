import TileSound
import SemP
import LinAlg
import StripUniqQ
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000

/-!
# PosBox: a passed position tile holds the letters of every real configuration over its box

`Act q`: the real letters `q : TL ℝ` solve the 15 equations, lie in the wide balls and in the window, and the small numbers are
`base + c^3 * outF q i`. `pos_box`: if `(q.T, q.v)` is in the box, the vector `vP q` is the zero of the tile (within the inner radii), and the
numbers `outF q i` lie in the balls `B.bl`.
-/

namespace P32T
open GK F7W PTM PT WT Complex P32L

theorem lay_ok : layOK LAY = true := by decide +kernel
theorem facts : DigitFacts LAY (layLn LAY 2) (layRn LAY 2) := factsN lay_ok rfl (by decide) (by decide)
theorem laySC : LAY.SC = 40 := rfl
theorem one40_eq : ((one40 : ℤ) : ℂ) = 2 ^ LAY.SC := by
  show ((Int.ofNat LAY.ONE : ℤ) : ℂ) = 2 ^ LAY.SC
  rw [Int.ofNat_eq_natCast, facts.hONE, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-! ## Lists -/

theorem getD_map0 (f : ℂ →+* ℂ) (l : List ℂ) (j : ℕ) : (l.map f).getD j 0 = f (l.getD j 0) := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j => simpa using ih j

theorem tlP_map (f : ℂ →+* ℂ) (l w : List ℂ) (hw : ∀ k, f (w.getD k 0) = w.getD k 0) : tlP (l.map f) w = tlMap f (tlP l w) := by
  simp only [tlP, tlMap, ptMap, getD_map0, hw]

theorem tlP_congr {l l' : List ℂ} (w : List ℂ) (h : ∀ j < 15, l.getD j 0 = l'.getD j 0) : tlP l w = tlP l' w := by
  simp only [tlP, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), h 5 (by norm_num),
    h 6 (by norm_num), h 7 (by norm_num), h 8 (by norm_num), h 9 (by norm_num), h 10 (by norm_num), h 11 (by norm_num), h 12 (by norm_num),
    h 13 (by norm_num), h 14 (by norm_num)]

/-! ## The real configuration -/

/-- its 15 letters -/
noncomputable def lP (q : TL ℝ) : List ℂ :=
  [(q.S : ℂ), (q.c : ℂ), (q.t : ℂ), (q.u : ℂ), (q.x12 : ℂ), (q.x13 : ℂ), (q.x02 : ℂ), (q.x03 : ℂ), (q.y2 : ℂ), (q.y3 : ℂ), (q.J : ℂ), (q.y0h : ℂ),
    (q.y1h : ℂ), (q.rr : ℂ), (q.mh : ℂ)]
noncomputable def vP (q : TL ℝ) : Fin 15 → ℂ := fun i => (lP q).getD i 0
/-- its small numbers, its class -/
noncomputable def sP (q : TL ℝ) : List ℂ :=
  [(q.L : ℂ), (q.R : ℂ), (q.mu : ℂ), (q.y0 : ℂ), (q.y1 : ℂ), (q.eJ : ℂ), (q.N1 : ℂ), (q.Mp : ℂ), (q.Y1S : ℂ)]
noncomputable def cls (q : TL ℝ) : List ℂ := [(q.s2c : ℂ), (q.s3c : ℂ), (q.t2c : ℂ), (q.t3c : ℂ)]
/-- its outputs -/
noncomputable def oP (q : TL ℝ) : List ℂ :=
  [((outF q 0 : ℝ) : ℂ), ((outF q 1 : ℝ) : ℂ), ((outF q 2 : ℝ) : ℂ), ((outF q 3 : ℝ) : ℂ), ((outF q 4 : ℝ) : ℂ), ((outF q 5 : ℝ) : ℂ),
    ((outF q 6 : ℝ) : ℂ), ((outF q 7 : ℝ) : ℂ), ((outF q 8 : ℝ) : ℂ), ((outF q 9 : ℝ) : ℂ), ((outF q 10 : ℝ) : ℂ)]
/-- its parameters -/
def pt2 (q : TL ℝ) : Fin 2 → ℝ := ![q.T, q.v]

theorem ofFn_vP (q : TL ℝ) : List.ofFn (vP q) = lP q := ofFn_getD (lP q) rfl

theorem tlP_lP (q : TL ℝ) : tlP (lP q) (pvB (sP q ++ cls q) (pt2 q)) = tlMap Complex.ofRealHom q := rfl

structure Act (q : TL ℝ) : Prop where
  pos : ∀ i < 15, posF q i = 0
  balls : (998/1000 ≤ q.L ∧ q.L ≤ 1) ∧ (998/1000 ≤ q.R ∧ q.R ≤ 1003/1000) ∧ (9978/10000 ≤ q.mu ∧ q.mu ≤ 10022/10000) ∧
      (9982/10000 ≤ q.y0 ∧ q.y0 ≤ 1) ∧ (9985/10000 ≤ q.y1 ∧ q.y1 ≤ 10019/10000) ∧ (1 ≤ q.eJ ∧ q.eJ ≤ 10006/10000) ∧
      (9964/10000 ≤ q.N1 ∧ q.N1 ≤ 1003/1000) ∧ (1998/1000 ≤ q.Mp ∧ q.Mp ≤ 20051/10000) ∧
      (9964/10000 ≤ q.Y1S ∧ q.Y1S ≤ 1004/1000)
  outs : q.L = 1 + q.c^3 * outF q 0 ∧ q.R = 1 + q.c^3 * outF q 1 ∧ q.mu = 1 + q.c^3 * outF q 2 ∧ q.y0 = 1 + q.c^3 * outF q 3 ∧
      q.y1 = 1 + q.c^3 * outF q 4 ∧ q.eJ = 1 + q.c^3 * outF q 5 ∧ q.N1 = 1 + q.c^3 * outF q 6 ∧ q.Mp = 2 + q.c^3 * outF q 7 ∧
      q.Y1S = 1 + q.c^3 * outF q 8
  v0 : 0 ≤ q.v
  v1 : q.v ≤ 9/100
  t0 : 59/100 ≤ q.t
  t1 : q.t ≤ 71/100
  u0 : -3/100 ≤ q.u
  u1 : q.u ≤ 1/10
  x12p : 0 < q.x12
  x13p : 0 < q.x13
  x02p : 0 < q.x02
  x03p : 0 < q.x03
  y2p : 0 < q.y2
  y3p : 0 < q.y3

/-! ## Balls -/

theorem ball_real {x : ℝ} {c : ℤ} {r : ℕ} (h1 : ((c : ℝ) - r) / 2 ^ 40 ≤ x) (h2 : x ≤ ((c : ℝ) + r) / 2 ^ 40) :
    ‖(x : ℂ) - (c : ℂ) / 2 ^ 40‖ ≤ (r : ℝ) / 2 ^ 40 := by
  have e : (x : ℂ) - (c : ℂ) / 2 ^ 40 = ((x - (c : ℝ) / 2 ^ 40 : ℝ) : ℂ) := by push_cast; ring
  rw [sub_div] at h1
  rw [add_div] at h2
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem real_ball {x : ℝ} {c : ℤ} {r : ℕ} (h : ‖(x : ℂ) - (c : ℂ) / 2 ^ 40‖ ≤ (r : ℝ) / 2 ^ 40) :
    ((c : ℝ) - r) / 2 ^ 40 ≤ x ∧ x ≤ ((c : ℝ) + r) / 2 ^ 40 := by
  have e : (x : ℂ) - (c : ℂ) / 2 ^ 40 = ((x - (c : ℝ) / 2 ^ 40 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le] at h
  rw [sub_div, add_div]
  constructor <;> linarith [h.1, h.2]

theorem InB.nil : InB [] [] := ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem InB.cons {c : ℤ} {r : ℕ} {bl : Bl} {x : ℂ} {w : List ℂ} (h : ‖x - (c : ℂ) / 2 ^ 40‖ ≤ (r : ℝ) / 2 ^ 40) (h2 : InB bl w) :
    InB ((c, r) :: bl) (x :: w) := by
  refine ⟨by rw [List.length_cons, List.length_cons, h2.1], fun k hk => ?_⟩
  cases k with
  | zero => exact h
  | succ k => exact h2.2 k (by simpa using hk)

theorem InB.append {b1 b2 : Bl} {w1 w2 : List ℂ} (h1 : InB b1 w1) (h2 : InB b2 w2) : InB (b1 ++ b2) (w1 ++ w2) := by
  refine ⟨by rw [List.length_append, List.length_append, h1.1, h2.1], fun k hk => ?_⟩
  rw [List.length_append] at hk
  by_cases h : k < b1.length
  · rw [List.getD_append _ _ _ _ (by rw [h1.1]; exact h), List.getD_append _ _ _ _ h]
    exact h1.2 k h
  · rw [List.getD_append_right _ _ _ _ (by rw [h1.1]; omega), List.getD_append_right _ _ _ _ (by omega), h1.1]
    exact h2.2 _ (by omega)

theorem inB_sP {q : TL ℝ} (h : Act q) : InB wideB (sP q) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h.balls
  refine InB.cons (ball_real (le_trans ?_ b0.1) (b0.2.trans ?_)) (InB.cons (ball_real (le_trans ?_ b1.1) (b1.2.trans ?_))
    (InB.cons (ball_real (le_trans ?_ b2.1) (b2.2.trans ?_)) (InB.cons (ball_real (le_trans ?_ b3.1) (b3.2.trans ?_))
    (InB.cons (ball_real (le_trans ?_ b4.1) (b4.2.trans ?_)) (InB.cons (ball_real (le_trans ?_ b5.1) (b5.2.trans ?_))
    (InB.cons (ball_real (le_trans ?_ b6.1) (b6.2.trans ?_)) (InB.cons (ball_real (le_trans ?_ b7.1) (b7.2.trans ?_))
    (InB.cons (ball_real (le_trans ?_ b8.1) (b8.2.trans ?_)) InB.nil)))))))) <;> norm_num

/-! ## The equations of the tile -/

noncomputable def FP (q : TL ℝ) (p : Fin 2 → ℝ) (z : Fin 15 → ℂ) (i : ℕ) : ℂ := posF (tlP (List.ofFn z) (pvB (sP q ++ cls q) p)) i

theorem meansP (q : TL ℝ) : Means PosS 15 (pvB (sP q ++ cls q)) (FP q) := by
  intro SC one h1 b p z i hi
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_mul]
  interval_cases i
  · exact Pos_out0 h1 b _ _
  · exact Pos_out1 h1 b _ _
  · exact Pos_out2 h1 b _ _
  · exact Pos_out3 h1 b _ _
  · exact Pos_out4 h1 b _ _
  · exact Pos_out5 h1 b _ _
  · exact Pos_out6 h1 b _ _
  · exact Pos_out7 h1 b _ _
  · exact Pos_out8 h1 b _ _
  · exact Pos_out9 h1 b _ _
  · exact Pos_out10 h1 b _ _
  · exact Pos_out11 h1 b _ _
  · exact Pos_out12 h1 b _ _
  · exact Pos_out13 h1 b _ _
  · exact Pos_out14 h1 b _ _

theorem conj_pv (q : TL ℝ) (p : Fin 2 → ℝ) (k : ℕ) : (starRingEnd ℂ) ((pvB (sP q ++ cls q) p).getD k 0) = (pvB (sP q ++ cls q) p).getD k 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | exact Complex.conj_ofReal _
    | (show (starRingEnd ℂ) (([] : List ℂ).getD k 0) = ([] : List ℂ).getD k 0
       rw [List.getD_nil, map_zero])

theorem posOut_sem (l w : List ℂ) (b : ℕ → ℂ) {j : ℕ} (hj : j < 11) :
    semAt LAY.SC b l w (PosOutP one40) (PosOutO.getD j 0) = outF (tlP l w) j := by
  interval_cases j
  · exact PosOut_out0 one40_eq b _ _
  · exact PosOut_out1 one40_eq b _ _
  · exact PosOut_out2 one40_eq b _ _
  · exact PosOut_out3 one40_eq b _ _
  · exact PosOut_out4 one40_eq b _ _
  · exact PosOut_out5 one40_eq b _ _
  · exact PosOut_out6 one40_eq b _ _
  · exact PosOut_out7 one40_eq b _ _
  · exact PosOut_out8 one40_eq b _ _
  · exact PosOut_out9 one40_eq b _ _
  · exact PosOut_out10 one40_eq b _ _

/-! ## The position tile -/

/-- the 15 real numbers `x` in the places of the letters of `q` -/
def qx (q : TL ℝ) (x : ℕ → ℝ) : TL ℝ where
  S := x 0
  c := x 1
  v := q.v
  L := q.L
  R := q.R
  t := x 2
  u := x 3
  x12 := x 4
  x13 := x 5
  x02 := x 6
  x03 := x 7
  J := x 10
  T := q.T
  y2 := x 8
  y3 := x 9
  y0h := x 11
  y1h := x 12
  rr := x 13
  mh := x 14
  mu := q.mu
  y0 := q.y0
  y1 := q.y1
  eJ := q.eJ
  N1 := q.N1
  Mp := q.Mp
  Y1S := q.Y1S
  s2c := q.s2c
  s3c := q.s3c
  t2c := q.t2c
  t3c := q.t3c

theorem win_le {x : ℝ} {c r : ℤ} (h : ((c : ℝ) - r) / 2 ^ 40 ≤ x) {a : ℝ} (ha : a ≤ ((c : ℝ) - r) / 2 ^ 40) : a ≤ x := ha.trans h

theorem pos_box {cb : Bl} {B : BoxD} (h : posOk cb B = true) {q : TL ℝ} (hq : Act q) (hc : InB cb (cls q))
    (hT : pt2 q ∈ (tG LAY 2 15 B.tP).box) :
    (tG LAY 2 15 B.tP).Good (ZF 15 (FP q)) ∧ (tG LAY 2 15 B.tP).Inner (pt2 q) (vP q) ∧ (pt2 q, vP q) ∈ ZF 15 (FP q) ∧
      InB B.bl (oP q) := by
  simp only [posOk, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hbox, hg, htube, hre, hcomp, hbl, hout⟩ := h
  have hpv := pinsB_ok ((inB_sP hq).append hc)
  have hgood : (tG LAY 2 15 B.tP).Good (ZF 15 (FP q)) := gt_good (T := B.tP) facts PosS_ok hpv (meansP q) hbox hg htube
  obtain ⟨z, hz, hin⟩ := hgood.ex _ hT
  obtain ⟨hcen, hlen, hrad⟩ := tubeOkG_len htube
  have hlen' : B.P.cen.length = 15 := hlen
  have hrad' : B.P.rad.length = 15 := hrad
  have hb := toBn_mem hbox hT
  -- the zero is real
  have hconj : ∀ i, (starRingEnd ℂ) (z i) = z i := by
    have h1 : (pt2 q, fun i => (starRingEnd ℂ) (z i)) ∈ ZF 15 (FP q) := by
      intro i hi
      show posF (tlP (List.ofFn fun i => (starRingEnd ℂ) (z i)) (pvB (sP q ++ cls q) (pt2 q))) i = 0
      have e : (List.ofFn fun i => (starRingEnd ℂ) (z i)) = (List.ofFn z).map (starRingEnd ℂ) := by
        rw [List.map_ofFn]
        rfl
      rw [e, tlP_map _ _ _ (conj_pv q _), posF_map _ _ hi,
        show posF (tlP (List.ofFn z) (pvB (sP q ++ cls q) (pt2 q))) i = 0 from hz i hi, map_zero]
    have h2 : (tG LAY 2 15 B.tP).InTube (pt2 q) (fun i => (starRingEnd ℂ) (z i)) := fun i =>
      realOk_sound facts hcen hre hb (by rw [hlen']; exact i.isLt) (hin i)
    exact fun i => congrFun (hgood.uniq _ hT _ _ h1 hz h2 (hin.inTube hgood)) i
  -- its real letters
  set x : ℕ → ℝ := fun j => ((List.ofFn z).getD j 0).re with hxdef
  have hx : ∀ j < 15, (List.ofFn z).getD j 0 = ((x j : ℝ) : ℂ) := by
    intro j hj
    have e : (starRingEnd ℂ) ((List.ofFn z).getD j 0) = (List.ofFn z).getD j 0 := by
      rw [getD_ofFn_lt z hj]
      exact hconj _
    exact (Complex.conj_eq_iff_re.mp e).symm
  have hl : ∀ j < 15, (List.ofFn z).getD j 0 = (lP (qx q x)).getD j 0 := by
    intro j hj
    rw [hx j hj]
    interval_cases j <;> rfl
  have etl : tlP (List.ofFn z) (pvB (sP q ++ cls q) (pt2 q)) = tlMap Complex.ofRealHom (qx q x) :=
    (tlP_congr _ hl).trans (tlP_lP (qx q x))
  have hpos : ∀ i < 15, posF (qx q x) i = 0 := by
    intro i hi
    have h1 : posF (tlP (List.ofFn z) (pvB (sP q ++ cls q) (pt2 q))) i = 0 := hz i hi
    rw [etl, posF_map _ _ hi] at h1
    exact Complex.ofReal_eq_zero.mp h1
  -- the window
  have hw : ∀ (j : ℕ) (hj : j < 15) (c : ℤ) (r : ℕ), (j, c, r) ∈ winB → ((c : ℝ) - r) / 2 ^ 40 ≤ x j ∧ x j ≤ ((c : ℝ) + r) / 2 ^ 40 := by
    intro j hj c r hm
    have h1 := compOk_sound facts hcen hcomp hb hm (hin ⟨j, hj⟩)
    have h2 := hx j hj
    rw [getD_ofFn_lt z hj] at h2
    rw [h2] at h1
    exact real_ball h1
  have w2 := hw 2 (by norm_num) 712964571136 60129542144 (by simp [winB])
  have w3 := hw 3 (by norm_num) 38654705664 68719476736 (by simp [winB])
  have w4 := hw 4 (by norm_num) 1649267441664 1374389534720 (by simp [winB])
  have w5 := hw 5 (by norm_num) 1649267441664 1374389534720 (by simp [winB])
  have w6 := hw 6 (by norm_num) 824633720832 549755813888 (by simp [winB])
  have w7 := hw 7 (by norm_num) 824633720832 549755813888 (by simp [winB])
  have w8 := hw 8 (by norm_num) 824633720832 549755813888 (by simp [winB])
  have w9 := hw 9 (by norm_num) 824633720832 549755813888 (by simp [winB])
  norm_num at w2 w3 w4 w5 w6 w7 w8 w9
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hq.balls
  have hqq : q = qx q x := P32S.posF_unique hq.pos hpos rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hq.v0 hq.v1 (by linarith [b0.1]) (by linarith [b1.1]) (by linarith [b1.2]) (by linarith [b3.1]) (by linarith [b4.1])
    (by linarith [b2.1]) (by linarith [b8.1]) (by linarith [b5.1]) hq.t0 hq.t1 (show 59/100 ≤ x 2 by linarith [w2.1])
    (show x 2 ≤ 71/100 by linarith [w2.2]) hq.u0 hq.u1 (show -3/100 ≤ x 3 by linarith [w3.1]) (show x 3 ≤ 1/10 by linarith [w3.2])
    hq.x12p hq.x13p hq.x02p hq.x03p hq.y2p hq.y3p (show 0 < x 4 by linarith [w4.1]) (show 0 < x 5 by linarith [w5.1])
    (show 0 < x 6 by linarith [w6.1]) (show 0 < x 7 by linarith [w7.1]) (show 0 < x 8 by linarith [w8.1]) (show 0 < x 9 by linarith [w9.1])
  have hzv : z = vP q := by
    funext i
    have h1 := hl i i.isLt
    rw [getD_ofFn_lt z i.isLt, ← hqq] at h1
    exact h1
  subst hzv
  refine ⟨hgood, hin, hz, ?_⟩
  -- the outputs
  have ho := outOk_sound (T := B.tP) (m := 15) facts hpv hbox hg hcen hlen hrad (progWF_of_b rfl) hout hT (hin.inTube hgood)
  refine ⟨hbl.symm, fun k hk => ?_⟩
  have hk' : k < 11 := by rw [hbl] at hk; exact hk
  have h1 := ho k hk'
  rw [posOut_sem _ _ _ hk', ofFn_vP, tlP_lP, outF_map _ _ hk'] at h1
  have e : (oP q).getD k 0 = Complex.ofRealHom (outF q k) := by interval_cases k <;> rfl
  rw [e]
  exact h1

end P32T

#print axioms P32T.pos_box

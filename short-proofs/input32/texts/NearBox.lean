import RspBoxN
import LinAlgN
import SemQ
import SemN
import NearGoal
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000

/-!
# NearBox: a passed box in the parameters `(x, r)`, `v = x^2`, `S = r x`

`ny_pos`: the upper left block of the tile is a tile of the position system, its zero is real, so it is the letters of the configuration.
`near_box`: the zero of the whole tile holds the first order letters, `wo = v/S^2`, the second order letters and `q8`. The tests of the outputs give `NearFact q`.
-/

namespace P32T
open GK F7W PTM PT WT Complex P32L

theorem layN_ok : layOK LAYN = true := by decide +kernel
theorem factsY : DigitFacts LAYN (layLn LAYN 2) (layRn LAYN 2) := factsN layN_ok rfl (by decide) (by decide)
theorem one40N_eq : ((one40 : ℤ) : ℂ) = 2 ^ LAYN.SC := one40_eq

/-! ## The letters -/

theorem tlN_map (f : ℂ →+* ℂ) (l w : List ℂ) (hw : ∀ k, f (w.getD k 0) = w.getD k 0) : tlN (l.map f) w = tlMap f (tlN l w) := by
  simp only [tlN, tlR, tlMap, ptMap, getD_map0, map_add, map_mul, map_pow, map_one, map_ofNat, hw]

theorem tlN_congr {l l' : List ℂ} (w : List ℂ) (h : ∀ j < 15, l.getD j 0 = l'.getD j 0) : tlN l w = tlN l' w := by
  simp only [tlN, tlR, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num), h 8 (by norm_num), h 9 (by norm_num), h 10 (by norm_num), h 11 (by norm_num), h 12 (by norm_num), h 13 (by norm_num), h 14 (by norm_num)]

theorem xnN_congr {l l' : List ℂ} (h : ∀ j < 23, l.getD j 0 = l'.getD j 0) : xnN l = xnN l' := by
  simp only [xnN, h 15 (by norm_num), h 16 (by norm_num), h 17 (by norm_num), h 18 (by norm_num), h 19 (by norm_num), h 20 (by norm_num), h 21 (by norm_num)]

theorem ndN_congr {l l' : List ℂ} (w : List ℂ) (h : ∀ j < 23, l.getD j 0 = l'.getD j 0) : ndN l w = ndN l' w := by
  simp only [ndN, tlN_congr w (fun j hj => h j (by omega)), xnN_congr h, h 22 (by norm_num)]

theorem conj_pvR (q : TL ℝ) (p : Fin 2 → ℝ) (k : ℕ) : (starRingEnd ℂ) ((pvR q p).getD k 0) = (pvR q p).getD k 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | exact Complex.conj_ofReal _
    | (show (starRingEnd ℂ) (([] : List ℂ).getD k 0) = ([] : List ℂ).getD k 0
       rw [List.getD_nil, map_zero])

/-- the 15 real numbers `y` in the places of the letters, over the point `(x, r)` -/
noncomputable def qy (q : TL ℝ) (x r : ℝ) (y : ℕ → ℝ) : TL ℝ where
  S := r * x
  c := y 1
  v := x * x
  L := 1 + (y 1)^3 * outF q 0
  R := 1 + (y 1)^3 * outF q 1
  t := y 2
  u := y 3
  x12 := y 4
  x13 := y 5
  x02 := y 6
  x03 := y 7
  J := y 10
  T := y 0
  y2 := y 8
  y3 := y 9
  y0h := y 11
  y1h := y 12
  rr := y 13
  mh := y 14
  mu := 1 + (y 1)^3 * outF q 2
  y0 := 1 + (y 1)^3 * outF q 3
  y1 := 1 + (y 1)^3 * outF q 4
  eJ := 1 + (y 1)^3 * outF q 5
  N1 := 1 + (y 1)^3 * outF q 6
  Mp := 2 + (y 1)^3 * outF q 7
  Y1S := 1 + (y 1)^3 * outF q 8
  s2c := q.s2c
  s3c := q.s3c
  t2c := q.t2c
  t3c := q.t3c

noncomputable def lY (y : ℕ → ℝ) : List ℂ := [((y 0 : ℝ) : ℂ), ((y 1 : ℝ) : ℂ), ((y 2 : ℝ) : ℂ), ((y 3 : ℝ) : ℂ), ((y 4 : ℝ) : ℂ), ((y 5 : ℝ) : ℂ), ((y 6 : ℝ) : ℂ), ((y 7 : ℝ) : ℂ), ((y 8 : ℝ) : ℂ), ((y 9 : ℝ) : ℂ), ((y 10 : ℝ) : ℂ), ((y 11 : ℝ) : ℂ), ((y 12 : ℝ) : ℂ), ((y 13 : ℝ) : ℂ), ((y 14 : ℝ) : ℂ)]

theorem tlN_lY (q : TL ℝ) (x r : ℝ) (y : ℕ → ℝ) : tlN (lY y) (pvR q ![x, r]) = tlMap Complex.ofRealHom (qy q x r y) := by
  simp only [tlMap, ptMap, qy, map_add, map_mul, map_pow, map_one, map_ofNat]
  rfl

/-- the letters of `q` in the order of the tile: `T` in place of `S` -/
noncomputable def lQ (q : TL ℝ) : List ℂ :=
  [(q.T : ℂ), (q.c : ℂ), (q.t : ℂ), (q.u : ℂ), (q.x12 : ℂ), (q.x13 : ℂ), (q.x02 : ℂ), (q.x03 : ℂ), (q.y2 : ℂ), (q.y3 : ℂ), (q.J : ℂ), (q.y0h : ℂ), (q.y1h : ℂ), (q.rr : ℂ), (q.mh : ℂ)]
noncomputable def vQ (q : TL ℝ) : Fin 15 → ℂ := fun i => (lQ q).getD i 0
theorem ofFn_vQ (q : TL ℝ) : List.ofFn (vQ q) = lQ q := ofFn_getD (lQ q) rfl

/-! ## The equations -/

noncomputable def FQ (q : TL ℝ) (p : Fin 2 → ℝ) (z : Fin 15 → ℂ) (i : ℕ) : ℂ := posF (tlN (List.ofFn z) (pvR q p)) i

theorem meansQ (q : TL ℝ) : Means PsyS 15 (pvR q) (FQ q) := by
  intro SC one h1 b p z i hi
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_mul]
  interval_cases i
  · exact Psy_out0 h1 b _ _
  · exact Psy_out1 h1 b _ _
  · exact Psy_out2 h1 b _ _
  · exact Psy_out3 h1 b _ _
  · exact Psy_out4 h1 b _ _
  · exact Psy_out5 h1 b _ _
  · exact Psy_out6 h1 b _ _
  · exact Psy_out7 h1 b _ _
  · exact Psy_out8 h1 b _ _
  · exact Psy_out9 h1 b _ _
  · exact Psy_out10 h1 b _ _
  · exact Psy_out11 h1 b _ _
  · exact Psy_out12 h1 b _ _
  · exact Psy_out13 h1 b _ _
  · exact Psy_out14 h1 b _ _

noncomputable def FN (q : TL ℝ) (p : Fin 2 → ℝ) (z : Fin 29 → ℂ) (i : ℕ) : ℂ :=
  if i < 15 then posF (tlN (List.ofFn z) (pvR q p)) i
  else if i < 22 then linF (tlN (List.ofFn z) (pvR q p)).toPt (xnN (List.ofFn z)) (PH2 (tlN (List.ofFn z) (pvR q p)) (lt3 (List.ofFn z) (pvR q p)))
    (PH3 (tlN (List.ofFn z) (pvR q p)) (lt2 (List.ofFn z) (pvR q p))) (PH0 (tlN (List.ofFn z) (pvR q p))) (i - 15)
  else if i = 22 then (List.ofFn z).getD 22 0 * ((pvR q p).getD 1 0 * (pvR q p).getD 1 0) - 1
  else if i < 28 then P32N.nearF (ndN (List.ofFn z) (pvR q p)) (n2N (List.ofFn z)) (i - 23)
  else P32N.q8 (ndN (List.ofFn z) (pvR q p)) (n2N (List.ofFn z)) - (List.ofFn z).getD 28 0

theorem meansN (q : TL ℝ) : Means NerS 29 (pvR q) (FN q) := by
  intro SC one h1 b p z i hi
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_mul]
  interval_cases i
  · exact Ner_out0 h1 b _ _
  · exact Ner_out1 h1 b _ _
  · exact Ner_out2 h1 b _ _
  · exact Ner_out3 h1 b _ _
  · exact Ner_out4 h1 b _ _
  · exact Ner_out5 h1 b _ _
  · exact Ner_out6 h1 b _ _
  · exact Ner_out7 h1 b _ _
  · exact Ner_out8 h1 b _ _
  · exact Ner_out9 h1 b _ _
  · exact Ner_out10 h1 b _ _
  · exact Ner_out11 h1 b _ _
  · exact Ner_out12 h1 b _ _
  · exact Ner_out13 h1 b _ _
  · exact Ner_out14 h1 b _ _
  · exact Ner_out15 h1 b _ _
  · exact Ner_out16 h1 b _ _
  · exact Ner_out17 h1 b _ _
  · exact Ner_out18 h1 b _ _
  · exact Ner_out19 h1 b _ _
  · exact Ner_out20 h1 b _ _
  · exact Ner_out21 h1 b _ _
  · exact Ner_out22 h1 b _ _
  · exact Ner_out23 h1 b _ _
  · exact Ner_out24 h1 b _ _
  · exact Ner_out25 h1 b _ _
  · exact Ner_out26 h1 b _ _
  · exact Ner_out27 h1 b _ _
  · exact Ner_out28 h1 b _ _

/-! ## The position letters -/

theorem ny_pos {cb : Bl} {B : BoxN} (h : nerOk cb B = true) {q : TL ℝ} (hq : Act q) (hT0 : -1 ≤ q.T) (hT1 : q.T ≤ 1) {x r : ℝ} (hx : x * x = q.v)
    (hS : r * x = q.S) (hb : InB B.bl (oP q)) (hc : InB cb (cls q)) (hp : ![x, r] ∈ (tG LAYN 2 15 B.tP).box) :
    (tG LAYN 2 15 B.tP).Good (ZF 15 (FQ q)) ∧ (tG LAYN 2 15 B.tP).Inner ![x, r] (vQ q) ∧ (![x, r], vQ q) ∈ ZF 15 (FQ q) ∧
      tlN (lQ q) (pvR q ![x, r]) = tlMap Complex.ofRealHom q := by
  simp only [nerOk, Bool.and_eq_true] at h
  obtain ⟨hbox, hg, htP, hre, hcomp, -⟩ := h
  have hboxP : boxOk 2 B.tP = true := hbox
  have hpv : Pins 2 (pinsB (B.bl ++ cb)) (pvR q) := pinsB_ok (hb.append hc)
  have hgood : (tG LAYN 2 15 B.tP).Good (ZF 15 (FQ q)) := gt_good (T := B.tP) factsY PsyS_ok hpv (meansQ q) hboxP hg htP
  obtain ⟨z, hz, hin⟩ := hgood.ex _ hp
  obtain ⟨hcen, hlen, hrad⟩ := tubeOkG_len htP
  have hlen' : B.tP.g.cen.length = 15 := hlen
  have hbn := toBn_mem hboxP hp
  -- the zero is real
  have hconj : ∀ i, (starRingEnd ℂ) (z i) = z i := by
    have h1 : (![x, r], fun i => (starRingEnd ℂ) (z i)) ∈ ZF 15 (FQ q) := by
      intro i hi
      show posF (tlN (List.ofFn fun i => (starRingEnd ℂ) (z i)) (pvR q ![x, r])) i = 0
      have e : (List.ofFn fun i => (starRingEnd ℂ) (z i)) = (List.ofFn z).map (starRingEnd ℂ) := by
        rw [List.map_ofFn]
        rfl
      rw [e, tlN_map _ _ _ (conj_pvR q _), posF_map _ _ hi,
        show posF (tlN (List.ofFn z) (pvR q ![x, r])) i = 0 from hz i hi, map_zero]
    have h2 : (tG LAYN 2 15 B.tP).InTube ![x, r] (fun i => (starRingEnd ℂ) (z i)) := fun i =>
      realOk_sound factsY hcen hre hbn (by rw [hlen']; exact i.isLt) (hin i)
    exact fun i => congrFun (hgood.uniq _ hp _ _ h1 hz h2 (hin.inTube hgood)) i
  -- its real letters
  set y : ℕ → ℝ := fun j => ((List.ofFn z).getD j 0).re with hydef
  have hy : ∀ j < 15, (List.ofFn z).getD j 0 = ((y j : ℝ) : ℂ) := by
    intro j hj
    have e : (starRingEnd ℂ) ((List.ofFn z).getD j 0) = (List.ofFn z).getD j 0 := by
      rw [getD_ofFn_lt z hj]
      exact hconj _
    exact (Complex.conj_eq_iff_re.mp e).symm
  have hl : ∀ j < 15, (List.ofFn z).getD j 0 = (lY y).getD j 0 := by
    intro j hj
    rw [hy j hj]
    interval_cases j <;> rfl
  have etl : tlN (List.ofFn z) (pvR q ![x, r]) = tlMap Complex.ofRealHom (qy q x r y) := (tlN_congr _ hl).trans (tlN_lY q x r y)
  have hpos : ∀ i < 15, posF (qy q x r y) i = 0 := by
    intro i hi
    have h1 : posF (tlN (List.ofFn z) (pvR q ![x, r])) i = 0 := hz i hi
    rw [etl, posF_map _ _ hi] at h1
    exact Complex.ofReal_eq_zero.mp h1
  -- the window
  have hw : ∀ (j : ℕ) (hj : j < 15) (c : ℤ) (e : ℕ), (j, c, e) ∈ winN → ((c : ℝ) - e) / 2 ^ 40 ≤ y j ∧ y j ≤ ((c : ℝ) + e) / 2 ^ 40 := by
    intro j hj c e hm
    have h1 := compOk_sound factsY hcen hcomp hbn hm (hin ⟨j, hj⟩)
    have h2 := hy j hj
    rw [getD_ofFn_lt z hj] at h2
    rw [h2] at h1
    exact real_ball h1
  have w1 := hw 1 (by norm_num) 1099511627776 824633720832 (by simp [winN, winB])
  have w2 := hw 2 (by norm_num) 712964571136 60129542144 (by simp [winN, winB])
  have w3 := hw 3 (by norm_num) 38654705664 68719476736 (by simp [winN, winB])
  have w4 := hw 4 (by norm_num) 1649267441664 1374389534720 (by simp [winN, winB])
  have w5 := hw 5 (by norm_num) 1649267441664 1374389534720 (by simp [winN, winB])
  have w6 := hw 6 (by norm_num) 824633720832 549755813888 (by simp [winN, winB])
  have w7 := hw 7 (by norm_num) 824633720832 549755813888 (by simp [winN, winB])
  have w8 := hw 8 (by norm_num) 824633720832 549755813888 (by simp [winN, winB])
  have w9 := hw 9 (by norm_num) 824633720832 549755813888 (by simp [winN, winB])
  norm_num at w1 w2 w3 w4 w5 w6 w7 w8 w9
  -- `c` and `T`
  have e0 : (1 + (y 0)^2) * (r * x) - 2 * y 0 = 0 := hpos 0 (by norm_num)
  have e1 : (1 + (y 0)^2) * y 1 - (1 - (y 0)^2) = 0 := hpos 1 (by norm_num)
  have f0 : (1 + q.T^2) * q.S - 2 * q.T = 0 := hq.pos 0 (by norm_num)
  have f1 : (1 + q.T^2) * q.c - (1 - q.T^2) = 0 := hq.pos 1 (by norm_num)
  rw [hS] at e0
  have p1 : (0 : ℝ) < 1 + (y 0)^2 := by positivity
  have p2 : (0 : ℝ) < 1 + q.T^2 := by positivity
  have s1 : q.S^2 + (y 1)^2 = 1 := by
    have h1 : (1 + (y 0)^2)^2 * (q.S^2 + (y 1)^2 - 1) = 0 := by
      linear_combination ((1 + (y 0)^2) * q.S + 2 * y 0) * e0 + ((1 + (y 0)^2) * y 1 + (1 - (y 0)^2)) * e1
    have h2 := (mul_eq_zero.mp h1).resolve_left (by positivity)
    linarith
  have s2 : q.S^2 + q.c^2 = 1 := by
    have h1 : (1 + q.T^2)^2 * (q.S^2 + q.c^2 - 1) = 0 := by
      linear_combination ((1 + q.T^2) * q.S + 2 * q.T) * f0 + ((1 + q.T^2) * q.c + (1 - q.T^2)) * f1
    have h2 := (mul_eq_zero.mp h1).resolve_left (by positivity)
    linarith
  have c0 : 0 ≤ q.c := by
    have h1 : (1 + q.T^2) * q.c = 1 - q.T^2 := by linarith
    have h2 : 0 ≤ (1 - q.T) * (1 + q.T) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (1 + q.T^2) * q.c := by rw [h1]; linarith
    exact (mul_nonneg_iff_of_pos_left p2).mp h3
  have hc1 : y 1 = q.c := by
    have h1 : (y 1 - q.c) * (y 1 + q.c) = 0 := by linear_combination s1 - s2
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exfalso
      linarith [w1.1]
  have t1 : q.S = y 0 * (1 + y 1) := by
    have h1 : (1 + (y 0)^2) * (q.S - y 0 * (1 + y 1)) = 0 := by linear_combination e0 - y 0 * e1
    have h2 := (mul_eq_zero.mp h1).resolve_left p1.ne'
    linarith
  have t2 : q.S = q.T * (1 + q.c) := by
    have h1 : (1 + q.T^2) * (q.S - q.T * (1 + q.c)) = 0 := by linear_combination f0 - q.T * f1
    have h2 := (mul_eq_zero.mp h1).resolve_left p2.ne'
    linarith
  have hT' : q.T = y 0 := by
    rw [hc1] at t1
    have h1 : (q.T - y 0) * (1 + q.c) = 0 := by linear_combination t1 - t2
    have h2 : (1 + q.c) ≠ 0 := by linarith
    have h3 := (mul_eq_zero.mp h1).resolve_right h2
    linarith
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hq.balls
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := hq.outs
  have hqq : q = qy q x r y := P32S.posF_unique hq.pos hpos hT' hx.symm
    (show q.L = 1 + (y 1)^3 * outF q 0 by rw [hc1]; exact o0)
    (show q.R = 1 + (y 1)^3 * outF q 1 by rw [hc1]; exact o1)
    (show q.mu = 1 + (y 1)^3 * outF q 2 by rw [hc1]; exact o2)
    (show q.y0 = 1 + (y 1)^3 * outF q 3 by rw [hc1]; exact o3)
    (show q.y1 = 1 + (y 1)^3 * outF q 4 by rw [hc1]; exact o4)
    (show q.eJ = 1 + (y 1)^3 * outF q 5 by rw [hc1]; exact o5)
    (show q.N1 = 1 + (y 1)^3 * outF q 6 by rw [hc1]; exact o6)
    (show q.Mp = 2 + (y 1)^3 * outF q 7 by rw [hc1]; exact o7)
    (show q.Y1S = 1 + (y 1)^3 * outF q 8 by rw [hc1]; exact o8) rfl rfl rfl rfl
    hq.v0 hq.v1 (by linarith [b0.1]) (by linarith [b1.1]) (by linarith [b1.2]) (by linarith [b3.1]) (by linarith [b4.1])
    (by linarith [b2.1]) (by linarith [b8.1]) (by linarith [b5.1]) hq.t0 hq.t1 (show 59/100 ≤ y 2 by linarith [w2.1])
    (show y 2 ≤ 71/100 by linarith [w2.2]) hq.u0 hq.u1 (show -3/100 ≤ y 3 by linarith [w3.1]) (show y 3 ≤ 1/10 by linarith [w3.2])
    hq.x12p hq.x13p hq.x02p hq.x03p hq.y2p hq.y3p (show 0 < y 4 by linarith [w4.1]) (show 0 < y 5 by linarith [w5.1])
    (show 0 < y 6 by linarith [w6.1]) (show 0 < y 7 by linarith [w7.1]) (show 0 < y 8 by linarith [w8.1]) (show 0 < y 9 by linarith [w9.1])
  have hlq : ∀ j < 15, (List.ofFn z).getD j 0 = (lQ (qy q x r y)).getD j 0 := by
    intro j hj
    rw [hy j hj]
    interval_cases j <;> rfl
  have hzv : z = vQ q := by
    funext i
    have h1 := hlq i i.isLt
    rw [getD_ofFn_lt z i.isLt, ← hqq] at h1
    exact h1
  rw [← hqq] at etl
  refine ⟨hgood, ?_, ?_, ?_⟩
  · rw [← hzv]
    exact hin
  · rw [← hzv]
    exact hz
  · rw [← ofFn_vQ, ← hzv]
    exact etl

theorem ny_second {cb : Bl} {B : BoxN} (h : nerOk cb B = true) {q : TL ℝ} (hq : Act q) (hT0 : -1 ≤ q.T) (hT1 : q.T ≤ 1) {x r : ℝ} (hx : x * x = q.v)
    (hS : r * x = q.S) (hb : InB B.bl (oP q)) (hc : InB cb (cls q)) (hp : ![x, r] ∈ (tG LAYN 2 29 B.tR).box) {z : Fin 29 → ℂ}
    (hin : (tG LAYN 2 29 B.tR).Inner ![x, r] z) (hz : ∀ i < 15, posF (tlN (List.ofFn z) (pvR q ![x, r])) i = 0) :
    (∀ j < 15, (List.ofFn z).getD j 0 = (lQ q).getD j 0) ∧ tlN (List.ofFn z) (pvR q ![x, r]) = tlMap Complex.ofRealHom q := by
  have hp' : ![x, r] ∈ (tG LAYN 2 15 B.tP).box := hp
  obtain ⟨hgood, hinP, hzP, htl⟩ := ny_pos h hq hT0 hT1 hx hS hb hc hp'
  simp only [nerOk, Bool.and_eq_true] at h
  obtain ⟨hbox, hg, htP, -, -, htR, hnear, -, -⟩ := h
  have hboxP : boxOk 2 B.tP = true := hbox
  have hcenP : (mkAll LAYN B.tP.g.cen).2 = true := (tubeOkG_len htP).1
  have hcenR : (mkAll LAYN B.g.cen).2 = true := (tubeOkG_len htR).1
  have hbn := toBn_mem hboxP hp'
  set y : Fin 15 → ℂ := fun i => z ⟨i, by omega⟩ with hy
  have hyl : ∀ j < 15, (List.ofFn z).getD j 0 = (List.ofFn y).getD j 0 := by
    intro j hj
    rw [getD_ofFn_lt z (show j < 29 by omega), getD_ofFn_lt y hj]
  have hyZ : (![x, r], y) ∈ ZF 15 (FQ q) := by
    intro i hi
    show posF (tlN (List.ofFn y) (pvR q ![x, r])) i = 0
    rw [← tlN_congr _ hyl]
    exact hz i hi
  have hyT : (tG LAYN 2 15 B.tP).InTube ![x, r] y := fun i =>
    nearOk_sound factsY hcenR hcenP hnear hbn i.isLt (hin ⟨i, by omega⟩)
  have hyv : y = vQ q := hgood.uniq _ hp' _ _ hyZ hzP hyT (hinP.inTube hgood)
  have hl : ∀ j < 15, (List.ofFn z).getD j 0 = (lQ q).getD j 0 := fun j hj => by rw [hyl j hj, hyv, ofFn_vQ]
  exact ⟨hl, (tlN_congr _ hl).trans htl⟩

/-! ## The second order -/

/-- the vector `(0, .., 0, s, c)` -/
def dvN (s : P32N.N2 ℂ) (c : ℂ) : Fin 29 → ℂ := fun i =>
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.Ut, s.Lt, s.Wt, s.Gt, s.Qt, c] : List ℂ).getD i 0

theorem dvN_low (z : Fin 29 → ℂ) (s : P32N.N2 ℂ) (c e : ℂ) (j : ℕ) (hj : j < 23) :
    (List.ofFn fun i => z i + e * dvN s c i).getD j 0 = (List.ofFn z).getD j 0 := by
  rw [getD_ofFn_lt _ (show j < 29 by omega), getD_ofFn_lt z (show j < 29 by omega)]
  have h : dvN s c ⟨j, by omega⟩ = 0 := by interval_cases j <;> rfl
  rw [h, mul_zero, add_zero]

theorem dvN_high (z : Fin 29 → ℂ) (s : P32N.N2 ℂ) (c e : ℂ) (j : ℕ) (hj : j < 6) :
    (List.ofFn fun i => z i + e * dvN s c i).getD (23 + j) 0 = (List.ofFn z).getD (23 + j) 0 + e * ([s.Ut, s.Lt, s.Wt, s.Gt, s.Qt, c] : List ℂ).getD j 0 := by
  rw [getD_ofFn_lt _ (show 23 + j < 29 by omega), getD_ofFn_lt z (show 23 + j < 29 by omega)]
  have h : dvN s c ⟨23 + j, by omega⟩ = ([s.Ut, s.Lt, s.Wt, s.Gt, s.Qt, c] : List ℂ).getD j 0 := by interval_cases j <;> rfl
  rw [h]

/-- three numbers that are not zero in the strip -/
theorem nz_of {q : TL ℝ} (hQ : P32F.InC q) : 0 < q.toPt.rho ∧ 0 < q.toPt.a12 ∧ 0 < q.toPt.a13 := by
  have hq := hQ.act
  have t0 := hq.t0
  have L0 := hq.balls.1.1
  have R0 := hq.balls.2.1.1
  have v0 := hQ.v0
  have f2 : q.t * q.toPt.a12 - (1 + q.t) * q.R * q.toPt.a02 = 0 := hq.pos 2 (by norm_num)
  have f3 : q.t * q.toPt.a13 - (1 + q.t) * q.R * q.toPt.a03 = 0 := hq.pos 3 (by norm_num)
  have f7 : q.x03^2 * ((1 + (q.t + q.v))^2 - (q.v * q.S)^2) - 1 = 0 := hq.pos 7 (by norm_num)
  have f0 : (1 + q.T^2) * q.S - 2 * q.T = 0 := hq.pos 0 (by norm_num)
  have f1 : (1 + q.T^2) * q.c - (1 - q.T^2) = 0 := hq.pos 1 (by norm_num)
  have tp : 0 < q.t := by linarith
  have Rp : 0 < q.R := by linarith
  have S1 : q.S^2 ≤ 1 := by
    have h1 : (1 + q.T^2)^2 * (q.S^2 + q.c^2 - 1) = 0 := by
      linear_combination ((1 + q.T^2) * q.S + 2 * q.T) * f0 + ((1 + q.T^2) * q.c + (1 - q.T^2)) * f1
    have h2 := (mul_eq_zero.mp h1).resolve_left (by positivity)
    nlinarith [sq_nonneg q.c]
  have h02 : 0 < q.toPt.a02 := by
    show 0 < q.L + q.x02^3
    have := pow_pos hq.x02p 3
    linarith
  have h03 : 0 < q.toPt.a03 := by
    show 0 < q.L - q.x03^3
    have k1 : (q.v * q.S)^2 ≤ q.v^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) S1
    have k2 : 2 ≤ (1 + (q.t + q.v))^2 - (q.v * q.S)^2 := by nlinarith [mul_pos tp v0]
    have k3 : q.x03^2 * 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left k2 (sq_nonneg q.x03)
      linarith
    have k4 : q.x03 ≤ 1 := by nlinarith [hq.x03p]
    have k5 : q.x03^3 ≤ q.x03^2 := by
      have := mul_le_mul_of_nonneg_left k4 (sq_nonneg q.x03)
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · show 0 < q.u + q.v
    linarith [hQ.u0]
  · have h1 : 0 < q.t * q.toPt.a12 := by
      have := mul_pos (mul_pos (by linarith : 0 < 1 + q.t) Rp) h02
      linarith
    exact (mul_pos_iff_of_pos_left tp).mp h1
  · have h1 : 0 < q.t * q.toPt.a13 := by
      have := mul_pos (mul_pos (by linarith : 0 < 1 + q.t) Rp) h03
      linarith
    exact (mul_pos_iff_of_pos_left tp).mp h1

theorem near_box {cb : Bl} {B : BoxN} (h : nerOk cb B = true) {q : TL ℝ} (hQ : P32F.InC q) (hU : P32F.Uq q) {x r : ℝ} (hx : x * x = q.v)
    (hS : r * x = q.S) (hb : InB B.bl (oP q)) (hc : InB cb (cls q)) (hp : ![x, r] ∈ (tG LAYN 2 29 B.tR).box) : P32F.NearFact q := by
  intro y s hy hs
  have h' := h
  simp only [nerOk, Bool.and_eq_true] at h'
  obtain ⟨hbox, hg, -, -, -, htR, -, hdir, hout⟩ := h'
  have hpv : Pins 2 (pinsB (B.bl ++ cb)) (pvR q) := pinsB_ok (hb.append hc)
  have hgood : (tG LAYN 2 29 B.tR).Good (ZF 29 (FN q)) := gt_good (T := B.tR) factsY NerS_ok hpv (meansN q) hbox hg htR
  obtain ⟨hcen, hlen, hrad⟩ := tubeOkG_len htR
  obtain ⟨z, hz, hin⟩ := hgood.ex _ hp
  have hF : ∀ i < 29, FN q ![x, r] z i = 0 := hz
  obtain ⟨hl, htl⟩ := ny_second h hQ.act hQ.T0 hQ.T1 hx hS hb hc hp hin (fun i hi => by
    have h1 := hF i (by omega)
    rwa [FN, ite_eq_left hi] at h1)
  have htl' : tlN (List.ofFn z) (pvR q ![x, r]) = qC q := htl
  have hc1 : (List.ofFn z).getD 1 0 = (q.c : ℂ) := hl 1 (by norm_num)
  have hl2 : lt2 (List.ofFn z) (pvR q ![x, r]) = m2C q := by
    show ((List.ofFn z).getD 1 0)^3 * ((outF q 9 : ℝ) : ℂ) = _
    rw [hc1]
    rfl
  have hl3 : lt3 (List.ofFn z) (pvR q ![x, r]) = m3C q := by
    show ((List.ofFn z).getD 1 0)^3 * ((outF q 10 : ℝ) : ℂ) = _
    rw [hc1]
    rfl
  -- the first order
  have hlin : ∀ i < 7, linF (qC q).toPt (xnN (List.ofFn z)) (PH2 (qC q) (m3C q)) (PH3 (qC q) (m2C q)) (PH0 (qC q)) i = 0 := by
    intro i hi
    have h1 := hF (i + 15) (by omega)
    rw [FN, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, htl', hl2, hl3] at h1
    exact h1
  obtain ⟨n1, n2, n3⟩ := nz_of hQ
  have c1 : (qC q).toPt.rho ≠ 0 := by
    have e : (qC q).toPt.rho = ((q.toPt.rho : ℝ) : ℂ) := by
      show (q.u : ℂ) + (q.v : ℂ) = ((q.u + q.v : ℝ) : ℂ)
      push_cast
      rfl
    rw [e]
    exact Complex.ofReal_ne_zero.mpr n1.ne'
  have c2 : (qC q).toPt.a12 ≠ 0 := by
    have e : (qC q).toPt.a12 = ((q.toPt.a12 : ℝ) : ℂ) := by
      show (q.x12 : ℂ)^3 - (q.L : ℂ) = ((q.x12^3 - q.L : ℝ) : ℂ)
      push_cast
      rfl
    rw [e]
    exact Complex.ofReal_ne_zero.mpr n2.ne'
  have c3 : (qC q).toPt.a13 ≠ 0 := by
    have e : (qC q).toPt.a13 = ((q.toPt.a13 : ℝ) : ℂ) := by
      show (q.x13 : ℂ)^3 - (q.L : ℂ) = ((q.x13^3 - q.L : ℝ) : ℂ)
      push_cast
      rfl
    rw [e]
    exact Complex.ofReal_ne_zero.mpr n3.ne'
  have hun : un (qC q).toPt (xnN (List.ofFn z)) = y :=
    lin_unique _ hU (Lin_of_linF _ _ c1 c2 c3 _ _ _ hlin) hy
  -- `wo`
  have h22 : (List.ofFn z).getD 22 0 * (((r : ℝ) : ℂ) * ((r : ℝ) : ℂ)) - 1 = 0 := by
    have h1 := hF 22 (by norm_num)
    rw [FN, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl] at h1
    exact h1
  have hSC : (qC q).S = ((r : ℝ) : ℂ) * ((x : ℝ) : ℂ) := by
    show ((q.S : ℝ) : ℂ) = _
    rw [← hS]
    push_cast
    rfl
  have hvC : (qC q).v = ((x : ℝ) : ℂ) * ((x : ℝ) : ℂ) := by
    show ((q.v : ℝ) : ℂ) = _
    rw [← hx]
    push_cast
    rfl
  have hS0 : (qC q).S ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.S0
  have hwS : (List.ofFn z).getD 22 0 * (qC q).S^2 = (qC q).v := by
    rw [hSC, hvC]
    linear_combination (((x : ℝ) : ℂ) * ((x : ℝ) : ℂ)) * h22
  have gU : (xnN (List.ofFn z)).U1 + (List.ofFn z).getD 22 0 * (qC q).S * (xnN (List.ofFn z)).U2 = y.U / (qC q).S := by
    rw [eq_div_iff hS0, ← hun]
    show _ = (qC q).S * (xnN (List.ofFn z)).U1 + (qC q).v * (xnN (List.ofFn z)).U2
    linear_combination (xnN (List.ofFn z)).U2 * hwS
  have gL : (xnN (List.ofFn z)).L1 + (List.ofFn z).getD 22 0 * (qC q).S * (xnN (List.ofFn z)).L2 = y.La / (qC q).S := by
    rw [eq_div_iff hS0, ← hun]
    show _ = (qC q).S * (xnN (List.ofFn z)).L1 + (qC q).v * (xnN (List.ofFn z)).L2
    linear_combination (xnN (List.ofFn z)).L2 * hwS
  have gW : (xnN (List.ofFn z)).W = y.W := by rw [← hun]; rfl
  have gG : (xnN (List.ofFn z)).G = y.G := by rw [← hun]; rfl
  have gQ : (xnN (List.ofFn z)).Q = y.Q := by rw [← hun]; rfl
  have gw : (List.ofFn z).getD 22 0 = (qC q).v / (qC q).S^2 := by
    rw [eq_div_iff (pow_ne_zero 2 hS0)]
    exact hwS
  have hnd : ndN (List.ofFn z) (pvR q ![x, r]) = P32F.dC q y := by
    unfold ndN P32F.dC
    rw [htl', gU, gL, gW, gG, gQ, gw]
  -- the second order
  have hnf : ∀ i < 5, P32N.nearF (P32F.dC q y) (n2N (List.ofFn z)) i = 0 := by
    intro i hi
    have h1 := hF (i + 23) (by omega)
    rw [FN, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, hnd] at h1
    exact h1
  have h28 : P32N.q8 (P32F.dC q y) (n2N (List.ofFn z)) - (List.ofFn z).getD 28 0 = 0 := by
    have h1 := hF 28 (by norm_num)
    rw [FN, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), hnd] at h1
    exact h1
  set δ : P32N.N2 ℂ := ⟨s.Ut - (n2N (List.ofFn z)).Ut, s.Lt - (n2N (List.ofFn z)).Lt, s.Wt - (n2N (List.ofFn z)).Wt, s.Gt - (n2N (List.ofFn z)).Gt,
    s.Qt - (n2N (List.ofFn z)).Qt⟩ with hδ
  set cc : ℂ := P32N.q8 (P32F.dC q y) s - (List.ofFn z).getD 28 0 with hcc
  have hzero := lin_zero hgood hp hin hz (d := dvN δ cc) (fun e i hi => by
    show FN q ![x, r] (fun i => z i + e * dvN δ cc i) i = 0
    have a0 : ∀ j < 23, (List.ofFn fun i => z i + e * dvN δ cc i).getD j 0 = (List.ofFn z).getD j 0 := fun j hj => dvN_low z δ cc e j hj
    have a1 := tlN_congr (pvR q ![x, r]) (fun j hj => a0 j (by omega))
    have a2 := xnN_congr a0
    have a3 : lt2 (List.ofFn fun i => z i + e * dvN δ cc i) (pvR q ![x, r]) = lt2 (List.ofFn z) (pvR q ![x, r]) := by
      simp only [lt2, a0 1 (by norm_num)]
    have a4 : lt3 (List.ofFn fun i => z i + e * dvN δ cc i) (pvR q ![x, r]) = lt3 (List.ofFn z) (pvR q ![x, r]) := by
      simp only [lt3, a0 1 (by norm_num)]
    have a5 := ndN_congr (pvR q ![x, r]) a0
    have a7 : n2N (List.ofFn fun i => z i + e * dvN δ cc i) = P32N.lineN (n2N (List.ofFn z)) s e := by
      have k0 := dvN_high z δ cc e 0 (by norm_num)
      have k1 := dvN_high z δ cc e 1 (by norm_num)
      have k2 := dvN_high z δ cc e 2 (by norm_num)
      have k3 := dvN_high z δ cc e 3 (by norm_num)
      have k4 := dvN_high z δ cc e 4 (by norm_num)
      show (⟨(List.ofFn fun i => z i + e * dvN δ cc i).getD 23 0, (List.ofFn fun i => z i + e * dvN δ cc i).getD 24 0, (List.ofFn fun i => z i + e * dvN δ cc i).getD 25 0,
        (List.ofFn fun i => z i + e * dvN δ cc i).getD 26 0, (List.ofFn fun i => z i + e * dvN δ cc i).getD 27 0⟩ : P32N.N2 ℂ) = _
      rw [show (23 : ℕ) = 23 + 0 from rfl, k0, show (24 : ℕ) = 23 + 1 from rfl, k1, show (25 : ℕ) = 23 + 2 from rfl, k2, show (26 : ℕ) = 23 + 3 from rfl, k3,
        show (27 : ℕ) = 23 + 4 from rfl, k4]
      rfl
    have a8 : (List.ofFn fun i => z i + e * dvN δ cc i).getD 28 0 = (List.ofFn z).getD 28 0 + e * cc := dvN_high z δ cc e 5 (by norm_num)
    have h0 := hF i hi
    by_cases h15 : i < 15
    · rw [FN, ite_eq_left h15] at h0 ⊢
      rw [a1]
      exact h0
    by_cases h22' : i < 22
    · rw [FN, ite_eq_right h15, ite_eq_left h22'] at h0 ⊢
      rw [a1, a2, a3, a4]
      exact h0
    by_cases e22 : i = 22
    · rw [FN, ite_eq_right h15, ite_eq_right h22', ite_eq_left e22] at h0 ⊢
      rw [a0 22 (by norm_num)]
      exact h0
    by_cases i28 : i < 28
    · rw [FN, ite_eq_right h15, ite_eq_right h22', ite_eq_right e22, ite_eq_left i28]
      rw [a5, a7, hnd, P32N.nearF_line, hnf _ (by omega), hs _ (by omega)]
      ring
    · rw [FN, ite_eq_right h15, ite_eq_right h22', ite_eq_right e22, ite_eq_right i28]
      rw [a5, a7, a8, hnd, P32N.q8_line, hcc]
      linear_combination (1 - e) * h28)
  have hg0 : ∀ (j : ℕ) (hj : j < 29), dvN δ cc ⟨j, hj⟩ = 0 := fun j hj => hzero ⟨j, hj⟩
  have hsn : n2N (List.ofFn z) = s := by
    have d0 : s.Ut - (n2N (List.ofFn z)).Ut = 0 := hg0 23 (by norm_num)
    have d1 : s.Lt - (n2N (List.ofFn z)).Lt = 0 := hg0 24 (by norm_num)
    have d2 : s.Wt - (n2N (List.ofFn z)).Wt = 0 := hg0 25 (by norm_num)
    have d3 : s.Gt - (n2N (List.ofFn z)).Gt = 0 := hg0 26 (by norm_num)
    have d4 : s.Qt - (n2N (List.ofFn z)).Qt = 0 := hg0 27 (by norm_num)
    have g0 := (sub_eq_zero.mp d0).symm
    have g1 := (sub_eq_zero.mp d1).symm
    have g2 := (sub_eq_zero.mp d2).symm
    have g3 := (sub_eq_zero.mp d3).symm
    have g4 := (sub_eq_zero.mp d4).symm
    calc n2N (List.ofFn z) = ⟨(n2N (List.ofFn z)).Ut, (n2N (List.ofFn z)).Lt, (n2N (List.ofFn z)).Wt, (n2N (List.ofFn z)).Gt, (n2N (List.ofFn z)).Qt⟩ := rfl
      _ = ⟨s.Ut, s.Lt, s.Wt, s.Gt, s.Qt⟩ := by rw [g0, g1, g2, g3, g4]
      _ = s := rfl
  have hq8 : (List.ofFn z).getD 28 0 = P32N.q8 (P32F.dC q y) s := by
    have : P32N.q8 (P32F.dC q y) s - (List.ofFn z).getD 28 0 = 0 := hg0 28 (by norm_num)
    exact (sub_eq_zero.mp this).symm
  -- the outputs
  have ht := hin.inTube hgood
  refine ⟨?_, ?_, ?_⟩
  · have h3 := gt_dir (T := B.tR) (m := 29) factsY hpv hbox hg hcen hlen hrad (progWF_of_b rfl) hdir hp ht
    have o0 : semAt LAYN.SC (toBn LAYN B.tR.xc B.tR.hw ![x, r]) (List.ofFn z) (pvR q ![x, r]) (NerOutP one40)
        (([NerOutO.getD 0 0, NerOutO.getD 3 0] : List ℕ).getD 0 0) = 64 * (List.ofFn z).getD 28 0 + 1 := NerOut_out0 one40N_eq _ _ _
    have o1 : semAt LAYN.SC (toBn LAYN B.tR.xc B.tR.hw ![x, r]) (List.ofFn z) (pvR q ![x, r]) (NerOutP one40)
        (([NerOutO.getD 0 0, NerOutO.getD 3 0] : List ℕ).getD 1 0) = 1 := NerOut_out3 one40N_eq _ _ _
    rw [o0, o1, hq8] at h3
    have e : (((1 : ℕ) : ℂ) + ((0 : ℤ) : ℂ) * I) * ((64 * P32N.q8 (P32F.dC q y) s + 1) * (starRingEnd ℂ) 1) = 64 * P32N.q8 (P32F.dC q y) s + 1 := by
      rw [map_one]
      push_cast
      ring
    rwa [e] at h3
  · have h3 := outOk_sound (T := B.tR) (m := 29) factsY hpv hbox hg hcen hlen hrad (progWF_of_b rfl) hout hp ht 0 (by norm_num)
    have o0 : semAt LAYN.SC (toBn LAYN B.tR.xc B.tR.hw ![x, r]) (List.ofFn z) (pvR q ![x, r]) (NerOutP one40)
        (([NerOutO.getD 1 0, NerOutO.getD 2 0] : List ℕ).getD 0 0) = P32N.rb1 (ndN (List.ofFn z) (pvR q ![x, r])) := NerOut_out1 one40N_eq _ _ _
    rw [o0, hnd] at h3
    have h4 : ‖P32N.rb1 (P32F.dC q y) - ((0 : ℤ) : ℂ) / 2 ^ 40‖ ≤ ((17592186044416 : ℕ) : ℝ) / 2 ^ 40 := h3
    rw [Int.cast_zero, zero_div, sub_zero] at h4
    refine h4.trans (le_of_eq ?_)
    norm_num
  · have h3 := outOk_sound (T := B.tR) (m := 29) factsY hpv hbox hg hcen hlen hrad (progWF_of_b rfl) hout hp ht 1 (by norm_num)
    have o0 : semAt LAYN.SC (toBn LAYN B.tR.xc B.tR.hw ![x, r]) (List.ofFn z) (pvR q ![x, r]) (NerOutP one40)
        (([NerOutO.getD 1 0, NerOutO.getD 2 0] : List ℕ).getD 1 0) = P32N.e1a (ndN (List.ofFn z) (pvR q ![x, r])) + (1 + I) * P32N.e1b (ndN (List.ofFn z) (pvR q ![x, r])) :=
      NerOut_out2 one40N_eq _ _ _
    rw [o0, hnd] at h3
    have h4 : ‖P32N.e1a (P32F.dC q y) + (1 + I) * P32N.e1b (P32F.dC q y) - ((0 : ℤ) : ℂ) / 2 ^ 40‖ ≤ ((87960930222080 : ℕ) : ℝ) / 2 ^ 40 := h3
    rw [Int.cast_zero, zero_div, sub_zero] at h4
    refine h4.trans (le_of_eq ?_)
    norm_num

end P32T

#print axioms P32T.near_box

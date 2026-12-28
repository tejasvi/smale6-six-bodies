import K40W.DriveV2
import K40W.RedRowV1

set_option autoImplicit false

/-!
# `K40W.DriveCubV1` (k40Leaf1, 2026-12-23): the driver for the cubic chart, bridge between the names of the sign pairs and the root letters

A state holds three constants `λ1, λ2, λ3` with `λk ^ 2 dk` near 1 on the node. The good letters `σk` of a datum (`σk ^ 2 dk = 1`, `K40W.RedRowV1`) are compared with them:
* `sb λ σ`: the sign of `Re (σ conj λ)`; `pairOf`: the name of the sign pair, bit 0 = "sign 2 differs from sign 1", bit 1 = "sign 3 differs from sign 1" (= the mask bits of ke1c);
* `near λ d`: `‖λ ^ 2 d - 1‖ <= 3 / 4`; **`sb_compat`**: two approximations with `0 < Re (λ' conj λ)` name every letter in the same way;
* **`rootOf_of`**: with `λ ^ 2 d = 1 + η` let `r'` be the root of `(1 + η) ^ 3 r' ^ 2 = 1` with POSITIVE REAL PART: then every root letter is `σ ^ 3 = ± λ ^ 3 r'` with the sign `sb λ σ` (form of the evaluator);
* `T1h`: `term1 + e2 term2 + e3 term3` with the letters `ρk` of positive sign; **`dead_of_T1`**: if it is not 0, no good letters have the name `(e2, e3)`;
* `EvOk`: what the evaluator has to prove; **`noU_of_run2`** (driver with repair, `K40W.DriveV2`), `noU_of_run`: a successful run on a node that holds the unit disc gives `NoU`.
-/

namespace K40W

open K40F K40COV

/-! ## 1. the names -/

/-- the sign of `Re (σ conj λ)` -/
noncomputable def sb (l σ : ℂ) : Bool := decide (0 < (σ * (starRingEnd ℂ) l).re)

/-- `λ` approximates a root of `λ ^ 2 d = 1` -/
def near (l d : ℂ) : Prop := ‖l ^ 2 * d - 1‖ ≤ 3 / 4

/-- a number with positive real part whose square is near 1 has a cube with positive real part -/
theorem cube_re_pos {m : ℂ} (h : ‖m ^ 2 - 1‖ ≤ 3 / 4) (hp : 0 < m.re) : 0 < (m ^ 3).re := by
  have h2 : ‖m ^ 2 - 1‖ ^ 2 ≤ 9 / 16 := by have := pow_le_pow_left₀ (norm_nonneg _) h 2; norm_num at this ⊢; exact this
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  have e1 : (m ^ 2 - 1).re = m.re ^ 2 - m.im ^ 2 - 1 := by rw [pow_two, Complex.sub_re, Complex.mul_re, Complex.one_re]; ring
  have e2 : (m ^ 2 - 1).im = 2 * m.re * m.im := by rw [pow_two, Complex.sub_im, Complex.mul_im, Complex.one_im]; ring
  have e3 : (m ^ 3).re = m.re * (m.re ^ 2 - 3 * m.im ^ 2) := by
    have : m ^ 3 = m * m * m := by ring
    rw [this, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
  rw [e1, e2] at h2
  rw [e3]
  refine mul_pos hp ?_
  by_contra hno
  push Not at hno
  obtain ⟨P, hP⟩ : ∃ P, P = m.re ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m.im ^ 2 := ⟨_, rfl⟩
  have k : (P + Q) ^ 2 - 2 * P + 2 * Q + 1 ≤ 9 / 16 := by rw [hP, hQ]; nlinarith [h2]
  rw [← hP, ← hQ] at hno
  nlinarith [sq_nonneg (P + Q - 1 / 2)]

section Names

variable {l l' σ d : ℂ}

theorem root_ne (h : σ ^ 2 * d = 1) : σ ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h

/-- `λ / σ` squares to `λ ^ 2 d` -/
theorem quot_sq (h : σ ^ 2 * d = 1) : (l / σ) ^ 2 = l ^ 2 * d := by
  have hs := root_ne h
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hs)]; linear_combination (-(l ^ 2)) * h

theorem re_quot (hs : σ ≠ 0) : (σ * (starRingEnd ℂ) l).re = Complex.normSq σ * (l / σ).re := by
  have e : l = l / σ * σ := (div_mul_cancel₀ _ hs).symm
  obtain ⟨m, hm⟩ : ∃ m, m = l / σ := ⟨_, rfl⟩
  rw [← hm] at e ⊢
  rw [e, Complex.normSq_apply]
  simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem sb_iff (h : σ ^ 2 * d = 1) : sb l σ = true ↔ 0 < (l / σ).re := by
  have hs := root_ne h
  rw [sb, decide_eq_true_eq, re_quot hs]
  exact ⟨fun k => (pos_iff_pos_of_mul_pos k).mp (Complex.normSq_pos.mpr hs), fun k => mul_pos (Complex.normSq_pos.mpr hs) k⟩

theorem re_ne (h : σ ^ 2 * d = 1) (hn : near l d) : (l / σ).re ≠ 0 := fun h0 => by
  have k := quot_sq (l := l) h
  rw [near, ← k] at hn
  have a := (Complex.abs_re_le_norm _).trans hn
  rw [abs_le] at a
  have b : ((l / σ) ^ 2 - 1).re = -((l / σ).im ^ 2) - 1 := by
    rw [pow_two, Complex.sub_re, Complex.mul_re, h0, Complex.one_re]; ring
  rw [b] at a
  nlinarith [sq_nonneg (l / σ).im, a.1]

/-- the other sign -/
theorem sb_neg (h : σ ^ 2 * d = 1) (hn : near l d) : sb l (-σ) = !sb l σ := by
  have h' : (-σ) ^ 2 * d = 1 := by rw [neg_sq]; exact h
  have k := re_ne h hn
  have e : (l / -σ).re = -(l / σ).re := by rw [div_neg, Complex.neg_re]
  cases hs : sb l σ with
  | true => rw [Bool.not_true, ← Bool.not_eq_true, sb_iff h', e]; have := (sb_iff h).mp hs; linarith
  | false =>
    rw [Bool.not_false, sb_iff h', e]
    have a : ¬ 0 < (l / σ).re := fun hp => by rw [(sb_iff h).mpr hp] at hs; exact Bool.noConfusion hs
    have := lt_of_le_of_ne (not_lt.mp a) k
    linarith

/-- **two approximations with `0 < Re (λ' conj λ)` give the same sign to every root letter** -/
theorem sb_compat (h : σ ^ 2 * d = 1) (hn : near l d) (hn' : near l' d) (hc : 0 < (l' * (starRingEnd ℂ) l).re) : sb l σ = sb l' σ := by
  have hs := root_ne h
  -- both quotients have squares near 1
  have key : ∀ m : ℂ, ‖m ^ 2 - 1‖ ≤ 3 / 4 → m.im ^ 2 < m.re ^ 2 := fun m hm => by
    have a := (Complex.abs_re_le_norm _).trans hm
    rw [abs_le, pow_two, Complex.sub_re, Complex.mul_re, Complex.one_re] at a
    nlinarith [a.1]
  have k1 := key (l / σ) (by rw [quot_sq h]; exact hn)
  have k2 := key (l' / σ) (by rw [quot_sq h]; exact hn')
  have hp : 0 < (l' / σ).re * (l / σ).re + (l' / σ).im * (l / σ).im := by
    have e1 : l = l / σ * σ := (div_mul_cancel₀ _ hs).symm
    have e2 : l' = l' / σ * σ := (div_mul_cancel₀ _ hs).symm
    obtain ⟨m, hm⟩ : ∃ m, m = l / σ := ⟨_, rfl⟩
    obtain ⟨m', hm'⟩ : ∃ m', m' = l' / σ := ⟨_, rfl⟩
    rw [← hm] at e1 ⊢
    rw [← hm'] at e2 ⊢
    have e : (l' * (starRingEnd ℂ) l).re = Complex.normSq σ * (m'.re * m.re + m'.im * m.im) := by
      rw [e1, e2, Complex.normSq_apply]
      simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [e] at hc
    exact (pos_iff_pos_of_mul_pos hc).mp (Complex.normSq_pos.mpr hs)
  have im_le : |(l' / σ).im * (l / σ).im| < |(l' / σ).re * (l / σ).re| := by
    rw [abs_mul, abs_mul]
    have a1 := sq_lt_sq.mp k1
    have a2 := sq_lt_sq.mp k2
    exact mul_lt_mul'' a2 a1 (abs_nonneg _) (abs_nonneg _)
  have hq : 0 < (l' / σ).re * (l / σ).re := by
    by_contra hno
    push Not at hno
    rw [abs_of_nonpos hno] at im_le
    have := (abs_lt.mp im_le).2
    linarith
  have t : 0 < (l / σ).re ↔ 0 < (l' / σ).re := ⟨fun p => (pos_iff_pos_of_mul_pos hq).mpr p, fun p => (pos_iff_pos_of_mul_pos hq).mp p⟩
  cases h1 : sb l σ with
  | true => exact ((sb_iff h).mpr (t.mp ((sb_iff h).mp h1))).symm
  | false =>
    cases h2 : sb l' σ with
    | false => rfl
    | true => rw [(sb_iff h).mpr (t.mpr ((sb_iff h).mp h2))] at h1; exact Bool.noConfusion h1

/-- **the sign of a root letter**: `σ ^ 3 = ± λ ^ 3 r'` with the sign `sb λ σ`, where `r'` is the root of `(λ ^ 2 d) ^ 3 r' ^ 2 = 1` with positive real part -/
theorem root_pos {r' : ℂ} (h : σ ^ 2 * d = 1) (hn : near l d) (hr : (l ^ 2 * d) ^ 3 * r' ^ 2 = 1) (h1 : 0 < r'.re) : σ ^ 3 = sgn (sb l σ) * (l ^ 3 * r') := by
  -- it is enough to treat a positive sign
  have pos : ∀ τ : ℂ, τ ^ 2 * d = 1 → sb l τ = true → τ ^ 3 = l ^ 3 * r' := by
    intro τ ht hp
    have hs := root_ne ht
    obtain ⟨m, hmd⟩ : ∃ m, m = l / τ := ⟨_, rfl⟩
    have hm2 : m ^ 2 = l ^ 2 * d := by rw [hmd]; exact quot_sq ht
    have hre : 0 < m.re := by rw [hmd]; exact (sb_iff ht).mp hp
    have hc := cube_re_pos (m := m) (by rw [hm2]; exact hn) hre
    have el : l = m * τ := by rw [hmd, div_mul_cancel₀ _ hs]
    have e1 : (m ^ 3 * r') ^ 2 = 1 := by
      calc (m ^ 3 * r') ^ 2 = (m ^ 2) ^ 3 * r' ^ 2 := by ring
        _ = 1 := by rw [hm2]; exact hr
    have e2 : m ^ 3 * r' = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e1.trans (one_pow 2).symm) with k | k
      · exact k
      · exfalso
        -- `r' = - conj (m ^ 3) / |m ^ 3| ^ 2` has a negative real part
        have q : Complex.normSq (m ^ 3) * r'.re = -(m ^ 3).re := by
          have k' : (starRingEnd ℂ) (m ^ 3) * (m ^ 3 * r') = -(starRingEnd ℂ) (m ^ 3) := by rw [k]; ring
          have k2 : (starRingEnd ℂ) (m ^ 3) * (m ^ 3 * r') = (Complex.normSq (m ^ 3) : ℂ) * r' := by rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (m ^ 3)), Complex.mul_conj]
          have k3 := congrArg Complex.re (k2.symm.trans k')
          rw [Complex.re_ofReal_mul, Complex.neg_re, Complex.conj_re] at k3
          exact k3
        have := mul_nonneg (Complex.normSq_nonneg (m ^ 3)) h1.le
        linarith
    calc τ ^ 3 = τ ^ 3 * (m ^ 3 * r') := by rw [e2, mul_one]
      _ = l ^ 3 * r' := by rw [el]; ring
  cases hs : sb l σ with
  | true => rw [pos σ h hs]; simp [sgn]
  | false =>
    have h' : (-σ) ^ 2 * d = 1 := by rw [neg_sq]; exact h
    have hs' : sb l (-σ) = true := by rw [sb_neg h hn, hs]; rfl
    have k := pos (-σ) h' hs'
    simp only [sgn, Bool.cond_false]
    linear_combination -k

end Names

/-! ## 2. the pairs -/

/-- three approximations -/
structure Lam where
  l1 : ℂ
  l2 : ℂ
  l3 : ℂ

/-- the letters of a datum at a point -/
structure Sig where
  σ1 : ℂ
  σ2 : ℂ
  σ3 : ℂ
  f : ℝ
  φ : ℝ
  V : ℝ
  t : ℝ

/-- **the name of the sign pair**: bit 0: sign 2 differs from sign 1, bit 1: sign 3 differs from sign 1 -/
noncomputable def pairOf (l : Lam) (σ : Sig) : Fin 4 :=
  match sb l.l1 σ.σ1 == sb l.l2 σ.σ2, sb l.l1 σ.σ1 == sb l.l3 σ.σ3 with
  | true, true => 0
  | false, true => 1
  | true, false => 2
  | false, false => 3

/-- the signs of a pair -/
def e2of (i : Fin 4) : Bool := ![true, false, true, false] i
def e3of (i : Fin 4) : Bool := ![true, true, false, false] i

theorem e2_pairOf (l : Lam) (σ : Sig) : e2of (pairOf l σ) = (sb l.l1 σ.σ1 == sb l.l2 σ.σ2) := by
  unfold pairOf; cases sb l.l1 σ.σ1 == sb l.l2 σ.σ2 <;> cases sb l.l1 σ.σ1 == sb l.l3 σ.σ3 <;> rfl
theorem e3_pairOf (l : Lam) (σ : Sig) : e3of (pairOf l σ) = (sb l.l1 σ.σ1 == sb l.l3 σ.σ3) := by
  unfold pairOf; cases sb l.l1 σ.σ1 == sb l.l2 σ.σ2 <;> cases sb l.l1 σ.σ1 == sb l.l3 σ.σ3 <;> rfl

/-- **the last equation for the pair `(e2, e3)`** with the letters `ρk` of positive sign: `term1 + e2 term2 + e3 term3` -/
def T1h (A2 A3 X1 X2 X3 α1 α2 α3 ρ1 ρ2 ρ3 : ℂ) (e2 e3 : Bool) : ℂ :=
  (A3 * X3 ^ 2 - A2 * X2 ^ 2) * (X2 * X3) * (α1 * ρ1) + sgn e2 * (A2 * (X1 ^ 2 - A3 * X3 ^ 2) * (X3 * X1) * (α2 * ρ2)) + sgn e3 * (A3 * (A2 * X2 ^ 2 - X1 ^ 2) * (X1 * X2) * (α3 * ρ3))

/-- `ρ` is the root letter of `d` with positive sign relative to `λ`: EVERY root letter `σ` has `σ ^ 3 = sb λ σ · ρ` -/
def RootOf (l d ρ : ℂ) : Prop := ∀ σ : ℂ, σ ^ 2 * d = 1 → σ ^ 3 = sgn (sb l σ) * ρ

/-- **the form of the evaluator**: `λ ^ 2 d = 1 + η`, `‖η‖ <= 3 / 4`, `r'` the root of `(1 + η) ^ 3 r' ^ 2 = 1` with positive real part: `ρ = λ ^ 3 r'` -/
theorem rootOf_of {l d η r' : ℂ} (hη : l ^ 2 * d = 1 + η) (hn : ‖η‖ ≤ 3 / 4) (hr : (1 + η) ^ 3 * r' ^ 2 = 1) (h1 : 0 < r'.re) : RootOf l d (l ^ 3 * r') := fun σ hσ =>
  root_pos hσ (by rw [near, hη, add_sub_cancel_left]; exact hn) (by rw [hη]; exact hr) h1

theorem near_of {l d η : ℂ} (hη : l ^ 2 * d = 1 + η) (hn : ‖η‖ ≤ 3 / 4) : near l d := by rw [near, hη, add_sub_cancel_left]; exact hn

/-- such a letter exists wherever `d` is not 0 -/
theorem exists_rootOf {l d : ℂ} (hn : near l d) : ∃ r' : ℂ, (l ^ 2 * d) ^ 3 * r' ^ 2 = 1 ∧ 0 < r'.re ∧ RootOf l d (l ^ 3 * r') := by
  have hz : l ^ 2 * d ≠ 0 := fun h0 => by rw [near, h0] at hn; norm_num at hn
  have hd : d ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
  obtain ⟨σ0, h0⟩ := IsAlgClosed.exists_pow_nat_eq (d⁻¹) (n := 2) (by norm_num)
  have hσ0 : σ0 ^ 2 * d = 1 := by rw [h0, inv_mul_cancel₀ hd]
  -- the letter of positive sign
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℂ, σ ^ 2 * d = 1 ∧ sb l σ = true := by
    cases h1 : sb l σ0 with
    | true => exact ⟨σ0, hσ0, h1⟩
    | false => exact ⟨-σ0, by rw [neg_sq]; exact hσ0, by rw [sb_neg hσ0 hn, h1]; rfl⟩
  have hs0 := root_ne hσ
  have hl : l ≠ 0 := fun h1 => hz (by rw [h1]; ring)
  have hm := cube_re_pos (m := l / σ) (by rw [quot_sq hσ]; exact hn) ((sb_iff hσ).mp hs)
  have e0 : (l ^ 2 * d) ^ 3 * ((σ / l) ^ 3) ^ 2 = 1 := by
    calc (l ^ 2 * d) ^ 3 * ((σ / l) ^ 3) ^ 2 = (σ ^ 2 * d) ^ 3 := by field_simp
      _ = 1 := by rw [hσ, one_pow]
  have e1 : 0 < ((σ / l) ^ 3).re := by
    have e : (σ / l) ^ 3 = ((l / σ) ^ 3)⁻¹ := by rw [← inv_pow, inv_div]
    rw [e, Complex.inv_re]
    exact div_pos hm (Complex.normSq_pos.mpr (pow_ne_zero 3 (div_ne_zero hl hs0)))
  exact ⟨(σ / l) ^ 3, e0, e1, fun τ ht => root_pos ht hn e0 e1⟩

section Cx

variable {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 u v α1 α2 α3 ρ1 ρ2 ρ3 : ℂ} {l : Lam} {σ : Sig} {V : ℝ}

/-- **test T1**: if `T1h` is not 0 for the pair `i`, no good letters have the name `i` -/
theorem dead_of_T1 (g : Good c x y A2 A3 w2 w3 u v α1 α2 α3 σ.σ1 σ.σ2 σ.σ3 σ.f V) (r1 : RootOf l.l1 (cX3 c u v ^ 2 - cX2 c u v ^ 2) ρ1) (r2 : RootOf l.l2 (cX1 c u v ^ 2 - cX3 c u v ^ 2) ρ2)
    (r3 : RootOf l.l3 (cX2 c u v ^ 2 - cX1 c u v ^ 2) ρ3) {i : Fin 4} (h : T1h A2 A3 (cX1 c u v) (cX2 c u v) (cX3 c u v) α1 α2 α3 ρ1 ρ2 ρ3 (e2of i) (e3of i) ≠ 0) : pairOf l σ ≠ i := by
  intro hi
  refine h ?_
  rw [← hi, e2_pairOf, e3_pairOf]
  unfold T1h
  rw [← sgn_mul, ← sgn_mul]
  have k := g.row
  rw [r1 _ g.d1, r2 _ g.d2, r3 _ g.d3] at k
  unfold RRr at k
  linear_combination sgn (sb l.l1 σ.σ1) * k - ((A3 * cX3 c u v ^ 2 - A2 * cX2 c u v ^ 2) * (cX2 c u v * cX3 c u v) * (α1 * ρ1)) * sgn_sq (sb l.l1 σ.σ1)

end Cx

/-! ## 3. the driver in the cubic chart -/

section Run

variable {N S E M : Type} (D : Drv N S E M)

/-- **what the evaluator has to prove** for one mass box, chart `c`, cube root `L`, at one point of the parameters: `reg n u`: `u` lies in the node; `lam l`: the constants of the state -/
structure EvOk (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 L α1 α2 α3 : ℂ) (reg : N → ℂ → Prop) (lam : S → Lam) : Prop where
  cut : ∀ n u, reg n u → ∃ i, reg (D.cut n i) u
  mv : ∀ n m n', D.mv n m = some n' → ∀ u, reg n u → reg n' u
  cp1 : ∀ l l', D.cp l l' = true → 0 < ((lam l').l1 * (starRingEnd ℂ) (lam l).l1).re
  cp2 : ∀ l l', D.cp l l' = true → 0 < ((lam l').l2 * (starRingEnd ℂ) (lam l).l2).re
  cp3 : ∀ l l', D.cp l l' = true → 0 < ((lam l').l3 * (starRingEnd ℂ) (lam l).l3).re
  ev : ∀ e n o l k, D.ev e n o = some (l, k) → ∀ u κ r : ℂ, reg n u → Reg c w2 w3 L u κ r →
    near (lam l).l1 (cX3 c u (L * r) ^ 2 - cX2 c u (L * r) ^ 2) ∧ near (lam l).l2 (cX1 c u (L * r) ^ 2 - cX3 c u (L * r) ^ 2) ∧ near (lam l).l3 (cX2 c u (L * r) ^ 2 - cX1 c u (L * r) ^ 2) ∧
    ∀ i : Fin 4, k.testBit i = true → ∀ σ : Sig, RealNum x y s b2 b3 σ.φ σ.V σ.t → (σ.f = σ.φ ∨ σ.f = -σ.φ) →
      Good c x y A2 A3 w2 w3 u (L * r) α1 α2 α3 σ.σ1 σ.σ2 σ.σ3 σ.f σ.V → pairOf (lam l) σ ≠ i

variable {D}

/-- points of a node in the region of the chart, with the letters `κ, r` -/
def Pt (c : Fin 6) (w2 w3 L : ℂ) : Type := {q : ℂ × ℂ × ℂ // Reg c w2 w3 L q.1 q.2.1 q.2.2}

/-- the letters of a datum at such a point -/
def goodAt (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 L α1 α2 α3 : ℂ) (q : Pt c w2 w3 L) (σ : Sig) : Prop :=
  RealNum x y s b2 b3 σ.φ σ.V σ.t ∧ (σ.f = σ.φ ∨ σ.f = -σ.φ) ∧ Good c x y A2 A3 w2 w3 q.1.1 (L * q.1.2.2) α1 α2 α3 σ.σ1 σ.σ2 σ.σ3 σ.f σ.V

/-- the approximations are valid at such a point -/
def valAt (c : Fin 6) (w2 w3 L : ℂ) (lam : S → Lam) (l : S) (q : Pt c w2 w3 L) : Prop :=
  near (lam l).l1 (cX3 c q.1.1 (L * q.1.2.2) ^ 2 - cX2 c q.1.1 (L * q.1.2.2) ^ 2) ∧ near (lam l).l2 (cX1 c q.1.1 (L * q.1.2.2) ^ 2 - cX3 c q.1.1 (L * q.1.2.2) ^ 2) ∧
    near (lam l).l3 (cX2 c q.1.1 (L * q.1.2.2) ^ 2 - cX1 c q.1.1 (L * q.1.2.2) ^ 2)

/-- **the specification of the evaluator gives the conditions of the driver** -/
theorem EvOk.drv {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L α1 α2 α3 : ℂ} {reg : N → ℂ → Prop} {lam : S → Lam} (H : EvOk D c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 reg lam) :
    DrvOk D (fun n (q : Pt c w2 w3 L) => reg n q.1.1) (goodAt c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3) (valAt c w2 w3 L lam) (fun l _ σ => pairOf (lam l) σ) := by
  refine ⟨fun n q hq => H.cut n q.1.1 hq, fun n m n' hm q hq => H.mv n m n' hm q.1.1 hq, fun e n o l k he q hq => ?_, fun l l' q hc hv hv' σ hg => ?_⟩
  · obtain ⟨v1, v2, v3, hk⟩ := H.ev e n o l k he q.1.1 q.1.2.1 q.1.2.2 hq q.2
    refine ⟨⟨v1, v2, v3⟩, fun σ hg => ?_⟩
    cases hb : k.testBit (pairOf (lam l) σ) with
    | false => rfl
    | true => exact absurd rfl (hk _ hb σ hg.1 hg.2.1 hg.2.2)
  · obtain ⟨-, -, g'⟩ := hg
    have e1 := sb_compat g'.d1 hv.1 hv'.1 (H.cp1 l l' hc)
    have e2 := sb_compat g'.d2 hv.2.1 hv'.2.1 (H.cp2 l l' hc)
    have e3 := sb_compat g'.d3 hv.2.2 hv'.2.2 (H.cp3 l l' hc)
    show pairOf (lam l) σ = pairOf (lam l') σ
    unfold pairOf
    rw [e1, e2, e3]

/-- **a successful run of the driver gives `NoU`** on the points of the first node -/
theorem noU_of_run {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L α1 α2 α3 : ℂ} {reg : N → ℂ → Prop} {lam : S → Lam} (hx : 0 < x) (hy : 0 < y)
    (H : EvOk D c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 reg lam) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    {fuel st st' : ℕ} {n : N} (hr : run D fuel st n none = some st') : NoU c x y s b2 b3 A2 A3 w2 w3 L {u | reg n u} := by
  refine noU_of_good hx hy a1 a2 a3 ?_
  intro u hu κ r hR φ V t f hN hf σ1 σ2 σ3 g
  exact run_sound_none H.drv hr (u := ⟨(u, κ, r), hR⟩) hu (σ := ⟨σ1, σ2, σ3, f, φ, V, t⟩) ⟨hN, hf, g⟩

/-- **the same for the driver with repair** (`K40W.DriveV2`) -/
theorem noU_of_run2 {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L α1 α2 α3 : ℂ} {reg : N → ℂ → Prop} {lam : S → Lam} (hx : 0 < x) (hy : 0 < y)
    (H : EvOk D c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 reg lam) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    {fuel st st' : ℕ} {n : N} (hr : run2 D fuel st n none = some st') : NoU c x y s b2 b3 A2 A3 w2 w3 L {u | reg n u} := by
  refine noU_of_good hx hy a1 a2 a3 ?_
  intro u hu κ r hR φ V t f hN hf σ1 σ2 σ3 g
  exact run2_sound_none H.drv hr (u := ⟨(u, κ, r), hR⟩) hu (σ := ⟨σ1, σ2, σ3, f, φ, V, t⟩) ⟨hN, hf, g⟩

end Run

end K40W

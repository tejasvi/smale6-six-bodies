import K40W.JoinWV1

set_option autoImplicit false

/-!
# `K40W.LeafKV1` (k40Leaf1, 2026-12-23): the statement of a leaf in the shape chart, and its tests

As `K40W.LeafV1` / `LeafTestV1`, for the shape chart (programs kd8 / kc1, kind 0; chart = `2 j + (0 if sg else 1)`).
* `ShapeAt j`: a datum in the chart with the smallest edge at body `j + 1` (cyclic order of the letters);
* `RegK`: the region of the chart: `‖k‖ <= 1`, `‖k‖ ^ 2 <= ‖1 + k ^ 2‖`, `W ^ 2 (1 + k ^ 2) = 1`, `Re W > 0`;
* **`NoK`**: no datum at one parameter point with the shape in a set `D`; `NoK.mono`, `NoK.of_cover`; **`noW_of_noK`**: the way back to `NoW`;
* tests: `noK_of_region`, **`noK_of_T1`**, **`noK_of_Bj`, `noK_of_Bp`, `noK_of_Bq`** (one root letter eliminated: regular at the branch points `Xj = 0`, `Xp = 0`, `Xq = 0`);
* for T2: `ShapePt.tests` gives `FF = q ^ 2`, `EE = E` with `q = 1 / m5`, `E = V / m5 ^ 2`; `sqrt_letter`: the root letter of `FF` with positive real part is `q`.
-/

namespace K40W

open K40F K40COV

/-! ## 1. the three positions of the smallest edge -/

/-- masses, positions, root letters in the order `j, p, q` of the chart -/
def sj (j : Fin 3) (a1 a2 a3 : ℂ) : ℂ := ![a1, a2, a3] j
def sp (j : Fin 3) (a1 a2 a3 : ℂ) : ℂ := ![a2, a3, a1] j
def sq (j : Fin 3) (a1 a2 a3 : ℂ) : ℂ := ![a3, a1, a2] j

/-- a datum in the shape chart with the smallest edge at body `j + 1` -/
def ShapeAt (j : Fin 3) (x y A2 A3 α1 α2 α3 k W : ℂ) (sg : Bool) (q E : ℝ) : Prop :=
  ShapePt (sj j 1 x y) (sp j 1 x y) (sq j 1 x y) (sj j 1 A2 A3) (sp j 1 A2 A3) (sq j 1 A2 A3) (sj j α1 α2 α3) (sp j α1 α2 α3) (sq j α1 α2 α3) k W sg q E

/-- the region of the chart, with the root letter `W` -/
structure RegK (k W : ℂ) : Prop where
  k_le : ‖k‖ ≤ 1
  k_low : ‖k‖ ^ 2 ≤ ‖1 + k ^ 2‖
  hW : W ^ 2 * (1 + k ^ 2) = 1
  W_re : 0 < W.re

/-- **no datum at the parameters `x, y, s` with the shape in `D`**, chart `(j, sg)` -/
def NoK (j : Fin 3) (sg : Bool) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 α1 α2 α3 : ℂ) (D : Set ℂ) : Prop :=
  ∀ k ∈ D, ∀ W : ℂ, RegK k W → ∀ φ V t : ℝ, RealNum x y s b2 b3 φ V t → ShapeAt j x y A2 A3 α1 α2 α3 k W sg (1 / φ) (V / φ ^ 2) → False

section Point

variable {j : Fin 3} {sg : Bool} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 α1 α2 α3 : ℂ}

theorem NoK.mono {D E : Set ℂ} (h : NoK j sg x y s b2 b3 A2 A3 α1 α2 α3 E) (hDE : D ⊆ E) : NoK j sg x y s b2 b3 A2 A3 α1 α2 α3 D := fun k hk => h k (hDE hk)

theorem NoK.of_cover {ι : Sort*} {D : Set ℂ} (E : ι → Set ℂ) (h : ∀ i, NoK j sg x y s b2 b3 A2 A3 α1 α2 α3 (E i)) (hD : ∀ k ∈ D, ∃ i, k ∈ E i) :
    NoK j sg x y s b2 b3 A2 A3 α1 α2 α3 D := fun k hk => by
  obtain ⟨i, hi⟩ := hD k hk
  exact h i k hi

end Point

/-- **the way back**: `NoK` on the unit disc for the six charts excludes every `WDat` at this parameter point -/
theorem no_wdat_of_noK {x y s : ℝ} {b2 b3 : Bool} {w2 w3 α1 α2 α3 : ℂ} (hx : 0 < x) (hy : 0 < y) (h1 : α1 ^ 2 * ((x : ℂ) ^ 2 / w2 ^ 2 - (y : ℂ) ^ 2 / w3 ^ 2) ^ 3 = 1)
    (h2 : α2 ^ 2 * ((y : ℂ) ^ 2 / w3 ^ 2 - 1) ^ 3 = 1) (h3 : α3 ^ 2 * (1 - (x : ℂ) ^ 2 / w2 ^ 2) ^ 3 = 1)
    (h : ∀ (j : Fin 3) (sg : Bool), NoK j sg x y s b2 b3 ((x : ℂ) ^ 2 / w2 ^ 2) ((y : ℂ) ^ 2 / w3 ^ 2) α1 α2 α3 {k | ‖k‖ ≤ 1}) : ∀ r : RedN ℂ, ¬ WDat x y s b2 b3 w2 w3 r := by
  intro r H
  have e2 := H.hN; have e3 := H.hF
  rw [← e2, ← e3] at h1 h; rw [← e3] at h2; rw [← e2] at h3
  obtain ⟨φ, V, t, c1, c2, c3, G1, G2, G3, t1, t2, t3, th, hφ, hV, ht, hl, hH, R, hN⟩ := H.rel hx hy
  have RN : RealNum x y s b2 b3 φ V t := ⟨hφ, hV, ht, hl, hH⟩
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have fin {j : Fin 3} {k W : ℂ} {sg : Bool} (S : ShapeAt j x y r.N r.F α1 α2 α3 k W sg (1 / φ) (V / φ ^ 2)) : False :=
    h j sg k (show ‖k‖ ≤ 1 from S.k_le) W ⟨S.k_le, S.k_low, S.hW, S.W_re⟩ φ V t RN S
  have H1 (p : ‖c2 - c3‖ ≤ ‖c3 - c1‖) (q : ‖c2 - c3‖ ≤ ‖c1 - c2‖) : False := by
    obtain ⟨k, W, sg, S⟩ := shapePt_of_rel R hφ hN one_ne_zero hx' hy' p q h1 h2 h3
    exact fin (j := 0) S
  have H2 (p : ‖c3 - c1‖ ≤ ‖c1 - c2‖) (q : ‖c3 - c1‖ ≤ ‖c2 - c3‖) : False := by
    obtain ⟨k, W, sg, S⟩ := shapePt_of_rel R.cyc hφ (by rw [NN_cyc]; exact hN) hx' hy' one_ne_zero p q h2 h3 h1
    exact fin (j := 1) S
  have H3 (p : ‖c1 - c2‖ ≤ ‖c2 - c3‖) (q : ‖c1 - c2‖ ≤ ‖c3 - c1‖) : False := by
    obtain ⟨k, W, sg, S⟩ := shapePt_of_rel R.cyc.cyc hφ (by rw [NN_cyc, NN_cyc]; exact hN) hy' one_ne_zero hx' p q h3 h1 h2
    exact fin (j := 2) S
  rcases le_total ‖c2 - c3‖ ‖c3 - c1‖ with a | a
  · rcases le_total ‖c2 - c3‖ ‖c1 - c2‖ with b | b
    · exact H1 a b
    · exact H3 b (b.trans a)
  · rcases le_total ‖c3 - c1‖ ‖c1 - c2‖ with b | b
    · exact H2 b a
    · exact H3 (b.trans a) b

/-- **from the leaves of the shape chart to `NoW`** -/
theorem noW_of_noK {b2 b3 : Bool} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (h : ∀ w2 w3 : ℂ, Rows x y b2 b3 s w2 w3 → ∃ α1 α2 α3 : ℂ,
    α1 ^ 2 * ((x : ℂ) ^ 2 / w2 ^ 2 - (y : ℂ) ^ 2 / w3 ^ 2) ^ 3 = 1 ∧ α2 ^ 2 * ((y : ℂ) ^ 2 / w3 ^ 2 - 1) ^ 3 = 1 ∧ α3 ^ 2 * (1 - (x : ℂ) ^ 2 / w2 ^ 2) ^ 3 = 1 ∧
      ∀ (j : Fin 3) (sg : Bool), NoK j sg x y s b2 b3 ((x : ℂ) ^ 2 / w2 ^ 2) ((y : ℂ) ^ 2 / w3 ^ 2) α1 α2 α3 {k | ‖k‖ ≤ 1}) : NoW b2 b3 x y s := by
  intro w2 w3 r W
  obtain ⟨α1, α2, α3, a1, a2, a3, H⟩ := h w2 w3 W.rows
  exact no_wdat_of_noK hx hy a1 a2 a3 H r W

/-! ## 2. the tests -/

section Cx

variable {mj mp mq Aj Ap Aq αj αp αq k W ij ip iq iM ρj ρp ρq : ℂ} {sg : Bool} {q E : ℝ}

theorem exists_root {d : ℂ} (hd : d ≠ 0) : ∃ ρ : ℂ, ρ ^ 2 * d ^ 3 = 1 := by
  obtain ⟨ρ, h⟩ := IsAlgClosed.exists_pow_nat_eq ((d ^ 3)⁻¹) (n := 2) (by norm_num)
  exact ⟨ρ, by rw [h, inv_mul_cancel₀ (pow_ne_zero 3 hd)]⟩

/-- the last equation without the root letter `ρj` -/
theorem ShapePt.Bj (P : ShapePt mj mp mq Aj Ap Aq αj αp αq k W sg q E) (hj : Aj * ij = 1) (hp : Ap * ip = 1) (hq : Aq * iq = 1) (hM : mj * mp * mq * iM = 1)
    (rp : ρp ^ 2 * Xp Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 = 1) (rq : ρq ^ 2 * Xq Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 = 1) :
    ∃ u : Bool, (mj * ij ^ 2 * k ^ 3) ^ 2 = (lp mp ip ρp + lq mq iq ρq u) ^ 2 * Xj Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 := by
  obtain ⟨ρj, rj⟩ := exists_root P.Xj_ne
  obtain ⟨u1, u2, T⟩ := P.tests ij ip iq iM ρj ρp ρq hj hp hq hM rj rp rq
  refine ⟨u1, ?_⟩
  have h : (sgn u2 * (mj * ij ^ 2 * k ^ 3)) * ρj + lp mp ip ρp + lq mq iq ρq u1 = 0 := by
    have := T.T; unfold TT lj at this
    linear_combination this - (sgn u2 * mj * ij ^ 2 * k ^ 3 * ρj) * hj
  rw [← elim_sq h rj]
  linear_combination (-((mj * ij ^ 2 * k ^ 3) ^ 2)) * sgn_sq u2

/-- the last equation without the root letter `ρp` -/
theorem ShapePt.Bp (P : ShapePt mj mp mq Aj Ap Aq αj αp αq k W sg q E) (hj : Aj * ij = 1) (hp : Ap * ip = 1) (hq : Aq * iq = 1) (hM : mj * mp * mq * iM = 1)
    (rj : ρj ^ 2 * Xj Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 = 1) (rq : ρq ^ 2 * Xq Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 = 1) :
    ∃ u : Bool, (mp * ip ^ 2) ^ 2 = (mq * iq ^ 2 * ρq + sgn u * (mj * ij ^ 2 * k ^ 3 * ρj)) ^ 2 * Xp Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 := by
  obtain ⟨ρp, rp⟩ := exists_root P.Xp_ne
  obtain ⟨u1, u2, T⟩ := P.tests ij ip iq iM ρj ρp ρq hj hp hq hM rj rp rq
  refine ⟨u1 == u2, ?_⟩
  have h : (sgn u1 * (mp * ip ^ 2)) * ρp + mq * iq ^ 2 * ρq + sgn (u1 == u2) * (mj * ij ^ 2 * k ^ 3 * ρj) = 0 := by
    have := T.T; unfold TT lj lp lq at this
    rw [← sgn_mul]
    linear_combination sgn u1 * this - (sgn u1 * sgn u2 * mj * ij ^ 2 * k ^ 3 * ρj) * hj - (mq * iq ^ 2 * ρq) * sgn_sq u1
  rw [← elim_sq h rp]
  linear_combination (-((mp * ip ^ 2) ^ 2)) * sgn_sq u1

/-- the last equation without the root letter `ρq` -/
theorem ShapePt.Bq (P : ShapePt mj mp mq Aj Ap Aq αj αp αq k W sg q E) (hj : Aj * ij = 1) (hp : Ap * ip = 1) (hq : Aq * iq = 1) (hM : mj * mp * mq * iM = 1)
    (rj : ρj ^ 2 * Xj Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 = 1) (rp : ρp ^ 2 * Xp Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 = 1) :
    ∃ u : Bool, (mq * iq ^ 2) ^ 2 = (mp * ip ^ 2 * ρp + sgn u * (mj * ij ^ 2 * k ^ 3 * ρj)) ^ 2 * Xq Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 := by
  obtain ⟨ρq, rq⟩ := exists_root P.Xq_ne
  obtain ⟨u1, u2, T⟩ := P.tests ij ip iq iM ρj ρp ρq hj hp hq hM rj rp rq
  refine ⟨u2, ?_⟩
  have h : (sgn u1 * (mq * iq ^ 2)) * ρq + mp * ip ^ 2 * ρp + sgn u2 * (mj * ij ^ 2 * k ^ 3 * ρj) = 0 := by
    have := T.T; unfold TT lj lp lq at this
    linear_combination this - (sgn u2 * mj * ij ^ 2 * k ^ 3 * ρj) * hj
  rw [← elim_sq h rq]
  linear_combination (-((mq * iq ^ 2) ^ 2)) * sgn_sq u1

/-- the root letter of `FF` with positive real part is `q = 1 / m5` -/
theorem sqrt_letter {a : ℂ} {q : ℝ} (hq : 0 < q) (h : a ^ 2 = ((q ^ 2 : ℝ) : ℂ)) (ha : 0 < a.re) : a = (q : ℂ) := by
  have e : a ^ 2 = (q : ℂ) ^ 2 := by rw [h]; push_cast; rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h1 | h1
  · exact h1
  · rw [h1, Complex.neg_re, Complex.ofReal_re] at ha; linarith

end Cx

section Tests

variable {j : Fin 3} {sg : Bool} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 α1 α2 α3 i2 i3 : ℂ} {D : Set ℂ}

theorem noK_of_region (h : ∀ k ∈ D, ∀ W : ℂ, RegK k W → False) : NoK j sg x y s b2 b3 A2 A3 α1 α2 α3 D := fun k hk W hR _ _ _ _ _ => h k hk W hR

/-- the inverses of the positions in the order of the chart -/
theorem inv_pos (h2 : A2 * i2 = 1) (h3 : A3 * i3 = 1) (j : Fin 3) :
    sj j 1 A2 A3 * sj j 1 i2 i3 = 1 ∧ sp j 1 A2 A3 * sp j 1 i2 i3 = 1 ∧ sq j 1 A2 A3 * sq j 1 i2 i3 = 1 := by
  fin_cases j
  · exact ⟨one_mul 1, h2, h3⟩
  · exact ⟨h2, h3, one_mul 1⟩
  · exact ⟨h3, one_mul 1, h2⟩

theorem inv_mass (hx : 0 < x) (hy : 0 < y) (j : Fin 3) : ∃ iM : ℂ, sj j 1 (x : ℂ) (y : ℂ) * sp j 1 (x : ℂ) (y : ℂ) * sq j 1 (x : ℂ) (y : ℂ) * iM = 1 := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have h : sj j 1 (x : ℂ) (y : ℂ) * sp j 1 (x : ℂ) (y : ℂ) * sq j 1 (x : ℂ) (y : ℂ) ≠ 0 := by
    fin_cases j
    · exact mul_ne_zero (mul_ne_zero one_ne_zero hx') hy'
    · exact mul_ne_zero (mul_ne_zero hx' hy') one_ne_zero
    · exact mul_ne_zero (mul_ne_zero hy' one_ne_zero) hx'
  exact ⟨_, mul_inv_cancel₀ h⟩

/-- the letters `X` of the chart `(j, sg)` -/
def kXj (j : Fin 3) (sg : Bool) (A2 A3 α1 α2 α3 k W : ℂ) : ℂ :=
  Xj (sj j 1 A2 A3) (sp j 1 A2 A3) (sq j 1 A2 A3) (sj j α1 α2 α3) (sp j α1 α2 α3) (sq j α1 α2 α3) k (sgn sg * Complex.I) W
def kXp (j : Fin 3) (sg : Bool) (A2 A3 α1 α2 α3 k W : ℂ) : ℂ :=
  Xp (sj j 1 A2 A3) (sp j 1 A2 A3) (sq j 1 A2 A3) (sj j α1 α2 α3) (sp j α1 α2 α3) (sq j α1 α2 α3) k (sgn sg * Complex.I) W
def kXq (j : Fin 3) (sg : Bool) (A2 A3 α1 α2 α3 k W : ℂ) : ℂ :=
  Xq (sj j 1 A2 A3) (sp j 1 A2 A3) (sq j 1 A2 A3) (sj j α1 α2 α3) (sp j α1 α2 α3) (sq j α1 α2 α3) k (sgn sg * Complex.I) W

/-- the light terms without root letters: `m / A ^ 2`, at `j` times `k ^ 3` -/
def kj (j : Fin 3) (x y : ℝ) (i2 i3 k : ℂ) : ℂ := sj j 1 (x : ℂ) (y : ℂ) * sj j 1 i2 i3 ^ 2 * k ^ 3
def kp (j : Fin 3) (x y : ℝ) (i2 i3 : ℂ) : ℂ := sp j 1 (x : ℂ) (y : ℂ) * sp j 1 i2 i3 ^ 2
def kq (j : Fin 3) (x y : ℝ) (i2 i3 : ℂ) : ℂ := sq j 1 (x : ℂ) (y : ℂ) * sq j 1 i2 i3 ^ 2

/-- **test T1** in the shape chart: the last equation has no zero in the disc, for the four sign pairs -/
theorem noK_of_T1 (hx : 0 < x) (hy : 0 < y) (h2 : A2 * i2 = 1) (h3 : A3 * i3 = 1)
    (h : ∀ k ∈ D, ∀ W ρj ρp ρq : ℂ, RegK k W → ρj ^ 2 * kXj j sg A2 A3 α1 α2 α3 k W ^ 3 = 1 → ρp ^ 2 * kXp j sg A2 A3 α1 α2 α3 k W ^ 3 = 1 → ρq ^ 2 * kXq j sg A2 A3 α1 α2 α3 k W ^ 3 = 1 →
      ∀ u1 u2 : Bool, kp j x y i2 i3 * ρp + sgn u1 * (kq j x y i2 i3 * ρq) + sgn u2 * (kj j x y i2 i3 k * ρj) ≠ 0) : NoK j sg x y s b2 b3 A2 A3 α1 α2 α3 D := by
  intro k hk W hR φ V t _ P
  obtain ⟨a1, a2, a3⟩ := inv_pos h2 h3 j
  obtain ⟨iM, hM⟩ := inv_mass hx hy j
  obtain ⟨ρj, rj⟩ := exists_root P.Xj_ne
  obtain ⟨ρp, rp⟩ := exists_root P.Xp_ne
  obtain ⟨ρq, rq⟩ := exists_root P.Xq_ne
  obtain ⟨u1, u2, T⟩ := P.tests _ _ _ iM ρj ρp ρq a1 a2 a3 hM rj rp rq
  refine h k hk W ρj ρp ρq hR rj rp rq u1 u2 ?_
  have := T.T; unfold TT lj lp lq at this
  unfold kp kq kj
  linear_combination this - (sgn u2 * sj j 1 (x : ℂ) (y : ℂ) * sj j 1 i2 i3 ^ 2 * k ^ 3 * ρj) * a1

/-- **test Bj**: a branch point `Xj = 0` may lie in the disc -/
theorem noK_of_Bj (hx : 0 < x) (hy : 0 < y) (h2 : A2 * i2 = 1) (h3 : A3 * i3 = 1)
    (h : ∀ k ∈ D, ∀ W ρp ρq : ℂ, RegK k W → ρp ^ 2 * kXp j sg A2 A3 α1 α2 α3 k W ^ 3 = 1 → ρq ^ 2 * kXq j sg A2 A3 α1 α2 α3 k W ^ 3 = 1 →
      ∀ u : Bool, kj j x y i2 i3 k ^ 2 - (kp j x y i2 i3 * ρp + sgn u * (kq j x y i2 i3 * ρq)) ^ 2 * kXj j sg A2 A3 α1 α2 α3 k W ^ 3 ≠ 0) : NoK j sg x y s b2 b3 A2 A3 α1 α2 α3 D := by
  intro k hk W hR φ V t _ P
  obtain ⟨a1, a2, a3⟩ := inv_pos h2 h3 j
  obtain ⟨iM, hM⟩ := inv_mass hx hy j
  obtain ⟨ρp, rp⟩ := exists_root P.Xp_ne
  obtain ⟨ρq, rq⟩ := exists_root P.Xq_ne
  obtain ⟨u, T⟩ := P.Bj a1 a2 a3 hM rp rq
  exact h k hk W ρp ρq hR rp rq u (sub_eq_zero.mpr T)

/-- **test Bp**: a branch point `Xp = 0` may lie in the disc -/
theorem noK_of_Bp (hx : 0 < x) (hy : 0 < y) (h2 : A2 * i2 = 1) (h3 : A3 * i3 = 1)
    (h : ∀ k ∈ D, ∀ W ρj ρq : ℂ, RegK k W → ρj ^ 2 * kXj j sg A2 A3 α1 α2 α3 k W ^ 3 = 1 → ρq ^ 2 * kXq j sg A2 A3 α1 α2 α3 k W ^ 3 = 1 →
      ∀ u : Bool, kp j x y i2 i3 ^ 2 - (kq j x y i2 i3 * ρq + sgn u * (kj j x y i2 i3 k * ρj)) ^ 2 * kXp j sg A2 A3 α1 α2 α3 k W ^ 3 ≠ 0) : NoK j sg x y s b2 b3 A2 A3 α1 α2 α3 D := by
  intro k hk W hR φ V t _ P
  obtain ⟨a1, a2, a3⟩ := inv_pos h2 h3 j
  obtain ⟨iM, hM⟩ := inv_mass hx hy j
  obtain ⟨ρj, rj⟩ := exists_root P.Xj_ne
  obtain ⟨ρq, rq⟩ := exists_root P.Xq_ne
  obtain ⟨u, T⟩ := P.Bp a1 a2 a3 hM rj rq
  exact h k hk W ρj ρq hR rj rq u (sub_eq_zero.mpr T)

/-- **test Bq**: a branch point `Xq = 0` may lie in the disc -/
theorem noK_of_Bq (hx : 0 < x) (hy : 0 < y) (h2 : A2 * i2 = 1) (h3 : A3 * i3 = 1)
    (h : ∀ k ∈ D, ∀ W ρj ρp : ℂ, RegK k W → ρj ^ 2 * kXj j sg A2 A3 α1 α2 α3 k W ^ 3 = 1 → ρp ^ 2 * kXp j sg A2 A3 α1 α2 α3 k W ^ 3 = 1 →
      ∀ u : Bool, kq j x y i2 i3 ^ 2 - (kp j x y i2 i3 * ρp + sgn u * (kj j x y i2 i3 k * ρj)) ^ 2 * kXq j sg A2 A3 α1 α2 α3 k W ^ 3 ≠ 0) : NoK j sg x y s b2 b3 A2 A3 α1 α2 α3 D := by
  intro k hk W hR φ V t _ P
  obtain ⟨a1, a2, a3⟩ := inv_pos h2 h3 j
  obtain ⟨iM, hM⟩ := inv_mass hx hy j
  obtain ⟨ρj, rj⟩ := exists_root P.Xj_ne
  obtain ⟨ρp, rp⟩ := exists_root P.Xp_ne
  obtain ⟨u, T⟩ := P.Bq a1 a2 a3 hM rj rp
  exact h k hk W ρj ρp hR rj rp u (sub_eq_zero.mpr T)

end Tests

end K40W

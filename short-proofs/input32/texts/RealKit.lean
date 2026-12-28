import ClassKit
import RealEnd
import NearBox
noncomputable section

set_option autoImplicit false

/-!
# RealKit (INPUT 32): from the boxes of a real class to the leaves of its case tree

`leafH`: an outer box in `(T, v)`: the window test leaves `8192 S^2 < b v`, the rectangle says the contrary.
`leafN`: a box around `T = 0`: the window for `S^2/v` is covered by boxes in `(x, r)`, `v = x^2`, `S = r x` (`leafQ`), they give `NearFact q`, and `real_false` ends it.
The trees are written by a program.
-/

namespace P32F
open P32T P32L

/-- what `GoalR` says of one configuration -/
def GoalAt (q : TL ℝ) : Prop :=
  Uq q ∧ (q.mu = 1 → q.Mp = q.toPt.Mp → P32N.Geo q.toPt → P32N.RCls q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c →
    ∀ (k : ℝ) (al be al2 be2 : Fin 4 → ℝ), 0 < k → ¬ RealOrd q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c k al be al2 be2)

section
variable {q : TL ℝ}

/-! ## Numbers -/

theorem S_eq (hQ : InC q) : (1 + q.T^2) * q.S = 2 * q.T := by
  have h : (1 + q.T^2) * q.S - 2 * q.T = 0 := hQ.act.pos 0 (by norm_num)
  linarith

/-- `S^2 = 4 T^2/(1+T^2)^2` rises with `|T|` on `[0, 1]` -/
theorem geo_abs (hQ : InC q) {b : ℕ} {T0 v1 : ℝ} (h0 : 0 ≤ T0) (hT : T0 ≤ |q.T|) (hv : q.v ≤ v1)
    (hc : (b : ℝ) * v1 * (1 + T0^2)^2 ≤ 8192 * (4 * T0^2)) : (b : ℝ) * q.v ≤ 8192 * q.S^2 := by
  have h1 : |q.T| ≤ 1 := abs_le.mpr ⟨hQ.T0, hQ.T1⟩
  have hS := S_eq hQ
  obtain ⟨a, ha⟩ : ∃ a, a = |q.T| := ⟨_, rfl⟩
  have a2 : a^2 = q.T^2 := by rw [ha, sq_abs]
  rw [← ha] at hT h1
  have p1 : (0 : ℝ) < (1 + a^2)^2 := by positivity
  have p0 : (0 : ℝ) < (1 + T0^2)^2 := by positivity
  have hS2 : (1 + a^2)^2 * q.S^2 = 4 * a^2 := by
    rw [a2]
    linear_combination ((1 + q.T^2) * q.S + 2 * q.T) * hS
  have mono : T0 * (1 + a^2) ≤ a * (1 + T0^2) := by
    have : 0 ≤ (a - T0) * (1 - a * T0) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have mono2 : (T0 * (1 + a^2))^2 ≤ (a * (1 + T0^2))^2 := pow_le_pow_left₀ (by positivity) mono 2
  have k1 : 4 * T0^2 ≤ q.S^2 * (1 + T0^2)^2 := by
    refine le_of_mul_le_mul_right ?_ p1
    calc 4 * T0^2 * (1 + a^2)^2 = 4 * (T0 * (1 + a^2))^2 := by ring
      _ ≤ 4 * (a * (1 + T0^2))^2 := by linarith
      _ = (1 + a^2)^2 * q.S^2 * (1 + T0^2)^2 := by rw [hS2]; ring
      _ = q.S^2 * (1 + T0^2)^2 * (1 + a^2)^2 := by ring
  have k2 : (b : ℝ) * q.v ≤ (b : ℝ) * v1 := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg b)
  refine le_of_mul_le_mul_right ?_ p0
  calc (b : ℝ) * q.v * (1 + T0^2)^2 ≤ (b : ℝ) * v1 * (1 + T0^2)^2 := mul_le_mul_of_nonneg_right k2 p0.le
    _ ≤ 8192 * (4 * T0^2) := hc
    _ ≤ 8192 * (q.S^2 * (1 + T0^2)^2) := by linarith
    _ = 8192 * q.S^2 * (1 + T0^2)^2 := by ring

theorem geo_pos (hQ : InC q) {b : ℕ} {T0 v1 : ℝ} (h0 : 0 ≤ T0) (hT : T0 ≤ q.T) (hv : q.v ≤ v1)
    (hc : (b : ℝ) * v1 * (1 + T0^2)^2 ≤ 8192 * (4 * T0^2)) : (b : ℝ) * q.v ≤ 8192 * q.S^2 := geo_abs hQ h0 (hT.trans (le_abs_self _)) hv hc
theorem geo_neg (hQ : InC q) {b : ℕ} {T0 v1 : ℝ} (h0 : T0 ≤ 0) (hT : q.T ≤ T0) (hv : q.v ≤ v1)
    (hc : (b : ℝ) * v1 * (1 + T0^2)^2 ≤ 8192 * (4 * T0^2)) : (b : ℝ) * q.v ≤ 8192 * q.S^2 := by
  refine geo_abs hQ (T0 := -T0) (by linarith) ?_ hv (by rw [neg_sq]; exact hc)
  exact (by linarith : -T0 ≤ -q.T).trans (neg_le_abs q.T)

/-! ## The point `(x, r)` -/

theorem xr_point (hQ : InC q) : ∃ x r : ℝ, x * x = q.v ∧ r * x = q.S ∧ 0 < r ∧ x ≠ 0 := by
  have hv := hQ.v0
  have s0 : 0 < Real.sqrt q.v := Real.sqrt_pos.mpr hv
  have s1 : Real.sqrt q.v * Real.sqrt q.v = q.v := Real.mul_self_sqrt hv.le
  rcases lt_or_gt_of_ne hQ.S0 with h | h
  · refine ⟨-Real.sqrt q.v, -q.S / Real.sqrt q.v, by linarith, ?_, div_pos (by linarith) s0, by linarith⟩
    field_simp
  · refine ⟨Real.sqrt q.v, q.S / Real.sqrt q.v, s1, ?_, div_pos h s0, s0.ne'⟩
    field_simp

section
variable {x r : ℝ}

theorem x_nonneg (hQ : InC q) (hS : r * x = q.S) (hr : 0 < r) (hT : 0 ≤ q.T) : 0 ≤ x := by
  have h1 := S_eq hQ
  have h2 : 0 ≤ (1 + q.T^2) * q.S := by rw [h1]; linarith
  have h3 : 0 ≤ q.S := (mul_nonneg_iff_of_pos_left (by positivity)).mp h2
  rw [← hS] at h3
  exact (mul_nonneg_iff_of_pos_left hr).mp h3
theorem x_nonpos (hQ : InC q) (hS : r * x = q.S) (hr : 0 < r) (hT : q.T ≤ 0) : x ≤ 0 := by
  have h1 := S_eq hQ
  by_contra hx
  push Not at hx
  have h2 : 0 < q.S := by rw [← hS]; exact mul_pos hr hx
  have h3 : 0 < (1 + q.T^2) * q.S := mul_pos (by positivity) h2
  linarith

/-- `|x|` from below and above by `v = x^2` -/
theorem x_lo (hx : x * x = q.v) (h0 : 0 ≤ x) {X c : ℝ} (hX : 0 ≤ X) (hv : c ≤ q.v) (hc : X^2 ≤ c) : X ≤ x :=
  (pow_le_pow_iff_left₀ hX h0 two_ne_zero).mp (by nlinarith)
theorem x_hi (hx : x * x = q.v) (h0 : 0 ≤ x) {X c : ℝ} (hX : 0 ≤ X) (hv : q.v ≤ c) (hc : c ≤ X^2) : x ≤ X :=
  (pow_le_pow_iff_left₀ h0 hX two_ne_zero).mp (by nlinarith)
theorem x_lo' (hx : x * x = q.v) (h0 : x ≤ 0) {X c : ℝ} (hX : X ≤ 0) (hv : q.v ≤ c) (hc : c ≤ X^2) : X ≤ x := by
  have := x_hi (q := q) (x := -x) (X := -X) (by linarith) (by linarith) (by linarith) hv (by rw [neg_sq]; exact hc)
  linarith
theorem x_hi' (hx : x * x = q.v) (h0 : x ≤ 0) {X c : ℝ} (hX : X ≤ 0) (hv : c ≤ q.v) (hc : X^2 ≤ c) : x ≤ X := by
  have := x_lo (q := q) (x := -x) (X := -X) (by linarith) (by linarith) (by linarith) hv (by rw [neg_sq]; exact hc)
  linarith
theorem r_lo {a : ℕ} (hr : 0 < r) (ha : (a : ℝ) ≤ 8192 * r^2) {X : ℝ} (hX : 0 ≤ X) (hc : 8192 * X^2 ≤ a) : X ≤ r :=
  (pow_le_pow_iff_left₀ hX hr.le two_ne_zero).mp (by linarith)
theorem r_hi {b : ℕ} (hr : 0 < r) (hb : 8192 * r^2 ≤ (b : ℝ)) {X : ℝ} (hX : 0 ≤ X) (hc : (b : ℝ) ≤ 8192 * X^2) : r ≤ X :=
  (pow_le_pow_iff_left₀ hr.le hX two_ne_zero).mp (by linarith)
end

/-! ## The leaves -/

theorem mem_boxN {B : BoxN} {a0 a1 b0 b1 : ℤ} (h : covOkN B a0 a1 b0 b1 = true) {x y : ℝ} (h0 : ((a0 : ℤ) : ℝ) / 2^40 ≤ x) (h1 : x ≤ ((a1 : ℤ) : ℝ) / 2^40)
    (h2 : ((b0 : ℤ) : ℝ) / 2^40 ≤ y) (h3 : y ≤ ((b1 : ℤ) : ℝ) / 2^40) : (![x, y] : Fin 2 → ℝ) ∈ (GK.tG LAYN 2 29 B.tR).box :=
  mem_icc (G := B.tR) rfl h h0 h1 h2 h3

/-- one box in `(x, r)` -/
theorem leafQ {cb bl : Bl} {B : BoxN} (h : nerOk cb B = true) (hbl : B.bl = bl) (hQ : InC q) (hc : InB cb (cls q)) (hb : InB bl (oP q)) (hU : Uq q) {x r : ℝ}
    (hx : x * x = q.v) (hS : r * x = q.S) {a0 a1 b0 b1 : ℤ} (hcov : covOkN B a0 a1 b0 b1 = true) (h0 : ((a0 : ℤ) : ℝ) / 2^40 ≤ x)
    (h1 : x ≤ ((a1 : ℤ) : ℝ) / 2^40) (h2 : ((b0 : ℤ) : ℝ) / 2^40 ≤ r) (h3 : r ≤ ((b1 : ℤ) : ℝ) / 2^40) : NearFact q :=
  near_box h hQ hU hx hS (by rw [hbl]; exact hb) hc (mem_boxN hcov h0 h1 h2 h3)

/-- one outer box in `(T, v)` -/
theorem leafH {cb : Bl} {B : BoxD} {b : ℕ} (hP : posOk cb B = true) (hW : rspW cb B false 0 b 8192 = true) (hQ : InC q) (e2 : q.s2c = q.t2c) (e3 : q.s3c = q.t3c)
    (hc : InB cb (cls q)) {a0 a1 b0 b1 : ℤ} (h : covOk B a0 a1 b0 b1 = true) (h0 : ((a0 : ℤ) : ℝ) / 2^40 ≤ q.T) (h1 : q.T ≤ ((a1 : ℤ) : ℝ) / 2^40)
    (h2 : ((b0 : ℤ) : ℝ) / 2^40 ≤ q.v) (h3 : q.v ≤ ((b1 : ℤ) : ℝ) / 2^40) (hg : (b : ℝ) * q.v ≤ 8192 * q.S^2) : GoalAt q := by
  obtain ⟨hU, hw⟩ := boxW_sound hP hW hQ.act hc hQ.v0 (mem_box h h0 h1 h2 h3)
  refine ⟨hU, fun hmu hM g C k al be al2 be2 hk hR => ?_⟩
  obtain ⟨y, hy, h0'⟩ := real_first hQ e2 e3 hmu hM g C hk hR
  have h4 := (hw y hy h0').1
  push_cast at h4
  linarith

/-- one box around `T = 0` -/
theorem leafN {cb : Bl} {B : BoxD} {a b : ℕ} (hP : posOk cb B = true) (hW : rspW cb B true a b 8192 = true) (hQ : InC q) (e2 : q.s2c = q.t2c) (e3 : q.s3c = q.t3c)
    (hv : q.v ≤ 27263/524288) (hc : InB cb (cls q)) {a0 a1 b0 b1 : ℤ} (h : covOk B a0 a1 b0 b1 = true) (h0 : ((a0 : ℤ) : ℝ) / 2^40 ≤ q.T)
    (h1 : q.T ≤ ((a1 : ℤ) : ℝ) / 2^40) (h2 : ((b0 : ℤ) : ℝ) / 2^40 ≤ q.v) (h3 : q.v ≤ ((b1 : ℤ) : ℝ) / 2^40) (hb2 : b ≤ 16384)
    (hn : InB B.bl (oP q) → Uq q → ∀ x r : ℝ, x * x = q.v → r * x = q.S → 0 < r → (a : ℝ) ≤ 8192 * r^2 → 8192 * r^2 ≤ (b : ℝ) → NearFact q) : GoalAt q := by
  have hT := mem_box h h0 h1 h2 h3
  obtain ⟨hU, hw⟩ := boxW_sound hP hW hQ.act hc hQ.v0 hT
  have hbl : InB B.bl (oP q) := (pos_box hP hQ.act hc hT).2.2.2
  refine ⟨hU, fun hmu hM g C k al be al2 be2 hk hR => ?_⟩
  obtain ⟨y, hy, h0'⟩ := real_first hQ e2 e3 hmu hM g C hk hR
  obtain ⟨w1, w2⟩ := hw y hy h0'
  have w3 := w2 rfl
  push_cast at w1 w3
  obtain ⟨x, r, hx, hS, hr, x0⟩ := xr_point hQ
  have hv0 := hQ.v0
  have hSv : q.S^2 = r^2 * q.v := by rw [← hS, ← hx]; ring
  rw [hSv] at w1 w3
  have w4 : (a : ℝ) ≤ 8192 * r^2 := le_of_mul_le_mul_right (by linarith) hv0
  have w5 : 8192 * r^2 ≤ (b : ℝ) := le_of_mul_le_mul_right (by linarith) hv0
  have w6 : q.S^2 ≤ 2 * q.v := by
    have h6 : (b : ℝ) ≤ 16384 := by exact_mod_cast hb2
    rw [hSv]
    exact mul_le_mul_of_nonneg_right (by linarith) hv0.le
  exact real_false hQ e2 e3 hv w6 (hn hbl hU x r hx hS hr w4 w5) hmu hM g C hk hR
end

end P32F

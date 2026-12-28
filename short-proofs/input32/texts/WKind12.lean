import WKill
noncomputable section

set_option autoImplicit false

/-!
# WKind12.lean: the two known families lie in the tube (kinds 1 and 2)

* `colOk_sound`: over the base point `b` the collinear zero `W2 = x, W3 = y` lies in the tube.
* `kiteOk_sound`: over the base point `b` the real kite `W2 = -x, W3 = -y` lies in the tube.
Both zeros are written down (`2 i / (i - x)`, `2 / sqrt (1 + x^2)` and so on). By the uniqueness in the tube the zero of
the tile is that zero.
-/

namespace F7W

open PTM PT PTM.Kill Finset Complex

/-! ## Two root lemmas -/

/-- a root `w = ± k / d` near `c` -/
theorem root_near {k c d : ℂ} {r δ : ℝ} (hk : k ≠ 0) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hd : δ ≤ ‖d‖)
    (h : ‖k - c * d‖ ≤ r * δ ∨ ‖k + c * d‖ ≤ r * δ) : ∃ w : ℂ, w ^ 2 * (d * d) = k ^ 2 ∧ ‖w - c‖ ≤ r := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hd
    have hz : δ = 0 := le_antisymm hd hδ
    have hk' : 0 < ‖k‖ := norm_pos_iff.mpr hk
    rcases h with h | h
    · rw [mul_zero, sub_zero, hz, mul_zero] at h
      linarith
    · rw [mul_zero, add_zero, hz, mul_zero] at h
      linarith
  have hdp : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hle : r * δ ≤ r * ‖d‖ := mul_le_mul_of_nonneg_left hd hr
  rcases h with h | h
  · refine ⟨k / d, by field_simp, ?_⟩
    have e : k / d - c = (k - c * d) / d := by field_simp
    rw [e, norm_div, div_le_iff₀ hdp]
    exact h.trans hle
  · refine ⟨-k / d, by field_simp, ?_⟩
    have e : -k / d - c = -(k + c * d) / d := by field_simp; ring
    rw [e, norm_div, norm_neg, div_le_iff₀ hdp]
    exact h.trans hle

/-- the real root `w = s 2 / sqrt Y` near `c`, where `s = ± 1` is the sign of `Re c` -/
theorem sqrt_near {c : ℂ} {Y m r s : ℝ} (hY : 1 ≤ Y) (hm : 0 < m) (hs : s = 1 ∨ s = -1) (hc : m ≤ s * c.re)
    (h : ‖4 - c ^ 2 * (Y : ℂ)‖ ≤ r * m) :
    ((s * (2 / Real.sqrt Y) : ℝ) : ℂ) ^ 2 * (Y : ℂ) = 4 ∧ ‖((s * (2 / Real.sqrt Y) : ℝ) : ℂ) - c‖ ≤ r := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY
  have hq : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : (s * (2 / Real.sqrt Y)) ^ 2 * Y = 4 := by
    rw [mul_pow, hs2, div_pow, Real.sq_sqrt hY0.le]
    field_simp
    norm_num
  have h1' : ((s * (2 / Real.sqrt Y) : ℝ) : ℂ) ^ 2 * (Y : ℂ) = 4 := by exact_mod_cast h1
  refine ⟨h1', ?_⟩
  set w : ℂ := ((s * (2 / Real.sqrt Y) : ℝ) : ℂ) with hw
  have h2 : (w - c) * (w + c) * (Y : ℂ) = 4 - c ^ 2 * (Y : ℂ) := by linear_combination h1'
  have h3 : m ≤ ‖w + c‖ := by
    have h4 : s * (w + c).re ≤ ‖w + c‖ := by
      have h5 := Complex.abs_re_le_norm (w + c)
      have h6 : s * (w + c).re ≤ |(w + c).re| := by
        rcases hs with rfl | rfl
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      exact h6.trans h5
    have h7 : s * (w + c).re = 2 / Real.sqrt Y + s * c.re := by
      rw [Complex.add_re, hw, Complex.ofReal_re]
      linear_combination (2 / Real.sqrt Y) * hs2
    have h8 : 0 ≤ 2 / Real.sqrt Y := by positivity
    linarith
  have h9 : ‖w - c‖ * m ≤ r * m := by
    refine le_trans ?_ h
    rw [← h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY0.le]
    have h10 : ‖w - c‖ * m ≤ ‖w - c‖ * ‖w + c‖ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    have h11 : ‖w - c‖ * ‖w + c‖ ≤ ‖w - c‖ * ‖w + c‖ * Y := le_mul_of_one_le_right (by positivity) hY
    exact h10.trans h11
  exact le_of_mul_le_mul_right h9 hm

section two

variable {ly : Lay} {L : SL 2} {R : Finset (Fin 2 → ℕ)}

theorem nearOk_sound (D : DigitFacts ly L R) {M : CM} {g : Bool} {f : (ℕ → ℂ) → ℂ} (hM : Holds L PR M f) {r den : ℕ}
    (h : nearOk ly (M, g) r den = true) {b : ℕ → ℂ} (hb : b ∈ PR) :
    ‖f b‖ ≤ (r : ℝ) / 2 ^ L.SC * ((den : ℝ) / 2 ^ L.SC) := by
  simp only [nearOk, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] at h
  obtain ⟨-, h2, h3⟩ := h
  have h4 := hi_spec (holds_norm D hM h2) PR_sub b hb
  rw [D.hONE] at h3
  have h5 : ((hi (norm ly M).1 : ℕ) : ℝ) * 2 ^ L.SC ≤ (r : ℝ) * (den : ℝ) := by exact_mod_cast h3
  have hQ : (0 : ℝ) < 2 ^ L.SC := by positivity
  refine h4.trans ?_
  rw [div_mul_div_comm, div_le_div_iff₀ hQ (by positivity)]
  nlinarith

theorem nearOk_guard {M : CM} {g : Bool} {r den : ℕ} (h : nearOk ly (M, g) r den = true) : g = true := by
  simp only [nearOk, Bool.and_eq_true] at h
  exact h.1

theorem holds_num (D : DigitFacts ly L R) (P : Set (ℕ → ℂ)) (k : ℕ) :
    Holds L P (cst (imul (k : ℤ) (Int.ofNat ly.ONE)) 0) (fun _ => (k : ℂ)) ∧
      Holds L P (cst 0 (imul (k : ℤ) (Int.ofNat ly.ONE))) (fun _ => (k : ℂ) * I) := by
  have hQ : (2 : ℂ) ^ L.SC ≠ 0 := pow_ne_zero _ two_ne_zero
  have h1 := hone_of D
  constructor
  · refine holds_congr (holds_cst D P _ 0) (fun b _ => ?_)
    rw [imul_eq, Int.cast_mul, h1, Int.cast_zero, zero_mul, add_zero, mul_div_assoc, div_self hQ, mul_one]
    norm_num
  · refine holds_congr (holds_cst D P 0 _) (fun b _ => ?_)
    rw [imul_eq, Int.cast_mul, h1, Int.cast_zero, zero_add, mul_right_comm, mul_div_assoc, div_self hQ, mul_one]
    norm_num

/-- `|i - t| ≥ 1` for real `t` -/
theorem one_le_I_sub (t : ℝ) : (1 : ℝ) ≤ ‖I - (t : ℂ)‖ ∧ (1 : ℝ) ≤ ‖-I - (t : ℂ)‖ := by
  constructor
  · have h := Complex.abs_im_le_norm (I - (t : ℂ))
    simpa using h
  · have h := Complex.abs_im_le_norm (-I - (t : ℂ))
    simpa using h

theorem X2_real (L : SL 2) (T : WTile) {b : ℕ → ℂ} (hb : b ∈ PR) : ∃ t : ℝ, X2 L T b = t := by
  obtain ⟨u, v, -, -, rfl⟩ := hb
  exact ⟨_, X2_bp L T u v⟩

theorem X3_real (L : SL 2) (T : WTile) {b : ℕ → ℂ} (hb : b ∈ PR) : ∃ t : ℝ, X3 L T b = t := by
  obtain ⟨u, v, -, -, rfl⟩ := hb
  exact ⟨_, X3_bp L T u v⟩

theorem one_div_one (D : DigitFacts ly L R) : ((ly.ONE : ℕ) : ℝ) / 2 ^ L.SC = 1 := by
  rw [D.hONE]
  push_cast
  exact div_self (by positivity)

/-- the pins as functions -/
theorem pin_hold (D : DigitFacts ly L R) (T : WTile) (k : ℕ) :
    Holds L PR ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero) (fun b => (pnv (X2 L T b) (X3 L T b)).getD k 0) :=
  pins_hold D PR T k

/-! ## Kind 1: the collinear zero -/

theorem colOk_sound (D : DigitFacts ly L R) (T : WTile) (hcen : (mkAll ly T.cen).2 = true)
    (h : colOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true) {b : ℕ → ℂ} (hb : b ∈ PR) :
    ∃ w : Fin 7 → ℂ, InT ly L T b w ∧ (∀ i < 7, E7 (X2 L T b) (X3 L T b) w i = 0) ∧ w 0 = X2 L T b ∧ w 1 = X3 L T b := by
  simp only [colOk, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.or_eq_true, and_true] at h
  obtain ⟨h0, h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ := h
  have hc := cenL_holds D PR T.cen hcen
  have hp := pin_hold D T
  have h2I := (holds_num D PR 2).2
  have one := one_div_one D
  have r0 : ∀ j, (0 : ℝ) ≤ (T.rad.getD j 0 : ℝ) / 2 ^ L.SC := fun j => div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hk : ((2 : ℕ) : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have hk2 : (((2 : ℕ) : ℂ) * I) ^ 2 = -4 := by
    push_cast
    linear_combination 4 * I_sq
  obtain ⟨x, hx⟩ := X2_real L T hb
  obtain ⟨y, hy⟩ := X3_real L T hb
  have t0 := nearOk_sound D (holds_sub (hp 0) (hc 0)) h0 hb
  have t1 := nearOk_sound D (holds_sub (hp 1) (hc 1)) h1 hb
  rw [one, mul_one] at t0 t1
  have key : ∀ j k : ℕ, (nearOk ly (sub (cst 0 (imul 2 (Int.ofNat ly.ONE))) (mul ly ((mkAll ly T.cen).1.getD j zero)
        ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero)).1, (mul ly ((mkAll ly T.cen).1.getD j zero)
        ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero)).2) (T.rad.getD j 0) ly.ONE = true ∨
      nearOk ly (add (cst 0 (imul 2 (Int.ofNat ly.ONE))) (mul ly ((mkAll ly T.cen).1.getD j zero)
        ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero)).1, (mul ly ((mkAll ly T.cen).1.getD j zero)
        ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero)).2) (T.rad.getD j 0) ly.ONE = true) →
      1 ≤ ‖(pnv (X2 L T b) (X3 L T b)).getD k 0‖ →
      ∃ w : ℂ, w ^ 2 * ((pnv (X2 L T b) (X3 L T b)).getD k 0 * (pnv (X2 L T b) (X3 L T b)).getD k 0) = -4 ∧
        ‖w - cenL ly L T.cen j b‖ ≤ (T.rad.getD j 0 : ℝ) / 2 ^ L.SC := by
    intro j k hor hn
    have hor' : ‖((2 : ℕ) : ℂ) * I - cenL ly L T.cen j b * (pnv (X2 L T b) (X3 L T b)).getD k 0‖ ≤
        (T.rad.getD j 0 : ℝ) / 2 ^ L.SC * 1 ∨
        ‖((2 : ℕ) : ℂ) * I + cenL ly L T.cen j b * (pnv (X2 L T b) (X3 L T b)).getD k 0‖ ≤
        (T.rad.getD j 0 : ℝ) / 2 ^ L.SC * 1 := by
      rcases hor with hor | hor
      · have hm := holds_mul D PR_sub (hc j) (hp k) (nearOk_guard hor)
        have := nearOk_sound D (holds_sub h2I hm) hor hb
        rw [one] at this
        exact Or.inl this
      · have hm := holds_mul D PR_sub (hc j) (hp k) (nearOk_guard hor)
        have := nearOk_sound D (holds_add h2I hm) hor hb
        rw [one] at this
        exact Or.inr this
    obtain ⟨w, hw1, hw2⟩ := root_near hk (r0 j) zero_le_one hn hor'
    exact ⟨w, by rw [hw1, hk2], hw2⟩
  have n2 := one_le_I_sub x
  have n3 := one_le_I_sub y
  rw [← hx] at n2
  rw [← hy] at n3
  obtain ⟨w2, a2, b2⟩ := key 2 4 h2 n2.1
  obtain ⟨w3, a3, b3⟩ := key 3 5 h3 n2.2
  obtain ⟨w4, a4, b4⟩ := key 4 6 h4 n3.1
  obtain ⟨w5, a5, b5⟩ := key 5 7 h5 n3.2
  have hx23 := holds_sub (hp 0) (hp 1)
  have l6 := loOk_sound D PR_sub hx23 h6 b hb
  have h7' : ‖((2 : ℕ) : ℂ) * I - cenL ly L T.cen 6 b * (X2 L T b - X3 L T b)‖ ≤
      (T.rad.getD 6 0 : ℝ) / 2 ^ L.SC * ((T.p : ℝ) / 2 ^ L.SC) ∨
      ‖((2 : ℕ) : ℂ) * I + cenL ly L T.cen 6 b * (X2 L T b - X3 L T b)‖ ≤
      (T.rad.getD 6 0 : ℝ) / 2 ^ L.SC * ((T.p : ℝ) / 2 ^ L.SC) := by
    rcases h7 with h7 | h7
    · exact Or.inl (nearOk_sound D (holds_sub h2I (holds_mul D PR_sub (hc 6) hx23 (nearOk_guard h7))) h7 hb)
    · exact Or.inr (nearOk_sound D (holds_add h2I (holds_mul D PR_sub (hc 6) hx23 (nearOk_guard h7))) h7 hb)
  obtain ⟨w6, a6, b6⟩ := root_near hk (r0 6) (div_nonneg (Nat.cast_nonneg _) (by positivity)) l6 h7'
  rw [hk2] at a6
  refine ⟨![X2 L T b, X3 L T b, w2, w3, w4, w5, w6], ?_, ?_, rfl, rfl⟩
  · intro i
    fin_cases i
    · exact t0
    · exact t1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
  · have a2' : w2 ^ 2 * ((I - X2 L T b) * (I - X2 L T b)) = -4 := a2
    have a3' : w3 ^ 2 * ((-I - X2 L T b) * (-I - X2 L T b)) = -4 := a3
    have a4' : w4 ^ 2 * ((I - X3 L T b) * (I - X3 L T b)) = -4 := a4
    have a5' : w5 ^ 2 * ((-I - X3 L T b) * (-I - X3 L T b)) = -4 := a5
    have e0 : d0v (X2 L T b) (X3 L T b) ![X2 L T b, X3 L T b, w2, w3, w4, w5, w6] = 0 := by
      show (X2 L T b - X3 L T b - X2 L T b + X3 L T b - I * (X3 L T b * X2 L T b - X2 L T b * X3 L T b)) / 2 = 0
      ring
    have e1 : d1v (X2 L T b) (X3 L T b) ![X2 L T b, X3 L T b, w2, w3, w4, w5, w6] = 0 := by
      show (X2 L T b - X3 L T b - X2 L T b + X3 L T b + I * (X3 L T b * X2 L T b - X2 L T b * X3 L T b)) / 2 = 0
      ring
    have eB : iBv (X2 L T b) (X3 L T b) ![X2 L T b, X3 L T b, w2, w3, w4, w5, w6] = 0 := by
      show I * (X3 L T b * X2 L T b - X2 L T b * X3 L T b) = 0
      ring
    intro i hi
    interval_cases i
    · show w2 ^ 2 * ((I - X2 L T b) * (I - X2 L T b)) + 4 = 0
      linear_combination a2'
    · show w3 ^ 2 * ((-I - X2 L T b) * (-I - X2 L T b)) + 4 = 0
      linear_combination a3'
    · show w4 ^ 2 * ((I - X3 L T b) * (I - X3 L T b)) + 4 = 0
      linear_combination a4'
    · show w5 ^ 2 * ((-I - X3 L T b) * (-I - X3 L T b)) + 4 = 0
      linear_combination a5'
    · have a6' : w6 ^ 2 * ((X2 L T b - X3 L T b) * (X2 L T b - X3 L T b)) = -4 := a6
      show w6 ^ 2 * ((X2 L T b - X3 L T b) * (X2 L T b - X3 L T b)) + 4 = 0
      linear_combination a6'
    · show d1v _ _ _ * (w2 ^ 3 - w4 ^ 3) - d0v _ _ _ * (w3 ^ 3 - w5 ^ 3) = 0
      rw [e0, e1]
      ring
    · show iBv _ _ _ * (w2 ^ 3 * w5 ^ 3 - w6 ^ 3) - (d1v _ _ _ * w2 ^ 3 - d0v _ _ _ * w3 ^ 3) *
        (w2 ^ 3 + w5 ^ 3 - w6 ^ 3 - 1) = 0
      rw [e0, e1, eB]
      ring

/-! ## Kind 2: the real kite -/

theorem mul_e_pos (D : DigitFacts ly L R) (A B : CM) : 0 < (mul ly A B).1.e := by
  have h1 : 0 < ly.NK := by
    rw [D.hNK]
    exact Finset.card_pos.mpr ⟨0, D.h0⟩
  show 0 < Nat.add _ (Nat.add ly.NK ly.NK)
  have h2 : ∀ a : ℕ, 0 < a + (ly.NK + ly.NK) := fun a => by omega
  exact h2 _

theorem hi_norm_sub_pos (ly : Lay) (a b : ℤ) (M : CM) (h : 0 < M.e) :
    0 < hi (PTM.norm ly (PTM.sub (PTM.cst a b) M)).1 := by
  have e : hi (PTM.norm ly (PTM.sub (PTM.cst a b) M)).1 =
      (l1N ly (isub a M.re) + l1N ly (isub b M.im)) + (0 + M.e) := rfl
  rw [e]
  omega

theorem reLo_sound (D : DigitFacts ly L R) {M : CM} {f : (ℕ → ℂ) → ℂ} (hM : Holds L PR M f) (h : 0 < reLo ly M)
    {b : ℕ → ℂ} (hb : b ∈ PR) {s : ℝ} (hs : (0 < dig0 ly M.re ∧ s = 1) ∨ (dig0 ly M.re < 0 ∧ s = -1)) :
    (reLo ly M : ℝ) / 2 ^ L.SC ≤ s * (f b).re := by
  unfold reLo at h ⊢
  cases hL : Nat.blt M.L ly.HALF with
  | false => rw [hL] at h; exact absurd h (lt_irrefl _)
  | true =>
    rw [hL] at h
    simp only [cond_true, Nat.sub_eq, Nat.add_eq, natAbsI_eq] at h ⊢
    have h1 := re_near D PR_sub PR_real hM (by simpa [Nat.blt_eq] using hL) b hb
    have hQ : (0 : ℝ) < 2 ^ L.SC := by positivity
    rw [Nat.cast_sub (by omega : l1N ly M.re - (dig0 ly M.re).natAbs + M.e ≤ (dig0 ly M.re).natAbs), sub_div]
    have h2 : (((dig0 ly M.re).natAbs : ℕ) : ℝ) = s * (dig0 ly M.re : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      rcases hs with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
      · rw [one_mul]; exact abs_of_pos (by exact_mod_cast h3)
      · rw [neg_one_mul]; exact abs_of_neg (by exact_mod_cast h3)
    rw [h2]
    obtain ⟨h4, h5⟩ := abs_le.mp h1
    rcases hs with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · rw [one_mul, one_mul]; linarith
    · rw [neg_one_mul, neg_one_mul, neg_div]; linarith

theorem kiteOk_sound (D : DigitFacts ly L R) (T : WTile) (hcen : (mkAll ly T.cen).2 = true)
    (h : kiteOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true) {b : ℕ → ℂ} (hb : b ∈ PR) :
    ∃ w : Fin 7 → ℂ, InT ly L T b w ∧ (∀ i < 7, E7 (X2 L T b) (X3 L T b) w i = 0) ∧ w 0 = -X2 L T b ∧
      w 1 = -X3 L T b := by
  simp only [kiteOk, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h0, h1, ⟨h2, h3, s23⟩, ⟨h4, h5, s45⟩, h6, h7⟩ := h
  have hc := cenL_holds D PR T.cen hcen
  have hp := pin_hold D T
  have h2n := (holds_num D PR 2).1
  have h4n := (holds_num D PR 4).1
  have one := one_div_one D
  have r0 : ∀ j, (0 : ℝ) ≤ (T.rad.getD j 0 : ℝ) / 2 ^ L.SC := fun j => div_nonneg (Nat.cast_nonneg _) (by positivity)
  obtain ⟨x, hx⟩ := X2_real L T hb
  obtain ⟨y, hy⟩ := X3_real L T hb
  have t0 := nearOk_sound D (holds_add (hp 0) (hc 0)) h0 hb
  have t1 := nearOk_sound D (holds_add (hp 1) (hc 1)) h1 hb
  rw [one, mul_one] at t0 t1
  -- the root near one centre, for a given sign
  have key : ∀ (j k k' : ℕ) (t : ℝ), (pnv (X2 L T b) (X3 L T b)).getD k 0 * (pnv (X2 L T b) (X3 L T b)).getD k' 0 =
        ((1 + t ^ 2 : ℝ) : ℂ) →
      nearOk ly (sub (cst (imul 4 (Int.ofNat ly.ONE)) 0) (mul ly (mul ly ((mkAll ly T.cen).1.getD j zero)
          ((mkAll ly T.cen).1.getD j zero)).1 (mul ly ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero)
          ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k' zero)).1).1,
        and (mul ly ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero) ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k' zero)).2
          (and (mul ly ((mkAll ly T.cen).1.getD j zero) ((mkAll ly T.cen).1.getD j zero)).2
            (mul ly (mul ly ((mkAll ly T.cen).1.getD j zero) ((mkAll ly T.cen).1.getD j zero)).1
              (mul ly ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero)
                ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k' zero)).1).2)) (T.rad.getD j 0)
        (reLo ly ((mkAll ly T.cen).1.getD j zero)) = true →
      ∀ s : ℝ, ((0 < dig0 ly ((mkAll ly T.cen).1.getD j zero).re ∧ s = 1) ∨
          (dig0 ly ((mkAll ly T.cen).1.getD j zero).re < 0 ∧ s = -1)) →
        ((s * (2 / Real.sqrt (1 + t ^ 2)) : ℝ) : ℂ) ^ 2 * ((1 + t ^ 2 : ℝ) : ℂ) = 4 ∧
          ‖((s * (2 / Real.sqrt (1 + t ^ 2)) : ℝ) : ℂ) - cenL ly L T.cen j b‖ ≤ (T.rad.getD j 0 : ℝ) / 2 ^ L.SC := by
    intro j k k' t ht hn s hs
    have hg := nearOk_guard hn
    simp only [Bool.and_eq_true] at hg
    obtain ⟨g1, g2, g3⟩ := hg
    have hm := holds_mul D PR_sub (holds_mul D PR_sub (hc j) (hc j) g2) (holds_mul D PR_sub (hp k) (hp k') g1) g3
    have h8 := nearOk_sound D (holds_sub h4n hm) hn hb
    have hpos : 0 < reLo ly ((mkAll ly T.cen).1.getD j zero) := by
      by_contra h9
      have h9' : reLo ly ((mkAll ly T.cen).1.getD j zero) = 0 := by omega
      have h10 := hn
      simp only [nearOk, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, h9', Nat.mul_zero, Nat.le_zero_eq, Nat.mul_eq_zero] at h10
      obtain ⟨-, -, h11⟩ := h10
      have h12 := mul_e_pos D (mul ly ((mkAll ly T.cen).1.getD j zero) ((mkAll ly T.cen).1.getD j zero)).1
        (mul ly ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero) ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k' zero)).1
      rcases h11 with h11 | h11
      · exact absurd h11 (hi_norm_sub_pos ly _ _ _ h12).ne'
      · rw [D.hONE] at h11
        exact absurd h11 (pow_ne_zero _ two_ne_zero)
    have hlo := reLo_sound D (hc j) hpos hb hs
    have hm0 : (0 : ℝ) < (reLo ly ((mkAll ly T.cen).1.getD j zero) : ℝ) / 2 ^ L.SC :=
      div_pos (by exact_mod_cast hpos) (by positivity)
    refine sqrt_near (by nlinarith [sq_nonneg t]) hm0 (hs.imp (fun h => h.2) (fun h => h.2)) hlo ?_
    have e : (4 : ℂ) - cenL ly L T.cen j b ^ 2 * ((1 + t ^ 2 : ℝ) : ℂ) = ((4 : ℕ) : ℂ) - cenL ly L T.cen j b *
        cenL ly L T.cen j b * ((pnv (X2 L T b) (X3 L T b)).getD k 0 * (pnv (X2 L T b) (X3 L T b)).getD k' 0) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact h8
  -- a common sign of two centres
  have sign : ∀ i j : ℕ, ile 1 (imul (dig0 ly ((mkAll ly T.cen).1.getD i zero).re)
      (dig0 ly ((mkAll ly T.cen).1.getD j zero).re)) = true →
      ∃ s : ℝ, ((0 < dig0 ly ((mkAll ly T.cen).1.getD i zero).re ∧ s = 1) ∨
          (dig0 ly ((mkAll ly T.cen).1.getD i zero).re < 0 ∧ s = -1)) ∧
        ((0 < dig0 ly ((mkAll ly T.cen).1.getD j zero).re ∧ s = 1) ∨
          (dig0 ly ((mkAll ly T.cen).1.getD j zero).re < 0 ∧ s = -1)) := by
    intro i j h
    rw [ile_eq, imul_eq, decide_eq_true_eq] at h
    rcases lt_trichotomy (dig0 ly ((mkAll ly T.cen).1.getD i zero).re) 0 with h1 | h1 | h1
    · refine ⟨-1, Or.inr ⟨h1, rfl⟩, Or.inr ⟨?_, rfl⟩⟩
      by_contra h2
      have := mul_nonpos_of_nonpos_of_nonneg h1.le (not_lt.mp h2)
      omega
    · rw [h1, zero_mul] at h
      omega
    · refine ⟨1, Or.inl ⟨h1, rfl⟩, Or.inl ⟨?_, rfl⟩⟩
      by_contra h2
      have := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.mp h2)
      omega
  have p45 : (pnv (X2 L T b) (X3 L T b)).getD 4 0 * (pnv (X2 L T b) (X3 L T b)).getD 5 0 = ((1 + x ^ 2 : ℝ) : ℂ) := by
    show (I - X2 L T b) * (-I - X2 L T b) = _
    rw [hx]
    push_cast
    linear_combination -I_sq
  have p67 : (pnv (X2 L T b) (X3 L T b)).getD 6 0 * (pnv (X2 L T b) (X3 L T b)).getD 7 0 = ((1 + y ^ 2 : ℝ) : ℂ) := by
    show (I - X3 L T b) * (-I - X3 L T b) = _
    rw [hy]
    push_cast
    linear_combination -I_sq
  obtain ⟨s, hs2, hs3⟩ := sign 2 3 s23
  obtain ⟨s', hs4, hs5⟩ := sign 4 5 s45
  obtain ⟨a2, b2⟩ := key 2 4 5 x p45 h2 s hs2
  obtain ⟨-, b3⟩ := key 3 4 5 x p45 h3 s hs3
  obtain ⟨a4, b4⟩ := key 4 6 7 y p67 h4 s' hs4
  obtain ⟨-, b5⟩ := key 5 6 7 y p67 h5 s' hs5
  have hx23 := holds_sub (hp 0) (hp 1)
  have l6 := loOk_sound D PR_sub hx23 h6 b hb
  have h7' : ‖((2 : ℕ) : ℂ) - cenL ly L T.cen 6 b * (X2 L T b - X3 L T b)‖ ≤
      (T.rad.getD 6 0 : ℝ) / 2 ^ L.SC * ((T.p : ℝ) / 2 ^ L.SC) ∨
      ‖((2 : ℕ) : ℂ) + cenL ly L T.cen 6 b * (X2 L T b - X3 L T b)‖ ≤
      (T.rad.getD 6 0 : ℝ) / 2 ^ L.SC * ((T.p : ℝ) / 2 ^ L.SC) := by
    rcases h7 with h7 | h7
    · exact Or.inl (nearOk_sound D (holds_sub h2n (holds_mul D PR_sub (hc 6) hx23 (nearOk_guard h7))) h7 hb)
    · exact Or.inr (nearOk_sound D (holds_add h2n (holds_mul D PR_sub (hc 6) hx23 (nearOk_guard h7))) h7 hb)
  obtain ⟨w6, a6, b6⟩ := root_near (by norm_num) (r0 6) (div_nonneg (Nat.cast_nonneg _) (by positivity)) l6 h7'
  have a6' : w6 ^ 2 * ((X2 L T b - X3 L T b) * (X2 L T b - X3 L T b)) = 4 :=
    Eq.trans (show w6 ^ 2 * ((X2 L T b - X3 L T b) * (X2 L T b - X3 L T b)) = ((2 : ℕ) : ℂ) ^ 2 from a6) (by norm_num)
  set w2 : ℂ := ((s * (2 / Real.sqrt (1 + x ^ 2)) : ℝ) : ℂ)
  set w4 : ℂ := ((s' * (2 / Real.sqrt (1 + y ^ 2)) : ℝ) : ℂ)
  rw [← p45] at a2
  rw [← p67] at a4
  have a2' : w2 ^ 2 * ((I - X2 L T b) * (-I - X2 L T b)) = 4 := a2
  have a4' : w4 ^ 2 * ((I - X3 L T b) * (-I - X3 L T b)) = 4 := a4
  refine ⟨![-X2 L T b, -X3 L T b, w2, w2, w4, w4, w6], ?_, ?_, rfl, rfl⟩
  · intro i
    fin_cases i
    · show ‖-X2 L T b - cenL ly L T.cen 0 b‖ ≤ _
      have e : -X2 L T b - cenL ly L T.cen 0 b = -(X2 L T b + cenL ly L T.cen 0 b) := by ring
      rw [e, norm_neg]
      exact t0
    · show ‖-X3 L T b - cenL ly L T.cen 1 b‖ ≤ _
      have e : -X3 L T b - cenL ly L T.cen 1 b = -(X3 L T b + cenL ly L T.cen 1 b) := by ring
      rw [e, norm_neg]
      exact t1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
  · have eB : iBv (X2 L T b) (X3 L T b) ![-X2 L T b, -X3 L T b, w2, w2, w4, w4, w6] = 0 := by
      show I * (X3 L T b * -X2 L T b - X2 L T b * -X3 L T b) = 0
      ring
    have e1 : d1v (X2 L T b) (X3 L T b) ![-X2 L T b, -X3 L T b, w2, w2, w4, w4, w6] =
        d0v (X2 L T b) (X3 L T b) ![-X2 L T b, -X3 L T b, w2, w2, w4, w4, w6] := by
      have := d1_sub_d0 (X2 L T b) (X3 L T b) ![-X2 L T b, -X3 L T b, w2, w2, w4, w4, w6]
      rw [eB] at this
      exact sub_eq_zero.mp this
    intro i hi
    interval_cases i
    · show w2 ^ 2 * ((I - X2 L T b) * (I - -X2 L T b)) + 4 = 0
      linear_combination -a2'
    · show w2 ^ 2 * ((-I - X2 L T b) * (-I - -X2 L T b)) + 4 = 0
      linear_combination -a2'
    · show w4 ^ 2 * ((I - X3 L T b) * (I - -X3 L T b)) + 4 = 0
      linear_combination -a4'
    · show w4 ^ 2 * ((-I - X3 L T b) * (-I - -X3 L T b)) + 4 = 0
      linear_combination -a4'
    · show w6 ^ 2 * ((X2 L T b - X3 L T b) * (-X2 L T b - -X3 L T b)) + 4 = 0
      linear_combination -a6'
    · show d1v _ _ _ * (w2 ^ 3 - w4 ^ 3) - d0v _ _ _ * (w2 ^ 3 - w4 ^ 3) = 0
      rw [e1]
      ring
    · show iBv _ _ _ * (w2 ^ 3 * w4 ^ 3 - w6 ^ 3) - (d1v _ _ _ * w2 ^ 3 - d0v _ _ _ * w2 ^ 3) *
        (w2 ^ 3 + w4 ^ 3 - w6 ^ 3 - 1) = 0
      rw [e1, eB]
      ring

end two

end F7W

#print axioms F7W.colOk_sound
#print axioms F7W.kiteOk_sound

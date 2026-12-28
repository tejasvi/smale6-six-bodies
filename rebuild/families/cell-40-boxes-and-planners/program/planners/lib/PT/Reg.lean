import PT.Maj

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Reg (k40Tm4, 2026-12-23): packed Taylor evaluator, part 4: registers and their product, for every layout

`Rg y μ j q a b M z` (clean register): `a`, `b` are the packed real and imaginary parts of the coefficients (units `2^-q`, kept places only), `M` the bound word: class sums and rest; `z` is the value.
`j` counts how many fresh registers were added up (static sizes). `Rw y μ j q A1 A2 B1 B2 M z` (raw register, after a product): real part `A1 - A2`, imaginary part `B1 - B2`, other places may hold
digits too. `Rg.mul`: product. `Rw.rnd`: rounding back to a clean register. -/

namespace PT

open Finset

/-- the bound of a product of two totals -/
def Ly.T (y : Ly) : ℕ := ((y.D + 2) * 2 ^ y.k) ^ 2
/-- the modulus -/
def Ly.N (y : Ly) : ℕ := 2 ^ (y.W * y.L)
/-- the number of kept places -/
def Ly.np (y : Ly) : ℕ := ∑ s ∈ range y.L, if y.K s = true then 1 else 0

/-- clean register -/
structure Rg (y : Ly) (μ : ℕ → ℂ) (j q a b M : ℕ) (z : ℂ) : Prop where
  ex : ∃ (f g : ℕ → ℤ) (m : ℕ → ℕ), Sup y (cx f g) ∧ (a : ℤ) ≡ ev (2 ^ y.W) y.L f [ZMOD (2 ^ y.W) ^ y.L] ∧ (b : ℤ) ≡ ev (2 ^ y.W) y.L g [ZMOD (2 ^ y.W) ^ y.L] ∧
    M = nd (2 ^ y.W) (y.D + 2) m ∧ (∀ d < y.D + 2, m d < j * 2 ^ y.u) ∧ (∀ d ≤ y.D, cn y (cx f g) d ≤ m d) ∧ ‖z * 2 ^ q - val y μ (cx f g)‖ ≤ m (y.D + 1)
  ha : a < j * (2 * y.N)
  hb : b < j * (2 * y.N)

/-- raw register -/
structure Rw (y : Ly) (μ : ℕ → ℂ) (j q A1 A2 B1 B2 M : ℕ) (z : ℂ) : Prop where
  ex : ∃ (f g : ℕ → ℤ) (m : ℕ → ℕ), (A1 : ℤ) - A2 ≡ ev (2 ^ y.W) y.L f [ZMOD (2 ^ y.W) ^ y.L] ∧ (B1 : ℤ) - B2 ≡ ev (2 ^ y.W) y.L g [ZMOD (2 ^ y.W) ^ y.L] ∧
    M = nd (2 ^ y.W) (y.D + 2) m ∧ (∀ d < y.D + 2, m d ≤ j * y.T) ∧ (∀ d ≤ y.D, cn y (cx f g) d ≤ m d) ∧ (∀ s < y.L, y.K s = false → ‖cx f g s‖ ≤ m (y.D + 1)) ∧
    ‖z * 2 ^ q - val y μ (cx f g)‖ ≤ m (y.D + 1)
  h1 : A1 ≤ j * (8192 * y.N ^ 2) ∧ A2 ≤ j * (8192 * y.N ^ 2)
  h2 : B1 ≤ j * (8192 * y.N ^ 2) ∧ B2 ≤ j * (8192 * y.N ^ 2)

/-! ## the bound word of a product -/

theorem mc_low {D : ℕ} {m m' : ℕ → ℕ} {u v : ℕ → ℝ} (hu : ∀ i ≤ D, u i ≤ m i) (hv : ∀ i ≤ D, v i ≤ m' i) (hv0 : ∀ i, 0 ≤ v i) {d : ℕ} (hd : d ≤ D) :
    ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), (if i + j = d then u i * v j else 0) ≤ (mc (D + 1) m m' d : ℝ) := by
  unfold mc
  push_cast
  rw [sum_range_succ (n := D + 1)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) (sum_nonneg fun j _ => by split_ifs <;> positivity)
  rw [sum_range_succ (n := D + 1)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun j hj => ?_) (by split_ifs <;> positivity)
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  by_cases h : i + j = d
  · rw [if_pos h, if_pos (by omega)]
    exact mul_le_mul (hu i hi') (hv j hj') (hv0 j) (Nat.cast_nonneg _)
  · rw [if_neg h, if_neg (by omega)]

theorem mc_top {D : ℕ} {m m' : ℕ → ℕ} {y : Ly} (hy : y.D = D) {u v : ℕ → ℝ} (hu : ∀ i ≤ D, u i ≤ m i) (hv : ∀ i ≤ D, v i ≤ m' i) (hv0 : ∀ i, 0 ≤ v i) :
    dr y u v + ((∑ i ∈ range (D + 1), (m i : ℝ)) * m' (D + 1) + m (D + 1) * (∑ j ∈ range (D + 1), (m' j : ℝ)) + m (D + 1) * m' (D + 1)) ≤ (mc (D + 1) m m' (D + 1) : ℝ) := by
  unfold mc dr
  push_cast
  rw [sum_range_succ (n := D + 1), sum_range_succ (n := D + 1) (f := fun j => if min (D + 1 + j) (D + 1) = D + 1 then (m (D + 1) : ℝ) * m' j else 0)]
  have e1 : ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1 + 1), (if min (i + j) (D + 1) = D + 1 then (m i : ℝ) * m' j else 0) =
      (∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), (if min (i + j) (D + 1) = D + 1 then (m i : ℝ) * m' j else 0)) + (∑ i ∈ range (D + 1), (m i : ℝ)) * m' (D + 1) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [sum_range_succ (n := D + 1), if_pos (c := min (i + (D + 1)) (D + 1) = D + 1) (by omega)]
  have e2 : ∑ j ∈ range (D + 1), (if min (D + 1 + j) (D + 1) = D + 1 then (m (D + 1) : ℝ) * m' j else 0) = m (D + 1) * ∑ j ∈ range (D + 1), (m' j : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [if_pos (by omega)]
  rw [e1, e2, if_pos (by omega), hy]
  have e3 : ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), (if D < i + j then u i * v j else 0) ≤ ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), (if min (i + j) (D + 1) = D + 1 then (m i : ℝ) * m' j else 0) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    by_cases h : D < i + j
    · rw [if_pos h, if_pos (by omega)]
      exact mul_le_mul (hu i hi') (hv j hj') (hv0 j) (Nat.cast_nonneg _)
    · rw [if_neg h, if_neg (by omega)]
  linarith

/-- **product of two registers** (`NZ` = modulus of the bound words) -/
theorem Rg.mul {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} {j' q' a' b' M' : ℕ} {z' : ℂ} (r : Rg y μ j q a b M z) (r' : Rg y μ j' q' a' b' M' z') {WM NZ : ℕ}
    (hWM : WM = nd (2 ^ y.W) (y.D + 2) (fun _ => 2 ^ y.W - 2 ^ y.k)) (hNZ : NZ = (2 ^ y.W) ^ (y.D + 2) - (2 ^ y.W) ^ (y.D + 1)) (hk : y.k ≤ y.W) (hT : y.T + 1 < 2 ^ y.W)
    (hu : j * 2 ^ y.u ≤ 2 ^ y.W) (hu' : j' * 2 ^ y.u ≤ 2 ^ y.W) (hj : j * j' ≤ 512) (w : Nat.land M WM = 0) (w' : Nat.land M' WM = 0) :
    Rw y μ 1 (q + q') (Nat.mul a a') (Nat.mul b b') (Nat.add (Nat.mul a b') (Nat.mul b a')) 0 (Nat.mod (Nat.mul M M') NZ) (z * z') := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  obtain ⟨⟨f', g', m', t0, t1, t2, t3, t4, t5, t6⟩, ha', hb'⟩ := r'
  have w1 := win_eq (W := y.W) (n := y.D + 2) hk hWM (m := m) (fun d hd => (s4 d hd).trans_le hu) (by rw [← s3]; exact w)
  have w2 := win_eq (W := y.W) (n := y.D + 2) hk hWM (m := m') (fun d hd => (t4 d hd).trans_le hu') (by rw [← t3]; exact w')
  have tt : ∀ m : ℕ → ℕ, (∀ d < y.D + 2, m d < 2 ^ y.k) → tot (y.D + 1 + 1) m ≤ (y.D + 2) * 2 ^ y.k := fun m hm => by
    refine (sum_le_card_nsmul (range (y.D + 1 + 1)) m (2 ^ y.k) (fun d hd => (hm d (mem_range.mp hd)).le)).trans ?_
    rw [card_range, smul_eq_mul]
  have hTT : tot (y.D + 1 + 1) m * tot (y.D + 1 + 1) m' ≤ y.T := by unfold Ly.T; rw [sq]; exact Nat.mul_le_mul (tt m w1) (tt m' w2)
  have hc : (cx (fun s => conv y.L f f' s - conv y.L g g' s) (fun s => conv y.L f g' s + conv y.L g f' s)) = conv y.L (cx f g) (cx f' g') := funext fun s => (cx_conv y.L f g f' g' s).symm
  have c0 : ∀ i, 0 ≤ cn y (cx f' g') i := cn_nonneg y _
  have top := mc_top (D := y.D) (y := y) rfl (m := m) (m' := m') s5 t5 c0
  have N2 : ∀ {x x' : ℕ}, x < j * (2 * y.N) → x' < j' * (2 * y.N) → x * x' ≤ 2048 * y.N ^ 2 := fun hx hx' => by
    refine (Nat.mul_le_mul hx.le hx'.le).trans ?_
    calc j * (2 * y.N) * (j' * (2 * y.N)) = j * j' * (4 * y.N ^ 2) := by ring
      _ ≤ 512 * (4 * y.N ^ 2) := Nat.mul_le_mul_right _ hj
      _ = 2048 * y.N ^ 2 := by ring
  refine ⟨⟨fun s => conv y.L f f' s - conv y.L g g' s, fun s => conv y.L f g' s + conv y.L g f' s, mc (y.D + 1) m m', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, Nat.zero_le _⟩⟩
  · rw [ev_sub]; show ((a * a' : ℕ) : ℤ) - ((b * b' : ℕ) : ℤ) ≡ _ [ZMOD _]
    push_cast
    exact ((s1.mul t1).trans (conv_ev _ _ _ _)).sub ((s2.mul t2).trans (conv_ev _ _ _ _))
  · rw [ev_add]; show ((a * b' + b * a' : ℕ) : ℤ) - ((0 : ℕ) : ℤ) ≡ _ [ZMOD _]
    push_cast
    rw [sub_zero]
    exact ((s1.mul t2).trans (conv_ev _ _ _ _)).add ((s2.mul t1).trans (conv_ev _ _ _ _))
  · show M * M' % NZ = _
    rw [s3, t3, hNZ]
    exact mc_word (X := 2 ^ y.W) (e := y.D + 1) (by omega)
  · intro d _; rw [one_mul]; exact (mc_le _ _ _ _).trans hTT
  · intro d hd; rw [hc]; exact (cn_conv h s0 t0 d).trans (mc_low s5 t5 c0 hd)
  · intro s hs hK; rw [hc]
    refine (gar_conv h s0 t0 hs hK).trans (le_trans (le_add_of_nonneg_right ?_) top)
    positivity
  · rw [hc]
    refine le_trans ?_ top
    have v1 := val_mul h s0 t0
    have v2 := (val_le h (cx f g)).trans (sum_le_sum fun i hi => s5 i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    have v3 := (val_le h (cx f' g')).trans (sum_le_sum fun i hi => t5 i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    generalize val y μ (conv y.L (cx f g) (cx f' g')) = V at v1 ⊢
    generalize val y μ (cx f g) = P at v1 v2 s6
    generalize val y μ (cx f' g') = P' at v1 v3 t6
    have e : z * z' * 2 ^ (q + q') - V = (P * P' - V) + (P * (z' * 2 ^ q' - P') + (z * 2 ^ q - P) * P' + (z * 2 ^ q - P) * (z' * 2 ^ q' - P')) := by rw [pow_add]; ring
    rw [e]
    have p : ∀ (x y : ℂ) (A B : ℝ), ‖x‖ ≤ A → ‖y‖ ≤ B → ‖x * y‖ ≤ A * B := fun x y A B hx hy => by rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
    exact (norm_add_le _ _).trans (add_le_add v1 ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (p _ _ _ _ v2 t6) (p _ _ _ _ s6 v3))) (p _ _ _ _ s6 t6))))
  · show a * a' ≤ _; have := N2 ha ha'; omega
  · show b * b' ≤ _; have := N2 hb hb'; omega
  · show a * b' + b * a' ≤ _; have := N2 ha hb'; have := N2 hb ha'; omega

/-! ## rounding -/

/-- the kept digits after rounding -/
theorem cx_kr {y : Ly} {σ : ℕ} (f g : ℕ → ℤ) {s : ℕ} (hK : y.K s = true) : ‖cx (kr y.K σ f) (kr y.K σ g) s - cx f g s / 2 ^ σ‖ ≤ 1 := by
  have e : cx (kr y.K σ f) (kr y.K σ g) s - cx f g s / 2 ^ σ = (((rdn σ (f s) : ℝ) - (f s : ℝ) / 2 ^ σ : ℝ) : ℂ) + (((rdn σ (g s) : ℝ) - (g s : ℝ) / 2 ^ σ : ℝ) : ℂ) * Complex.I := by
    unfold cx kr
    rw [if_pos hK, if_pos hK]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have := rdn_bd σ (f s)
  have := rdn_bd σ (g s)
  linarith

theorem kr_sup (y : Ly) (σ : ℕ) (f g : ℕ → ℤ) : Sup y (cx (kr y.K σ f) (kr y.K σ g)) := fun s _ hs => by
  unfold cx kr; rw [if_neg (by rw [hs]; exact Bool.false_ne_true), if_neg (by rw [hs]; exact Bool.false_ne_true)]; simp

theorem np_cast (y : Ly) : (y.np : ℝ) = ∑ s ∈ range y.L, if y.K s = true then (1 : ℝ) else 0 := by unfold Ly.np; push_cast; rfl

/-- **rounding of a raw register** -/
theorem Rw.rnd {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q σ A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j (q + σ) A1 A2 B1 B2 M z) {C BC MK UN RD MM ρ : ℕ} (hc : Rnc y.W y.L σ y.K C BC MK UN)
    (hm : Rmc y.W (y.D + 2) σ ρ RD MM) (hρ : y.np ≤ ρ) (hC : j * (8192 * y.N ^ 2) ≤ C) (hT : j * y.T + (ρ + 1) * 2 ^ σ ≤ 2 ^ (y.W - 1)) (hu : y.W ≤ y.u + σ) :
    Rg y μ 1 q (PT.rnd BC σ MK UN A1 A2) (PT.rnd BC σ MK UN B1 B2) (rnm RD σ MM M) z := by
  obtain ⟨⟨f, g, m, s1, s2, s3, s4, s5, s6, s7⟩, ⟨-, hA⟩, ⟨-, hB⟩⟩ := r
  have hp : (0 : ℝ) < 2 ^ σ := by positivity
  have hpn : 0 < 2 ^ σ := by positivity
  have hnp : 1 ≤ ρ := le_trans (by unfold Ly.np; exact (by rw [if_pos h.h0.2.1] : 1 = (if y.K 0 = true then 1 else 0)).le.trans (single_le_sum (f := fun s => if y.K s = true then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_range.mpr h.h0.1))) hρ
  -- the digits are small
  have dg : ∀ s < y.L, ‖cx f g s‖ ≤ ((j * y.T : ℕ) : ℝ) := fun s hs => by
    by_cases hK : y.K s = true
    · have h1 := h.cD s hs hK
      exact ((le_cn (cx f g) hs hK).trans (s5 _ h1)).trans (by exact_mod_cast s4 _ (by omega))
    · exact (s6 s hs (by simpa using hK)).trans (by exact_mod_cast s4 _ (by omega))
  have big : j * y.T + 2 ^ σ < 2 ^ (y.W - 1) := by nlinarith
  have small : ∀ x : ℤ, |(x : ℝ)| ≤ ((j * y.T : ℕ) : ℝ) → |x| + 2 ^ σ < 2 ^ (y.W - 1) := fun x hx => by
    have h1 : |x| ≤ ((j * y.T : ℕ) : ℤ) := by exact_mod_cast hx
    have h2 : ((j * y.T : ℕ) : ℤ) + 2 ^ σ < 2 ^ (y.W - 1) := by exact_mod_cast big
    linarith
  obtain ⟨a1, a2⟩ := rnd_rep hc s1 (hA.trans hC) (fun s hs => small _ ((abs_re_cx f g s).trans (dg s hs)))
  obtain ⟨b1, b2⟩ := rnd_rep hc s2 (hB.trans hC) (fun s hs => small _ ((abs_im_cx f g s).trans (dg s hs)))
  have hW1 : 2 ^ (y.W - 1) ≤ 2 ^ y.W := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  obtain ⟨m1, m2⟩ := rnm_eq hm (m := m) (fun d hd => by have := s4 d hd; omega)
  have hρ' : (y.np : ℝ) ≤ ρ := by exact_mod_cast hρ
  have n2 : ‖(2 : ℂ) ^ σ‖ = 2 ^ σ := by rw [norm_pow]; norm_num
  refine ⟨⟨kr y.K σ f, kr y.K σ g, _, kr_sup y σ f g, a1, b1, by rw [s3]; exact m1, ?_, ?_, ?_⟩, by unfold Ly.N; rw [one_mul]; exact a2, by unfold Ly.N; rw [one_mul]; exact b2⟩
  · intro d hd; rw [one_mul]; exact (m2 d hd).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro d hd
    refine le_trans ?_ (ceil_div (m d) ρ σ)
    have e1 : cn y (cx (kr y.K σ f) (kr y.K σ g)) d ≤ cn y (cx f g) d / 2 ^ σ + y.np := by
      rw [np_cast]
      unfold cn
      rw [sum_div, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      by_cases hK : y.K s = true
      · by_cases hd' : y.cl s = d
        · rw [if_pos ⟨hK, hd'⟩, if_pos ⟨hK, hd'⟩, if_pos hK]
          have h1 := cx_kr (σ := σ) f g hK
          have h2 : cx (kr y.K σ f) (kr y.K σ g) s = cx f g s / 2 ^ σ + (cx (kr y.K σ f) (kr y.K σ g) s - cx f g s / 2 ^ σ) := by ring
          rw [h2]
          refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) h1)
          rw [norm_div, n2]
        · rw [if_neg (fun e => hd' e.2), if_neg (fun e => hd' e.2), if_pos hK]; norm_num
      · rw [if_neg (fun e => hK e.1), if_neg (fun e => hK e.1), if_neg hK]; norm_num
    have e2 := div_le_div_of_nonneg_right (s5 d hd) hp.le
    linarith
  · refine le_trans ?_ (ceil_div (m (y.D + 1)) ρ σ)
    have e1 : ‖val y μ (cx f g) / 2 ^ σ - val y μ (cx (kr y.K σ f) (kr y.K σ g))‖ ≤ y.np := by
      rw [np_cast]
      unfold val
      rw [sum_div, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      by_cases hK : y.K s = true
      · rw [if_pos hK, if_pos hK, show cx f g s * μ s / 2 ^ σ - cx (kr y.K σ f) (kr y.K σ g) s * μ s = -(cx (kr y.K σ f) (kr y.K σ g) s - cx f g s / 2 ^ σ) * μ s by ring, norm_mul, norm_neg]
        exact mul_le_one₀ (cx_kr f g hK) (norm_nonneg _) (h.le s)
      · rw [if_neg hK, if_neg hK]; simp
    have e2 : z * 2 ^ q - val y μ (cx (kr y.K σ f) (kr y.K σ g)) = (z * 2 ^ (q + σ) - val y μ (cx f g)) / 2 ^ σ + (val y μ (cx f g) / 2 ^ σ - val y μ (cx (kr y.K σ f) (kr y.K σ g))) := by
      rw [pow_add]; field_simp; ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (e1.trans hρ'))
    rw [norm_div, n2]
    exact div_le_div_of_nonneg_right s7 hp.le

end PT
#print axioms PT.Rg.mul
#print axioms PT.Rw.rnd

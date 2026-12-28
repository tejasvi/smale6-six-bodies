import PTMOps_v1
import PTMSemDefs_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM model semantics (`PTMSem_v1.lean`)

`Holds L P M f`: the complex model `M` holds the function `f` on the base set `P`, through a ghost coefficient pair
`cr ci` on the kept set `L.K` with `M.re = kron L.s L.Dv L.K cr`, `M.im = kron .. ci`, l1 at most `M.L`, and
`‖f b - pval b‖ ≤ M.e / 2 ^ SC` on `P`. This file proves the operations that need no digit decoding (S2, S3, S6).
-/

namespace PTM

open Finset

variable {n : ℕ}

/-- monomial value at a base point -/
noncomputable def monoV (a : Fin n → ℕ) (b : ℕ → ℂ) : ℂ := ∏ i : Fin n, b i ^ a i

/-- coefficient as a complex number -/
noncomputable def cz (x y : ℤ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

/-- polynomial value of a ghost coefficient pair on `K`, scale `2 ^ SC` -/
noncomputable def pval (SC : ℕ) (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) (b : ℕ → ℂ) : ℂ :=
  (∑ a ∈ K, cz (cr a) (ci a) * monoV a b) / 2 ^ SC

/-- the base polydisc in the first `n` coordinates -/
def PD (n : ℕ) : Set (ℕ → ℂ) := {b | ∀ i < n, ‖b i‖ ≤ 1}

/-- semantic layout: slot width, scale, radix vector, kept set -/
structure SL (n : ℕ) where
  s : ℕ
  SC : ℕ
  Dv : Fin n → ℕ
  K : Finset (Fin n → ℕ)

/-- l1 of a ghost pair on `K` -/
def l1G (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) : ℕ := ∑ a ∈ K, ((cr a).natAbs + (ci a).natAbs)

/-- the model `M` holds the function `f` on the base set `P` -/
def Holds (L : SL n) (P : Set (ℕ → ℂ)) (M : CM) (f : (ℕ → ℂ) → ℂ) : Prop :=
  ∃ cr ci : (Fin n → ℕ) → ℤ, M.re = kron L.s L.Dv L.K cr ∧ M.im = kron L.s L.Dv L.K ci ∧
    l1G L.K cr ci ≤ M.L ∧ ∀ b ∈ P, ‖f b - pval L.SC L.K cr ci b‖ ≤ (M.e : ℝ) / 2 ^ L.SC

/-! ## Bounds (S2, S6) -/

theorem monoV_norm_le (a : Fin n → ℕ) {b : ℕ → ℂ} (hb : b ∈ PD n) : ‖monoV a b‖ ≤ 1 := by
  unfold monoV
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hb i i.isLt)

theorem cz_norm_le (x y : ℤ) : ‖cz x y‖ ≤ (x.natAbs + y.natAbs : ℕ) := by
  unfold cz
  calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = (x.natAbs + y.natAbs : ℕ) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast, Nat.cast_add,
        Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

theorem pval_norm_le (SC : ℕ) (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) {b : ℕ → ℂ} (hb : b ∈ PD n) :
    ‖pval SC K cr ci b‖ ≤ (l1G K cr ci : ℝ) / 2 ^ SC := by
  unfold pval l1G
  rw [norm_div, norm_pow, Complex.norm_two]
  gcongr
  calc ‖∑ a ∈ K, cz (cr a) (ci a) * monoV a b‖ ≤ ∑ a ∈ K, ‖cz (cr a) (ci a) * monoV a b‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ K, (((cr a).natAbs + (ci a).natAbs : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      calc ‖cz (cr a) (ci a)‖ * ‖monoV a b‖ ≤ ‖cz (cr a) (ci a)‖ * 1 :=
            mul_le_mul_of_nonneg_left (monoV_norm_le a hb) (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact cz_norm_le _ _
    _ = ((∑ a ∈ K, ((cr a).natAbs + (ci a).natAbs) : ℕ) : ℝ) := (Nat.cast_sum _ _).symm

/-- S6: `sup |f| ≤ hi / 2 ^ SC` -/
theorem hi_spec {L : SL n} {P : Set (ℕ → ℂ)} {M : CM} {f : (ℕ → ℂ) → ℂ} (h : Holds L P M f) (hP : P ⊆ PD n) :
    ∀ b ∈ P, ‖f b‖ ≤ (hi M : ℝ) / 2 ^ L.SC := by
  obtain ⟨cr, ci, -, -, hl, he⟩ := h
  intro b hb
  have h1 := pval_norm_le L.SC L.K cr ci (hP hb)
  have h2 := he b hb
  have h3 : (l1G L.K cr ci : ℝ) ≤ M.L := by exact_mod_cast hl
  calc ‖f b‖ ≤ ‖pval L.SC L.K cr ci b‖ + ‖f b - pval L.SC L.K cr ci b‖ := norm_le_insert' _ _
    _ ≤ (l1G L.K cr ci : ℝ) / 2 ^ L.SC + (M.e : ℝ) / 2 ^ L.SC := add_le_add h1 h2
    _ ≤ (M.L : ℝ) / 2 ^ L.SC + (M.e : ℝ) / 2 ^ L.SC := by gcongr
    _ = (hi M : ℝ) / 2 ^ L.SC := by simp only [hi, Nat.add_eq, Nat.cast_add]; ring

/-! ## Linear operations (S3) -/

theorem kron_add (s : ℕ) (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (p q : (Fin n → ℕ) → ℤ) :
    kron s Dv S p + kron s Dv S q = kron s Dv S (fun g => p g + q g) := by
  unfold kron
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun g _ => by ring)

theorem kron_neg (s : ℕ) (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (p : (Fin n → ℕ) → ℤ) :
    -kron s Dv S p = kron s Dv S (fun g => -p g) := by
  unfold kron
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun g _ => by ring)

theorem kron_smul (s : ℕ) (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (k : ℤ) (p : (Fin n → ℕ) → ℤ) :
    k * kron s Dv S p = kron s Dv S (fun g => k * p g) := by
  unfold kron
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun g _ => by ring)

theorem pval_add (SC : ℕ) (K : Finset (Fin n → ℕ)) (cr ci dr di : (Fin n → ℕ) → ℤ) (b : ℕ → ℂ) :
    pval SC K cr ci b + pval SC K dr di b = pval SC K (fun g => cr g + dr g) (fun g => ci g + di g) b := by
  unfold pval cz
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun g _ => by push_cast; ring)

theorem pval_smul (SC : ℕ) (K : Finset (Fin n → ℕ)) (k : ℤ) (cr ci : (Fin n → ℕ) → ℤ) (b : ℕ → ℂ) :
    (k : ℂ) * pval SC K cr ci b = pval SC K (fun g => k * cr g) (fun g => k * ci g) b := by
  unfold pval cz
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun g _ => by push_cast; ring)

theorem l1G_add_le (K : Finset (Fin n → ℕ)) (cr ci dr di : (Fin n → ℕ) → ℤ) :
    l1G K (fun g => cr g + dr g) (fun g => ci g + di g) ≤ l1G K cr ci + l1G K dr di := by
  unfold l1G
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  beta_reduce
  have h1 := Int.natAbs_add_le (cr g) (dr g)
  have h2 := Int.natAbs_add_le (ci g) (di g)
  omega

theorem l1G_smul (K : Finset (Fin n → ℕ)) (k : ℤ) (cr ci : (Fin n → ℕ) → ℤ) :
    l1G K (fun g => k * cr g) (fun g => k * ci g) = k.natAbs * l1G K cr ci := by
  unfold l1G
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun g _ => by rw [Int.natAbs_mul, Int.natAbs_mul]; ring)

theorem holds_add {L : SL n} {P : Set (ℕ → ℂ)} {M N : CM} {f g : (ℕ → ℂ) → ℂ}
    (hM : Holds L P M f) (hN : Holds L P N g) : Holds L P (add M N) (fun b => f b + g b) := by
  obtain ⟨cr, ci, hr, hi', hl, he⟩ := hM
  obtain ⟨dr, di, hr2, hi2, hl2, he2⟩ := hN
  refine ⟨fun x => cr x + dr x, fun x => ci x + di x, ?_, ?_, ?_, ?_⟩
  · simp only [add, iadd_eq, hr, hr2, kron_add]
  · simp only [add, iadd_eq, hi', hi2, kron_add]
  · simp only [add, Nat.add_eq]
    exact le_trans (l1G_add_le _ _ _ _ _) (Nat.add_le_add hl hl2)
  · intro b hb
    rw [← pval_add]
    simp only [add, Nat.add_eq]
    calc ‖f b + g b - (pval L.SC L.K cr ci b + pval L.SC L.K dr di b)‖
        = ‖(f b - pval L.SC L.K cr ci b) + (g b - pval L.SC L.K dr di b)‖ := by congr 1; ring
      _ ≤ ‖f b - pval L.SC L.K cr ci b‖ + ‖g b - pval L.SC L.K dr di b‖ := norm_add_le _ _
      _ ≤ (M.e : ℝ) / 2 ^ L.SC + (N.e : ℝ) / 2 ^ L.SC := add_le_add (he b hb) (he2 b hb)
      _ = ((M.e + N.e : ℕ) : ℝ) / 2 ^ L.SC := by push_cast; ring

theorem holds_smul {L : SL n} {P : Set (ℕ → ℂ)} {M : CM} {f : (ℕ → ℂ) → ℂ} (k : ℤ)
    (hM : Holds L P M f) : Holds L P (smul k M) (fun b => (k : ℂ) * f b) := by
  obtain ⟨cr, ci, hr, hi', hl, he⟩ := hM
  refine ⟨fun x => k * cr x, fun x => k * ci x, ?_, ?_, ?_, ?_⟩
  · simp only [smul, imul_eq, hr, kron_smul]
  · simp only [smul, imul_eq, hi', kron_smul]
  · simp only [smul, Nat.mul_eq, natAbsI_eq]
    rw [l1G_smul]
    exact Nat.mul_le_mul_left _ hl
  · intro b hb
    rw [← pval_smul]
    simp only [smul, Nat.mul_eq, natAbsI_eq]
    calc ‖(k : ℂ) * f b - (k : ℂ) * pval L.SC L.K cr ci b‖ = ‖(k : ℂ)‖ * ‖f b - pval L.SC L.K cr ci b‖ := by
          rw [← mul_sub, norm_mul]
      _ ≤ (k.natAbs : ℝ) * ((M.e : ℝ) / 2 ^ L.SC) := by
          rw [Complex.norm_intCast]
          exact mul_le_mul (by rw [Nat.cast_natAbs, Int.cast_abs]) (he b hb) (norm_nonneg _) (by positivity)
      _ = ((k.natAbs * M.e : ℕ) : ℝ) / 2 ^ L.SC := by push_cast; ring

theorem holds_neg {L : SL n} {P : Set (ℕ → ℂ)} {M : CM} {f : (ℕ → ℂ) → ℂ}
    (hM : Holds L P M f) : Holds L P (neg M) (fun b => -f b) := by
  obtain ⟨cr, ci, hr, hi', hl, he⟩ := hM
  refine ⟨fun x => -cr x, fun x => -ci x, ?_, ?_, ?_, ?_⟩
  · simp only [neg, ineg_eq, hr, kron_neg]
  · simp only [neg, ineg_eq, hi', kron_neg]
  · show l1G L.K (fun x => -cr x) (fun x => -ci x) ≤ M.L
    simpa [l1G, Int.natAbs_neg] using hl
  · intro b hb
    have h1 : pval L.SC L.K (fun x => -cr x) (fun x => -ci x) b = -pval L.SC L.K cr ci b := by
      have := pval_smul L.SC L.K (-1) cr ci b
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at this
      rw [← this]
    rw [h1, show -f b - -pval L.SC L.K cr ci b = -(f b - pval L.SC L.K cr ci b) by ring, norm_neg]
    exact he b hb

theorem holds_sub {L : SL n} {P : Set (ℕ → ℂ)} {M N : CM} {f g : (ℕ → ℂ) → ℂ}
    (hM : Holds L P M f) (hN : Holds L P N g) : Holds L P (sub M N) (fun b => f b - g b) := by
  have h := holds_add hM (holds_neg hN)
  have e1 : add M (neg N) = sub M N := by
    simp only [add, neg, sub, isub_eq, iadd_eq, ineg_eq, sub_eq_add_neg]
  rw [e1] at h
  simpa [sub_eq_add_neg] using h

theorem holds_zero (L : SL n) (P : Set (ℕ → ℂ)) : Holds L P zero (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · simp [zero, kron]
  · simp [zero, kron]
  · simp [zero, l1G]
  · intro b _
    simp [zero, pval, cz]

end PTM

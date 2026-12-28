import PTMSemIface_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM model semantics: the digit-decoding operations (`PTMSemMul_v1.lean`)

`holds_mul`, `holds_norm`, `holds_mk`, `holds_cst`, `holds_bvar` and `holds_rcp`, against `DigitFacts` of
`PTMSemIface_v1`. The last section discharges the matching `Spec`s of the interface.
-/

namespace PTM

open Finset PT

variable {n : ℕ}

/-! ## Exponent algebra -/

theorem idx_add (Dv : Fin n → ℕ) (a c : Fin n → ℕ) : idx Dv (a + c) = idx Dv a + idx Dv c := by
  unfold idx
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, add_mul])

theorem idx_zero (Dv : Fin n → ℕ) : idx Dv 0 = 0 := by
  simp [idx]

theorem monoV_add (a c : Fin n → ℕ) (b : ℕ → ℂ) : monoV (a + c) b = monoV a b * monoV c b := by
  unfold monoV
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [Pi.add_apply, pow_add])

theorem monoV_zero (b : ℕ → ℂ) : monoV (0 : Fin n → ℕ) b = 1 := by
  simp [monoV]

theorem monoV_single (i : Fin n) (b : ℕ → ℂ) : monoV (Pi.single i 1) b = b i := by
  unfold monoV
  rw [Fintype.prod_eq_single i (fun j hj => by rw [Pi.single_eq_of_ne hj, pow_zero]), Pi.single_eq_same, pow_one]

theorem add_mem_Gbox {Dv : Fin n → ℕ} {K : Finset (Fin n → ℕ)} (hK : ∀ a ∈ K, ∀ i, 2 * a i < Dv i)
    {a c : Fin n → ℕ} (ha : a ∈ K) (hc : c ∈ K) : a + c ∈ Gbox Dv := by
  unfold Gbox
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Pi.add_apply]
  have h1 := hK a ha i
  have h2 := hK c hc i
  omega

theorem sub_Gbox {Dv : Fin n → ℕ} {K : Finset (Fin n → ℕ)} (hK : ∀ a ∈ K, ∀ i, 2 * a i < Dv i) :
    K ⊆ Gbox Dv := by
  intro a ha
  unfold Gbox
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have h1 := hK a ha i
  omega

/-- a product of two weighted sums over `K` as a weighted sum of convolution coefficients over `G` -/
theorem sum_mul_sum_conv {R : Type*} [CommSemiring R] (K G : Finset (Fin n → ℕ))
    (hKG : ∀ a ∈ K, ∀ c ∈ K, a + c ∈ G) (w : (Fin n → ℕ) → R) (hw : ∀ a c, w (a + c) = w a * w c)
    (u v : (Fin n → ℕ) → R) :
    (∑ a ∈ K, u a * w a) * (∑ c ∈ K, v c * w c) =
      ∑ g ∈ G, (∑ a ∈ K, ∑ c ∈ K, if a + c = g then u a * v c else 0) * w g := by
  rw [Finset.sum_mul_sum]
  symm
  calc ∑ g ∈ G, (∑ a ∈ K, ∑ c ∈ K, if a + c = g then u a * v c else 0) * w g
      = ∑ g ∈ G, ∑ a ∈ K, ∑ c ∈ K, if a + c = g then u a * v c * w g else 0 := by
        simp only [Finset.sum_mul, ite_mul, zero_mul]
    _ = ∑ a ∈ K, ∑ c ∈ K, ∑ g ∈ G, if a + c = g then u a * v c * w g else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a ∈ K, ∑ c ∈ K, u a * w a * (v c * w c) := by
        refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun c hc => ?_))
        rw [Finset.sum_ite_eq]
        simp only [hKG a ha c hc, ↓reduceIte, hw]
        ring

/-- D1: the packed product is the packed convolution -/
theorem kron_mul_conv (s : ℕ) (Dv : Fin n → ℕ) (K : Finset (Fin n → ℕ)) (hK : ∀ a ∈ K, ∀ i, 2 * a i < Dv i)
    (p q : (Fin n → ℕ) → ℤ) : kron s Dv K p * kron s Dv K q = kron s Dv (Gbox Dv) (conv K p q) := by
  unfold kron conv
  exact sum_mul_sum_conv K (Gbox Dv) (fun a ha c hc => add_mem_Gbox hK ha hc)
    (fun g => (2 : ℤ) ^ (s * idx Dv g)) (fun a c => by simp only [idx_add, mul_add, pow_add]) p q

/-! ## Complex coefficients -/

theorem cz_sum {ι : Type*} (s : Finset ι) (x y : ι → ℤ) :
    cz (∑ i ∈ s, x i) (∑ i ∈ s, y i) = ∑ i ∈ s, cz (x i) (y i) := by
  unfold cz
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]

theorem cz_mul (x y u v : ℤ) : cz x y * cz u v = cz (x * u - y * v) (x * v + y * u) := by
  unfold cz
  push_cast
  linear_combination ((y : ℂ) * v) * Complex.I_sq

theorem cz_conv (K : Finset (Fin n → ℕ)) (ar ai br bi : (Fin n → ℕ) → ℤ) (g : Fin n → ℕ) :
    (∑ a ∈ K, ∑ c ∈ K, if a + c = g then cz (ar a) (ai a) * cz (br c) (bi c) else 0) =
      cz (conv K ar br g - conv K ai bi g) (conv K ar bi g + conv K ai br g) := by
  have e1 : conv K ar br g - conv K ai bi g =
      ∑ a ∈ K, ∑ c ∈ K, if a + c = g then ar a * br c - ai a * bi c else 0 := by
    unfold conv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases h : a + c = g <;> simp [h]
  have e2 : conv K ar bi g + conv K ai br g =
      ∑ a ∈ K, ∑ c ∈ K, if a + c = g then ar a * bi c + ai a * br c else 0 := by
    unfold conv
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases h : a + c = g <;> simp [h]
  rw [e1, e2, cz_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [cz_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases h : a + c = g
  · simp only [h, ↓reduceIte]
    exact cz_mul _ _ _ _
  · simp [h, cz]

/-- the product of two polynomial values is the value of the convolution at scale `2 ^ (2 SC)` -/
theorem pval_mul (SC : ℕ) {Dv : Fin n → ℕ} {K : Finset (Fin n → ℕ)} (hK : ∀ a ∈ K, ∀ i, 2 * a i < Dv i)
    (ar ai br bi : (Fin n → ℕ) → ℤ) (b : ℕ → ℂ) :
    pval SC K ar ai b * pval SC K br bi b =
      pval (2 * SC) (Gbox Dv) (fun g => conv K ar br g - conv K ai bi g)
        (fun g => conv K ar bi g + conv K ai br g) b := by
  simp only [pval]
  rw [div_mul_div_comm, ← pow_add, ← two_mul,
    sum_mul_sum_conv K (Gbox Dv) (fun a ha c hc => add_mem_Gbox hK ha hc) (fun g => monoV g b)
      (fun a c => monoV_add a c b)]
  congr 1
  exact Finset.sum_congr rfl (fun g _ => by rw [cz_conv])

theorem pval_split (S : ℕ) {K G : Finset (Fin n → ℕ)} (h : K ⊆ G) (cr ci : (Fin n → ℕ) → ℤ) (b : ℕ → ℂ) :
    pval S G cr ci b = pval S K cr ci b + pval S (G \ K) cr ci b := by
  simp only [pval]
  rw [← add_div, ← Finset.sum_sdiff h]
  ring

theorem pval_round (SC : ℕ) (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) (b : ℕ → ℂ) :
    pval (2 * SC) K cr ci b =
      pval SC K (fun g => cr g / 2 ^ SC) (fun g => ci g / 2 ^ SC) b +
        pval (2 * SC) K (fun g => cr g % 2 ^ SC) (fun g => ci g % 2 ^ SC) b := by
  have key : ∀ g, cz (cr g) (ci g) =
      (2 : ℂ) ^ SC * cz (cr g / 2 ^ SC) (ci g / 2 ^ SC) + cz (cr g % 2 ^ SC) (ci g % 2 ^ SC) := by
    intro g
    have e1 : (cr g : ℂ) = ((2 ^ SC * (cr g / 2 ^ SC) + cr g % 2 ^ SC : ℤ) : ℂ) := by
      rw [Int.mul_ediv_add_emod]
    have e2 : (ci g : ℂ) = ((2 ^ SC * (ci g / 2 ^ SC) + ci g % 2 ^ SC : ℤ) : ℂ) := by
      rw [Int.mul_ediv_add_emod]
    unfold cz
    rw [e1, e2]
    push_cast
    ring
  have hne : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsum : ∑ g ∈ K, cz (cr g) (ci g) * monoV g b =
      2 ^ SC * ∑ g ∈ K, cz (cr g / 2 ^ SC) (ci g / 2 ^ SC) * monoV g b +
        ∑ g ∈ K, cz (cr g % 2 ^ SC) (ci g % 2 ^ SC) * monoV g b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun g _ => by rw [key g]; ring)
  simp only [pval]
  rw [hsum, add_div]
  congr 1
  rw [two_mul, pow_add, mul_div_mul_left _ _ hne]

/-! ## Nat bounds -/

theorem pow_half_le {s : ℕ} (hs : 1 ≤ s) : 2 ^ (s - 1) ≤ 2 ^ s - 1 := by
  have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
  omega

theorem cdivN_spec (z k : ℕ) : z ≤ 2 ^ k * cdivN z k := by
  have e1 : Nat.shiftLeft 1 k = 2 ^ k := by
    have h := Nat.shiftLeft_eq 1 k
    rw [one_mul] at h
    exact h
  have e2 : cdivN z k = (z + (2 ^ k - 1)) / 2 ^ k := by
    unfold cdivN
    rw [e1]
    exact Nat.shiftRight_eq_div_pow _ _
  rw [e2]
  have h1 := Nat.div_add_mod (z + (2 ^ k - 1)) (2 ^ k)
  have h2 := Nat.mod_lt (z + (2 ^ k - 1)) (Nat.two_pow_pos k)
  have h3 := Nat.two_pow_pos k
  omega

theorem cdivN_real (z k : ℕ) : (z : ℝ) / 2 ^ k ≤ (cdivN z k : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast cdivN_spec z k

theorem ceil_div_spec (x d : ℕ) (hd : 0 < d) : x ≤ d * ((x + d - 1) / d) := by
  have h1 := Nat.div_add_mod (x + d - 1) d
  have h2 := Nat.mod_lt (x + d - 1) hd
  omega

theorem natAbs_ediv_mul_le (c : ℤ) (SC : ℕ) : 2 ^ SC * (c / 2 ^ SC).natAbs ≤ c.natAbs + 2 ^ SC := by
  have hQ : (0 : ℤ) < 2 ^ SC := by positivity
  have h1 : 2 ^ SC * (c / 2 ^ SC) + c % 2 ^ SC = c := Int.mul_ediv_add_emod c (2 ^ SC)
  have h2 := Int.emod_nonneg c (ne_of_gt hQ)
  have h3 := Int.emod_lt_of_pos c hQ
  have key : (2 : ℤ) ^ SC * |c / 2 ^ SC| ≤ |c| + 2 ^ SC := by
    rcases abs_cases (c / 2 ^ SC) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]
      have := le_abs_self c
      linarith
    · rw [e, mul_neg]
      have := neg_abs_le c
      linarith
  have h4 : ((2 ^ SC * (c / 2 ^ SC).natAbs : ℕ) : ℤ) ≤ ((c.natAbs + 2 ^ SC : ℕ) : ℤ) := by
    push_cast [Int.natCast_natAbs]
    exact key
  exact_mod_cast h4

theorem l1G_div_le (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) (SC : ℕ) :
    l1G K (fun g => cr g / 2 ^ SC) (fun g => ci g / 2 ^ SC) ≤
      cdivN (∑ g ∈ K, (cr g).natAbs + ∑ g ∈ K, (ci g).natAbs) SC + (K.card + K.card) := by
  have hsum : 2 ^ SC * l1G K (fun g => cr g / 2 ^ SC) (fun g => ci g / 2 ^ SC) ≤
      (∑ g ∈ K, (cr g).natAbs + ∑ g ∈ K, (ci g).natAbs) + 2 ^ SC * (K.card + K.card) := by
    unfold l1G
    rw [Finset.mul_sum]
    calc ∑ g ∈ K, 2 ^ SC * ((cr g / 2 ^ SC).natAbs + (ci g / 2 ^ SC).natAbs)
        ≤ ∑ g ∈ K, (((cr g).natAbs + 2 ^ SC) + ((ci g).natAbs + 2 ^ SC)) := by
          refine Finset.sum_le_sum (fun g _ => ?_)
          rw [Nat.mul_add]
          exact Nat.add_le_add (natAbs_ediv_mul_le (cr g) SC) (natAbs_ediv_mul_le (ci g) SC)
      _ = (∑ g ∈ K, (cr g).natAbs + ∑ g ∈ K, (ci g).natAbs) + 2 ^ SC * (K.card + K.card) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          ring
  have hc := cdivN_spec (∑ g ∈ K, (cr g).natAbs + ∑ g ∈ K, (ci g).natAbs) SC
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ SC) _ (Nat.two_pow_pos SC)
  rw [Nat.mul_add]
  omega

/-! ## Digit sums of a convolution -/

theorem sum_abs_conv_le (K S : Finset (Fin n → ℕ)) (p q : (Fin n → ℕ) → ℤ) :
    ∑ g ∈ S, |conv K p q g| ≤ (∑ a ∈ K, |p a|) * ∑ c ∈ K, |q c| := by
  rw [Finset.sum_mul_sum]
  calc ∑ g ∈ S, |conv K p q g|
      ≤ ∑ g ∈ S, ∑ a ∈ K, ∑ c ∈ K, if a + c = g then |p a| * |q c| else 0 := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        unfold conv
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun c _ => ?_)))
        by_cases h : a + c = g <;> simp [h, abs_mul]
    _ = ∑ a ∈ K, ∑ c ∈ K, ∑ g ∈ S, if a + c = g then |p a| * |q c| else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ ≤ ∑ a ∈ K, ∑ c ∈ K, |p a| * |q c| := by
        refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun c _ => ?_))
        rw [Finset.sum_ite_eq]
        by_cases h : a + c ∈ S
        · simp only [h, ↓reduceIte, le_refl]
        · simp only [h, ↓reduceIte]
          exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem l1G_int (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) :
    ((l1G K cr ci : ℕ) : ℤ) = (∑ a ∈ K, |cr a|) + ∑ a ∈ K, |ci a| := by
  unfold l1G
  push_cast [Int.natCast_natAbs]
  rw [Finset.sum_add_distrib]

theorem conv_bounds {K S : Finset (Fin n → ℕ)} {ar ai br bi : (Fin n → ℕ) → ℤ} {LA LB : ℕ}
    (hA : l1G K ar ai ≤ LA) (hB : l1G K br bi ≤ LB) :
    ∑ g ∈ S, |conv K ar br g - conv K ai bi g| ≤ (LA : ℤ) * LB ∧
      ∑ g ∈ S, |conv K ar bi g + conv K ai br g| ≤ (LA : ℤ) * LB := by
  have hA' : (∑ a ∈ K, |ar a|) + ∑ a ∈ K, |ai a| ≤ (LA : ℤ) := by
    rw [← l1G_int]
    exact_mod_cast hA
  have hB' : (∑ a ∈ K, |br a|) + ∑ a ∈ K, |bi a| ≤ (LB : ℤ) := by
    rw [← l1G_int]
    exact_mod_cast hB
  have n1 : 0 ≤ ∑ a ∈ K, |ar a| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have n2 : 0 ≤ ∑ a ∈ K, |ai a| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have n3 : 0 ≤ ∑ a ∈ K, |br a| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have n4 : 0 ≤ ∑ a ∈ K, |bi a| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have c1 := sum_abs_conv_le K S ar br
  have c2 := sum_abs_conv_le K S ai bi
  have c3 := sum_abs_conv_le K S ar bi
  have c4 := sum_abs_conv_le K S ai br
  have hprod : ((∑ a ∈ K, |ar a|) + ∑ a ∈ K, |ai a|) * ((∑ a ∈ K, |br a|) + ∑ a ∈ K, |bi a|) ≤ (LA : ℤ) * LB :=
    mul_le_mul hA' hB' (by positivity) (by positivity)
  have m1 := mul_nonneg n1 n4
  have m2 := mul_nonneg n2 n3
  have m3 := mul_nonneg n1 n3
  have m4 := mul_nonneg n2 n4
  constructor
  · calc ∑ g ∈ S, |conv K ar br g - conv K ai bi g|
        ≤ ∑ g ∈ S, (|conv K ar br g| + |conv K ai bi g|) := Finset.sum_le_sum (fun g _ => abs_sub _ _)
      _ = ∑ g ∈ S, |conv K ar br g| + ∑ g ∈ S, |conv K ai bi g| := Finset.sum_add_distrib
      _ ≤ (LA : ℤ) * LB := by nlinarith
  · calc ∑ g ∈ S, |conv K ar bi g + conv K ai br g|
        ≤ ∑ g ∈ S, (|conv K ar bi g| + |conv K ai br g|) := Finset.sum_le_sum (fun g _ => abs_add_le _ _)
      _ = ∑ g ∈ S, |conv K ar bi g| + ∑ g ∈ S, |conv K ai br g| := Finset.sum_add_distrib
      _ ≤ (LA : ℤ) * LB := by nlinarith

/-- balanced digits and a digit sum below `2 ^ s - 1` from an l1 bound below `2 ^ (s - 1)` -/
theorem digits_of_sum {s : ℕ} (hs : 1 ≤ s) {S : Finset (Fin n → ℕ)} {c : (Fin n → ℕ) → ℤ}
    (hc : ∑ g ∈ S, |c g| < 2 ^ (s - 1)) :
    (∀ g ∈ S, -(2 : ℤ) ^ (s - 1) ≤ c g ∧ c g < 2 ^ (s - 1)) ∧ ∑ g ∈ S, (c g).natAbs < 2 ^ s - 1 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · have h1 : |c g| ≤ ∑ g ∈ S, |c g| := Finset.single_le_sum (f := fun g => |c g|) (fun _ _ => abs_nonneg _) hg
    have h2 := abs_lt.mp (lt_of_le_of_lt h1 hc)
    exact ⟨h2.1.le, h2.2⟩
  · have h1 : ((∑ g ∈ S, (c g).natAbs : ℕ) : ℤ) < 2 ^ (s - 1) := by
      push_cast [Int.natCast_natAbs]
      exact hc
    have h2 : ∑ g ∈ S, (c g).natAbs < 2 ^ (s - 1) := by exact_mod_cast h1
    have h3 := pow_half_le hs
    omega

/-! ## Products (S4) -/

theorem holds_mul {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) {A B : CM} {f g : (ℕ → ℂ) → ℂ} (hA : Holds L P A f) (hB : Holds L P B g)
    (hok : (mul ly A B).2 = true) : Holds L P (mul ly A B).1 (fun b => f b * g b) := by
  obtain ⟨ar, ai, hAr, hAi, hlA, heA⟩ := hA
  obtain ⟨br, bi, hBr, hBi, hlB, heB⟩ := hB
  have hguard : (A.L + 1) * (B.L + 1) < 2 ^ (L.s - 1) := by
    have h := hok
    simp only [mul, Nat.blt_eq, Nat.mul_eq, Nat.succ_eq_add_one, D.hHALF] at h
    exact h
  have hs1 : 1 ≤ L.s := by have := D.hSCs; omega
  obtain ⟨cR, hcR⟩ : ∃ cR : (Fin n → ℕ) → ℤ, cR = fun g => conv L.K ar br g - conv L.K ai bi g := ⟨_, rfl⟩
  obtain ⟨cI, hcI⟩ : ∃ cI : (Fin n → ℕ) → ℤ, cI = fun g => conv L.K ar bi g + conv L.K ai br g := ⟨_, rfl⟩
  have hxr : isub (imul B.re (iadd A.re A.im)) (imul A.im (iadd B.re B.im)) = kron L.s L.Dv (Gbox L.Dv) cR := by
    rw [isub_eq, imul_eq, imul_eq, iadd_eq, iadd_eq,
      show B.re * (A.re + A.im) - A.im * (B.re + B.im) = A.re * B.re - A.im * B.im by ring,
      hAr, hAi, hBr, hBi, kron_mul_conv _ _ _ D.hK, kron_mul_conv _ _ _ D.hK]
    simp only [kron, hcR, sub_mul, Finset.sum_sub_distrib]
  have hxi : iadd (imul B.re (iadd A.re A.im)) (imul A.re (isub B.im B.re)) = kron L.s L.Dv (Gbox L.Dv) cI := by
    rw [iadd_eq, imul_eq, imul_eq, iadd_eq, isub_eq,
      show B.re * (A.re + A.im) + A.re * (B.im - B.re) = A.re * B.im + A.im * B.re by ring,
      hAr, hAi, hBr, hBi, kron_mul_conv _ _ _ D.hK, kron_mul_conv _ _ _ D.hK]
    simp only [kron, hcI, add_mul, Finset.sum_add_distrib]
  obtain ⟨bR, bI⟩ := conv_bounds (S := Gbox L.Dv) hlA hlB
  have hLL : (A.L : ℤ) * B.L < 2 ^ (L.s - 1) := by
    have h1 : A.L * B.L ≤ (A.L + 1) * (B.L + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    exact_mod_cast lt_of_le_of_lt h1 hguard
  have hcRs : ∑ g ∈ Gbox L.Dv, |cR g| < 2 ^ (L.s - 1) := by
    rw [hcR]
    exact lt_of_le_of_lt bR hLL
  have hcIs : ∑ g ∈ Gbox L.Dv, |cI g| < 2 ^ (L.s - 1) := by
    rw [hcI]
    exact lt_of_le_of_lt bI hLL
  obtain ⟨dR1, dR2⟩ := digits_of_sum hs1 hcRs
  obtain ⟨dI1, dI2⟩ := digits_of_sum hs1 hcIs
  obtain ⟨pR, kR, drR⟩ := D.part_spec cR dR1 dR2
  obtain ⟨pI, kI, drI⟩ := D.part_spec cI dI1 dI2
  have hmul : mul ly A B = (⟨(part ly (kron L.s L.Dv (Gbox L.Dv) cR)).P, (part ly (kron L.s L.Dv (Gbox L.Dv) cI)).P,
      cdivN ((part ly (kron L.s L.Dv (Gbox L.Dv) cR)).ks + (part ly (kron L.s L.Dv (Gbox L.Dv) cI)).ks) L.SC +
        (L.K.card + L.K.card),
      cdivN ((part ly (kron L.s L.Dv (Gbox L.Dv) cR)).drop + (part ly (kron L.s L.Dv (Gbox L.Dv) cI)).drop +
        (A.e * (B.L + B.e) + B.e * A.L)) L.SC + (L.K.card + L.K.card)⟩, (mul ly A B).2) := by
    simp only [mul, hxr, hxi, D.hSC, D.hNK, Nat.add_eq, Nat.mul_eq]
  rw [hmul]
  refine ⟨fun g => cR g / 2 ^ L.SC, fun g => cI g / 2 ^ L.SC, pR, pI, ?_, ?_⟩
  · show l1G L.K (fun g => cR g / 2 ^ L.SC) (fun g => cI g / 2 ^ L.SC) ≤ _
    rw [kR, kI]
    exact l1G_div_le L.K cR cI L.SC
  · intro b hb
    show ‖f b * g b - pval L.SC L.K (fun g => cR g / 2 ^ L.SC) (fun g => cI g / 2 ^ L.SC) b‖ ≤
      ((cdivN ((part ly (kron L.s L.Dv (Gbox L.Dv) cR)).drop + (part ly (kron L.s L.Dv (Gbox L.Dv) cI)).drop +
        (A.e * (B.L + B.e) + B.e * A.L)) L.SC + (L.K.card + L.K.card) : ℕ) : ℝ) / 2 ^ L.SC
    rw [drR, drI]
    have hbD := hP hb
    have hQ : (0 : ℝ) < 2 ^ L.SC := by positivity
    have hpA : ‖pval L.SC L.K ar ai b‖ ≤ (A.L : ℝ) / 2 ^ L.SC :=
      (pval_norm_le L.SC L.K ar ai hbD).trans (by gcongr)
    have hpB : ‖pval L.SC L.K br bi b‖ ≤ (B.L : ℝ) / 2 ^ L.SC :=
      (pval_norm_le L.SC L.K br bi hbD).trans (by gcongr)
    have e1 := heA b hb
    have e2 := heB b hb
    -- the exact product of the two polynomials, split into kept, rounding and dropped parts
    have hprod : pval L.SC L.K ar ai b * pval L.SC L.K br bi b =
        pval L.SC L.K (fun g => cR g / 2 ^ L.SC) (fun g => cI g / 2 ^ L.SC) b +
          pval (2 * L.SC) L.K (fun g => cR g % 2 ^ L.SC) (fun g => cI g % 2 ^ L.SC) b +
            pval (2 * L.SC) (Gbox L.Dv \ L.K) cR cI b := by
      rw [pval_mul L.SC D.hK, ← hcR, ← hcI, pval_split _ (sub_Gbox D.hK), pval_round]
    have hT : ‖f b * g b - pval L.SC L.K ar ai b * pval L.SC L.K br bi b‖ ≤
        ((A.e * (B.L + B.e) + B.e * A.L : ℕ) : ℝ) / 2 ^ (2 * L.SC) := by
      have hg' : ‖g b‖ ≤ ((B.L : ℝ) + B.e) / 2 ^ L.SC := by
        calc ‖g b‖ ≤ ‖pval L.SC L.K br bi b‖ + ‖g b - pval L.SC L.K br bi b‖ := norm_le_insert' _ _
          _ ≤ (B.L : ℝ) / 2 ^ L.SC + (B.e : ℝ) / 2 ^ L.SC := add_le_add hpB e2
          _ = ((B.L : ℝ) + B.e) / 2 ^ L.SC := by ring
      calc ‖f b * g b - pval L.SC L.K ar ai b * pval L.SC L.K br bi b‖
          = ‖(f b - pval L.SC L.K ar ai b) * g b + pval L.SC L.K ar ai b * (g b - pval L.SC L.K br bi b)‖ := by
            congr 1
            ring
        _ ≤ ‖f b - pval L.SC L.K ar ai b‖ * ‖g b‖ + ‖pval L.SC L.K ar ai b‖ * ‖g b - pval L.SC L.K br bi b‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ (A.e : ℝ) / 2 ^ L.SC * (((B.L : ℝ) + B.e) / 2 ^ L.SC) + (A.L : ℝ) / 2 ^ L.SC * ((B.e : ℝ) / 2 ^ L.SC) := by
            gcongr
        _ = ((A.e * (B.L + B.e) + B.e * A.L : ℕ) : ℝ) / 2 ^ (2 * L.SC) := by
            rw [two_mul, pow_add]
            push_cast
            field_simp
    have hrnd : ‖pval (2 * L.SC) L.K (fun g => cR g % 2 ^ L.SC) (fun g => cI g % 2 ^ L.SC) b‖ ≤
        ((L.K.card + L.K.card : ℕ) : ℝ) / 2 ^ L.SC := by
      refine (pval_norm_le _ _ _ _ hbD).trans ?_
      have hl : l1G L.K (fun g => cR g % 2 ^ L.SC) (fun g => cI g % 2 ^ L.SC) ≤ (L.K.card + L.K.card) * 2 ^ L.SC := by
        unfold l1G
        have hm : ∀ c : ℤ, (c % 2 ^ L.SC).natAbs ≤ 2 ^ L.SC := by
          intro c
          have hQi : (0 : ℤ) < 2 ^ L.SC := by positivity
          have h1 := Int.emod_nonneg c (ne_of_gt hQi)
          have h2 := Int.emod_lt_of_pos c hQi
          have h3 : (((c % 2 ^ L.SC).natAbs : ℕ) : ℤ) ≤ ((2 ^ L.SC : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs, abs_of_nonneg h1]
            push_cast
            exact h2.le
          exact_mod_cast h3
        calc ∑ g ∈ L.K, ((cR g % 2 ^ L.SC).natAbs + (cI g % 2 ^ L.SC).natAbs)
            ≤ ∑ _g ∈ L.K, (2 ^ L.SC + 2 ^ L.SC) := Finset.sum_le_sum (fun g _ => Nat.add_le_add (hm _) (hm _))
          _ = (L.K.card + L.K.card) * 2 ^ L.SC := by rw [Finset.sum_const, smul_eq_mul]; ring
      have hl' : (l1G L.K (fun g => cR g % 2 ^ L.SC) (fun g => cI g % 2 ^ L.SC) : ℝ) ≤
          ((L.K.card + L.K.card : ℕ) : ℝ) * 2 ^ L.SC := by exact_mod_cast hl
      rw [div_le_div_iff₀ (by positivity) hQ, two_mul, pow_add]
      nlinarith
    have hdrop : ‖pval (2 * L.SC) (Gbox L.Dv \ L.K) cR cI b‖ ≤
        ((∑ g ∈ Gbox L.Dv \ L.K, (cR g).natAbs + ∑ g ∈ Gbox L.Dv \ L.K, (cI g).natAbs : ℕ) : ℝ) /
          2 ^ (2 * L.SC) := by
      refine (pval_norm_le _ _ _ _ hbD).trans (le_of_eq ?_)
      unfold l1G
      rw [Finset.sum_add_distrib]
    have hceil := cdivN_real (∑ g ∈ Gbox L.Dv \ L.K, (cR g).natAbs + ∑ g ∈ Gbox L.Dv \ L.K, (cI g).natAbs +
      (A.e * (B.L + B.e) + B.e * A.L)) L.SC
    have hsplit : f b * g b - pval L.SC L.K (fun g => cR g / 2 ^ L.SC) (fun g => cI g / 2 ^ L.SC) b =
        (f b * g b - pval L.SC L.K ar ai b * pval L.SC L.K br bi b) +
          pval (2 * L.SC) L.K (fun g => cR g % 2 ^ L.SC) (fun g => cI g % 2 ^ L.SC) b +
            pval (2 * L.SC) (Gbox L.Dv \ L.K) cR cI b := by
      rw [hprod]
      ring
    rw [hsplit]
    have hQ2 : (2 : ℝ) ^ (2 * L.SC) = 2 ^ L.SC * 2 ^ L.SC := by rw [two_mul, pow_add]
    calc ‖(f b * g b - pval L.SC L.K ar ai b * pval L.SC L.K br bi b) +
          pval (2 * L.SC) L.K (fun g => cR g % 2 ^ L.SC) (fun g => cI g % 2 ^ L.SC) b +
            pval (2 * L.SC) (Gbox L.Dv \ L.K) cR cI b‖
        ≤ ‖f b * g b - pval L.SC L.K ar ai b * pval L.SC L.K br bi b‖ +
          ‖pval (2 * L.SC) L.K (fun g => cR g % 2 ^ L.SC) (fun g => cI g % 2 ^ L.SC) b‖ +
            ‖pval (2 * L.SC) (Gbox L.Dv \ L.K) cR cI b‖ := norm_add₃_le
      _ ≤ ((A.e * (B.L + B.e) + B.e * A.L : ℕ) : ℝ) / 2 ^ (2 * L.SC) +
          ((L.K.card + L.K.card : ℕ) : ℝ) / 2 ^ L.SC +
            ((∑ g ∈ Gbox L.Dv \ L.K, (cR g).natAbs + ∑ g ∈ Gbox L.Dv \ L.K, (cI g).natAbs : ℕ) : ℝ) /
              2 ^ (2 * L.SC) := by gcongr
      _ = ((∑ g ∈ Gbox L.Dv \ L.K, (cR g).natAbs + ∑ g ∈ Gbox L.Dv \ L.K, (cI g).natAbs +
            (A.e * (B.L + B.e) + B.e * A.L) : ℕ) : ℝ) / 2 ^ L.SC / 2 ^ L.SC +
            ((L.K.card + L.K.card : ℕ) : ℝ) / 2 ^ L.SC := by
          rw [hQ2]
          push_cast
          field_simp
          ring
      _ ≤ ((cdivN (∑ g ∈ Gbox L.Dv \ L.K, (cR g).natAbs + ∑ g ∈ Gbox L.Dv \ L.K, (cI g).natAbs +
            (A.e * (B.L + B.e) + B.e * A.L)) L.SC : ℕ) : ℝ) / 2 ^ L.SC +
            ((L.K.card + L.K.card : ℕ) : ℝ) / 2 ^ L.SC := by gcongr
      _ = _ := by push_cast; ring

/-! ## Norm, data models, constants, base variables (S5) -/

theorem kron_ext_zero {s : ℕ} {Dv : Fin n → ℕ} {K R : Finset (Fin n → ℕ)} (hKR : K ⊆ R)
    (c : (Fin n → ℕ) → ℤ) : kron s Dv R (fun g => if g ∈ K then c g else 0) = kron s Dv K c := by
  unfold kron
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hKR]

theorem l1N_ghost {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : ℤ}
    {c : (Fin n → ℕ) → ℤ} (hP : P = kron L.s L.Dv L.K c) (hc : ∑ g ∈ L.K, (c g).natAbs < 2 ^ (L.s - 1)) :
    l1N ly P = ∑ g ∈ L.K, (c g).natAbs := by
  have hs1 : 1 ≤ L.s := by have := D.hSCs; omega
  have hsumR : ∑ g ∈ R, (if g ∈ L.K then c g else 0).natAbs = ∑ g ∈ L.K, (c g).natAbs := by
    simp only [apply_ite Int.natAbs, Int.natAbs_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr D.hKR]
  have hdig : ∀ g ∈ R, -(2 : ℤ) ^ (L.s - 1) ≤ (if g ∈ L.K then c g else 0) ∧
      (if g ∈ L.K then c g else 0) < 2 ^ (L.s - 1) := by
    intro g _
    by_cases hgK : g ∈ L.K
    · simp only [hgK, ↓reduceIte]
      have h1 : (c g).natAbs ≤ ∑ g ∈ L.K, (c g).natAbs :=
        Finset.single_le_sum (f := fun g => (c g).natAbs) (fun _ _ => Nat.zero_le _) hgK
      have h2 : ((c g).natAbs : ℤ) < 2 ^ (L.s - 1) := by exact_mod_cast lt_of_le_of_lt h1 hc
      rw [Int.natCast_natAbs] at h2
      exact ⟨by linarith [neg_abs_le (c g)], by linarith [le_abs_self (c g)]⟩
    · simp only [hgK, ↓reduceIte]
      exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  have hsum : ∑ g ∈ R, (if g ∈ L.K then c g else 0).natAbs < 2 ^ L.s - 1 := by
    rw [hsumR]
    have := pow_half_le hs1
    omega
  rw [hP, ← kron_ext_zero D.hKR, D.l1N_spec _ hdig hsum, hsumR]

theorem holds_norm {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    {M : CM} {f : (ℕ → ℂ) → ℂ} (hM : Holds L P M f) (hok : (norm ly M).2 = true) :
    Holds L P (norm ly M).1 f := by
  obtain ⟨cr, ci, hr, hi', hl, he⟩ := hM
  have hlt : M.L < 2 ^ (L.s - 1) := by
    have h := hok
    simp only [norm, Nat.blt_eq, D.hHALF] at h
    exact h
  have hsplit : l1G L.K cr ci = ∑ g ∈ L.K, (cr g).natAbs + ∑ g ∈ L.K, (ci g).natAbs := by
    unfold l1G
    rw [Finset.sum_add_distrib]
  have h1 := l1N_ghost D hr (by omega)
  have h2 := l1N_ghost D hi' (by omega)
  refine ⟨cr, ci, hr, hi', ?_, he⟩
  show l1G L.K cr ci ≤ l1N ly M.re + l1N ly M.im
  rw [h1, h2]
  omega

theorem holds_mk {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) (P : Set (ℕ → ℂ))
    {re im : ℤ} (hok : (mk ly re im).2 = true) :
    ∃ cr ci : (Fin n → ℕ) → ℤ, Holds L P (mk ly re im).1 (fun b => pval L.SC L.K cr ci b) := by
  have h := hok
  simp only [mk, Bool.and_eq_true] at h
  obtain ⟨cr, hr, hlr⟩ := D.mkOk1_spec re h.1
  obtain ⟨ci, hi', hli⟩ := D.mkOk1_spec im h.2
  refine ⟨cr, ci, cr, ci, hr, hi', ?_, ?_⟩
  · show l1G L.K cr ci ≤ l1N ly re + l1N ly im
    rw [hlr, hli]
    unfold l1G
    exact le_of_eq Finset.sum_add_distrib
  · intro b _
    simp [mk]

/-- a ghost pair with one nonzero exponent `g0` -/
theorem single_ghost {L : SL n} {g0 : Fin n → ℕ} (h0 : g0 ∈ L.K) (x y : ℤ) :
    kron L.s L.Dv L.K (fun g => if g = g0 then x else 0) = x * 2 ^ (L.s * idx L.Dv g0) ∧
    kron L.s L.Dv L.K (fun g => if g = g0 then y else 0) = y * 2 ^ (L.s * idx L.Dv g0) ∧
    l1G L.K (fun g => if g = g0 then x else 0) (fun g => if g = g0 then y else 0) = x.natAbs + y.natAbs ∧
    ∀ b, pval L.SC L.K (fun g => if g = g0 then x else 0) (fun g => if g = g0 then y else 0) b =
      cz x y * monoV g0 b / 2 ^ L.SC := by
  refine ⟨?_, ?_, ?_, fun b => ?_⟩
  · simp only [kron, ite_mul, zero_mul, Finset.sum_ite_eq', h0, ↓reduceIte]
  · simp only [kron, ite_mul, zero_mul, Finset.sum_ite_eq', h0, ↓reduceIte]
  · simp only [l1G, apply_ite Int.natAbs, Int.natAbs_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', h0,
      ↓reduceIte]
  · have e : ∀ g, cz (if g = g0 then x else 0) (if g = g0 then y else 0) * monoV g b =
        if g = g0 then cz x y * monoV g0 b else 0 := by
      intro g
      by_cases h : g = g0
      · simp only [h, ↓reduceIte]
      · simp [h, cz]
    simp only [pval, e, Finset.sum_ite_eq', h0, ↓reduceIte]

theorem holds_cst {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) (P : Set (ℕ → ℂ))
    (a c : ℤ) : Holds L P (PTM.cst a c) (fun _ => ((a : ℂ) + (c : ℂ) * Complex.I) / 2 ^ L.SC) := by
  obtain ⟨k1, k2, k3, k4⟩ := single_ghost (L := L) D.h0 a c
  refine ⟨fun g => if g = 0 then a else 0, fun g => if g = 0 then c else 0, ?_, ?_, ?_, ?_⟩
  · show a = _
    rw [k1, idx_zero, mul_zero, pow_zero, mul_one]
  · show c = _
    rw [k2, idx_zero, mul_zero, pow_zero, mul_one]
  · show _ ≤ Nat.add (natAbsI a) (natAbsI c)
    rw [k3, natAbsI_eq, natAbsI_eq, Nat.add_eq]
  · intro b _
    rw [k4, monoV_zero]
    simp [cz, PTM.cst]

theorem holds_bvar {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) (P : Set (ℕ → ℂ))
    (i : Fin n) : Holds L P (bvar ly i) (fun b => b i) := by
  obtain ⟨k1, k2, k3, k4⟩ := single_ghost (L := L) (D.hE i) (2 ^ L.SC) 0
  refine ⟨fun g => if g = Pi.single i 1 then 2 ^ L.SC else 0, fun g => if g = Pi.single i 1 then 0 else 0,
    ?_, ?_, ?_, ?_⟩
  · show Int.ofNat (Nat.shiftLeft ly.ONE (ly.VSH.getD i 0)) = _
    have e : Nat.shiftLeft (2 ^ L.SC) (L.s * idx L.Dv (Pi.single i 1)) =
        2 ^ L.SC * 2 ^ (L.s * idx L.Dv (Pi.single i 1)) := Nat.shiftLeft_eq _ _
    rw [k1, D.hVSH i, D.hONE, Int.ofNat_eq_natCast, e]
    norm_cast
  · show (0 : ℤ) = _
    rw [k2, zero_mul]
  · show _ ≤ ly.ONE
    rw [k3, D.hONE, Int.natAbs_zero, add_zero, Int.natAbs_pow]
    norm_num
  · intro b _
    rw [k4, monoV_single]
    have e : cz (2 ^ L.SC) 0 * b i / 2 ^ L.SC = b i := by
      rw [div_eq_iff (pow_ne_zero _ two_ne_zero)]
      unfold cz
      push_cast
      ring
    rw [e, sub_self, norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-! ## Reciprocals (S5) -/

/-- the contraction of `rcp`: `sigma = hi (norm (1 - a r))` -/
def rcpSig (ly : Lay) (a r : CM) : ℕ := hi (norm ly (sub (PTM.cst (Int.ofNat ly.ONE) 0) (mul ly a r).1)).1

theorem rcp_e (ly : Lay) (a r : CM) :
    (rcp ly a r).1.e = (r.L * rcpSig ly a r + (ly.ONE - rcpSig ly a r) - 1) / (ly.ONE - rcpSig ly a r) := rfl

theorem rcp_ok (ly : Lay) (a r : CM) : (rcp ly a r).2 = true ↔ ((mul ly a r).2 = true ∧
    (norm ly (sub (PTM.cst (Int.ofNat ly.ONE) 0) (mul ly a r).1)).2 = true ∧ rcpSig ly a r < ly.ONE ∧ r.e = 0) := by
  unfold rcp rcpSig
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]

/-- the analytic step: `‖1 - F p‖ ≤ sg / Q < 1` gives `‖F⁻¹ - p‖ ≤ ‖p‖ σ / (1 - σ)` -/
theorem rcp_err_bound {F p : ℂ} {Lr sg Q E : ℝ} (hQ : 0 < Q) (hsg : sg < Q) (hsg0 : 0 ≤ sg)
    (hp : ‖p‖ ≤ Lr / Q) (hs : ‖1 - F * p‖ ≤ sg / Q) (hE : Lr * sg / (Q - sg) ≤ E) :
    ‖F⁻¹ - p‖ ≤ E / Q := by
  have hσ : sg / Q < 1 := (div_lt_one hQ).mpr hsg
  have hFp : F * p ≠ 0 := by
    intro h0
    rw [h0, sub_zero, norm_one] at hs
    linarith
  have hF : F ≠ 0 := left_ne_zero_of_mul hFp
  have hp0 : p ≠ 0 := right_ne_zero_of_mul hFp
  have key : F⁻¹ - p = p * (1 - F * p) / (F * p) := by
    field_simp
  have hden : 1 - sg / Q ≤ ‖F * p‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (1 - F * p)
    rw [norm_one, sub_sub_cancel] at h
    linarith
  have hpos : 0 < 1 - sg / Q := by linarith
  have hLr : 0 ≤ Lr / Q := (norm_nonneg _).trans hp
  have hQs : Q - sg ≠ 0 := by linarith
  have hQ0 : Q ≠ 0 := ne_of_gt hQ
  rw [key, norm_div, norm_mul]
  calc ‖p‖ * ‖1 - F * p‖ / ‖F * p‖ ≤ Lr / Q * (sg / Q) / (1 - sg / Q) :=
        div_le_div₀ (mul_nonneg hLr (div_nonneg hsg0 hQ.le)) (mul_le_mul hp hs (norm_nonneg _) hLr) hpos hden
    _ = Lr * sg / (Q - sg) / Q := by
        field_simp
    _ ≤ E / Q := by gcongr

theorem rcp_one {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) :
    (((Int.ofNat ly.ONE : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ L.SC = 1 := by
  have h : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ L.SC := by
    rw [Int.ofNat_eq_natCast, D.hONE]
    norm_num
  rw [h, Int.cast_zero, zero_mul, add_zero]
  exact div_self (pow_ne_zero _ two_ne_zero)

theorem rcp_nonzero {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) {A S : CM} {f ρ : (ℕ → ℂ) → ℂ} (hA : Holds L P A f) (hS : Holds L P S ρ)
    (hok : (rcp ly A S).2 = true) : ∀ b ∈ P, f b ≠ 0 := by
  obtain ⟨hm, hn, hsig, -⟩ := (rcp_ok ly A S).mp hok
  have hpm := holds_mul D hP hA hS hm
  have hnorm := holds_norm D (holds_sub (holds_cst D P (Int.ofNat ly.ONE) 0) hpm) hn
  have hsigma := hi_spec hnorm hP
  intro b hb hf
  have h3 := hsigma b hb
  rw [rcp_one D] at h3
  have h4 : ‖(1 : ℂ) - f b * ρ b‖ ≤ (rcpSig ly A S : ℝ) / 2 ^ L.SC := h3
  rw [hf, zero_mul, sub_zero, norm_one] at h4
  have hsigR : (rcpSig ly A S : ℝ) < 2 ^ L.SC := by
    have hONE : (ly.ONE : ℝ) = 2 ^ L.SC := by rw [D.hONE]; push_cast; ring
    rw [← hONE]
    exact_mod_cast hsig
  have h5 : (rcpSig ly A S : ℝ) / 2 ^ L.SC < 1 := (div_lt_one (by positivity)).mpr hsigR
  linarith

theorem holds_rcp {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) {A S : CM} {f ρ : (ℕ → ℂ) → ℂ} (hA : Holds L P A f) (hS : Holds L P S ρ)
    (hok : (rcp ly A S).2 = true) : Holds L P (rcp ly A S).1 (fun b => (f b)⁻¹) := by
  obtain ⟨hm, hn, hsig, he0⟩ := (rcp_ok ly A S).mp hok
  have hpm := holds_mul D hP hA hS hm
  have hnorm := holds_norm D (holds_sub (holds_cst D P (Int.ofNat ly.ONE) 0) hpm) hn
  have hsigma := hi_spec hnorm hP
  obtain ⟨sr, si, hSr, hSi, hlS, heS⟩ := hS
  refine ⟨sr, si, hSr, hSi, hlS, fun b hb => ?_⟩
  have hQ : (0 : ℝ) < 2 ^ L.SC := by positivity
  have hONE : (ly.ONE : ℝ) = 2 ^ L.SC := by rw [D.hONE]; push_cast; ring
  have hρ : ρ b = pval L.SC L.K sr si b := by
    have h0 := heS b hb
    rw [he0, Nat.cast_zero, zero_div] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hc1 := rcp_one D
  have h1 : ‖1 - f b * pval L.SC L.K sr si b‖ ≤ (rcpSig ly A S : ℝ) / 2 ^ L.SC := by
    have h3 := hsigma b hb
    rw [hc1] at h3
    rw [← hρ]
    exact h3
  have hsigR : (rcpSig ly A S : ℝ) < 2 ^ L.SC := by
    rw [← hONE]
    exact_mod_cast hsig
  have hp : ‖pval L.SC L.K sr si b‖ ≤ (S.L : ℝ) / 2 ^ L.SC :=
    (pval_norm_le L.SC L.K sr si (hP hb)).trans (by gcongr)
  have hE : (S.L : ℝ) * rcpSig ly A S / (2 ^ L.SC - rcpSig ly A S) ≤ ((rcp ly A S).1.e : ℝ) := by
    rw [rcp_e]
    have hden : 0 < ly.ONE - rcpSig ly A S := Nat.sub_pos_of_lt hsig
    have hc := ceil_div_spec (S.L * rcpSig ly A S) (ly.ONE - rcpSig ly A S) hden
    have hdR : ((ly.ONE - rcpSig ly A S : ℕ) : ℝ) = 2 ^ L.SC - rcpSig ly A S := by
      rw [Nat.cast_sub hsig.le, hONE]
    have hc' : ((S.L * rcpSig ly A S : ℕ) : ℝ) ≤ ((ly.ONE - rcpSig ly A S : ℕ) : ℝ) *
        (((S.L * rcpSig ly A S + (ly.ONE - rcpSig ly A S) - 1) / (ly.ONE - rcpSig ly A S) : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [hdR] at hc'
    push_cast at hc'
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact rcp_err_bound hQ hsigR (Nat.cast_nonneg _) hp h1 hE

/-! ## The interface statements -/

theorem holdsMulSpec : HoldsMulSpec := by
  intro n ly L R D P hP A B f g hA hB hok
  exact holds_mul D hP hA hB hok

theorem holdsNormSpec : HoldsNormSpec := by
  intro n ly L R D P M f hM hok
  exact holds_norm D hM hok

theorem holdsMkSpec : HoldsMkSpec := by
  intro n ly L R D P re im hok
  exact holds_mk D P hok

theorem holdsCstSpec : HoldsCstSpec := by
  intro n ly L R D P a c
  exact holds_cst D P a c

theorem holdsBvarSpec : HoldsBvarSpec := by
  intro n ly L R D P i
  exact holds_bvar D P i

theorem holdsRcpSpec : HoldsRcpSpec := by
  intro n ly L R D P hP A S f ρ hA hS hok
  exact holds_rcp D hP hA hS hok

theorem rcpNonzeroSpec : RcpNonzeroSpec := by
  intro n ly L R D P hP A S f ρ hA hS hok
  exact rcp_nonzero D hP hA hS hok

end PTM

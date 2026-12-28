import PTMSemMul_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM kill operations: soundness (`PTMKillSound_v1.lean`)

The four kill statements of `PTMSemIface_v1`, from `Holds` and `DigitFacts`:
* `loOkCSSpec : LoOkCSSpec` and `hiVCSSpec : HiVCSSpec` hold on the whole complex polydisc,
* `imGtRBSpec : ImGtRBSpec` and `conjRRBSpec : ConjRRBSpec` need a real base (`hreal`).
Helper lemmas live in `PTM.Kill`.
-/

namespace PTM

namespace Kill

open Finset PT

variable {n : ℕ}

/-! ## Coefficients -/

theorem cz_re (x y : ℤ) : (cz x y).re = x := by
  simp [cz]

theorem cz_im (x y : ℤ) : (cz x y).im = y := by
  simp [cz]

theorem cz_norm_sq (x y : ℤ) : ‖cz x y‖ ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, cz_re, cz_im]
  ring

theorem conj_cz (x y : ℤ) : (starRingEnd ℂ) (cz x y) = cz x (-y) := by
  unfold cz
  simp

/-! ## The constant digit of a ghost coefficient function -/

/-- the constant digit of a packed component is the constant ghost coefficient -/
theorem dig0_ghost {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : ℤ}
    {c : (Fin n → ℕ) → ℤ} (hP : P = kron L.s L.Dv L.K c) (hc : ∑ g ∈ L.K, (c g).natAbs < 2 ^ (L.s - 1)) :
    dig0 ly P = c 0 := by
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
  rw [hP, ← kron_ext_zero D.hKR, D.dig0_spec _ hdig]
  simp only [D.h0, ↓reduceIte]

/-- everything the kill operations read off a model whose `L` passes the guard -/
theorem holds_decode {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    {M : CM} {f : (ℕ → ℂ) → ℂ} (hM : Holds L P M f) (hL : M.L < ly.HALF) :
    ∃ cr ci : (Fin n → ℕ) → ℤ, dig0 ly M.re = cr 0 ∧ dig0 ly M.im = ci 0 ∧
      l1N ly M.re = ∑ g ∈ L.K, (cr g).natAbs ∧ l1N ly M.im = ∑ g ∈ L.K, (ci g).natAbs ∧
      ∀ b ∈ P, ‖f b - pval L.SC L.K cr ci b‖ ≤ (M.e : ℝ) / 2 ^ L.SC := by
  obtain ⟨cr, ci, hr, hi', hl, he⟩ := hM
  have hlt : M.L < 2 ^ (L.s - 1) := by
    rw [← D.hHALF]
    exact hL
  have hsplit : l1G L.K cr ci = ∑ g ∈ L.K, (cr g).natAbs + ∑ g ∈ L.K, (ci g).natAbs := by
    unfold l1G
    rw [Finset.sum_add_distrib]
  have hcr : ∑ g ∈ L.K, (cr g).natAbs < 2 ^ (L.s - 1) := by omega
  have hci : ∑ g ∈ L.K, (ci g).natAbs < 2 ^ (L.s - 1) := by omega
  exact ⟨cr, ci, dig0_ghost D hr hcr, dig0_ghost D hi' hci, l1N_ghost D hr hcr, l1N_ghost D hi' hci, he⟩

/-! ## Constant term and tail of a polynomial value -/

theorem pval_split0 (SC : ℕ) {K : Finset (Fin n → ℕ)} (h0 : (0 : Fin n → ℕ) ∈ K) (cr ci : (Fin n → ℕ) → ℤ)
    (b : ℕ → ℂ) :
    pval SC K cr ci b = (cz (cr 0) (ci 0) + ∑ a ∈ K.erase 0, cz (cr a) (ci a) * monoV a b) / 2 ^ SC := by
  unfold pval
  rw [← Finset.add_sum_erase K _ h0, monoV_zero, mul_one]

theorem l1G_erase0 {K : Finset (Fin n → ℕ)} (h0 : (0 : Fin n → ℕ) ∈ K) (cr ci : (Fin n → ℕ) → ℤ) :
    ((cr 0).natAbs + (ci 0).natAbs) + l1G (K.erase 0) cr ci = l1G K cr ci := by
  unfold l1G
  exact Finset.add_sum_erase K (fun a => (cr a).natAbs + (ci a).natAbs) h0

/-- a coefficient sum is at most its l1 on the polydisc -/
theorem tail_norm_le (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) {b : ℕ → ℂ} (hb : b ∈ PD n) :
    ‖∑ a ∈ K, cz (cr a) (ci a) * monoV a b‖ ≤ (l1G K cr ci : ℝ) := by
  have h := pval_norm_le 0 K cr ci hb
  unfold pval at h
  rw [pow_zero, div_one, pow_zero, div_one] at h
  exact h

/-! ## Real base points -/

theorem monoV_real (a : Fin n → ℕ) {b : ℕ → ℂ} (hb : ∀ i < n, (b i).im = 0) :
    monoV a b = ((∏ i : Fin n, (b i).re ^ a i : ℝ) : ℂ) := by
  unfold monoV
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Complex.ofReal_pow]
  congr 1
  exact Complex.ext (by simp) (by simp [hb i i.isLt])

theorem monoV_im_real (a : Fin n → ℕ) {b : ℕ → ℂ} (hb : ∀ i < n, (b i).im = 0) : (monoV a b).im = 0 := by
  rw [monoV_real a hb, Complex.ofReal_im]

/-- coefficient-wise conjugation conjugates the value at a real base point -/
theorem pval_conj (SC : ℕ) (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) {b : ℕ → ℂ}
    (hb : ∀ i < n, (b i).im = 0) :
    pval SC K cr (fun g => -ci g) b = (starRingEnd ℂ) (pval SC K cr ci b) := by
  unfold pval
  rw [map_div₀, map_pow, map_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_mul, conj_cz, monoV_real a hb, Complex.conj_ofReal]
  · rw [map_ofNat]

/-- at a real base point the imaginary part of a coefficient sum only sees the imaginary coefficients -/
theorem tail_im_real_le (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) {b : ℕ → ℂ} (hb : b ∈ PD n)
    (hre : ∀ i < n, (b i).im = 0) :
    |(∑ a ∈ K, cz (cr a) (ci a) * monoV a b).im| ≤ ((∑ a ∈ K, (ci a).natAbs : ℕ) : ℝ) := by
  rw [Complex.im_sum, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
  have h1 : (cz (cr a) (ci a) * monoV a b).im = (ci a : ℝ) * (monoV a b).re := by
    rw [Complex.mul_im, cz_re, cz_im, monoV_im_real a hre]
    ring
  have h2 : |(monoV a b).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (monoV_norm_le a hb)
  rw [h1, abs_mul, Nat.cast_natAbs, Int.cast_abs]
  calc |(ci a : ℝ)| * |(monoV a b).re| ≤ |(ci a : ℝ)| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |(ci a : ℝ)| := mul_one _

/-! ## The two analytic cores -/

/-- lower bound of `‖F‖` from the constant term `C`, a tail `Tl` and the remainder -/
theorem lo_core {F C Tl : ℂ} {SC : ℕ} {e rest l : ℝ} (hT : ‖Tl‖ ≤ rest)
    (he : ‖F - (C + Tl) / 2 ^ SC‖ ≤ e / 2 ^ SC) (hC : l + rest + e ≤ ‖C‖) : l / 2 ^ SC ≤ ‖F‖ := by
  have hQ : (0 : ℝ) < 2 ^ SC := by positivity
  have h1 : ‖(C + Tl) / 2 ^ SC‖ = ‖C + Tl‖ / 2 ^ SC := by
    rw [norm_div, norm_pow, Complex.norm_two]
  have h2 : ‖C‖ - ‖Tl‖ ≤ ‖C + Tl‖ := by
    have h := norm_sub_norm_le C (-Tl)
    rw [norm_neg, sub_neg_eq_add] at h
    exact h
  have h3 : ‖(C + Tl) / 2 ^ SC‖ - ‖F - (C + Tl) / 2 ^ SC‖ ≤ ‖F‖ := by
    have h := norm_sub_norm_le ((C + Tl) / 2 ^ SC) ((C + Tl) / 2 ^ SC - F)
    rw [sub_sub_cancel, norm_sub_rev] at h
    exact h
  rw [h1] at h3
  have h4 : ‖F - (C + Tl) / 2 ^ SC‖ * 2 ^ SC ≤ e := (le_div_iff₀ hQ).mp he
  have h5 : ‖C + Tl‖ / 2 ^ SC * 2 ^ SC = ‖C + Tl‖ := div_mul_cancel₀ _ (ne_of_gt hQ)
  have h6 := mul_le_mul_of_nonneg_right h3 hQ.le
  rw [sub_mul, h5] at h6
  rw [div_le_iff₀ hQ]
  linarith

/-- lower bound of `|Im F|` from the constant term `C`, a bound on the imaginary part of the tail and the remainder -/
theorem im_core {F C Tl : ℂ} {SC : ℕ} {e rest T : ℝ} (hT : |Tl.im| ≤ rest)
    (he : ‖F - (C + Tl) / 2 ^ SC‖ ≤ e / 2 ^ SC) (hC : rest + e + T < |C.im|) : T / 2 ^ SC < |F.im| := by
  have hQ : (0 : ℝ) < 2 ^ SC := by positivity
  have hp : ((C + Tl) / 2 ^ SC).im = (C.im + Tl.im) / 2 ^ SC := by
    have e2 : ((2 : ℂ) ^ SC) = (((2 : ℝ) ^ SC : ℝ) : ℂ) := by push_cast; rfl
    rw [e2, Complex.div_ofReal_im, Complex.add_im]
  have h1 : |(F - (C + Tl) / 2 ^ SC).im| ≤ e / 2 ^ SC := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_im, hp] at h1
  have h2 : |F.im * 2 ^ SC - (C.im + Tl.im)| ≤ e := by
    have e3 : F.im * 2 ^ SC - (C.im + Tl.im) = (F.im - (C.im + Tl.im) / 2 ^ SC) * 2 ^ SC := by
      field_simp
    rw [e3, abs_mul, abs_of_pos hQ]
    exact (le_div_iff₀ hQ).mp h1
  have h3 : |F.im| * 2 ^ SC = |F.im * 2 ^ SC| := by rw [abs_mul, abs_of_pos hQ]
  rw [div_lt_iff₀ hQ, h3]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp hT
  rcases abs_cases C.im with ⟨hc, _⟩ | ⟨hc, _⟩
  · rw [hc] at hC
    exact lt_abs.mpr (Or.inl (by linarith [a1.1, a2.1]))
  · rw [hc] at hC
    exact lt_abs.mpr (Or.inr (by linarith [a1.2, a2.2]))

/-! ## The four kill operations -/

/-- CS: `loOk` certifies `‖f‖ ≥ l / 2 ^ SC` on the complex polydisc -/
theorem loOk_sound {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) {M : CM} {f : (ℕ → ℂ) → ℂ} {l : ℕ} (hM : Holds L P M f) (hok : loOk ly M l = true) :
    ∀ b ∈ P, (l : ℝ) / 2 ^ L.SC ≤ ‖f b‖ := by
  have h := hok
  simp only [loOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, natAbsI_eq] at h
  obtain ⟨hL, hle⟩ := h
  obtain ⟨cr, ci, d0r, d0i, lr, li, he⟩ := holds_decode D hM hL
  rw [d0r, d0i, lr, li] at hle
  have hsum := l1G_erase0 D.h0 cr ci
  have hl1 : l1G L.K cr ci = ∑ g ∈ L.K, (cr g).natAbs + ∑ g ∈ L.K, (ci g).natAbs := by
    unfold l1G
    rw [Finset.sum_add_distrib]
  have hrest : (∑ g ∈ L.K, (cr g).natAbs + ∑ g ∈ L.K, (ci g).natAbs) - ((cr 0).natAbs + (ci 0).natAbs) =
      l1G (L.K.erase 0) cr ci := by omega
  rw [hrest] at hle
  intro b hb
  have he' := he b hb
  rw [pval_split0 L.SC D.h0 cr ci b] at he'
  have hT : ‖∑ a ∈ L.K.erase 0, cz (cr a) (ci a) * monoV a b‖ ≤ (l1G (L.K.erase 0) cr ci : ℝ) :=
    tail_norm_le (L.K.erase 0) cr ci (hP hb)
  refine lo_core hT he' ?_
  have h1 : (((cr 0).natAbs : ℕ) : ℝ) ^ 2 = ((cr 0 : ℤ) : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h2 : (((ci 0).natAbs : ℕ) : ℝ) ^ 2 = ((ci 0 : ℤ) : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h3 : (((l + (l1G (L.K.erase 0) cr ci + M.e)) * (l + (l1G (L.K.erase 0) cr ci + M.e)) : ℕ) : ℝ) ≤
      (((cr 0).natAbs * (cr 0).natAbs + (ci 0).natAbs * (ci 0).natAbs : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at h3
  have hsq : ((l : ℝ) + (l1G (L.K.erase 0) cr ci : ℝ) + (M.e : ℝ)) ^ 2 ≤ ‖cz (cr 0) (ci 0)‖ ^ 2 := by
    rw [cz_norm_sq, ← h1, ← h2]
    nlinarith [h3]
  have hn := norm_nonneg (cz (cr 0) (ci 0))
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [hsq, hlt, hn]

/-- CS: `hiV` bounds `‖f‖` on the complex polydisc -/
theorem hiV_sound {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) {M : CM} {f : (ℕ → ℂ) → ℂ} (hM : Holds L P M f) (hL : M.L < ly.HALF) :
    ∀ b ∈ P, ‖f b‖ ≤ (hiV ly M : ℝ) / 2 ^ L.SC := by
  have hok : (norm ly M).2 = true := by
    show Nat.blt M.L ly.HALF = true
    rw [Nat.blt_eq]
    exact hL
  exact hi_spec (holds_norm D hM hok) hP

/-- RB: `imGt` bounds `|Im f|` from below at real base points -/
theorem imGt_sound {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) (hreal : ∀ b ∈ P, ∀ i < n, (b i).im = 0) {M : CM} {f : (ℕ → ℂ) → ℂ} {T : ℕ}
    (hM : Holds L P M f) (hok : imGt ly M T = true) : ∀ b ∈ P, (T : ℝ) / 2 ^ L.SC < |(f b).im| := by
  have h := hok
  simp only [imGt, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq, Nat.sub_eq, natAbsI_eq] at h
  obtain ⟨hL, hlt⟩ := h
  obtain ⟨cr, ci, -, d0i, -, li, he⟩ := holds_decode D hM hL
  rw [d0i, li] at hlt
  have hsum : (ci 0).natAbs + ∑ a ∈ L.K.erase 0, (ci a).natAbs = ∑ a ∈ L.K, (ci a).natAbs :=
    Finset.add_sum_erase L.K (fun a => (ci a).natAbs) D.h0
  have h2 : ∑ a ∈ L.K.erase 0, (ci a).natAbs + M.e + T < (ci 0).natAbs := by omega
  intro b hb
  have he' := he b hb
  rw [pval_split0 L.SC D.h0 cr ci b] at he'
  have hT := tail_im_real_le (L.K.erase 0) cr ci (hP hb) (hreal b hb)
  refine im_core hT he' ?_
  have h1 : (((ci 0).natAbs : ℕ) : ℝ) = |((ci 0 : ℤ) : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [cz_im, ← h1]
  exact_mod_cast h2

/-- RB: coefficient-wise conjugation holds the conjugate function at real base points -/
theorem holds_conjR {L : SL n} {P : Set (ℕ → ℂ)} (hreal : ∀ b ∈ P, ∀ i < n, (b i).im = 0) {M : CM}
    {f : (ℕ → ℂ) → ℂ} (hM : Holds L P M f) : Holds L P (conjR M) (fun b => (starRingEnd ℂ) (f b)) := by
  obtain ⟨cr, ci, hr, hi', hl, he⟩ := hM
  refine ⟨cr, fun g => -ci g, hr, ?_, ?_, ?_⟩
  · show ineg M.im = _
    rw [ineg_eq, hi', kron_neg]
  · show l1G L.K cr (fun g => -ci g) ≤ M.L
    simpa [l1G, Int.natAbs_neg] using hl
  · intro b hb
    show ‖(starRingEnd ℂ) (f b) - pval L.SC L.K cr (fun g => -ci g) b‖ ≤ (M.e : ℝ) / 2 ^ L.SC
    rw [pval_conj L.SC L.K cr ci (hreal b hb), ← map_sub, Complex.norm_conj]
    exact he b hb

end Kill

/-! ## The interface statements -/

theorem loOkCSSpec : LoOkCSSpec := by
  intro n ly L R D P hP M f l hM hok
  exact Kill.loOk_sound D hP hM hok

theorem hiVCSSpec : HiVCSSpec := by
  intro n ly L R D P hP M f hM hL
  exact Kill.hiV_sound D hP hM hL

theorem imGtRBSpec : ImGtRBSpec := by
  intro n ly L R D P hP hreal M f T hM hok
  exact Kill.imGt_sound D hP hreal hM hok

theorem conjRRBSpec : ConjRRBSpec := by
  intro n L P hreal M f hM
  exact Kill.holds_conjR hreal hM

end PTM

#print axioms PTM.loOkCSSpec
#print axioms PTM.hiVCSSpec
#print axioms PTM.imGtRBSpec
#print axioms PTM.conjRRBSpec

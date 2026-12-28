import Mathlib

set_option autoImplicit false

/-!
# RouteD.Krawczyk: the Krawczyk inclusion theorem, plain and parametric

Unknowns `z : Fin n → 𝕜` with `𝕜 = ℂ` (products of closed discs) or `𝕜 = ℝ` (boxes, for example `ℂ^n` written as
`ℝ^(2n)`). `discs c r = {z | ∀ i, ‖z i - c i‖ ≤ r i}`.

* `krawczyk`: `F` differentiable on `X = discs c r` with derivative `F' z`, `Y` any matrix, `B` a Jacobian enclosure
  `|(I - Y F'(z)) v|_i ≤ ∑ j, B i j |v_j|` on `X` (entrywise form: `hJ_of_matrix`), and the Krawczyk test
  `|(Y F(c))_i| + ∑ j, B i j r_j < r_i` (the disc evaluation of `K(X) = c - Y F(c) + (I - Y J(X))(X - c)` lies in the
  interior of `X`). Then `F` has exactly one zero in `X`.
* Proof: the Newton-like map `N z = z - Y F(z)` maps `X` into `X` and contracts in the weighted norm `max_i |v_i| / r_i`
  (mean value inequality on segments, `slope_bound`), so the iteration from `c` converges (`exists_fixed`). `Y` is
  invertible because `I - Y F'(c)` contracts. Uniqueness: two zeros are two fixed points (`weighted_zero`).
* `krawczyk_param`, `krawczyk_tube`, `exists_tube_zero`: the same for every parameter `b ∈ Box` (centre, matrix,
  radii and bounds may depend on `b`, for example through Taylor models, `tm_bound`).
-/

namespace RouteD

open Set Filter Topology Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Product of the closed discs `‖z i - c i‖ ≤ r i` (boxes when `𝕜 = ℝ`). -/
def discs (c : Fin n → 𝕜) (r : Fin n → ℝ) : Set (Fin n → 𝕜) := {z | ∀ i, ‖z i - c i‖ ≤ r i}

theorem center_mem_discs {c : Fin n → 𝕜} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) : c ∈ discs c r := by
  intro i
  rw [sub_self, norm_zero]
  exact hr i

theorem convex_discs (c : Fin n → 𝕜) (r : Fin n → ℝ) : Convex ℝ (discs c r) := by
  intro z hz w hw a b ha hb hab i
  have e : (a • z + b • w) i - c i = a • (z i - c i) + b • (w i - c i) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_sub, smul_sub]
    conv_lhs => rw [← one_smul ℝ (c i), ← hab, add_smul]
    abel
  rw [e]
  calc ‖a • (z i - c i) + b • (w i - c i)‖ ≤ ‖a • (z i - c i)‖ + ‖b • (w i - c i)‖ := norm_add_le _ _
    _ = a * ‖z i - c i‖ + b * ‖w i - c i‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r i + b * r i :=
      add_le_add (mul_le_mul_of_nonneg_left (hz i) ha) (mul_le_mul_of_nonneg_left (hw i) hb)
    _ = r i := by rw [← add_mul, hab, one_mul]

theorem isClosed_discs (c : Fin n → 𝕜) (r : Fin n → ℝ) : IsClosed (discs c r) := by
  have e : discs c r = ⋂ i, {z : Fin n → 𝕜 | ‖z i - c i‖ ≤ r i} := by
    ext z
    rw [mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

/-- Mean value inequality, coordinate by coordinate, for `N z = z - Y F(z)` on a convex set. -/
theorem slope_bound {F : (Fin n → 𝕜) → (Fin n → 𝕜)} {F' : (Fin n → 𝕜) → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)}
    {X : Set (Fin n → 𝕜)} (hX : Convex ℝ X) {Y : Matrix (Fin n) (Fin n) 𝕜} {B : Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ z ∈ X, HasFDerivAt F (F' z) z)
    (hJ : ∀ z ∈ X, ∀ (v : Fin n → 𝕜) (i : Fin n), ‖v i - (Y *ᵥ F' z v) i‖ ≤ ∑ j, B i j * ‖v j‖)
    {z w : Fin n → 𝕜} (hz : z ∈ X) (hw : w ∈ X) (i : Fin n) :
    ‖(z i - (Y *ᵥ F z) i) - (w i - (Y *ᵥ F w) i)‖ ≤ ∑ j, B i j * ‖z j - w j‖ := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ → (Fin n → 𝕜), p = fun t => w + t • (z - w) := ⟨_, rfl⟩
  have hpX : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ X := by
    intro t ht
    rw [hp]
    exact hX.add_smul_sub_mem hw hz ht
  have hpd : ∀ t : ℝ, HasDerivAt p (z - w) t := by
    intro t
    rw [hp]
    simpa using ((hasDerivAt_id t).smul_const (z - w)).const_add w
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => p s i - ∑ j, Y i j * F (p s) j)
      ((z - w) i - ∑ j, Y i j * F' (p t) (z - w) j) (Icc 0 1) t := by
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    have hFp : HasDerivAt (fun s => F (p s)) (F' (p t) (z - w)) t := by
      have h := ((hF (p t) (hpX t ht)).restrictScalars ℝ).comp_hasDerivAt t (hpd t)
      simpa [Function.comp_def] using h
    have hsum : HasDerivAt (fun s => ∑ j, Y i j * F (p s) j) (∑ j, Y i j * F' (p t) (z - w) j) t :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp hFp j).const_mul (Y i j)
    exact (hasDerivAt_pi.mp (hpd t) i).sub hsum
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(z - w) i - ∑ j, Y i j * F' (p t) (z - w) j‖ ≤ ∑ j, B i j * ‖z j - w j‖ := by
    intro t ht
    have h := hJ (p t) (hpX t (Ico_subset_Icc_self ht)) (z - w) i
    simpa [Matrix.mulVec, dotProduct] using h
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have h1 : p 1 = z := by rw [hp]; simp
  have h0 : p 0 = w := by rw [hp]; simp
  rw [h1, h0] at key
  simpa [Matrix.mulVec, dotProduct] using key

/-- A nonnegative `a` with `a ≤ B a` vanishes when `B r ≤ q r` with `r > 0`, `B ≥ 0`, `q < 1`. -/
theorem weighted_zero {r : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {q : ℝ} (hr : ∀ i, 0 < r i)
    (hB : ∀ i j, 0 ≤ B i j) (hq : q < 1) (hBr : ∀ i, ∑ j, B i j * r j ≤ q * r i) {a : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ ∑ j, B i j * a j) (i : Fin n) : a i = 0 := by
  have hne : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun j => a j / r j)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = a i0 / r i0 := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (ha0 i0) (hr i0).le
  have haj : ∀ j, a j ≤ δ * r j := by
    intro j
    have h := hi0 j
    rw [← hδ, div_le_iff₀ (hr j)] at h
    exact h
  have hai0 : δ * r i0 = a i0 := by rw [hδ]; exact div_mul_cancel₀ (a i0) (hr i0).ne'
  have h1 : a i0 ≤ δ * (q * r i0) :=
    calc a i0 ≤ ∑ j, B i0 j * a j := ha i0
      _ ≤ ∑ j, B i0 j * (δ * r j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (haj j) (hB i0 j)
      _ = δ * ∑ j, B i0 j * r j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ δ * (q * r i0) := mul_le_mul_of_nonneg_left (hBr i0) hδ0
  have h2 : a i0 ≤ q * a i0 := by
    have e : δ * (q * r i0) = q * a i0 := by rw [← hai0]; ring
    linarith
  have h3 : a i0 ≤ 0 := by nlinarith [ha0 i0]
  have hδz : δ = 0 := by
    rw [hδ]
    have : a i0 = 0 := le_antisymm h3 (ha0 i0)
    rw [this, zero_div]
  have h4 := haj i
  rw [hδz, zero_mul] at h4
  exact le_antisymm h4 (ha0 i)

/-- A uniform contraction factor from finitely many strict inequalities `s i < r i`. -/
theorem exists_q (s r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hs : ∀ i, s i < r i) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i, s i ≤ q * r i := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, le_refl _, zero_lt_one, fun i => isEmptyElim i⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => s i / r i)
    refine ⟨max 0 (s i0 / r i0), le_max_left _ _, max_lt zero_lt_one ?_, fun i => ?_⟩
    · rw [div_lt_one (hr i0)]
      exact hs i0
    · have h1 : s i / r i ≤ max 0 (s i0 / r i0) := (hi0 i).trans (le_max_right _ _)
      rwa [div_le_iff₀ (hr i)] at h1

/-- Fixed point of a map that sends `discs c r` into itself and contracts in the weighted norm. -/
theorem exists_fixed {N : (Fin n → 𝕜) → (Fin n → 𝕜)} {c : Fin n → 𝕜} {r : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {q : ℝ} (hr : ∀ i, 0 < r i) (hB : ∀ i j, 0 ≤ B i j) (hq0 : 0 ≤ q)
    (hq : q < 1) (hBr : ∀ i, ∑ j, B i j * r j ≤ q * r i) (hmaps : ∀ z ∈ discs c r, N z ∈ discs c r)
    (hcontr : ∀ z ∈ discs c r, ∀ w ∈ discs c r, ∀ i, ‖N z i - N w i‖ ≤ ∑ j, B i j * ‖z j - w j‖) :
    ∃ z ∈ discs c r, N z = z := by
  have hcX : c ∈ discs c r := center_mem_discs fun i => (hr i).le
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → (Fin n → 𝕜), x 0 = c ∧ ∀ k, x (k + 1) = N (x k) :=
    ⟨fun k => N^[k] c, rfl, fun k => Function.iterate_succ_apply' N k c⟩
  have hxX : ∀ k, x k ∈ discs c r := by
    intro k
    induction k with
    | zero => rw [hx0]; exact hcX
    | succ k ih => rw [hxs k]; exact hmaps _ ih
  have hstep : ∀ k i, ‖x (k + 1) i - x k i‖ ≤ q ^ k * r i := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [pow_zero, one_mul, hxs 0, hx0]
      exact hmaps c hcX i
    | succ k ih =>
      intro i
      calc ‖x (k + 1 + 1) i - x (k + 1) i‖ = ‖N (x (k + 1)) i - N (x k) i‖ := by rw [hxs (k + 1), hxs k]
        _ ≤ ∑ j, B i j * ‖x (k + 1) j - x k j‖ := hcontr _ (hxX _) _ (hxX _) i
        _ ≤ ∑ j, B i j * (q ^ k * r j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hB i j)
        _ = q ^ k * ∑ j, B i j * r j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ q ^ k * (q * r i) := mul_le_mul_of_nonneg_left (hBr i) (pow_nonneg hq0 k)
        _ = q ^ (k + 1) * r i := by ring
  have hR : ∀ i, r i ≤ ∑ j, r j := fun i =>
    Finset.single_le_sum (f := r) (fun j _ => (hr j).le) (Finset.mem_univ i)
  have hdist : ∀ k, dist (x k) (x (k + 1)) ≤ (∑ j, r j) * q ^ k := by
    intro k
    rw [dist_pi_le_iff (mul_nonneg (Finset.sum_nonneg fun j _ => (hr j).le) (pow_nonneg hq0 k))]
    intro i
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖x (k + 1) i - x k i‖ ≤ q ^ k * r i := hstep k i
      _ ≤ q ^ k * ∑ j, r j := mul_le_mul_of_nonneg_left (hR i) (pow_nonneg hq0 k)
      _ = (∑ j, r j) * q ^ k := mul_comm _ _
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (∑ j, r j) hq hdist)
  have hzX : z ∈ discs c r := (isClosed_discs c r).mem_of_tendsto hz (Eventually.of_forall hxX)
  refine ⟨z, hzX, ?_⟩
  have hL0 : 0 ≤ ∑ i, ∑ j, B i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB i j
  have hlip : ∀ u ∈ discs c r, dist (N u) (N z) ≤ (∑ i, ∑ j, B i j) * dist u z := by
    intro u hu
    rw [dist_pi_le_iff (mul_nonneg hL0 dist_nonneg)]
    intro i
    rw [dist_eq_norm]
    calc ‖N u i - N z i‖ ≤ ∑ j, B i j * ‖u j - z j‖ := hcontr u hu z hzX i
      _ ≤ ∑ j, B i j * dist u z := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact dist_le_pi_dist u z j) (hB i j)
      _ = (∑ j, B i j) * dist u z := by rw [Finset.sum_mul]
      _ ≤ (∑ i, ∑ j, B i j) * dist u z :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, B i j)
            (fun i _ => Finset.sum_nonneg fun j _ => hB i j) (Finset.mem_univ i)) dist_nonneg
  have hN : Tendsto (fun k => N (x k)) atTop (𝓝 (N z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun k => (∑ i, ∑ j, B i j) * dist (x k) z) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hz).const_mul (∑ i, ∑ j, B i j)
    exact squeeze_zero (fun k => dist_nonneg) (fun k => hlip (x k) (hxX k)) h0
  have hshift : Tendsto (fun k => N (x k)) atTop (𝓝 z) := by
    have h := (Filter.tendsto_add_atTop_iff_nat 1).mpr hz
    simpa only [hxs] using h
  exact tendsto_nhds_unique hN hshift

/-- **Krawczyk.** If the disc evaluation of `K(X)` lies in the interior of `X = discs c r`, then `F` has exactly one
zero in `X`. -/
theorem krawczyk {F : (Fin n → 𝕜) → (Fin n → 𝕜)} {F' : (Fin n → 𝕜) → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)}
    {c : Fin n → 𝕜} {r : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) 𝕜} {B : Matrix (Fin n) (Fin n) ℝ}
    (hr : ∀ i, 0 < r i)
    (hF : ∀ z ∈ discs c r, HasFDerivAt F (F' z) z)
    (hJ : ∀ z ∈ discs c r, ∀ (v : Fin n → 𝕜) (i : Fin n), ‖v i - (Y *ᵥ F' z v) i‖ ≤ ∑ j, B i j * ‖v j‖)
    (hK : ∀ i, ‖(Y *ᵥ F c) i‖ + ∑ j, B i j * r j < r i) :
    ∃! z, z ∈ discs c r ∧ F z = 0 := by
  have hcX : c ∈ discs c r := center_mem_discs fun i => (hr i).le
  have hB : ∀ i j, 0 ≤ B i j := by
    intro i j
    have h := hJ c hcX (Pi.single j 1) i
    have hs : ∑ l, B i l * ‖(Pi.single j (1 : 𝕜) : Fin n → 𝕜) l‖ = B i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [hl]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hs] at h
    exact (norm_nonneg _).trans h
  obtain ⟨q, hq0, hq1, hq⟩ := exists_q (fun i => ∑ j, B i j * r j) r hr
    (fun i => by linarith [hK i, norm_nonneg ((Y *ᵥ F c) i)])
  obtain ⟨N, hN⟩ : ∃ N : (Fin n → 𝕜) → (Fin n → 𝕜), ∀ z, N z = z - Y *ᵥ F z := ⟨_, fun _ => rfl⟩
  have hcontr : ∀ z ∈ discs c r, ∀ w ∈ discs c r, ∀ i, ‖N z i - N w i‖ ≤ ∑ j, B i j * ‖z j - w j‖ := by
    intro z hz w hw i
    rw [hN z, hN w, Pi.sub_apply, Pi.sub_apply]
    exact slope_bound (convex_discs c r) hF hJ hz hw i
  have hmaps : ∀ z ∈ discs c r, N z ∈ discs c r := by
    intro z hz i
    have h1 := hcontr z hz c hcX i
    have h2 : N c i - c i = -(Y *ᵥ F c) i := by rw [hN c, Pi.sub_apply]; ring
    calc ‖N z i - c i‖ = ‖(N z i - N c i) + (N c i - c i)‖ := by congr 1; ring
      _ ≤ ‖N z i - N c i‖ + ‖N c i - c i‖ := norm_add_le _ _
      _ ≤ ∑ j, B i j * ‖z j - c j‖ + ‖(Y *ᵥ F c) i‖ := by rw [h2, norm_neg]; linarith [h1]
      _ ≤ ∑ j, B i j * r j + ‖(Y *ᵥ F c) i‖ :=
        add_le_add (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (hB i j)) le_rfl
      _ ≤ r i := by linarith [hK i]
  obtain ⟨z, hzX, hNz⟩ := exists_fixed hr hB hq0 hq1 hq hmaps hcontr
  have hYinj : Function.Injective (Matrix.toLin' Y) := by
    have hinj : Function.Injective ((Matrix.toLin' Y).comp (F' c : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜))) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hv' : Y *ᵥ F' c v = 0 := by
        rw [LinearMap.comp_apply, Matrix.toLin'_apply] at hv
        exact hv
      have ha : ∀ i, ‖v i‖ ≤ ∑ j, B i j * ‖v j‖ := by
        intro i
        have h := hJ c hcX v i
        rwa [hv', Pi.zero_apply, sub_zero] at h
      funext i
      exact norm_eq_zero.mp (weighted_zero hr hB hq1 hq (fun i => norm_nonneg (v i)) ha i)
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    apply LinearMap.injective_iff_surjective.mpr
    intro w
    obtain ⟨u, hu⟩ := hsurj w
    exact ⟨F' c u, hu⟩
  have hFz : F z = 0 := by
    have h1 : Y *ᵥ F z = 0 := by
      have h := hNz
      rw [hN z] at h
      have h' : z - Y *ᵥ F z - z = z - z := by rw [h]
      rwa [sub_sub_cancel_left, sub_self, neg_eq_zero] at h'
    apply hYinj
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h1, Matrix.mulVec_zero]
  refine ⟨z, ⟨hzX, hFz⟩, ?_⟩
  rintro w ⟨hwX, hFw⟩
  have hNw : N w = w := by rw [hN w, hFw, Matrix.mulVec_zero, sub_zero]
  have ha : ∀ i, ‖w i - z i‖ ≤ ∑ j, B i j * ‖w j - z j‖ := by
    intro i
    have h := hcontr w hwX z hzX i
    rwa [hNw, hNz] at h
  funext i
  exact sub_eq_zero.mp (norm_eq_zero.mp (weighted_zero hr hB hq1 hq (fun i => norm_nonneg (w i - z i)) ha i))

/-- Entrywise Jacobian enclosure: `F' z v = J z *ᵥ v` and `‖(1 - Y * J z) i j‖ ≤ B i j` give the `hJ` of `krawczyk`. -/
theorem hJ_of_matrix {X : Set (Fin n → 𝕜)} {F' : (Fin n → 𝕜) → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)}
    {J : (Fin n → 𝕜) → Matrix (Fin n) (Fin n) 𝕜} {Y : Matrix (Fin n) (Fin n) 𝕜} {B : Matrix (Fin n) (Fin n) ℝ}
    (hFJ : ∀ z ∈ X, ∀ v, F' z v = J z *ᵥ v) (hB : ∀ z ∈ X, ∀ i j, ‖(1 - Y * J z) i j‖ ≤ B i j) :
    ∀ z ∈ X, ∀ (v : Fin n → 𝕜) (i : Fin n), ‖v i - (Y *ᵥ F' z v) i‖ ≤ ∑ j, B i j * ‖v j‖ := by
  intro z hz v i
  have e : v i - (Y *ᵥ F' z v) i = ((1 - Y * J z) *ᵥ v) i := by
    rw [hFJ z hz v, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply]
  rw [e]
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, (1 - Y * J z) i j * v j‖ ≤ ∑ j, ‖(1 - Y * J z) i j * v j‖ := norm_sum_le _ _
    _ = ∑ j, ‖(1 - Y * J z) i j‖ * ‖v j‖ := by simp only [norm_mul]
    _ ≤ ∑ j, B i j * ‖v j‖ :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hB z hz i j) (norm_nonneg _)

/-! ## One unknown, and two examples -/

theorem mulVec_fin_one (y : 𝕜) (u : Fin 1 → 𝕜) (i : Fin 1) :
    ((fun _ _ => y : Matrix (Fin 1) (Fin 1) 𝕜) *ᵥ u) i = y * u 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- `krawczyk` for one unknown: `HasDerivAt f (f' z) z` and `‖1 - y f'(z)‖ ≤ β` on the disc `‖z - c‖ ≤ r`, and
`‖y f(c)‖ + β r < r`. -/
theorem krawczyk_scalar {f f' : 𝕜 → 𝕜} {c y : 𝕜} {r β : ℝ} (hr : 0 < r)
    (hf : ∀ z, ‖z - c‖ ≤ r → HasDerivAt f (f' z) z) (hJ : ∀ z, ‖z - c‖ ≤ r → ‖1 - y * f' z‖ ≤ β)
    (hK : ‖y * f c‖ + β * r < r) : ∃! z, ‖z - c‖ ≤ r ∧ f z = 0 := by
  have hmem : ∀ v : Fin 1 → 𝕜, v ∈ discs (fun _ => c) (fun _ => r) ↔ ‖v 0 - c‖ ≤ r := by
    intro v
    constructor
    · intro h
      exact h 0
    · intro h i
      rw [Subsingleton.elim i 0]
      exact h
  have happ : ∀ (v w : Fin 1 → 𝕜) (i : Fin 1),
      (ContinuousLinearMap.pi (fun _ : Fin 1 => (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (f' (v 0))).comp
        (ContinuousLinearMap.proj 0)) : (Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜)) w i = w 0 * f' (v 0) := by
    intro v w i
    simp
  have hB1 : ∀ a : Fin 1 → ℝ, ∑ j, (fun _ _ => β : Matrix (Fin 1) (Fin 1) ℝ) 0 j * a j = β * a 0 := by
    intro a
    simp
  obtain ⟨v, ⟨hvX, hFv⟩, huniq⟩ := krawczyk (𝕜 := 𝕜) (n := 1) (F := fun v _ => f (v 0))
    (F' := fun v => ContinuousLinearMap.pi fun _ =>
      (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (f' (v 0))).comp (ContinuousLinearMap.proj 0))
    (c := fun _ => c) (r := fun _ => r) (Y := fun _ _ => y) (B := fun _ _ => β) (fun _ => hr)
    (fun v hv => by
      have h1 : HasFDerivAt (fun v : Fin 1 → 𝕜 => f (v 0))
          ((ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (f' (v 0))).comp (ContinuousLinearMap.proj 0)) v :=
        (hf (v 0) ((hmem v).mp hv)).hasFDerivAt.comp v (hasFDerivAt_apply 0 v)
      exact hasFDerivAt_pi.mpr fun _ => h1)
    (fun v hv w i => by
      rw [Subsingleton.elim i 0, mulVec_fin_one, happ, hB1]
      calc ‖w 0 - y * (w 0 * f' (v 0))‖ = ‖1 - y * f' (v 0)‖ * ‖w 0‖ := by
            rw [← norm_mul]
            congr 1
            ring
        _ ≤ β * ‖w 0‖ := mul_le_mul_of_nonneg_right (hJ (v 0) ((hmem v).mp hv)) (norm_nonneg _))
    (fun i => by
      rw [mulVec_fin_one, hB1]
      exact hK)
  refine ⟨v 0, ⟨(hmem v).mp hvX, congrFun hFv 0⟩, fun z hz => ?_⟩
  have h := huniq (fun _ => z) ⟨(hmem _).mpr hz.1, funext fun _ => hz.2⟩
  exact congrFun h 0

/-- Example (`𝕜 = ℝ`): `z ^ 2 = 2` has exactly one root with `|z - 7/5| ≤ 1/20`. -/
theorem example_sqrt_two : ∃! z : ℝ, ‖z - 7 / 5‖ ≤ 1 / 20 ∧ z ^ 2 - 2 = 0 := by
  refine krawczyk_scalar (f := fun z : ℝ => z ^ 2 - 2) (f' := fun z => 2 * z) (y := 5 / 14) (β := 1 / 28)
    (by norm_num) (fun z _ => ?_) (fun z hz => ?_) ?_
  · simpa using (hasDerivAt_pow 2 z).sub_const 2
  · rw [Real.norm_eq_abs, abs_le] at hz ⊢
    constructor <;> linarith [hz.1, hz.2]
  · norm_num [Real.norm_eq_abs, abs_of_pos]

/-- Example (`𝕜 = ℂ`): `z ^ 2 + 1` has exactly one zero in the disc `‖z - I‖ ≤ 1/2`. -/
theorem example_I : ∃! z : ℂ, ‖z - Complex.I‖ ≤ 1 / 2 ∧ z ^ 2 + 1 = 0 := by
  refine krawczyk_scalar (f := fun z : ℂ => z ^ 2 + 1) (f' := fun z => 2 * z) (y := -Complex.I / 2)
    (β := 1 / 2) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) ?_
  · simpa using (hasDerivAt_pow 2 z).add_const 1
  · have e : (1 : ℂ) - -Complex.I / 2 * (2 * z) = Complex.I * (z - Complex.I) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e, norm_mul, Complex.norm_I, one_mul]
    exact hz
  · have e : -Complex.I / 2 * (Complex.I ^ 2 + 1) = 0 := by rw [Complex.I_sq]; ring
    simp only [e, norm_zero, zero_add]
    norm_num

/-! ## Parametric forms -/

/-- One Krawczyk check per parameter `b ∈ Box` (the parameter may include an enclosed u-root). -/
theorem krawczyk_param {P : Type*} {Box : Set P} {F : P → (Fin n → 𝕜) → (Fin n → 𝕜)}
    {F' : P → (Fin n → 𝕜) → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)} {c : P → Fin n → 𝕜} {r : P → Fin n → ℝ}
    {Y : P → Matrix (Fin n) (Fin n) 𝕜} {B : P → Matrix (Fin n) (Fin n) ℝ}
    (hr : ∀ b ∈ Box, ∀ i, 0 < r b i)
    (hF : ∀ b ∈ Box, ∀ z ∈ discs (c b) (r b), HasFDerivAt (F b) (F' b z) z)
    (hJ : ∀ b ∈ Box, ∀ z ∈ discs (c b) (r b), ∀ (v : Fin n → 𝕜) (i : Fin n),
      ‖v i - (Y b *ᵥ F' b z v) i‖ ≤ ∑ j, B b i j * ‖v j‖)
    (hK : ∀ b ∈ Box, ∀ i, ‖(Y b *ᵥ F b (c b)) i‖ + ∑ j, B b i j * r b j < r b i) :
    ∀ b ∈ Box, ∃! z, z ∈ discs (c b) (r b) ∧ F b z = 0 :=
  fun b hb => krawczyk (hr b hb) (hF b hb) (hJ b hb) (hK b hb)

/-- A tube with moving centre `c b`, fixed radii `r` and uniform bounds: `‖(Y b F(b, c b))_i‖ ≤ ρ i` and the
Jacobian enclosure `B` on the whole tube. -/
theorem krawczyk_tube {P : Type*} {Box : Set P} {F : P → (Fin n → 𝕜) → (Fin n → 𝕜)}
    {F' : P → (Fin n → 𝕜) → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)} {c : P → Fin n → 𝕜} {r ρ : Fin n → ℝ}
    {Y : P → Matrix (Fin n) (Fin n) 𝕜} {B : Matrix (Fin n) (Fin n) ℝ}
    (hr : ∀ i, 0 < r i)
    (hF : ∀ b ∈ Box, ∀ z ∈ discs (c b) r, HasFDerivAt (F b) (F' b z) z)
    (hJ : ∀ b ∈ Box, ∀ z ∈ discs (c b) r, ∀ (v : Fin n → 𝕜) (i : Fin n),
      ‖v i - (Y b *ᵥ F' b z v) i‖ ≤ ∑ j, B i j * ‖v j‖)
    (hρ : ∀ b ∈ Box, ∀ i, ‖(Y b *ᵥ F b (c b)) i‖ ≤ ρ i)
    (hK : ∀ i, ρ i + ∑ j, B i j * r j < r i) :
    ∀ b ∈ Box, ∃! z, z ∈ discs (c b) r ∧ F b z = 0 :=
  fun b hb => krawczyk hr (hF b hb) (hJ b hb) fun i => by linarith [hρ b hb i, hK i]

/-- The zero of a parametric Krawczyk tube as a function of the parameter. -/
theorem exists_tube_zero {P : Type*} {Box : Set P} {F : P → (Fin n → 𝕜) → (Fin n → 𝕜)} {X : P → Set (Fin n → 𝕜)}
    (h : ∀ b ∈ Box, ∃! z, z ∈ X b ∧ F b z = 0) :
    ∃ ζ : P → (Fin n → 𝕜), ∀ b ∈ Box, (ζ b ∈ X b ∧ F b (ζ b) = 0) ∧ ∀ z ∈ X b, F b z = 0 → z = ζ b := by
  classical
  refine ⟨fun b => if hb : b ∈ Box then (h b hb).exists.choose else 0, fun b hb => ?_⟩
  simp only [hb, dite_true]
  refine ⟨(h b hb).exists.choose_spec, fun z hz hFz => ?_⟩
  exact (h b hb).unique ⟨hz, hFz⟩ (h b hb).exists.choose_spec

/-- A Taylor-model bound: `‖g b - p b‖ ≤ ε` and `‖p b‖ ≤ M` on the box give `‖g b‖ ≤ M + ε`. -/
theorem tm_bound {P E : Type*} [SeminormedAddCommGroup E] {Box : Set P} {g p : P → E} {ε M : ℝ}
    (hrem : ∀ b ∈ Box, ‖g b - p b‖ ≤ ε) (hp : ∀ b ∈ Box, ‖p b‖ ≤ M) : ∀ b ∈ Box, ‖g b‖ ≤ M + ε := by
  intro b hb
  calc ‖g b‖ = ‖p b + (g b - p b)‖ := by congr 1; abel
    _ ≤ ‖p b‖ + ‖g b - p b‖ := norm_add_le _ _
    _ ≤ M + ε := add_le_add (hp b hb) (hrem b hb)

end RouteD

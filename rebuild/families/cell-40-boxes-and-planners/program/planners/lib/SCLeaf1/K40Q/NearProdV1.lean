import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

/-!
# `SCLeaf1.K40Q.NearProdV1` (scLeaf1, 2026-12-23): cell 40, inputs 30 / 31, lemmas L1, L2, L3

Page: Pure Mathlib; complex numbers and norms only.
No derivative, no uniqueness, no existence, no count.

* `near_of_prod_core`: if `‖c‖ * ∏ ‖w - a i‖ ≤ del`, then the nearest `a j` has
  `‖c‖ * (‖w - a j‖ * ∏_{i ≠ j} ‖a i - a j‖) ≤ 8 * del` (no separation hypothesis at all);
* `near_of_prod` (L1): with `1 ≤ ‖c‖`, `0 < s` and `s ≤ ‖a i - a j‖` for the six pairs, some `j` has `‖w - a j‖ ≤ 8 * del / s ^ 3`;
  `near_of_prod_fin`: the same for `a : Fin 4 → ℂ` with `∃ j`;
* `near_of_prod_rad`: the form for a checker: lower bounds `S i j` of the six separations and radii `e j` with
  `8 * del ≤ e j * (S_ij * S_kj * S_lj)` (the three separations of `j`); then some `j` has `‖w - a j‖ ≤ e j`;
* `prod_of_root` (L2): from `P(w) = 0`, `‖w‖ ≤ W`, `‖d k‖ ≤ D k` and `P(w) - c * ∏ (w - a i) = d0 + d1 w + d2 w ^ 2 + d3 w ^ 3`
  the hypothesis of L1 with `del = D0 + D1 W + D2 W ^ 2 + D3 W ^ 3`;
* `root_bound` (L3, generic): every root `w` of `w ^ 2 (k0 + w K2) ^ 2 + x ^ 3 (k0 + w K2) ^ 2 + y ^ 3 K3 ^ 2 w ^ 2`
  (the form of `RGC.K40B.Curve.quart_eval`) with `K2 ≠ 0`, `‖k0‖ ≤ ‖K2‖`, `‖K3‖ ≤ ‖K2‖`, `‖x‖ ≤ 1`, `‖y‖ ≤ 1` has `‖w‖ ≤ 3`.
-/

namespace SCLeaf1.K40Q

/-! ## L1 -/

/-- the triangle step: `‖a i - a j‖ ≤ 2 ‖w - a i‖` when `a j` is at least as near to `w` as `a i` -/
theorem sep_le_two {w ai aj : ℂ} (h : ‖w - aj‖ ≤ ‖w - ai‖) : ‖ai - aj‖ ≤ 2 * ‖w - ai‖ := by
  have e : ai - aj = (w - aj) - (w - ai) := by ring
  have t := norm_sub_le (w - aj) (w - ai)
  rw [← e] at t
  linarith

/-- the core when the first point is the nearest -/
theorem core_one {c w a1 a2 a3 a4 : ℂ} {del : ℝ}
    (hP : ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) ≤ del)
    (h2 : ‖w - a1‖ ≤ ‖w - a2‖) (h3 : ‖w - a1‖ ≤ ‖w - a3‖) (h4 : ‖w - a1‖ ≤ ‖w - a4‖) :
    ‖c‖ * (‖w - a1‖ * (‖a2 - a1‖ * ‖a3 - a1‖ * ‖a4 - a1‖)) ≤ 8 * del := by
  have e2 := sep_le_two h2
  have e3 := sep_le_two h3
  have e4 := sep_le_two h4
  have p2 : (0 : ℝ) ≤ 2 * ‖w - a2‖ := by positivity
  have p3 : (0 : ℝ) ≤ 2 * ‖w - a3‖ := by positivity
  have hp : ‖a2 - a1‖ * ‖a3 - a1‖ * ‖a4 - a1‖ ≤ (2 * ‖w - a2‖) * (2 * ‖w - a3‖) * (2 * ‖w - a4‖) :=
    mul_le_mul (mul_le_mul e2 e3 (norm_nonneg _) p2) e4 (norm_nonneg _) (mul_nonneg p2 p3)
  have hq : ‖w - a1‖ * (‖a2 - a1‖ * ‖a3 - a1‖ * ‖a4 - a1‖) ≤ ‖w - a1‖ * ((2 * ‖w - a2‖) * (2 * ‖w - a3‖) * (2 * ‖w - a4‖)) :=
    mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hr := mul_le_mul_of_nonneg_left hq (norm_nonneg c)
  have e : ‖c‖ * (‖w - a1‖ * ((2 * ‖w - a2‖) * (2 * ‖w - a3‖) * (2 * ‖w - a4‖))) =
      8 * (‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖)) := by ring
  linarith

theorem case_one {c w a1 a2 a3 a4 : ℂ} {del : ℝ}
    (hP : ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) ≤ del)
    (h2 : ‖w - a1‖ ≤ ‖w - a2‖) (h3 : ‖w - a1‖ ≤ ‖w - a3‖) (h4 : ‖w - a1‖ ≤ ‖w - a4‖) :
    ‖c‖ * (‖w - a1‖ * (‖a2 - a1‖ * ‖a3 - a1‖ * ‖a4 - a1‖)) ≤ 8 * del :=
  core_one hP h2 h3 h4

theorem case_two {c w a1 a2 a3 a4 : ℂ} {del : ℝ}
    (hP : ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) ≤ del)
    (h1 : ‖w - a2‖ ≤ ‖w - a1‖) (h3 : ‖w - a2‖ ≤ ‖w - a3‖) (h4 : ‖w - a2‖ ≤ ‖w - a4‖) :
    ‖c‖ * (‖w - a2‖ * (‖a1 - a2‖ * ‖a3 - a2‖ * ‖a4 - a2‖)) ≤ 8 * del := by
  have e : ‖c‖ * (‖w - a2‖ * ‖w - a1‖ * ‖w - a3‖ * ‖w - a4‖) = ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) := by ring
  exact core_one (a1 := a2) (a2 := a1) (a3 := a3) (a4 := a4) (by rw [e]; exact hP) h1 h3 h4

theorem case_three {c w a1 a2 a3 a4 : ℂ} {del : ℝ}
    (hP : ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) ≤ del)
    (h1 : ‖w - a3‖ ≤ ‖w - a1‖) (h2 : ‖w - a3‖ ≤ ‖w - a2‖) (h4 : ‖w - a3‖ ≤ ‖w - a4‖) :
    ‖c‖ * (‖w - a3‖ * (‖a1 - a3‖ * ‖a2 - a3‖ * ‖a4 - a3‖)) ≤ 8 * del := by
  have e : ‖c‖ * (‖w - a3‖ * ‖w - a1‖ * ‖w - a2‖ * ‖w - a4‖) = ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) := by ring
  exact core_one (a1 := a3) (a2 := a1) (a3 := a2) (a4 := a4) (by rw [e]; exact hP) h1 h2 h4

theorem case_four {c w a1 a2 a3 a4 : ℂ} {del : ℝ}
    (hP : ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) ≤ del)
    (h1 : ‖w - a4‖ ≤ ‖w - a1‖) (h2 : ‖w - a4‖ ≤ ‖w - a2‖) (h3 : ‖w - a4‖ ≤ ‖w - a3‖) :
    ‖c‖ * (‖w - a4‖ * (‖a1 - a4‖ * ‖a2 - a4‖ * ‖a3 - a4‖)) ≤ 8 * del := by
  have e : ‖c‖ * (‖w - a4‖ * ‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖) = ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) := by ring
  exact core_one (a1 := a4) (a2 := a1) (a3 := a2) (a4 := a3) (by rw [e]; exact hP) h1 h2 h3

/-- **the core of L1**: the nearest of the four points; no separation hypothesis -/
theorem near_of_prod_core {c w a1 a2 a3 a4 : ℂ} {del : ℝ}
    (hP : ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) ≤ del) :
    ‖c‖ * (‖w - a1‖ * (‖a2 - a1‖ * ‖a3 - a1‖ * ‖a4 - a1‖)) ≤ 8 * del ∨
    ‖c‖ * (‖w - a2‖ * (‖a1 - a2‖ * ‖a3 - a2‖ * ‖a4 - a2‖)) ≤ 8 * del ∨
    ‖c‖ * (‖w - a3‖ * (‖a1 - a3‖ * ‖a2 - a3‖ * ‖a4 - a3‖)) ≤ 8 * del ∨
    ‖c‖ * (‖w - a4‖ * (‖a1 - a4‖ * ‖a2 - a4‖ * ‖a3 - a4‖)) ≤ 8 * del := by
  rcases le_total ‖w - a1‖ ‖w - a2‖ with h12 | h21
  · rcases le_total ‖w - a3‖ ‖w - a4‖ with h34 | h43
    · rcases le_total ‖w - a1‖ ‖w - a3‖ with h13 | h31
      · exact Or.inl (case_one hP h12 h13 (h13.trans h34))
      · exact Or.inr (Or.inr (Or.inl (case_three hP h31 (h31.trans h12) h34)))
    · rcases le_total ‖w - a1‖ ‖w - a4‖ with h14 | h41
      · exact Or.inl (case_one hP h12 (h14.trans h43) h14)
      · exact Or.inr (Or.inr (Or.inr (case_four hP h41 (h41.trans h12) h43)))
  · rcases le_total ‖w - a3‖ ‖w - a4‖ with h34 | h43
    · rcases le_total ‖w - a2‖ ‖w - a3‖ with h23 | h32
      · exact Or.inr (Or.inl (case_two hP h21 h23 (h23.trans h34)))
      · exact Or.inr (Or.inr (Or.inl (case_three hP (h32.trans h21) h32 h34)))
    · rcases le_total ‖w - a2‖ ‖w - a4‖ with h24 | h42
      · exact Or.inr (Or.inl (case_two hP h21 (h24.trans h43) h24))
      · exact Or.inr (Or.inr (Or.inr (case_four hP (h42.trans h21) h42 h43)))

/-- from the core inequality of one point to its radius, with one common separation `s` -/
theorem rad_of_sep {cn d n1 n2 n3 del s : ℝ} (hc : 1 ≤ cn) (hd : 0 ≤ d) (hs : 0 < s)
    (h1 : s ≤ n1) (h2 : s ≤ n2) (h3 : s ≤ n3) (h : cn * (d * (n1 * n2 * n3)) ≤ 8 * del) :
    d ≤ 8 * del / s ^ 3 := by
  have q1 : 0 ≤ n1 := hs.le.trans h1
  have q2 : 0 ≤ n2 := hs.le.trans h2
  have hs3 : s * s * s ≤ n1 * n2 * n3 :=
    mul_le_mul (mul_le_mul h1 h2 hs.le q1) h3 hs.le (mul_nonneg q1 q2)
  have e3 : s ^ 3 = s * s * s := by ring
  have hn : 0 ≤ n1 * n2 * n3 := le_trans (mul_pos (mul_pos hs hs) hs).le hs3
  have a : d * (s * s * s) ≤ d * (n1 * n2 * n3) := mul_le_mul_of_nonneg_left hs3 hd
  have b : d * (n1 * n2 * n3) ≤ cn * (d * (n1 * n2 * n3)) := le_mul_of_one_le_left (mul_nonneg hd hn) hc
  rw [le_div_iff₀ (pow_pos hs 3), e3]
  linarith

/-- from the core inequality of one point to its radius, with three lower bounds of the separations -/
theorem rad_of_seps {cn d n1 n2 n3 S1 S2 S3 e del : ℝ} (hc : 1 ≤ cn) (hd : 0 ≤ d)
    (p1 : 0 < S1) (p2 : 0 < S2) (p3 : 0 < S3) (h1 : S1 ≤ n1) (h2 : S2 ≤ n2) (h3 : S3 ≤ n3)
    (he : 8 * del ≤ e * (S1 * S2 * S3)) (h : cn * (d * (n1 * n2 * n3)) ≤ 8 * del) : d ≤ e := by
  have q1 : 0 ≤ n1 := p1.le.trans h1
  have q2 : 0 ≤ n2 := p2.le.trans h2
  have hS : S1 * S2 * S3 ≤ n1 * n2 * n3 :=
    mul_le_mul (mul_le_mul h1 h2 p2.le q1) h3 p3.le (mul_nonneg q1 q2)
  have hS0 : 0 < S1 * S2 * S3 := mul_pos (mul_pos p1 p2) p3
  have hn : 0 ≤ n1 * n2 * n3 := hS0.le.trans hS
  have a : d * (S1 * S2 * S3) ≤ d * (n1 * n2 * n3) := mul_le_mul_of_nonneg_left hS hd
  have b : d * (n1 * n2 * n3) ≤ cn * (d * (n1 * n2 * n3)) := le_mul_of_one_le_left (mul_nonneg hd hn) hc
  exact le_of_mul_le_mul_right (by linarith) hS0

/-- **L1** (`near_of_prod`): four points with all six separations at least `s` -/
theorem near_of_prod {c w a1 a2 a3 a4 : ℂ} {del s : ℝ} (hc : 1 ≤ ‖c‖)
    (hP : ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) ≤ del) (hs : 0 < s)
    (h12 : s ≤ ‖a1 - a2‖) (h13 : s ≤ ‖a1 - a3‖) (h14 : s ≤ ‖a1 - a4‖)
    (h23 : s ≤ ‖a2 - a3‖) (h24 : s ≤ ‖a2 - a4‖) (h34 : s ≤ ‖a3 - a4‖) :
    ‖w - a1‖ ≤ 8 * del / s ^ 3 ∨ ‖w - a2‖ ≤ 8 * del / s ^ 3 ∨ ‖w - a3‖ ≤ 8 * del / s ^ 3 ∨ ‖w - a4‖ ≤ 8 * del / s ^ 3 := by
  have r21 : s ≤ ‖a2 - a1‖ := by rw [norm_sub_rev]; exact h12
  have r31 : s ≤ ‖a3 - a1‖ := by rw [norm_sub_rev]; exact h13
  have r41 : s ≤ ‖a4 - a1‖ := by rw [norm_sub_rev]; exact h14
  have r32 : s ≤ ‖a3 - a2‖ := by rw [norm_sub_rev]; exact h23
  have r42 : s ≤ ‖a4 - a2‖ := by rw [norm_sub_rev]; exact h24
  have r43 : s ≤ ‖a4 - a3‖ := by rw [norm_sub_rev]; exact h34
  rcases near_of_prod_core hP with h | h | h | h
  · exact Or.inl (rad_of_sep hc (norm_nonneg _) hs r21 r31 r41 h)
  · exact Or.inr (Or.inl (rad_of_sep hc (norm_nonneg _) hs h12 r32 r42 h))
  · exact Or.inr (Or.inr (Or.inl (rad_of_sep hc (norm_nonneg _) hs h13 h23 r43 h)))
  · exact Or.inr (Or.inr (Or.inr (rad_of_sep hc (norm_nonneg _) hs h14 h24 h34 h)))

/-- **L1 with `∃ j`** for `a : Fin 4 → ℂ` -/
theorem near_of_prod_fin {c w : ℂ} (a : Fin 4 → ℂ) {del s : ℝ} (hc : 1 ≤ ‖c‖)
    (hP : ‖c‖ * (‖w - a 0‖ * ‖w - a 1‖ * ‖w - a 2‖ * ‖w - a 3‖) ≤ del) (hs : 0 < s)
    (hsep : ∀ i j : Fin 4, i ≠ j → s ≤ ‖a i - a j‖) : ∃ j : Fin 4, ‖w - a j‖ ≤ 8 * del / s ^ 3 := by
  rcases near_of_prod hc hP hs (hsep 0 1 (by decide)) (hsep 0 2 (by decide)) (hsep 0 3 (by decide))
      (hsep 1 2 (by decide)) (hsep 1 3 (by decide)) (hsep 2 3 (by decide)) with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

/-- **L1, radius form for a checker**: `Sij` are lower bounds of `‖a i - a j‖` (`i < j`), `ej` radii with
`8 * del ≤ ej * (product of the three bounds of the separations of j)` -/
theorem near_of_prod_rad {c w a1 a2 a3 a4 : ℂ} {del S12 S13 S14 S23 S24 S34 e1 e2 e3 e4 : ℝ} (hc : 1 ≤ ‖c‖)
    (hP : ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) ≤ del)
    (p12 : 0 < S12) (p13 : 0 < S13) (p14 : 0 < S14) (p23 : 0 < S23) (p24 : 0 < S24) (p34 : 0 < S34)
    (h12 : S12 ≤ ‖a1 - a2‖) (h13 : S13 ≤ ‖a1 - a3‖) (h14 : S14 ≤ ‖a1 - a4‖)
    (h23 : S23 ≤ ‖a2 - a3‖) (h24 : S24 ≤ ‖a2 - a4‖) (h34 : S34 ≤ ‖a3 - a4‖)
    (he1 : 8 * del ≤ e1 * (S12 * S13 * S14)) (he2 : 8 * del ≤ e2 * (S12 * S23 * S24))
    (he3 : 8 * del ≤ e3 * (S13 * S23 * S34)) (he4 : 8 * del ≤ e4 * (S14 * S24 * S34)) :
    ‖w - a1‖ ≤ e1 ∨ ‖w - a2‖ ≤ e2 ∨ ‖w - a3‖ ≤ e3 ∨ ‖w - a4‖ ≤ e4 := by
  have r21 : S12 ≤ ‖a2 - a1‖ := by rw [norm_sub_rev]; exact h12
  have r31 : S13 ≤ ‖a3 - a1‖ := by rw [norm_sub_rev]; exact h13
  have r41 : S14 ≤ ‖a4 - a1‖ := by rw [norm_sub_rev]; exact h14
  have r32 : S23 ≤ ‖a3 - a2‖ := by rw [norm_sub_rev]; exact h23
  have r42 : S24 ≤ ‖a4 - a2‖ := by rw [norm_sub_rev]; exact h24
  have r43 : S34 ≤ ‖a4 - a3‖ := by rw [norm_sub_rev]; exact h34
  rcases near_of_prod_core hP with h | h | h | h
  · exact Or.inl (rad_of_seps hc (norm_nonneg _) p12 p13 p14 r21 r31 r41 he1 h)
  · exact Or.inr (Or.inl (rad_of_seps hc (norm_nonneg _) p12 p23 p24 h12 r32 r42 he2 h))
  · exact Or.inr (Or.inr (Or.inl (rad_of_seps hc (norm_nonneg _) p13 p23 p34 h13 h23 r43 he3 h)))
  · exact Or.inr (Or.inr (Or.inr (rad_of_seps hc (norm_nonneg _) p14 p24 p34 h14 h24 h34 he4 h)))

/-! ## L2 -/

/-- **L2** (`prod_of_root`): the hypothesis of L1 from a root, a bound of the root and bounds of the
coefficients of `P - c * ∏ (X - a i)` -/
theorem prod_of_root {Pw c a1 a2 a3 a4 w d0 d1 d2 d3 : ℂ} {W D0 D1 D2 D3 : ℝ} (hP : Pw = 0) (hw : ‖w‖ ≤ W)
    (h0 : ‖d0‖ ≤ D0) (h1 : ‖d1‖ ≤ D1) (h2 : ‖d2‖ ≤ D2) (h3 : ‖d3‖ ≤ D3)
    (hid : Pw - c * ((w - a1) * (w - a2) * (w - a3) * (w - a4)) = d0 + d1 * w + d2 * w ^ 2 + d3 * w ^ 3) :
    ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) ≤ D0 + D1 * W + D2 * W ^ 2 + D3 * W ^ 3 := by
  have e : c * ((w - a1) * (w - a2) * (w - a3) * (w - a4)) = -(d0 + d1 * w + d2 * w ^ 2 + d3 * w ^ 3) := by
    linear_combination hP - hid
  have hn : ‖c‖ * (‖w - a1‖ * ‖w - a2‖ * ‖w - a3‖ * ‖w - a4‖) = ‖d0 + d1 * w + d2 * w ^ 2 + d3 * w ^ 3‖ := by
    have t := congrArg norm e
    simp only [norm_mul, norm_neg] at t
    exact t
  have t1 := norm_add_le (d0 + d1 * w + d2 * w ^ 2) (d3 * w ^ 3)
  have t2 := norm_add_le (d0 + d1 * w) (d2 * w ^ 2)
  have t3 := norm_add_le d0 (d1 * w)
  have n1 : ‖d1 * w‖ = ‖d1‖ * ‖w‖ := norm_mul _ _
  have n2 : ‖d2 * w ^ 2‖ = ‖d2‖ * ‖w‖ ^ 2 := by rw [norm_mul, norm_pow]
  have n3 : ‖d3 * w ^ 3‖ = ‖d3‖ * ‖w‖ ^ 3 := by rw [norm_mul, norm_pow]
  have m1 : ‖d1‖ * ‖w‖ ≤ D1 * W := mul_le_mul h1 hw (norm_nonneg _) ((norm_nonneg _).trans h1)
  have m2 : ‖d2‖ * ‖w‖ ^ 2 ≤ D2 * W ^ 2 :=
    mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity) ((norm_nonneg _).trans h2)
  have m3 : ‖d3‖ * ‖w‖ ^ 3 ≤ D3 * W ^ 3 :=
    mul_le_mul h3 (pow_le_pow_left₀ (norm_nonneg _) hw 3) (by positivity) ((norm_nonneg _).trans h3)
  rw [hn]
  linarith

/-! ## L3 (generic form) -/

/-- **L3** (generic): a root of the quartic of the two rows (form of `RGC.K40B.Curve.quart_eval`) has norm at most 3 -/
theorem root_bound {k0 K2 K3 x y w : ℂ} (hK2 : K2 ≠ 0) (hk0 : ‖k0‖ ≤ ‖K2‖) (hK3 : ‖K3‖ ≤ ‖K2‖)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hP : w ^ 2 * (k0 + w * K2) ^ 2 + x ^ 3 * (k0 + w * K2) ^ 2 + y ^ 3 * K3 ^ 2 * w ^ 2 = 0) : ‖w‖ ≤ 3 := by
  by_contra hno
  have hr : 3 < ‖w‖ := not_le.mp hno
  have hn0 : 0 < ‖K2‖ := norm_pos_iff.mpr hK2
  -- the factor `k0 + w K2`
  have hu : ‖K2‖ * (‖w‖ - 1) ≤ ‖k0 + w * K2‖ := by
    have t := norm_sub_le (k0 + w * K2) k0
    have e : (k0 + w * K2) - k0 = w * K2 := by ring
    rw [e, norm_mul] at t
    have e2 : ‖K2‖ * (‖w‖ - 1) = ‖w‖ * ‖K2‖ - ‖K2‖ := by ring
    linarith
  -- the factor `w ^ 2 + x ^ 3`
  have hv : ‖w‖ ^ 2 - 1 ≤ ‖w ^ 2 + x ^ 3‖ := by
    have t := norm_sub_le (w ^ 2 + x ^ 3) (x ^ 3)
    have e : (w ^ 2 + x ^ 3) - x ^ 3 = w ^ 2 := by ring
    rw [e, norm_pow, norm_pow] at t
    have : ‖x‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    linarith
  -- the equation of norms
  have eq : (k0 + w * K2) ^ 2 * (w ^ 2 + x ^ 3) = -(y ^ 3 * K3 ^ 2 * w ^ 2) := by linear_combination hP
  have heq : ‖k0 + w * K2‖ ^ 2 * ‖w ^ 2 + x ^ 3‖ = ‖y‖ ^ 3 * ‖K3‖ ^ 2 * ‖w‖ ^ 2 := by
    have t := congrArg norm eq
    simp only [norm_mul, norm_pow, norm_neg] at t
    exact t
  have hup : ‖y‖ ^ 3 * ‖K3‖ ^ 2 * ‖w‖ ^ 2 ≤ ‖K2‖ ^ 2 * ‖w‖ ^ 2 := by
    have a : ‖y‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
    have b : ‖K3‖ ^ 2 ≤ ‖K2‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hK3 2
    have c : ‖y‖ ^ 3 * ‖K3‖ ^ 2 ≤ 1 * ‖K2‖ ^ 2 := mul_le_mul a b (by positivity) zero_le_one
    have d := mul_le_mul_of_nonneg_right c (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2)
    linarith
  have q1 : 4 ≤ (‖w‖ - 1) ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 3)]
  have q2 : 8 ≤ ‖w‖ ^ 2 - 1 := by nlinarith [sq_nonneg (‖w‖ - 3)]
  have hr1 : 0 ≤ ‖K2‖ * (‖w‖ - 1) := mul_nonneg hn0.le (by linarith)
  have hlo : (‖K2‖ * (‖w‖ - 1)) ^ 2 * (‖w‖ ^ 2 - 1) ≤ ‖k0 + w * K2‖ ^ 2 * ‖w ^ 2 + x ^ 3‖ :=
    mul_le_mul (pow_le_pow_left₀ hr1 hu 2) hv (by linarith) (by positivity)
  have key : (‖w‖ - 1) ^ 2 * (‖w‖ ^ 2 - 1) ≤ ‖w‖ ^ 2 := by
    have h := hlo.trans (heq.le.trans hup)
    have e : (‖K2‖ * (‖w‖ - 1)) ^ 2 * (‖w‖ ^ 2 - 1) = ‖K2‖ ^ 2 * ((‖w‖ - 1) ^ 2 * (‖w‖ ^ 2 - 1)) := by ring
    rw [e] at h
    exact le_of_mul_le_mul_left h (pow_pos hn0 2)
  have q3 : 4 * (‖w‖ ^ 2 - 1) ≤ (‖w‖ - 1) ^ 2 * (‖w‖ ^ 2 - 1) := mul_le_mul_of_nonneg_right q1 (by linarith)
  linarith

end SCLeaf1.K40Q

#print axioms SCLeaf1.K40Q.near_of_prod_core
#print axioms SCLeaf1.K40Q.near_of_prod
#print axioms SCLeaf1.K40Q.near_of_prod_fin
#print axioms SCLeaf1.K40Q.near_of_prod_rad
#print axioms SCLeaf1.K40Q.prod_of_root
#print axioms SCLeaf1.K40Q.root_bound

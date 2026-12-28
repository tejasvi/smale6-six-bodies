import Q2SM.SetD

set_option autoImplicit false
set_option linter.all false

/-!
# Q2SM.SetT (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0, `d25 / sigma` small): **THE FINER SET OF ONE LINE IN THE LETTERS WITH THE CUBE ROOT OF `d25 / sigma`**

As `Q2SM.GSet`, with the letters `1 / a2`, `t` (`t^3 = d25 / sigma`), `d35 / sigma`, `d12 t / d25`, `d23 / d25`, `d13 / d35`: they stay of size one and nearly affine when `d25 / sigma` is small and changes by half its size over a box.
* **`GSetT cls L`**;  **`negSet_GSetT`**: the sign partner of the set is the set of the line with the last three letters negated.
Standard axioms only. -/

namespace Q2SM

open C143L1

/-- **the finer set of one line, letters with the cube root** -/
def GSetT (cls : Fin 3) (L : Ln) : Set RG.BK :=
  {b | ∃ (σ ρ2 ρ3 τ : ℝ) (q : ℕ → ℝ) (a2 Pv e s d12 d13 d23 t : ℂ), 0 < σ ∧ σ ^ 3 * ρ2 = 1 ∧ 0 < ρ3 ∧ (∀ i, |q i| ≤ 1) ∧
    (2 ^ 64 * σ = (L.p0 : ℝ) + (L.h0 : ℝ) * q 0 ∧ 2 ^ 64 * (ρ2 - ρ3) = (L.p1 : ℝ) + (L.h1 : ℝ) * q 1 ∧ 2 ^ 64 * (ρ2 * (1 - τ)) = (L.p2 : ℝ) + (L.h2 : ℝ) * q 2) ∧
    MixRows ρ2 ρ3 a2 Pv e s d12 d13 d23 ∧ (wt cls τ).2.2 * Pv = (wt cls τ).1 + (wt cls τ).2.1 * (ρ2 : ℂ) * a2 ∧ (a2 ≠ 0 ∧ e ≠ 0 ∧ s ≠ 0) ∧ t ^ 3 = e / (σ : ℂ) ∧
    (Near L.l0 q a2⁻¹ ∧ Near L.l1 q t ∧ Near L.l2 q (s / (σ : ℂ)) ∧ Near L.l3 q (d12 / e * t) ∧ Near L.l4 q (d23 / e) ∧ Near L.l5 q (d13 / s)) ∧
    b = bkOf ρ2 a2 (-Pv / (ρ3 : ℂ)) e s d12 d13 d23}

theorem neg_memT {cls : Fin 3} {L : Ln} {b : RG.BK} (h : b ∈ GSetT cls L) : K03HG.Cover.negBK b ∈ GSetT cls (negLn L) := by
  obtain ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, d12, d13, d23, t, hσ, h2, h3, hq, hp, hM, hl, hne, ht, ⟨n0, n1, n2, n3, n4, n5⟩, rfl⟩ := h
  refine ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, -d12, -d13, -d23, t, hσ, h2, h3, hq, hp, ?_, hl, hne, ht, ⟨n0, n1, n2, ?_, ?_, ?_⟩, rfl⟩
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM
    exact ⟨m1, m2, by linear_combination m3, by linear_combination m4, by linear_combination m5, by linear_combination -m6⟩
  · rw [neg_div, neg_mul]; exact near_neg n3
  · rw [neg_div]; exact near_neg n4
  · rw [neg_div]; exact near_neg n5

/-- **the sign partner of the set** -/
theorem negSet_GSetT (cls : Fin 3) (L : Ln) : K03HG.Cover.negSet (GSetT cls L) = GSetT cls (negLn L) := by
  ext b
  constructor
  · intro h
    have := neg_memT (show K03HG.Cover.negBK b ∈ GSetT cls L from h)
    rwa [negBK_negBK] at this
  · intro h
    have := neg_memT h
    rw [negLn_negLn] at this
    exact this

end Q2SM

#print axioms Q2SM.negSet_GSetT

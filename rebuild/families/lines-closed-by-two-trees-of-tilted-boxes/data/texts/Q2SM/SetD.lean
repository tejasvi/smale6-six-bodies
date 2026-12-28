import C143L1.MixRowsV1
import C143L1.TileV2
import C143L1.LeafV1
import K03HG.TileCoverV1

set_option autoImplicit false
set_option linter.all false

/-!
# Q2SM.SetD (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **THE FINER SET OF ONE LINE IN LETTERS WITHOUT A QUOTIENT BY sigma**

Parameters `sigma` (`sigma^3 rho2 = 1`), `rho2 - rho3`, `rho2 (1 - tau)` in a box `(p + h q) / 2^64`, `|q| <= 1`, which may begin at `sigma = 0`; the letters `1 / a2`, `d25 / sigma`, `d35 / d25`, `d12 / d25`, `d23 / d25`, `d13 / d25` within the radii of six
affine functions of `q` (coefficients and radii times `2^64`).
* `Lt`, `Ln`, `Near`, **`GSet cls L`**: the blocks `C143L1.bkOf` of the class `cls` (rows `MixRows`, law of `C143L1.wt`) with these parameters and letters;
* `negLn`, **`negSet_GSet`**: the sign partner of the set is the set of the line with the last three letters negated.
Standard axioms only. -/

namespace Q2SM

open C143L1

/-- one letter: an affine function of the three normalized parameters (real part `a`, imaginary part `b`) and its radii, all times `2^64` -/
structure Lt where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  b0 : ℤ
  b1 : ℤ
  b2 : ℤ
  b3 : ℤ
  rr : ℕ
  ri : ℕ

/-- the box of the parameters (centre and half width times `2^64`) and the six letters -/
structure Ln where
  p0 : ℤ
  p1 : ℤ
  p2 : ℤ
  h0 : ℤ
  h1 : ℤ
  h2 : ℤ
  l0 : Lt
  l1 : Lt
  l2 : Lt
  l3 : Lt
  l4 : Lt
  l5 : Lt

/-- the letter `u` lies within the radii of `l` at the normalized parameters `q` -/
def Near (l : Lt) (q : ℕ → ℝ) (u : ℂ) : Prop :=
  |2 ^ 64 * u.re - ((l.a0 : ℝ) + (l.a1 : ℝ) * q 0 + (l.a2 : ℝ) * q 1 + (l.a3 : ℝ) * q 2)| ≤ (l.rr : ℝ) ∧
  |2 ^ 64 * u.im - ((l.b0 : ℝ) + (l.b1 : ℝ) * q 0 + (l.b2 : ℝ) * q 1 + (l.b3 : ℝ) * q 2)| ≤ (l.ri : ℝ)

/-- **the finer set of one line** -/
def GSet (cls : Fin 3) (L : Ln) : Set RG.BK :=
  {b | ∃ (σ ρ2 ρ3 τ : ℝ) (q : ℕ → ℝ) (a2 Pv e s d12 d13 d23 : ℂ), 0 < σ ∧ σ ^ 3 * ρ2 = 1 ∧ 0 < ρ3 ∧ (∀ i, |q i| ≤ 1) ∧
    (2 ^ 64 * σ = (L.p0 : ℝ) + (L.h0 : ℝ) * q 0 ∧ 2 ^ 64 * (ρ2 - ρ3) = (L.p1 : ℝ) + (L.h1 : ℝ) * q 1 ∧ 2 ^ 64 * (ρ2 * (1 - τ)) = (L.p2 : ℝ) + (L.h2 : ℝ) * q 2) ∧
    MixRows ρ2 ρ3 a2 Pv e s d12 d13 d23 ∧ (wt cls τ).2.2 * Pv = (wt cls τ).1 + (wt cls τ).2.1 * (ρ2 : ℂ) * a2 ∧ (a2 ≠ 0 ∧ e ≠ 0 ∧ s ≠ 0) ∧
    (Near L.l0 q a2⁻¹ ∧ Near L.l1 q (e / (σ : ℂ)) ∧ Near L.l2 q (s / e) ∧ Near L.l3 q (d12 / e) ∧ Near L.l4 q (d23 / e) ∧ Near L.l5 q (d13 / e)) ∧
    b = bkOf ρ2 a2 (-Pv / (ρ3 : ℂ)) e s d12 d13 d23}

/-! ## the sign partner -/

def negLt (l : Lt) : Lt := ⟨-l.a0, -l.a1, -l.a2, -l.a3, -l.b0, -l.b1, -l.b2, -l.b3, l.rr, l.ri⟩
/-- the line of the sign partner -/
def negLn (L : Ln) : Ln := { L with l3 := negLt L.l3, l4 := negLt L.l4, l5 := negLt L.l5 }

theorem near_neg {l : Lt} {q : ℕ → ℝ} {u : ℂ} (h : Near l q u) : Near (negLt l) q (-u) := by
  obtain ⟨h1, h2⟩ := h
  unfold Near negLt
  constructor
  · rw [← abs_neg]; refine (le_of_eq ?_).trans h1; congr 1; push_cast; simp only [Complex.neg_re]; ring
  · rw [← abs_neg]; refine (le_of_eq ?_).trans h2; congr 1; push_cast; simp only [Complex.neg_im]; ring

theorem negLt_negLt (l : Lt) : negLt (negLt l) = l := by cases l; simp [negLt]
theorem negLn_negLn (L : Ln) : negLn (negLn L) = L := by cases L; simp [negLn, negLt_negLt]

theorem neg_mem {cls : Fin 3} {L : Ln} {b : RG.BK} (h : b ∈ GSet cls L) : K03HG.Cover.negBK b ∈ GSet cls (negLn L) := by
  obtain ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, d12, d13, d23, hσ, h2, h3, hq, hp, hM, hl, hne, ⟨n0, n1, n2, n3, n4, n5⟩, rfl⟩ := h
  refine ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, -d12, -d13, -d23, hσ, h2, h3, hq, hp, ?_, hl, hne, ⟨n0, n1, n2, ?_, ?_, ?_⟩, rfl⟩
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM
    exact ⟨m1, m2, by linear_combination m3, by linear_combination m4, by linear_combination m5, by linear_combination -m6⟩
  · rw [neg_div]; exact near_neg n3
  · rw [neg_div]; exact near_neg n4
  · rw [neg_div]; exact near_neg n5

theorem negBK_negBK (b : RG.BK) : K03HG.Cover.negBK (K03HG.Cover.negBK b) = b := by cases b; simp [K03HG.Cover.negBK]

/-- **the sign partner of the set** -/
theorem negSet_GSet (cls : Fin 3) (L : Ln) : K03HG.Cover.negSet (GSet cls L) = GSet cls (negLn L) := by
  ext b
  constructor
  · intro h
    have := neg_mem (show K03HG.Cover.negBK b ∈ GSet cls L from h)
    rwa [negBK_negBK] at this
  · intro h
    have := neg_mem h
    rw [negLn_negLn] at this
    exact this

end Q2SM

#print axioms Q2SM.negSet_GSet

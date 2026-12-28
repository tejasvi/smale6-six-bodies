import K40W.AutoV2
import K40W.AutoCubV1
import K40W.SignV1

set_option autoImplicit false

/-!
# `K40W.CubOrdV1` (k40Leaf1, 2026-12-23): the cubic chart in the order `p, q, j` = places of `1, u, v`

* `oP, oQ, oJ`: body data in the order of the chart; `oI`: `1` for the cyclic charts 1, 3, 5, `i` for the others;
* **`GoodO`**: the letters of a datum in that order: `σp ^ 2 (v ^ 2 - u ^ 2) = 1`, `σq ^ 2 (1 - v ^ 2) = 1`, `σj ^ 2 (u ^ 2 - 1) = 1` and the relation; the SAME formulas for all six charts; **`Good.ord`**;
* `drK`: the functions of `K40W.AutoV2` with dyadic squares; `EvC`: what an evaluator has to prove; **`EvC.dr`**: then the conditions of the driver hold; names of the pairs in the order `p, q, j`;
* `dead2C`: test T2 (numbers `F`, `E` of `K40W.SignV1`) for a body-ordered name.
-/

namespace K40W

open K40F K40COV

/-! ## 1. the order of the chart -/

/-- datum at the body with `X = 1` -/
def oP {K : Type} (c : Fin 6) (a1 a2 a3 : K) : K := ![a1, a1, a2, a2, a3, a3] c
/-- datum at the body with `X = u` -/
def oQ {K : Type} (c : Fin 6) (a1 a2 a3 : K) : K := ![a3, a2, a1, a3, a2, a1] c
/-- datum at the body with `X = v` -/
def oJ {K : Type} (c : Fin 6) (a1 a2 a3 : K) : K := ![a2, a3, a3, a1, a1, a2] c
/-- orientation -/
def oI (c : Fin 6) : ℂ := ![Complex.I, 1, Complex.I, 1, Complex.I, 1] c

theorem oP_w (c : Fin 6) (w2 w3 : ℂ) : wP c w2 w3 = oP c 1 w2 w3 := by fin_cases c <;> rfl
theorem oQ_w (c : Fin 6) (w2 w3 : ℂ) : wQ c w2 w3 = oQ c 1 w2 w3 := by fin_cases c <;> rfl
theorem oJ_w (c : Fin 6) (w2 w3 : ℂ) : wJ c w2 w3 = oJ c 1 w2 w3 := by fin_cases c <;> rfl

/-- **the letters of a datum in the order of the chart** -/
structure GoodO (c : Fin 6) (A2 A3 u v α1 α2 α3 σp σq σj : ℂ) : Prop where
  dp : σp ^ 2 * (v ^ 2 - u ^ 2) = 1
  dq : σq ^ 2 * (1 - v ^ 2) = 1
  dj : σj ^ 2 * (u ^ 2 - 1) = 1
  row : oP c α1 α2 α3 * oP c 1 A2 A3 * (oJ c 1 A2 A3 * v ^ 2 - oQ c 1 A2 A3 * u ^ 2) * (u * v) * σp ^ 3 + oQ c α1 α2 α3 * oQ c 1 A2 A3 * (oP c 1 A2 A3 - oJ c 1 A2 A3 * v ^ 2) * v * σq ^ 3 +
    oJ c α1 α2 α3 * oJ c 1 A2 A3 * (oQ c 1 A2 A3 * u ^ 2 - oP c 1 A2 A3) * u * σj ^ 3 = 0

/-- **the letters of a datum give the letters in the order of the chart** -/
theorem Good.ord {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 : ℂ} {f V : ℝ} (g : Good c x y A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 f V) :
    GoodO c A2 A3 u v α1 α2 α3 (oI c * oP c σ1 σ2 σ3) (oI c * oQ c σ1 σ2 σ3) (oI c * oJ c σ1 σ2 σ3) := by
  obtain ⟨d1, d2, d3, row, -, -⟩ := g
  unfold RRr at row
  have I2 := Complex.I_sq
  have I3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * I2
  fin_cases c
  · change σ1 ^ 2 * (u ^ 2 - v ^ 2) = 1 at d1
    change σ2 ^ 2 * (1 ^ 2 - u ^ 2) = 1 at d2
    change σ3 ^ 2 * (v ^ 2 - 1 ^ 2) = 1 at d3
    change (A3 * u ^ 2 - A2 * v ^ 2) * (v * u) * (α1 * σ1 ^ 3) + A2 * (1 ^ 2 - A3 * u ^ 2) * (u * 1) * (α2 * σ2 ^ 3) + A3 * (A2 * v ^ 2 - 1 ^ 2) * (1 * v) * (α3 * σ3 ^ 3) = 0 at row
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (Complex.I * σ1) ^ 2 * (v ^ 2 - u ^ 2) = 1; linear_combination d1 + σ1 ^ 2 * (v ^ 2 - u ^ 2) * I2
    · change (Complex.I * σ3) ^ 2 * (1 - v ^ 2) = 1; linear_combination d3 + σ3 ^ 2 * (1 - v ^ 2) * I2
    · change (Complex.I * σ2) ^ 2 * (u ^ 2 - 1) = 1; linear_combination d2 + σ2 ^ 2 * (u ^ 2 - 1) * I2
    · change α1 * 1 * (A2 * v ^ 2 - A3 * u ^ 2) * (u * v) * (Complex.I * σ1) ^ 3 + α3 * A3 * (1 - A2 * v ^ 2) * v * (Complex.I * σ3) ^ 3 + α2 * A2 * (A3 * u ^ 2 - 1) * u * (Complex.I * σ2) ^ 3 = 0
      linear_combination Complex.I * row + (α1 * (A2 * v ^ 2 - A3 * u ^ 2) * (u * v) * σ1 ^ 3 + α3 * A3 * (1 - A2 * v ^ 2) * v * σ3 ^ 3 + α2 * A2 * (A3 * u ^ 2 - 1) * u * σ2 ^ 3) * I3
  · change σ1 ^ 2 * (v ^ 2 - u ^ 2) = 1 at d1
    change σ2 ^ 2 * (1 ^ 2 - v ^ 2) = 1 at d2
    change σ3 ^ 2 * (u ^ 2 - 1 ^ 2) = 1 at d3
    change (A3 * v ^ 2 - A2 * u ^ 2) * (u * v) * (α1 * σ1 ^ 3) + A2 * (1 ^ 2 - A3 * v ^ 2) * (v * 1) * (α2 * σ2 ^ 3) + A3 * (A2 * u ^ 2 - 1 ^ 2) * (1 * u) * (α3 * σ3 ^ 3) = 0 at row
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (1 * σ1) ^ 2 * (v ^ 2 - u ^ 2) = 1; linear_combination d1
    · change (1 * σ2) ^ 2 * (1 - v ^ 2) = 1; linear_combination d2
    · change (1 * σ3) ^ 2 * (u ^ 2 - 1) = 1; linear_combination d3
    · change α1 * 1 * (A3 * v ^ 2 - A2 * u ^ 2) * (u * v) * (1 * σ1) ^ 3 + α2 * A2 * (1 - A3 * v ^ 2) * v * (1 * σ2) ^ 3 + α3 * A3 * (A2 * u ^ 2 - 1) * u * (1 * σ3) ^ 3 = 0
      linear_combination row
  · change σ1 ^ 2 * (v ^ 2 - 1 ^ 2) = 1 at d1
    change σ2 ^ 2 * (u ^ 2 - v ^ 2) = 1 at d2
    change σ3 ^ 2 * (1 ^ 2 - u ^ 2) = 1 at d3
    change (A3 * v ^ 2 - A2 * 1 ^ 2) * (1 * v) * (α1 * σ1 ^ 3) + A2 * (u ^ 2 - A3 * v ^ 2) * (v * u) * (α2 * σ2 ^ 3) + A3 * (A2 * 1 ^ 2 - u ^ 2) * (u * 1) * (α3 * σ3 ^ 3) = 0 at row
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (Complex.I * σ2) ^ 2 * (v ^ 2 - u ^ 2) = 1; linear_combination d2 + σ2 ^ 2 * (v ^ 2 - u ^ 2) * I2
    · change (Complex.I * σ1) ^ 2 * (1 - v ^ 2) = 1; linear_combination d1 + σ1 ^ 2 * (1 - v ^ 2) * I2
    · change (Complex.I * σ3) ^ 2 * (u ^ 2 - 1) = 1; linear_combination d3 + σ3 ^ 2 * (u ^ 2 - 1) * I2
    · change α2 * A2 * (A3 * v ^ 2 - 1 * u ^ 2) * (u * v) * (Complex.I * σ2) ^ 3 + α1 * 1 * (A2 - A3 * v ^ 2) * v * (Complex.I * σ1) ^ 3 + α3 * A3 * (1 * u ^ 2 - A2) * u * (Complex.I * σ3) ^ 3 = 0
      linear_combination Complex.I * row + (α2 * A2 * (A3 * v ^ 2 - 1 * u ^ 2) * (u * v) * σ2 ^ 3 + α1 * 1 * (A2 - A3 * v ^ 2) * v * σ1 ^ 3 + α3 * A3 * (1 * u ^ 2 - A2) * u * σ3 ^ 3) * I3
  · change σ1 ^ 2 * (u ^ 2 - 1 ^ 2) = 1 at d1
    change σ2 ^ 2 * (v ^ 2 - u ^ 2) = 1 at d2
    change σ3 ^ 2 * (1 ^ 2 - v ^ 2) = 1 at d3
    change (A3 * u ^ 2 - A2 * 1 ^ 2) * (1 * u) * (α1 * σ1 ^ 3) + A2 * (v ^ 2 - A3 * u ^ 2) * (u * v) * (α2 * σ2 ^ 3) + A3 * (A2 * 1 ^ 2 - v ^ 2) * (v * 1) * (α3 * σ3 ^ 3) = 0 at row
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (1 * σ2) ^ 2 * (v ^ 2 - u ^ 2) = 1; linear_combination d2
    · change (1 * σ3) ^ 2 * (1 - v ^ 2) = 1; linear_combination d3
    · change (1 * σ1) ^ 2 * (u ^ 2 - 1) = 1; linear_combination d1
    · change α2 * A2 * (1 * v ^ 2 - A3 * u ^ 2) * (u * v) * (1 * σ2) ^ 3 + α3 * A3 * (A2 - 1 * v ^ 2) * v * (1 * σ3) ^ 3 + α1 * 1 * (A3 * u ^ 2 - A2) * u * (1 * σ1) ^ 3 = 0
      linear_combination row
  · change σ1 ^ 2 * (1 ^ 2 - u ^ 2) = 1 at d1
    change σ2 ^ 2 * (v ^ 2 - 1 ^ 2) = 1 at d2
    change σ3 ^ 2 * (u ^ 2 - v ^ 2) = 1 at d3
    change (A3 * 1 ^ 2 - A2 * u ^ 2) * (u * 1) * (α1 * σ1 ^ 3) + A2 * (v ^ 2 - A3 * 1 ^ 2) * (1 * v) * (α2 * σ2 ^ 3) + A3 * (A2 * u ^ 2 - v ^ 2) * (v * u) * (α3 * σ3 ^ 3) = 0 at row
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (Complex.I * σ3) ^ 2 * (v ^ 2 - u ^ 2) = 1; linear_combination d3 + σ3 ^ 2 * (v ^ 2 - u ^ 2) * I2
    · change (Complex.I * σ2) ^ 2 * (1 - v ^ 2) = 1; linear_combination d2 + σ2 ^ 2 * (1 - v ^ 2) * I2
    · change (Complex.I * σ1) ^ 2 * (u ^ 2 - 1) = 1; linear_combination d1 + σ1 ^ 2 * (u ^ 2 - 1) * I2
    · change α3 * A3 * (1 * v ^ 2 - A2 * u ^ 2) * (u * v) * (Complex.I * σ3) ^ 3 + α2 * A2 * (A3 - 1 * v ^ 2) * v * (Complex.I * σ2) ^ 3 + α1 * 1 * (A2 * u ^ 2 - A3) * u * (Complex.I * σ1) ^ 3 = 0
      linear_combination Complex.I * row + (α3 * A3 * (1 * v ^ 2 - A2 * u ^ 2) * (u * v) * σ3 ^ 3 + α2 * A2 * (A3 - 1 * v ^ 2) * v * σ2 ^ 3 + α1 * 1 * (A2 * u ^ 2 - A3) * u * σ1 ^ 3) * I3
  · change σ1 ^ 2 * (1 ^ 2 - v ^ 2) = 1 at d1
    change σ2 ^ 2 * (u ^ 2 - 1 ^ 2) = 1 at d2
    change σ3 ^ 2 * (v ^ 2 - u ^ 2) = 1 at d3
    change (A3 * 1 ^ 2 - A2 * v ^ 2) * (v * 1) * (α1 * σ1 ^ 3) + A2 * (u ^ 2 - A3 * 1 ^ 2) * (1 * u) * (α2 * σ2 ^ 3) + A3 * (A2 * v ^ 2 - u ^ 2) * (u * v) * (α3 * σ3 ^ 3) = 0 at row
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (1 * σ3) ^ 2 * (v ^ 2 - u ^ 2) = 1; linear_combination d3
    · change (1 * σ1) ^ 2 * (1 - v ^ 2) = 1; linear_combination d1
    · change (1 * σ2) ^ 2 * (u ^ 2 - 1) = 1; linear_combination d2
    · change α3 * A3 * (A2 * v ^ 2 - 1 * u ^ 2) * (u * v) * (1 * σ3) ^ 3 + α1 * 1 * (A3 - A2 * v ^ 2) * v * (1 * σ1) ^ 3 + α2 * A2 * (1 * u ^ 2 - A3) * u * (1 * σ2) ^ 3 = 0
      linear_combination row

/-- **the unknown of a datum is not 0** (the heights are finite) -/
theorem CubAt.u_ne {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 u v : ℂ} {φ V : ℝ} (P : CubAt c x y A2 A3 w2 w3 u v φ V) : u ≠ 0 := by
  have n1 := P.n1; have n2 := P.n2; have n3 := P.n3
  fin_cases c <;> assumption

/-! ## 2. the driver in the order of the chart -/

/-- hand on a square with its numbers as numerals -/
def fcK {A : Type} (n : Nk) (k : Nk → A) : A := fnat n.k fun a => fnat n.X fun b => fnat n.Y fun c => k ⟨a, b, c⟩
theorem fcK_eq {A : Type} (n : Nk) (k : Nk → A) : fcK n k = k n := rfl

/-- **the functions of the driver with dyadic squares**, no moves; `dec`, `stp` free -/
def drK {S : Type} (ev : Nk → Option S → Option (S × ℕ)) (cp : S → S → Bool) (dec : Nk → S → Bool) (stp : Nk → Bool) : Dr Nk S := ⟨cutK, ev, cp, fun n _ => n, dec, stp, fcK⟩

section Run

variable {S : Type}

/-- the letters `σ` belong to a datum at the point `(u, v)` of the chart -/
def DatO (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 α1 α2 α3 u v : ℂ) (σ : Sig) : Prop :=
  GoodO c A2 A3 u v α1 α2 α3 σ.σ1 σ.σ2 σ.σ3 ∧ RealNum x y s b2 b3 σ.φ σ.V σ.t ∧ (σ.f = σ.φ ∨ σ.f = -σ.φ) ∧ u ≠ 0 ∧
    ∃ τ1 τ2 τ3 : ℂ, σ.σ1 = oI c * oP c τ1 τ2 τ3 ∧ σ.σ2 = oI c * oQ c τ1 τ2 τ3 ∧ σ.σ3 = oI c * oJ c τ1 τ2 τ3 ∧ Good c x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 σ.f σ.V

/-- **what the evaluator has to prove** at one point of the parameters: for all letters of a datum in the node the approximations are valid and the pair of the letters is not in the dead set -/
structure EvC (ev : Nk → Option S → Option (S × ℕ)) (cp : S → S → Bool) (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 L α1 α2 α3 : ℂ) (lam : S → Lam) : Prop where
  cp1 : ∀ l l', cp l l' = true → 0 < ((lam l').l1 * (starRingEnd ℂ) (lam l).l1).re
  cp2 : ∀ l l', cp l l' = true → 0 < ((lam l').l2 * (starRingEnd ℂ) (lam l).l2).re
  cp3 : ∀ l l', cp l l' = true → 0 < ((lam l').l3 * (starRingEnd ℂ) (lam l).l3).re
  ev : ∀ n o l k, ev n o = some (l, k) → ∀ u κ r : ℂ, regK n u → Reg c w2 w3 L u κ r → ∀ σ : Sig, DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u (L * r) σ →
    (near (lam l).l1 ((L * r) ^ 2 - u ^ 2) ∧ near (lam l).l2 (1 - (L * r) ^ 2) ∧ near (lam l).l3 (u ^ 2 - 1)) ∧ k.testBit (pairOf (lam l) σ) = false

variable {ev : Nk → Option S → Option (S × ℕ)} {cp : S → S → Bool} {dec : Nk → S → Bool} {stp : Nk → Bool} {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L α1 α2 α3 : ℂ} {lam : S → Lam}

/-- **the specification of the evaluator gives the conditions of the driver** -/
theorem EvC.dr (H : EvC ev cp c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 lam) :
    DrOk (drK ev cp dec stp) (fun n (q : Pt c w2 w3 L) => regK n q.1.1) (fun q σ => DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 q.1.1 (L * q.1.2.2) σ)
      (fun l q => near (lam l).l1 ((L * q.1.2.2) ^ 2 - q.1.1 ^ 2) ∧ near (lam l).l2 (1 - (L * q.1.2.2) ^ 2) ∧ near (lam l).l3 (q.1.1 ^ 2 - 1)) (fun l _ σ => pairOf (lam l) σ) := by
  refine ⟨fun n q hq => regK_cut n q.1.1 hq, fun n o l k he q hq σ hσ => H.ev n o l k he q.1.1 q.1.2.1 q.1.2.2 hq q.2 σ hσ, fun l l' q hc hv hv' σ hg => ?_, fun n _ q hq => hq, fun n k => rfl⟩
  have g' := hg.1
  have e1 := sb_compat g'.dp hv.1 hv'.1 (H.cp1 l l' hc)
  have e2 := sb_compat g'.dq hv.2.1 hv'.2.1 (H.cp2 l l' hc)
  have e3 := sb_compat g'.dj hv.2.2 hv'.2.2 (H.cp3 l l' hc)
  show pairOf (lam l) σ = pairOf (lam l') σ
  unfold pairOf
  rw [e1, e2, e3]

/-- **a pair with a relation that is not 0 is dead**, names in the order of the chart -/
theorem dead_of_relO {l : Lam} {σ : Sig} {u v ρp ρq ρj : ℂ} (g : GoodO c A2 A3 u v α1 α2 α3 σ.σ1 σ.σ2 σ.σ3) (r1 : RootOf l.l1 (v ^ 2 - u ^ 2) ρp) (r2 : RootOf l.l2 (1 - v ^ 2) ρq) (r3 : RootOf l.l3 (u ^ 2 - 1) ρj)
    {i : Fin 4} (h : oP c α1 α2 α3 * oP c 1 A2 A3 * (oJ c 1 A2 A3 * v ^ 2 - oQ c 1 A2 A3 * u ^ 2) * (u * v) * ρp +
      sgn (e2of i) * (oQ c α1 α2 α3 * oQ c 1 A2 A3 * (oP c 1 A2 A3 - oJ c 1 A2 A3 * v ^ 2) * v * ρq) + sgn (e3of i) * (oJ c α1 α2 α3 * oJ c 1 A2 A3 * (oQ c 1 A2 A3 * u ^ 2 - oP c 1 A2 A3) * u * ρj) ≠ 0) :
    pairOf l σ ≠ i := by
  intro hi
  refine h ?_
  rw [← hi, e2_pairOf, e3_pairOf, ← sgn_mul, ← sgn_mul]
  have k := g.row
  rw [r1 _ g.dp, r2 _ g.dq, r3 _ g.dj] at k
  linear_combination sgn (sb l.l1 σ.σ1) * k - (oP c α1 α2 α3 * oP c 1 A2 A3 * (oJ c 1 A2 A3 * v ^ 2 - oQ c 1 A2 A3 * u ^ 2) * (u * v) * ρp) * sgn_sq (sb l.l1 σ.σ1)

end Run

end K40W

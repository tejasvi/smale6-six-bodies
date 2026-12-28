import SCLeaf1.K40Q.SharpV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `SCLeaf1.K40Q.SharpV2` (scLeaf1, 2026-12-23): `wFn` = `SCLeaf1.K40Q.Sh.wF` with the number `n` of Newton steps as an argument
(same proof; `wF` = `wFn` with `n = 3`). For small discs (from the box check of the cell) and boxes where three steps do not reach the natural size.
-/

namespace SCLeaf1.K40Q.Sh

open K40W K40W.Flt PT PT.L35 RGC.K40B.Curve

variable {A : Type}

/-- **sharpening with `n` Newton steps** -/
def wFn (B : MBox) (b2 b3 : Bool) (a1 a2 c1 c2 r n : ℕ) (K : FR → Option A) : Option A :=
  coefF B b2 b3 fun k4 k3 k2 k1 k0 => cstF a1 a2 c1 c2 20 fun w0 =>
    nwF k4 k3 k2 k1 k0 64 n w0 (r * 2 ^ 44) fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K

theorem wF_eq (B : MBox) (b2 b3 : Bool) (a1 a2 c1 c2 r : ℕ) (K : FR → Option A) : wF B b2 b3 a1 a2 c1 c2 r K = wFn B b2 b3 a1 a2 c1 c2 r 3 K := rfl

theorem wFn_ok {B : MBox} {b2 b3 : Bool} {a1 a2 c1 c2 r n : ℕ} {K : FR → Option A} {z : A} (h : wFn B b2 b3 a1 a2 c1 c2 r n K = some z) :
    ∃ W : FR, K W = some z ∧ ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
      RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 → ‖w2 - cstV a1 a2 c1 c2 20‖ ≤ (r : ℝ) / 2 ^ 20 →
      Rg y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0 := by
  unfold wFn at h
  obtain ⟨k4, k3, k2, k1, k0, h, HC⟩ := coefF_ok h
  obtain ⟨w0, h, H0⟩ := cstF_ok h
  obtain ⟨W, en, h, HN⟩ := nwF_ok _ h
  obtain ⟨Wf, hK, HS⟩ := slkF_ok h
  refine ⟨Wf, hK, fun p w2 w3 hL hC hd => ?_⟩
  -- the points of the statement
  let P := {q : Pnt × ℂ × ℂ // RowL (kapP (B.S q.1) ^ 2) (Kc b2 (B.S q.1)) (Kc b3 (B.S q.1)) q.2.1 q.2.2 ∧
    RowC ((B.X q.1 ^ 2 : ℝ) : ℂ) ((B.Y q.1 ^ 2 : ℝ) : ℂ) q.2.1 q.2.2 ∧ ‖q.2.1 - cstV a1 a2 c1 c2 20‖ ≤ (r : ℝ) / 2 ^ 20}
  let π : P → Pnt := fun q => q.1.1
  have hμ : ∀ q : P, Mo y ((π q).mu) := fun q => (π q).mo
  obtain ⟨G4, G3, G2, G1, G0⟩ := HC π
  have Gw := H0 (fun q : P => (π q).mu) hμ
  have hroot : ∀ q : P, qv (C4f B b2 (π q)) (C3f B b2 (π q)) (C2f B b2 b3 (π q)) (C1f B b2 (π q)) (C0f B (π q)) q.1.2.1 = 0 :=
    fun q => rows_qv q.2.1 q.2.2.1
  have hb : ∀ q : P, ‖q.1.2.1 - cstV a1 a2 c1 c2 20‖ * 2 ^ 64 ≤ ((r * 2 ^ 44 : ℕ) : ℝ) := fun q => by
    have d := q.2.2.2
    have e : ((r * 2 ^ 44 : ℕ) : ℝ) = (r : ℝ) / 2 ^ 20 * 2 ^ 64 := by push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right d (by positivity)
  obtain ⟨N, GN, hN⟩ := HN (fun q : P => (π q).mu) hμ _ _ _ _ _ _ (fun q => q.1.2.1) G4 G3 G2 G1 G0 Gw hroot hb
  have Gf := HS (fun q : P => (π q).mu) hμ N (fun q => q.1.2.1) GN fun q => by
    have t := hN q
    have e : (en : ℝ) * 2 ^ W.q / 2 ^ 64 ≤ ((en * 2 ^ W.q / 2 ^ 64 + 1 : ℕ) : ℝ) := by
      have := div_le_succ (en * 2 ^ W.q) (2 ^ 64) (by positivity)
      push_cast at this ⊢
      linarith
    have t' : ‖q.1.2.1 - N q‖ * 2 ^ W.q ≤ (en : ℝ) * 2 ^ W.q / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right t (by positivity : (0 : ℝ) ≤ 2 ^ W.q)
      linarith
    linarith
  exact Gf ⟨(p, w2, w3), hL, hC, hd⟩

end SCLeaf1.K40Q.Sh

#print axioms SCLeaf1.K40Q.Sh.wFn_ok

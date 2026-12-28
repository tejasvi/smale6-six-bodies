import DomK1G.G2Id16V1
import C147TB.ChartCkV1

/-!
# DomK1G.G2Id16CkV1: the SIXTEEN numbers in c147bk1's doubly scaled charts over base chart Ck
(powers of k (3, 0, 0, 0, -2): `u0 = S W^3 X0`, `u4 = X4`, the rest as chart Ik; 57 of the 109 packs).  For `S : C147T3.SD C147TB.cfCk` with `S.e0 = 2 m`:
**`canon_G2_16Ck`**: `NKDSharp3.HGenG.can16 ρ u = valsG2b (ex16Ck m S.n1 S.A S.B) (xG2 S.e0 S.n1 ρ) (S.zz ρ u)`.  Standard axioms only.
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace DomK1G.G2

open DomK1G.GG2b DomK1G.GC NKDSharp3.HMod JR4K.BIG C147TB C147T3
open FFarGap1.ZFBoxPhi (xm)

/-- the 16 exponent triples in `(V, K, j)` for base chart Ck (order of `NKDSharp3.HGenG.can16`); `e0 = 2 m` -/
def ex16Ck (m n1 : ℕ) (A B : ℕ → ℤ) : List (ℤ × ℤ × ℤ) :=
  [(B 0 - m, A 0, 3), (B 1 + m, A 1, -3), (B 2 + m, A 2, 3), (B 3 + m, n1 + A 3, 3), (B 4, A 4, 0),
   (B 5, A 5, 0), (B 6, A 6, 0), (B 7, A 7, 0), (B 8, A 8, 0), (B 9, A 9, 0),
   (-(2 * m : ℤ), 0, 0), (-(2 * m : ℤ), 0, -6), (-(2 * m : ℤ), -(n1 : ℤ), -6),
   (B 0 + B 1, A 0 + A 1, 0), (B 0 + B 2, A 0 + A 2, 6), (B 0 + B 3, n1 + A 0 + A 3, 6)]

/-- **the sixteen numbers of the doubly scaled chart Ck** -/
theorem canon_G2_16Ck (S : SD cfCk) (m : ℕ) (hm : S.e0 = 2 * m) (ρ : Fin 3 → ℝ) (hρ : ρ ∈ okM) (u : Fin 10 → ℂ) :
    NKDSharp3.HGenG.can16 ρ u = valsG2b (ex16Ck m S.n1 S.A S.B) (xG2 S.e0 S.n1 ρ) (S.zz ρ u) := by
  obtain ⟨hV, hK, hj, hρ0, hρ1, hρ2, hSv, hM, hC, hW⟩ := facts S.e0 S.n1 m ρ hm S.he0 S.hn1 hρ
  set V := rz S.e0 ρ with hVd
  set K := rk S.n1 ρ with hKd
  set j := Real.sqrt (rt (1 / 3) ρ) with hjd
  have hx0 : xG2 S.e0 S.n1 ρ 0 = V := rfl
  have hx1 : xG2 S.e0 S.n1 ρ 1 = K := rfl
  have hx2 : xG2 S.e0 S.n1 ρ 2 = j := rfl
  have hV0 : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have hK0 : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  have hj0 : (j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj.ne'
  have hzz : ∀ i, S.zz ρ u i = ((K : ℂ) ^ S.A i * (V : ℂ) ^ S.B i)⁻¹ * xCk (cfCk.Eq ρ) u i := fun i => rfl
  have hE : ∀ i, cfCk.Eq ρ i = scE ((sq1 ρ : ℝ) : ℂ) ((rz 1 ρ : ℝ) : ℂ) ((cc ρ : ℝ) : ℂ) ((rt (1 / 3) ρ : ℝ) : ℂ) i := by
    intro i; simp [CF2.Eq, cfCk]
  simp only [NKDSharp3.HGenG.can16, valsG2b, ex16Ck, ea, List.getD_cons_zero, List.getD_cons_succ, xm_eq, hx0, hx1, hx2, List.cons.injEq]
  simp only [hzz, xCk, hE, scE, hSv, hM, hC, hW]
  push_cast
  rw [hρ0, hρ1, hρ2]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    simp only [zpow_add₀ hV0, zpow_add₀ hK0, zpow_add₀ hj0, zpow_sub₀ hV0, zpow_sub₀ hK0, zpow_neg, zpow_natCast, zpow_ofNat, zpow_zero, mul_one, one_mul] <;>
    field_simp <;> (try ring) <;> (try (rw [show ((m : ℤ) * 2) = ((m * 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]))

end DomK1G.G2

#print axioms DomK1G.G2.canon_G2_16Ck

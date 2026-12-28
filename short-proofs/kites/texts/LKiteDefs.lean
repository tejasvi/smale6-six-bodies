import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # LKiteDefs: the inputs 34, 36, 37, 38 and 39 (diagram 88, the four bodies form a kite): the last statements, and every definition that they use, over Mathlib alone

THE LAST STATEMENTS:
* `DegB2.DegKiteCoreN`                                                         (input 34, this is the input itself)
* `R3W5.PK4EENeN` and `R3W5.PK4EEEqN`                                          (input 36, by the lemma `R3W5.r3w5_of_pk4N` of the full proof, which is not here)
* `C127CensusGlue.NormMx .. -> False` and `C127CensusGlue.NormOO .. -> False`  (inputs 37 and 38; the inputs are `exists c, CensusHiMx c /\ EndLoMx c` and `exists c, CensusHiOO c /\ EndLoOO c`)
* `DC66.PK4A3NPCX`, with the condition of order four `DC66.T4D`                (input 39, by `DC66.r3a3_of_pk4A3X` and three lemmas before it in the full proof, which are not here)
Every definition is copied WORD FOR WORD from the Lean text of the module that holds it in the full proof, in the SAME namespace, under the SAME name. No theorem. Changed against the texts, and nothing else:
* `import` lines: only `import Mathlib`;
* `open` lines: only the namespaces that exist here and that the definitions use;
* comments and theorems of the files are not copied (doc strings of the copied definitions are). -/

-- ### Class127ComplexDziobek_v1 (text Class127ComplexDziobek_v1.lean,
--     sha256 da709262e3815f02)

namespace Smale6AllMasses.Class127Dziobek

/-- Order-0 complex 4-body central configuration core (`M4 * lam = 1` normalization). -/
structure Complex4BodyCore (m : Fin 4 -> Real) (Z W : Fin 4 -> Complex)
    (P : Fin 4 -> Fin 4 -> Complex) : Prop where
  hm_pos : forall k : Fin 4, 0 < m k
  hp_sym : forall i j : Fin 4, P i j = P j i
  hdist : forall i j : Fin 4, Not (i = j) -> P i j ^ 2 * (Z i - Z j) * (W i - W j) = 1
  hfz : forall i : Fin 4,
    ((m i : Complex) * Z i -
      Finset.univ.sum (fun j : Fin 4 =>
        if j = i then (0 : Complex)
        else (m i : Complex) * (m j : Complex) * P i j ^ 3 * (Z i - Z j))) = 0
  hfw : forall i : Fin 4,
    ((m i : Complex) * W i -
      Finset.univ.sum (fun j : Fin 4 =>
        if j = i then (0 : Complex)
        else (m i : Complex) * (m j : Complex) * P i j ^ 3 * (W i - W j))) = 0

/-- Total complex K4 potential energy `sum_{0 <= i < j <= 3} m_i m_j P_{ij}`. -/
def k4CoreEnergy (m : Fin 4 -> Real) (P : Fin 4 -> Fin 4 -> Complex) : Complex :=
  ((m 0 * m 1 : Real) : Complex) * P 0 1 +
  ((m 0 * m 2 : Real) : Complex) * P 0 2 +
  ((m 0 * m 3 : Real) : Complex) * P 0 3 +
  ((m 1 * m 2 : Real) : Complex) * P 1 2 +
  ((m 1 * m 3 : Real) : Complex) * P 1 3 +
  ((m 2 * m 3 : Real) : Complex) * P 2 3

end Smale6AllMasses.Class127Dziobek

-- ### Class127AllPSubleadingKernelTorque_v1 (text Class127AllPSubleadingKernelTorque_v1.lean,
--     sha256 5d21c811dd9cfced)

namespace Smale6AllMasses.Class127Dziobek

/-- Exact linearized K4 Z-force row `i : Fin 4` (with `dp_ij` eliminated via the linearized
pair-distance equation `dp_ij = -(1/2) * P_ij^3 * ((dz_i - dz_j)(W_i - W_j) + (Z_i - Z_j)(dw_i - dw_j))`). -/
noncomputable def K4LinRowZ (m : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (dz dw : Fin 4 -> Complex) (i : Fin 4) : Complex :=
  (m i : Complex) * dz i -
    Finset.univ.sum (fun j : Fin 4 =>
      if j = i then (0 : Complex)
      else (m i : Complex) * (m j : Complex) *
        (P i j ^ 3 * (dz i - dz j) -
          (3 / 2 : Complex) * P i j ^ 5 *
            ((dz i - dz j) * (W i - W j) + (Z i - Z j) * (dw i - dw j)) * (Z i - Z j)))

/-- Exact linearized K4 W-force row `i : Fin 4`. -/
noncomputable def K4LinRowW (m : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (dz dw : Fin 4 -> Complex) (i : Fin 4) : Complex :=
  (m i : Complex) * dw i -
    Finset.univ.sum (fun j : Fin 4 =>
      if j = i then (0 : Complex)
      else (m i : Complex) * (m j : Complex) *
        (P i j ^ 3 * (dw i - dw j) -
          (3 / 2 : Complex) * P i j ^ 5 *
            ((dz i - dz j) * (W i - W j) + (Z i - Z j) * (dw i - dw j)) * (W i - W j)))

end Smale6AllMasses.Class127Dziobek

-- ### Class127ComplexKiteRigidityAndT1_v1 (text Class127ComplexKiteRigidityAndT1_v1.lean,
--     sha256 9f72554e9be7aaba)

namespace Smale6AllMasses.Class127Dziobek

/-- Conjugate-symmetric complex 4-body central configuration core (`m = ![m0, m0, m2, m3]`):
bodies `(0, 1)` form a conjugate pair with `Im Z_0 != 0`, bodies `(2, 3)` lie on the real axis,
and `(W, P)` share the reflection symmetry `W_1 = conj W_0`, `W_2, W_3 in R`,
`P_12 = conj P_02`, `P_13 = conj P_03`. Note that `Z_2, Z_3` may have either sign. -/
structure ComplexKiteSym (m0 m2 m3 : Real) (Z W : Fin 4 -> Complex)
    (P : Fin 4 -> Fin 4 -> Complex) : Prop where
  hm0 : 0 < m0
  hm2 : 0 < m2
  hm3 : 0 < m3
  hcore : Complex4BodyCore (![m0, m0, m2, m3]) Z W P
  hZ1 : Z 1 = starRingEnd Complex (Z 0)
  hZ0im : Not ((Z 0).im = 0)
  hZ2im : (Z 2).im = 0
  hZ3im : (Z 3).im = 0
  hW1 : W 1 = starRingEnd Complex (W 0)
  hW2im : (W 2).im = 0
  hW3im : (W 3).im = 0
  hP12 : P 1 2 = starRingEnd Complex (P 0 2)
  hP13 : P 1 3 = starRingEnd Complex (P 0 3)

end Smale6AllMasses.Class127Dziobek

-- ### Class127ComplexKiteAntiphaseOOAndRealityChain_v1 (text Class127ComplexKiteAntiphaseOOAndRealityChain_v1.lean,
--     sha256 1baa4e935252c46c)

namespace Smale6AllMasses.Class127Dziobek

/-- Exact pair cubic `D3U` term `-(15/8) P^7 u^3 + (9/2) P^5 a c u` (`u = a W + c Z`),
matching `C127T3.d3uPair`. -/
noncomputable def k4D3UPair (Z W P a c : Complex) : Complex :=
  -(15 / 8 : Complex) * P ^ 7 * (a * W + c * Z) ^ 3 +
    (9 / 2 : Complex) * P ^ 5 * a * c * (a * W + c * Z)

/-- Exact core-level cubic `T3` constant `K_core(m, Z, W, dz, dw, b, P)`, matching `C127T3.c6K`. -/
noncomputable def k4CoreT3K (m : Fin 4 -> Real) (Z W dz dw b : Fin 4 -> Complex)
    (P : Fin 4 -> Fin 4 -> Complex) : Complex :=
  -(1 / 2 : Complex) *
    (((m 0 * m 1 : Real) : Complex) * k4D3UPair (Z 0 - Z 1) (W 0 - W 1) (P 0 1) (dz 0 - dz 1) (dw 0 - dw 1) +
     ((m 0 * m 2 : Real) : Complex) * k4D3UPair (Z 0 - Z 2) (W 0 - W 2) (P 0 2) (dz 0 - dz 2) (dw 0 - dw 2) +
     ((m 0 * m 3 : Real) : Complex) * k4D3UPair (Z 0 - Z 3) (W 0 - W 3) (P 0 3) (dz 0 - dz 3) (dw 0 - dw 3) +
     ((m 1 * m 2 : Real) : Complex) * k4D3UPair (Z 1 - Z 2) (W 1 - W 2) (P 1 2) (dz 1 - dz 2) (dw 1 - dw 2) +
     ((m 1 * m 3 : Real) : Complex) * k4D3UPair (Z 1 - Z 3) (W 1 - W 3) (P 1 3) (dz 1 - dz 3) (dw 1 - dw 3) +
     ((m 2 * m 3 : Real) : Complex) * k4D3UPair (Z 2 - Z 3) (W 2 - W 3) (P 2 3) (dz 2 - dz 3) (dw 2 - dw 3)) -
  (9 / 8 : Complex) *
    (b 0 * dz 0 ^ 2 / Z 0 + b 1 * dz 1 ^ 2 / Z 1 + b 2 * dz 2 ^ 2 / Z 2 + b 3 * dz 3 ^ 2 / Z 3)

end Smale6AllMasses.Class127Dziobek

-- ### C127AsmCoreD2_c116L_v1 (text C127AsmCoreD2_c116L_v1.lean,
--     sha256 badfbfe8d629417e)

namespace C127Asm

open Smale6AllMasses.Class127Dziobek

/-- Universal HolderE at the core (`HoldK4_127` with `k4CoreEnergy`). -/
def HoldC (m4 : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℂ) : Prop :=
  0 < (k4CoreEnergy m4 P).re ∧
    (m4 0 * m4 1 + m4 0 * m4 2 + m4 0 * m4 3 + m4 1 * m4 2 + m4 1 * m4 3 + m4 2 * m4 3) ^ 3 <
      (m4 0 + m4 1 + m4 2 + m4 3) * (k4CoreEnergy m4 P).re ^ 3

/-- Real-conjugate core (`RConj127`). -/
def RConjC (Z W : Fin 4 → ℂ) (c : ℂ) : Prop := ∀ k, W k = c * starRingEnd ℂ (Z k)

/-- Real pair coefficients (`RealP127`). -/
def RealPC (P : Fin 4 → Fin 4 → ℂ) : Prop :=
  (P 0 1).im = 0 ∧ (P 0 2).im = 0 ∧ (P 0 3).im = 0 ∧ (P 1 2).im = 0 ∧ (P 1 3).im = 0 ∧ (P 2 3).im = 0

end C127Asm

-- ### C127AsmCxKite_c116L_v1 (text C127AsmCxKite_c116L_v1.lean,
--     sha256 ec7b398bc0c9bcd6)

namespace C127Asm

open Smale6AllMasses.Class127Dziobek

/-- Conjugate-symmetric complex kite (the shape of `t1_conj_sym_kite_classification`). -/
def KiteCore (mv : Fin 4 → ℝ) (Z : Fin 4 → ℂ) : Prop :=
  mv 0 = mv 1 ∧ Z 1 = starRingEnd ℂ (Z 0) ∧ (Z 0).im ≠ 0 ∧ 0 < (Z 2).re ∧ (Z 2).im = 0 ∧ 0 < (Z 3).re ∧ (Z 3).im = 0

/-- `Σ_k m_k a_k y_k`. -/
def PsumK (mv a : Fin 4 → ℝ) (y : Fin 4 → ℂ) : ℂ :=
  ((mv 0 * a 0 : ℝ) : ℂ) * y 0 + ((mv 1 * a 1 : ℝ) : ℂ) * y 1 + ((mv 2 * a 2 : ℝ) : ℂ) * y 2 + ((mv 3 * a 3 : ℝ) : ℂ) * y 3

/-- The T1 data of the kite classification: square roots `y` (kite-symmetric), signs `α`, `β`, and the T1 relation. -/
def KiteT1Core (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (α β : Fin 4 → ℝ) (mu : ℝ) : Prop :=
  (∀ k, y k ^ 2 * Z k = 1) ∧ y 1 = starRingEnd ℂ (y 0) ∧ (y 2).im = 0 ∧ (y 3).im = 0 ∧
    (∀ k, α k = 1 ∨ α k = -1) ∧ (∀ k, β k = 1 ∨ β k = -1) ∧
    PsumK mv α y * (mu : ℂ) + Complex.I * PsumK mv β y = 0

/-- Residue 1: co-phase Even-Even with `P_sum = Q_sum = 0`. -/
def ResEE (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (α β : Fin 4 → ℝ) : Prop :=
  α 0 = α 1 ∧ β 0 = β 1 ∧ PsumK mv α y = 0 ∧ PsumK mv β y = 0 ∧ α 0 * β 0 = α 2 * β 2 ∧ α 0 * β 0 = α 3 * β 3

/-- Residue 3: non-co-phase Odd-Odd on the quadratic. -/
def ResOO (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (α β : Fin 4 → ℝ) : Prop :=
  α 0 = -α 1 ∧ β 0 = -β 1 ∧
    (mv 2 * α 2 * (y 2).re + mv 3 * α 3 * (y 3).re) * (mv 2 * β 2 * (y 2).re + mv 3 * β 3 * (y 3).re) +
      4 * mv 0 ^ 2 * α 0 * β 0 * (y 0).im ^ 2 = 0 ∧
    ¬ (α 0 * β 0 = α 2 * β 2 ∧ α 0 * β 0 = α 3 * β 3)

end C127Asm

-- ### C127AsmKiteWire_c116L_v1 (text C127AsmKiteWire_c116L_v1.lean,
--     sha256 ba6214f6d181229a)

namespace C127Asm

open Smale6AllMasses.Class127Dziobek

/-- The first ResEE regime: `0 ≤ A0 C0 ∧ (A0 ≠ 0 ∨ C0 ≠ 0)` (gauged core `Z'`, `W'`). -/
def EEReg1 (mv : Fin 4 → ℝ) (Z' W' y : Fin 4 → ℂ) (α : Fin 4 → ℝ) : Prop :=
  0 ≤ (2 * mv 0 * α 0 * (W' 0 * y 0).re + mv 2 * α 2 * (W' 2).re * (y 2).re + mv 3 * α 3 * (W' 3).re * (y 3).re) *
      (2 * mv 0 * α 0 * (y 0 / Z' 0).re + mv 2 * α 2 * ((y 2).re / (Z' 2).re) + mv 3 * α 3 * ((y 3).re / (Z' 3).re)) ∧
    ((2 * mv 0 * α 0 * (W' 0 * y 0).re + mv 2 * α 2 * (W' 2).re * (y 2).re + mv 3 * α 3 * (W' 3).re * (y 3).re) ≠ 0 ∨
      (2 * mv 0 * α 0 * (y 0 / Z' 0).re + mv 2 * α 2 * ((y 2).re / (Z' 2).re) + mv 3 * α 3 * ((y 3).re / (Z' 3).re)) ≠ 0)

end C127Asm

-- ### C127AsmKiteV6_c116L_v1 (text C127AsmKiteV6_c116L_v1.lean,
--     sha256 cc9c2de3347d3183)

namespace C127Asm

open Smale6AllMasses.Class127Dziobek

/-- The same-sign axial ResEE regime (`s_k = α_k Re y_k`). -/
def EERegSS (y : Fin 4 → ℂ) (α : Fin 4 → ℝ) : Prop :=
  0 < (α 0 * (y 0).re) * (α 2 * (y 2).re) ∧ 0 < (α 0 * (y 0).re) * (α 3 * (y 3).re)

/-- The sign-invariant WsubP regime. -/
def EEReg2S (W' y : Fin 4 → ℂ) (α : Fin 4 → ℝ) : Prop :=
  (W' 0).re ≤ (W' 2).re ∧ (W' 0).re ≤ (W' 3).re ∧ (α 0 * (y 0).re) * (α 2 * (y 2).re) < 0 ∧
    (α 0 * (y 0).re) * (α 3 * (y 3).re) < 0

end C127Asm

-- ### C127AsmKiteMOSkel_c116L_v1 (text C127AsmKiteMOSkel_c116L_v1.lean,
--     sha256 7240a88b70780a40)

namespace C127Asm

open Smale6AllMasses.Class127Dziobek

/-- ResMixed, branch 1 (`α0 = α1`, `β0 = -β1`), with the ResMixed curve. -/
def ResMixedB1 (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (α β : Fin 4 → ℝ) : Prop :=
  (α 0 = α 1 ∧ β 0 = -β 1 ∧ mv 2 * β 2 * (y 2).re + mv 3 * β 3 * (y 3).re = 0) ∧
    mv 2 ^ 2 * (Z 3).re = mv 3 ^ 2 * (Z 2).re

end C127Asm

-- ### C127AsmKitePK4_c116L_v1 (text C127AsmKitePK4_c116L_v1.lean,
--     sha256 1b77a335508943d5)

namespace C127Asm

open Smale6AllMasses.Class127Dziobek

/-- The kite K4 mass vector `![mv 0, mv 0, mv 2, mv 3]`. -/
noncomputable def k42mv (mv : Fin 4 → ℝ) : Fin 4 → ℝ := ![mv 0, mv 0, mv 2, mv 3]

/-- `2 mv0 γ0 Im y0` (`Q_im`, `P_im`, `T_b`). -/
noncomputable def k42Qim (mv : Fin 4 → ℝ) (y : Fin 4 → ℂ) (γ : Fin 4 → ℝ) : ℝ := 2 * mv 0 * γ 0 * (y 0).im

/-- `2 mv0 γ0 Re y0 + mv2 γ2 Re y2 + mv3 γ3 Re y3` (`P_re`, `Q_re`). -/
noncomputable def k42Pre (mv : Fin 4 → ℝ) (y : Fin 4 → ℂ) (γ : Fin 4 → ℝ) : ℝ :=
  2 * mv 0 * γ 0 * (y 0).re + mv 2 * γ 2 * (y 2).re + mv 3 * γ 3 * (y 3).re

/-- `mv2 γ2 Re y2 + mv3 γ3 Re y3` (`S_a`). -/
noncomputable def k42Sa (mv : Fin 4 → ℝ) (y : Fin 4 → ℂ) (γ : Fin 4 → ℝ) : ℝ :=
  mv 2 * γ 2 * (y 2).re + mv 3 * γ 3 * (y 3).re

/-- Forcing vector `B` for Mixed branch 1. -/
noncomputable def k42BpB1 (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (α β : Fin 4 → ℝ) : Fin 4 → ℂ := fun k =>
  if k = 0 ∨ k = 1 then
    (k42mv mv k : ℂ) * (((k42Qim mv y β * α k : ℝ) : ℂ) + Complex.I * ((k42Pre mv y α * β k : ℝ) : ℂ)) * (y k / Z k)
  else
    (k42mv mv k : ℂ) * ((k42Qim mv y β * α k : ℝ) : ℂ) * (y k / Z k)

/-- Forcing vector `C` for Mixed branch 1. -/
noncomputable def k42CpB1 (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (α β : Fin 4 → ℝ) : Fin 4 → ℂ := fun k =>
  if k = 0 ∨ k = 1 then 0
  else
    (k42mv mv k : ℂ) * ((k42Pre mv y α * β k : ℝ) : ℂ) * (y k / Z k)

/-- Forcing vector `B` for ResOO. -/
noncomputable def k42BpOO (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (α β : Fin 4 → ℝ) : Fin 4 → ℂ := fun k =>
  if k = 0 ∨ k = 1 then
    (k42mv mv k : ℂ) * (-Complex.I * ((k42Qim mv y β * α k : ℝ) : ℂ)) * (y k / Z k)
  else
    (k42mv mv k : ℂ) * ((k42Sa mv y α * β k : ℝ) : ℂ) * (y k / Z k)

/-- Forcing vector `C` for ResOO. -/
noncomputable def k42CpOO (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (α β : Fin 4 → ℝ) : Fin 4 → ℂ := fun k =>
  if k = 0 ∨ k = 1 then
    (k42mv mv k : ℂ) * (-Complex.I * ((k42Sa mv y α * β k : ℝ) : ℂ)) * (y k / Z k)
  else
    (k42mv mv k : ℂ) * ((-(k42Qim mv y β * α k) : ℝ) : ℂ) * (y k / Z k)

/-- The mass-only angle ratio (Mixed branches). -/
def K42Angle (mv : Fin 4 → ℝ) (Z : Fin 4 → ℂ) : Prop :=
  ((Z 0).re - (Z 2).re) / (Z 0).im * (mv 2 ^ 3 + mv 3 ^ 3 + 2 * mv 0 * mv 3 ^ 2) =
    ((Z 0).re - (Z 3).re) / (Z 0).im * (mv 2 ^ 3 + mv 3 ^ 3 + 2 * mv 0 * mv 2 ^ 2)

/-- Pure-K4 `H = 0` data with forcing vectors `B`, `C`. -/
def K42HData (mv : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (B C : Fin 4 → ℂ) : Prop :=
  ∃ dzB dwB dzC dwC : Fin 4 → ℂ,
    dzB 2 = 0 ∧ dzC 2 = 0 ∧
    (∀ i : Fin 4, K4LinRowZ (k42mv mv) Z W P dzB dwB i = 0) ∧
    (∀ i : Fin 4, K4LinRowW (k42mv mv) Z W P dzB dwB i = B i) ∧
    (∀ i : Fin 4, K4LinRowZ (k42mv mv) Z W P dzC dwC i = 0) ∧
    (∀ i : Fin 4, K4LinRowW (k42mv mv) Z W P dzC dwC i = C i) ∧
    (B 0 * dzB 0 + B 1 * dzB 1 + B 2 * dzB 2 + B 3 * dzB 3).re =
      (C 0 * dzC 0 + C 1 * dzC 1 + C 2 * dzC 2 + C 3 * dzC 3).re ∧
    (B 0 * dzC 0 + B 1 * dzC 1 + B 2 * dzC 2 + B 3 * dzC 3).re = 0

end C127Asm

-- ### C127AsmKiteK43_c116L_v1 (text C127AsmKiteK43_c116L_v1.lean,
--     sha256 9f9af2fe212d47a9)

namespace C127Asm

open Smale6AllMasses.Class127Dziobek

/-- The number `A0`. -/
noncomputable def kA0 (mv : Fin 4 → ℝ) (W' y : Fin 4 → ℂ) (α : Fin 4 → ℝ) : ℝ :=
  2 * mv 0 * α 0 * (W' 0 * y 0).re + mv 2 * α 2 * (W' 2).re * (y 2).re + mv 3 * α 3 * (W' 3).re * (y 3).re

/-- The number `C0`. -/
noncomputable def kC0 (mv : Fin 4 → ℝ) (Z' y : Fin 4 → ℂ) (α : Fin 4 → ℝ) : ℝ :=
  2 * mv 0 * α 0 * (y 0 / Z' 0).re + mv 2 * α 2 * ((y 2).re / (Z' 2).re) + mv 3 * α 3 * ((y 3).re / (Z' 3).re)

/-- The excluded degenerate cases of ResEE. -/
def EEDeg43 (mv : Fin 4 → ℝ) (Z' W' y : Fin 4 → ℂ) (α : Fin 4 → ℝ) : Prop :=
  ((α 0 * (y 0).re) * (α 2 * (y 2).re) < 0 ∧ (α 0 * (y 0).re) * (α 3 * (y 3).re) < 0 ∧ kC0 mv Z' y α = 0) ∨
  (kA0 mv W' y α = 0 ∧ kC0 mv Z' y α = 0 ∧ ((W' 0).re ≤ (W' 2).re ∨ (W' 0).re ≤ (W' 3).re ∨ (W' 0).re ≤ 0)) ∨
  (0 < (α 0 * (y 0).re) * (α 2 * (y 2).re) ∧ (α 0 * (y 0).re) * (α 3 * (y 3).re) < 0 ∧ (Z' 3).re ≤ (Z' 2).re ∧
    kC0 mv Z' y α = 0) ∨
  ((α 0 * (y 0).re) * (α 2 * (y 2).re) < 0 ∧ 0 < (α 0 * (y 0).re) * (α 3 * (y 3).re) ∧ (Z' 2).re ≤ (Z' 3).re ∧
    kC0 mv Z' y α = 0)

/-- The equal-mass polynomial regime (`K0` from any solution `(dz0, dw0)` of the forced K4 system). -/
def EEPolyReg (mv : Fin 4 → ℝ) (M4 E4 : ℝ) (Z' W' y : Fin 4 → ℂ) (α : Fin 4 → ℝ) (P' : Fin 4 → Fin 4 → ℂ) : Prop :=
  ∀ dz0 dw0 : Fin 4 → ℂ, dz0 2 = 0 →
    (∀ i : Fin 4, K4LinRowZ (k42mv mv) Z' W' P' dz0 dw0 i = 0) →
    (∀ i : Fin 4, K4LinRowW (k42mv mv) Z' W' P' dz0 dw0 i = ((k42mv mv i * α i : ℝ) : ℂ) * (y i / Z' i)) →
    (kA0 mv W' y α ≤ 0 ∧ kC0 mv Z' y α ≤ 0 ∧ (kA0 mv W' y α < 0 ∨ kC0 mv Z' y α < 0) ∧
      (M4 ^ 2 * (-(k4CoreT3K (k42mv mv) Z' W' dz0 dw0 (fun k => ((k42mv mv k * α k : ℝ) : ℂ) * (y k / Z' k))
          P').re) - 10800 * (-kA0 mv W' y α)) ^ 3 < 5467500 * M4 ^ 2 * (-kC0 mv Z' y α) ^ 3 ∧
      64 * E4 ^ 3 * (-(k4CoreT3K (k42mv mv) Z' W' dz0 dw0 (fun k => ((k42mv mv k * α k : ℝ) : ℂ) * (y k / Z' k))
          P').re) ≤ 3 * (-kA0 mv W' y α) * M4 ^ 3 + 3 * (-kC0 mv Z' y α) * E4 * M4 ^ 2) ∨
    (0 ≤ kA0 mv W' y α ∧ 0 ≤ kC0 mv Z' y α ∧ (0 < kA0 mv W' y α ∨ 0 < kC0 mv Z' y α) ∧
      (M4 ^ 2 * (k4CoreT3K (k42mv mv) Z' W' dz0 dw0 (fun k => ((k42mv mv k * α k : ℝ) : ℂ) * (y k / Z' k))
          P').re - 10800 * kA0 mv W' y α) ^ 3 < 5467500 * M4 ^ 2 * kC0 mv Z' y α ^ 3 ∧
      64 * E4 ^ 3 * (k4CoreT3K (k42mv mv) Z' W' dz0 dw0 (fun k => ((k42mv mv k * α k : ℝ) : ℂ) * (y k / Z' k))
          P').re ≤ 3 * kA0 mv W' y α * M4 ^ 3 + 3 * kC0 mv Z' y α * E4 * M4 ^ 2)

end C127Asm

-- ### C127AsmKitePK4C_c116L_v1 (text C127AsmKitePK4C_c116L_v1.lean,
--     sha256 1a1ccb49554e1421)

namespace C127Asm

open Smale6AllMasses.Class127Dziobek

/-- Not a real kite: not (all pair coefficients real and `W = c conj Z` for some `c`). -/
def NonRealKite (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) : Prop :=
  ¬ (RealPC P ∧ ∃ c : ℂ, RConjC Z W c)

end C127Asm

-- ### C127CensusGlue_c116L_v1 (text C127CensusGlue_c116L_v1.lean,
--     sha256 7e7b5ad377aef437)

namespace C127CensusGlue

open Smale6AllMasses.Class127Dziobek C127Asm

/-- The normalized OO antecedents (first disjunct, `b > 0`). -/
def NormOO (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (al be : Fin 4 -> Real) (mu : Real) : Prop :=
  0 < mu /\ mv 0 = 1 /\ mv 1 = 1 /\ Z 2 = 1 /\ 0 < (Z 0).im /\
  KiteCore mv Z /\ HoldC mv P /\ NonRealKite Z W P /\ ComplexKiteSym 1 (mv 2) (mv 3) Z W P /\
  KiteT1Core mv Z y al be mu /\ ResOO mv Z y al be /\
  (al 0 * be 0 * al 2 * be 2 = 1 /\ al 0 * be 0 * al 3 * be 3 = -1) /\
  K42HData mv Z W P (k42BpOO mv Z y al be) (k42CpOO mv Z y al be)

/-- The normalized Mx antecedents (B1, `m3 < m2`, `b > 0`). -/
def NormMx (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (al be : Fin 4 -> Real) (mu : Real) : Prop :=
  0 < mu /\ mv 0 = 1 /\ mv 1 = 1 /\ Z 2 = 1 /\ mv 3 < mv 2 /\ 0 < (Z 0).im /\
  KiteCore mv Z /\ HoldC mv P /\ NonRealKite Z W P /\ ComplexKiteSym 1 (mv 2) (mv 3) Z W P /\
  KiteT1Core mv Z y al be mu /\ ResMixedB1 mv Z y al be /\ K42Angle mv Z /\
  K42HData mv Z W P (k42BpB1 mv Z y al be) (k42CpB1 mv Z y al be)

end C127CensusGlue

-- ### GBC127C1KiteFieldsV1 (text GBC127C1KiteFieldsV1.lean,
--     sha256 0ea6d15727631a7e)

namespace GBC127C1

open C127CensusGlue

/-- Census part of the normalized OO residue: no datum with `c <= m2`. -/
def CensusHiOO (c : Real) : Prop :=
  forall (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (al be : Fin 4 -> Real) (mu : Real), NormOO mv Z W P y al be mu -> c <= mv 2 -> False

/-- End part of the normalized OO residue: no datum with `m2 < c`. -/
def EndLoOO (c : Real) : Prop :=
  forall (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (al be : Fin 4 -> Real) (mu : Real), NormOO mv Z W P y al be mu -> mv 2 < c -> False

/-- Census part of the normalized Mx residue: no datum with `c <= m2`. -/
def CensusHiMx (c : Real) : Prop :=
  forall (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (al be : Fin 4 -> Real) (mu : Real), NormMx mv Z W P y al be mu -> c <= mv 2 -> False

/-- End part of the normalized Mx residue: no datum with `m2 < c`. -/
def EndLoMx (c : Real) : Prop :=
  forall (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (al be : Fin 4 -> Real) (mu : Real), NormMx mv Z W P y al be mu -> mv 2 < c -> False

end GBC127C1

-- ### DegB2.CoreV1 (text DegB2_CoreV1.lean,
--     sha256 d24b0744f713456a)

namespace DegB2

open Smale6AllMasses.Class127Dziobek C127Asm

/-- The kite `dT1` functional. -/
noncomputable def kiteB (mv : Fin 4 → ℝ) (y : Fin 4 → ℂ) (al be : Fin 4 → ℝ) (mu : ℝ) : Fin 4 → ℂ :=
  fun k => ((mv k : ℝ) : ℂ) * y k ^ 3 * (((mu * al k : ℝ) : ℂ) + Complex.I * ((be k : ℝ) : ℂ))

/-- Gauge-free nondegeneracy of the K4 core relative to the functional `b`. -/
def NondegFree (mv : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (b : Fin 4 → ℂ) : Prop :=
  ∀ dz dw : Fin 4 → ℂ, (∀ i, K4LinRowZ mv Z W P dz dw i = 0) → (∀ i, K4LinRowW mv Z W P dz dw i = 0) →
    b 0 * dz 0 + b 1 * dz 1 + b 2 * dz 2 + b 3 * dz 3 = 0 →
    ∃ κ : ℂ, ∀ i, dz i = κ * Z i ∧ dw i = -(κ * W i)

/-- **DegKiteCoreN** (the statement of input 34): normalized HoldC conj-symmetric kite cores
with a T1 datum are nondegenerate relative to the kite `dT1` functional. -/
def DegKiteCoreN : Prop :=
  ∀ (mv : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (y : Fin 4 → ℂ) (al be : Fin 4 → ℝ) (mu : ℝ),
    0 < mu → mv 0 = 1 → mv 1 = 1 → Z 2 = 1 → 0 < (Z 0).im →
    KiteCore mv Z → HoldC mv P → NonRealKite Z W P → ComplexKiteSym 1 (mv 2) (mv 3) Z W P →
    KiteT1Core mv Z y al be mu → NondegFree mv Z W P (kiteB mv y al be mu)

end DegB2

-- ### R3A3RedV1 (text R3A3RedV1.lean,
--     sha256 543c8c4aefdcce05)

namespace R3A3

open Smale6AllMasses.Class127Dziobek C127Asm

/-- The body of `OO50Reg` on pure K4 data (`m4s := mv`, `Z' := Z`, `W' := W`, `P' := P`). -/
def OO50K (mv : Fin 4 -> Real) (M4 s4 E4 : Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (y : Fin 4 -> Complex) (alpha beta : Fin 4 -> Real) : Prop :=
      let eps : Real := alpha 0 * beta 0
      let m4s : Fin 4 -> Real := mv
      let m4v' : Fin 4 -> Real := ![m4s 0, m4s 0, m4s 2, m4s 3]
      let Z' : Fin 4 -> Complex := Z
      let W' : Fin 4 -> Complex := W
      let P' : Fin 4 -> Fin 4 -> Complex := P
      let b0 : Fin 4 -> Complex := fun k =>
        if k = 0 \/ k = 1 then
          ((m4v' k * alpha k : Real) : Complex) * (-Complex.I) * (y k / Z' k)
        else
          ((m4v' k * (-eps * alpha k) : Real) : Complex) * (y k / Z' k)
      let A : Real := 2 * m4s 0 * alpha 0 * (W' 0 * y 0).im +
        eps * (m4s 2 * alpha 2 * (W' 2).re * (y 2).re + m4s 3 * alpha 3 * (W' 3).re * (y 3).re)
      let C : Real := 2 * m4s 0 * alpha 0 * (y 0 / Z' 0).im +
        eps * (m4s 2 * alpha 2 * ((y 2).re / (Z' 2).re) + m4s 3 * alpha 3 * ((y 3).re / (Z' 3).re))
      let cr : Real := E4 * M4 ^ (Inv.inv ((3 : Nat) : Real)) / s4
      let P_cr : Real := 22 - 3 * cr
      let Q_cr : Real := 9 * (cr - 1)
      forall dz0 dw0 : Fin 4 -> Complex,
        dz0 2 = 0 ->
        (forall i : Fin 4, K4LinRowZ m4v' Z' W' P' dz0 dw0 i = 0) ->
        (forall i : Fin 4, K4LinRowW m4v' Z' W' P' dz0 dw0 i = b0 i) ->
        let K0 : Real := (k4CoreT3K m4v' Z' W' dz0 dw0 b0 P').re
        let K : Real := -K0
        ((0 <= A /\ 0 <= C /\ K <= 0 /\ (0 < A \/ 0 < C \/ K < 0)) \/
         (A <= 0 /\ C <= 0 /\ 0 <= K /\ (A < 0 \/ C < 0 \/ 0 < K))) \/
        ((A <= 0 /\ C <= 0 /\ (A < 0 \/ C < 0) /\
          (M4 ^ 2 * (-K) - 10800 * (-A)) ^ 3 < 5467500 * M4 ^ 2 * (-C) ^ 3 /\
          64 * E4 ^ 3 * (-K) <= 3 * (-A) * M4 ^ 3 + 3 * (-C) * E4 * M4 ^ 2) \/
         (0 <= A /\ 0 <= C /\ (0 < A \/ 0 < C) /\
          (M4 ^ 2 * K - 10800 * A) ^ 3 < 5467500 * M4 ^ 2 * C ^ 3 /\
          64 * E4 ^ 3 * K <= 3 * A * M4 ^ 3 + 3 * C * E4 * M4 ^ 2)) \/
        (cr <= 31 / 12 /\
         ((A <= 0 /\ C <= 0 /\ (A < 0 \/ C < 0) /\
           64 * (Q_cr ^ 2 * M4 ^ 2 * (-K) - 3 * (-A) * P_cr ^ 2) ^ 3 <= 27 * Q_cr ^ 2 * M4 ^ 2 * (-C) ^ 3 * P_cr ^ 4) \/
          (0 <= A /\ 0 <= C /\ (0 < A \/ 0 < C) /\
           64 * (Q_cr ^ 2 * M4 ^ 2 * K - 3 * A * P_cr ^ 2) ^ 3 <= 27 * Q_cr ^ 2 * M4 ^ 2 * C ^ 3 * P_cr ^ 4))) \/
        (cr <= 31 / 12 /\ 0 < |A| /\
         Q_cr ^ 2 * M4 ^ 2 * |C| ^ 3 <= 64 * |A| ^ 3 * P_cr ^ 2 /\
         27 * Q_cr ^ 2 * M4 ^ 2 * |C| ^ 3 * P_cr ^ 4 <= 64 * (3 * |A| * P_cr ^ 2 - Q_cr ^ 2 * M4 ^ 2 * |K|) ^ 3)

/-- the antiphase right-hand side `b0` on pure K4 data. -/
noncomputable def b0K (mv : Fin 4 -> Real) (Z y : Fin 4 -> Complex) (alpha beta : Fin 4 -> Real) : Fin 4 -> Complex :=
  fun k =>
    if k = 0 \/ k = 1 then
      (((![mv 0, mv 0, mv 2, mv 3] : Fin 4 -> Real) k * alpha k : Real) : Complex) * (-Complex.I) * (y k / Z k)
    else
      (((![mv 0, mv 0, mv 2, mv 3] : Fin 4 -> Real) k * (-(alpha 0 * beta 0) * alpha k) : Real) : Complex) *
        (y k / Z k)

/-- The explicit `H = 0` solution of the gauged K4 system with right-hand side `b0`. -/
def HSol (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (alpha beta : Fin 4 -> Real) : Prop :=
  exists dz0 dw0 : Fin 4 -> Complex, dz0 2 = 0 /\
    (forall i : Fin 4, K4LinRowZ ![mv 0, mv 0, mv 2, mv 3] Z W P dz0 dw0 i = 0) /\
    (forall i : Fin 4, K4LinRowW ![mv 0, mv 0, mv 2, mv 3] Z W P dz0 dw0 i = b0K mv Z y alpha beta i) /\
    b0K mv Z y alpha beta 0 * dz0 0 + b0K mv Z y alpha beta 1 * dz0 1 + b0K mv Z y alpha beta 2 * dz0 2 +
      b0K mv Z y alpha beta 3 * dz0 3 = 0

/-- second elementary symmetric function of four masses. -/
def e2 (mv : Fin 4 -> Real) : Real :=
  mv 0 * mv 1 + mv 0 * mv 2 + mv 0 * mv 3 + mv 1 * mv 2 + mv 1 * mv 3 + mv 2 * mv 3

end R3A3

-- ### R3W5RedV1 (text R3W5RedV1.lean,
--     sha256 4de70eaea3a5e6e9)

namespace R3W5

open Smale6AllMasses.Class127Dziobek C127Asm

/-- The body of `EERegSOS` on pure K4 data (`mvK := mv`, `M4`, `s4`, `E4 := Re k4Energy0` as arguments). -/
def EERegSOSK (mv : Fin 4 -> Real) (M4 s4 E4 : Real) (Z W y : Fin 4 -> Complex) (alpha : Fin 4 -> Real) : Prop :=
  E4 * M4 ^ (Inv.inv ((3 : Nat) : Real)) / s4 ≤ 31 / 12 ∧
    (2 * mv 0 * alpha 0 * (W 0 * y 0).re +
        mv 2 * alpha 2 * (W 2).re * (y 2).re +
        mv 3 * alpha 3 * (W 3).re * (y 3).re) ≠ 0 ∧
    5 ^ 3 * (9 * (E4 * M4 ^ (Inv.inv ((3 : Nat) : Real)) / s4 - 1)) ^ 2 * M4 ^ 2 *
      |2 * mv 0 * alpha 0 * (y 0 / Z 0).re +
        mv 2 * alpha 2 * ((y 2).re / (Z 2).re) +
        mv 3 * alpha 3 * ((y 3).re / (Z 3).re)| ^ 3 ≤
    28 ^ 3 * (22 - 3 * (E4 * M4 ^ (Inv.inv ((3 : Nat) : Real)) / s4)) ^ 2 *
      |2 * mv 0 * alpha 0 * (W 0 * y 0).re +
        mv 2 * alpha 2 * (W 2).re * (y 2).re +
        mv 3 * alpha 3 * (W 3).re * (y 3).re| ^ 3

/-- The condition `hA0` on pure K4 data. -/
def EE49A0eqK (mv : Fin 4 -> Real) (W y : Fin 4 -> Complex) (alpha : Fin 4 -> Real) : Prop :=
      let m4s : Fin 4 -> Real := mv
      let W' : Fin 4 -> Complex := W
      2 * m4s 0 * alpha 0 * (W' 0 * y 0).re +
        m4s 2 * alpha 2 * (W' 2).re * (y 2).re + m4s 3 * alpha 3 * (W' 3).re * (y 3).re = 0

/-- The condition `hC0` on pure K4 data. -/
def EE49C0eqK (mv : Fin 4 -> Real) (Z y : Fin 4 -> Complex) (alpha : Fin 4 -> Real) : Prop :=
      let m4s : Fin 4 -> Real := mv
      let Z' : Fin 4 -> Complex := Z
      2 * m4s 0 * alpha 0 * (y 0 / Z' 0).re +
        m4s 2 * alpha 2 * ((y 2).re / (Z' 2).re) + m4s 3 * alpha 3 * ((y 3).re / (Z' 3).re) = 0

/-- The condition `hK0_ne` on pure K4 data. -/
def EE49K0NeK (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (alpha : Fin 4 -> Real) : Prop :=
      let m4s : Fin 4 -> Real := mv
      let m4v' : Fin 4 -> Real := ![m4s 0, m4s 0, m4s 2, m4s 3]
      let Z' : Fin 4 -> Complex := Z
      let W' : Fin 4 -> Complex := W
      let P' : Fin 4 -> Fin 4 -> Complex := P
      let b0 : Fin 4 -> Complex := fun k => ((m4v' k * alpha k : Real) : Complex) * (y k / Z' k)
      forall dz0 dw0 : Fin 4 -> Complex,
        dz0 2 = 0 ->
        (forall i : Fin 4, K4LinRowZ m4v' Z' W' P' dz0 dw0 i = 0) ->
        (forall i : Fin 4, K4LinRowW m4v' Z' W' P' dz0 dw0 i = b0 i) ->
        Not ((k4CoreT3K m4v' Z' W' dz0 dw0 b0 P').re = 0)

/-- The all-mass pin case on pure K4 data. -/
def EE49PinK (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (alpha : Fin 4 -> Real) : Prop :=
  EE49A0eqK mv W y alpha ∧ EE49C0eqK mv Z y alpha ∧ EE49K0NeK mv Z W P y alpha

/-- The K0-sign condition `hreg` for `m0 != m5` on pure K4 data. -/
def EE49SignK (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (alpha : Fin 4 -> Real) : Prop :=
      let m4s : Fin 4 -> Real := mv
      let m4v' : Fin 4 -> Real := ![m4s 0, m4s 0, m4s 2, m4s 3]
      let Z' : Fin 4 -> Complex := Z
      let W' : Fin 4 -> Complex := W
      let P' : Fin 4 -> Fin 4 -> Complex := P
      let b0 : Fin 4 -> Complex := fun k => ((m4v' k * alpha k : Real) : Complex) * (y k / Z' k)
      let A0 : Real := 2 * m4s 0 * alpha 0 * (W' 0 * y 0).re +
        m4s 2 * alpha 2 * (W' 2).re * (y 2).re + m4s 3 * alpha 3 * (W' 3).re * (y 3).re
      let C0 : Real := 2 * m4s 0 * alpha 0 * (y 0 / Z' 0).re +
        m4s 2 * alpha 2 * ((y 2).re / (Z' 2).re) + m4s 3 * alpha 3 * ((y 3).re / (Z' 3).re)
      forall dz0 dw0 : Fin 4 -> Complex,
        dz0 2 = 0 ->
        (forall i : Fin 4, K4LinRowZ m4v' Z' W' P' dz0 dw0 i = 0) ->
        (forall i : Fin 4, K4LinRowW m4v' Z' W' P' dz0 dw0 i = b0 i) ->
        let K0 : Real := (k4CoreT3K m4v' Z' W' dz0 dw0 b0 P').re
        (0 <= A0 * K0 /\ (Not (A0 = 0) \/ Not (K0 = 0))) \/
        (C0 * K0 <= 0 /\ (Not (C0 = 0) \/ Not (K0 = 0)))

/-- The condition `hcr_ub` on pure K4 data. -/
def EE49CrUbK (M4 s4 E4 : Real) : Prop :=
      let cr : Real := E4 * M4 ^ (Inv.inv ((3 : Nat) : Real)) / s4
      cr <= 31 / 12

/-- The condition `hdom` on pure K4 data. -/
def EE49DomK (mv : Fin 4 -> Real) (M4 s4 E4 : Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (y : Fin 4 -> Complex) (alpha : Fin 4 -> Real) : Prop :=
      let m4s : Fin 4 -> Real := mv
      let m4v' : Fin 4 -> Real := ![m4s 0, m4s 0, m4s 2, m4s 3]
      let Z' : Fin 4 -> Complex := Z
      let W' : Fin 4 -> Complex := W
      let P' : Fin 4 -> Fin 4 -> Complex := P
      let b0 : Fin 4 -> Complex := fun k => ((m4v' k * alpha k : Real) : Complex) * (y k / Z' k)
      let A0 : Real := 2 * m4s 0 * alpha 0 * (W' 0 * y 0).re +
        m4s 2 * alpha 2 * (W' 2).re * (y 2).re + m4s 3 * alpha 3 * (W' 3).re * (y 3).re
      let cr : Real := E4 * M4 ^ (Inv.inv ((3 : Nat) : Real)) / s4
      forall dz0 dw0 : Fin 4 -> Complex,
        dz0 2 = 0 ->
        (forall i : Fin 4, K4LinRowZ m4v' Z' W' P' dz0 dw0 i = 0) ->
        (forall i : Fin 4, K4LinRowW m4v' Z' W' P' dz0 dw0 i = b0 i) ->
        let K0 : Real := (k4CoreT3K m4v' Z' W' dz0 dw0 b0 P').re
        (Not (A0 = 0) \/ Not (K0 = 0)) /\
        405 * (cr - 1) ^ 2 * M4 ^ 2 * |K0| <= 6 * (22 - 3 * cr) ^ 2 * |A0|

/-- The body of `EE50Reg` on pure K4 data (`beta` is not read by it). -/
def EE50K (mv : Fin 4 -> Real) (M4 s4 E4 : Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (y : Fin 4 -> Complex) (alpha : Fin 4 -> Real) : Prop :=
      let m4s : Fin 4 -> Real := mv
      let m4v' : Fin 4 -> Real := ![m4s 0, m4s 0, m4s 2, m4s 3]
      let Z' : Fin 4 -> Complex := Z
      let W' : Fin 4 -> Complex := W
      let P' : Fin 4 -> Fin 4 -> Complex := P
      let b0 : Fin 4 -> Complex := fun k => ((m4v' k * alpha k : Real) : Complex) * (y k / Z' k)
      let A : Real := 2 * m4s 0 * alpha 0 * (W' 0 * y 0).re +
        m4s 2 * alpha 2 * (W' 2).re * (y 2).re + m4s 3 * alpha 3 * (W' 3).re * (y 3).re
      let C : Real := 2 * m4s 0 * alpha 0 * (y 0 / Z' 0).re +
        m4s 2 * alpha 2 * ((y 2).re / (Z' 2).re) + m4s 3 * alpha 3 * ((y 3).re / (Z' 3).re)
      let cr : Real := E4 * M4 ^ (Inv.inv ((3 : Nat) : Real)) / s4
      let P_cr : Real := 22 - 3 * cr
      let Q_cr : Real := 9 * (cr - 1)
      forall dz0 dw0 : Fin 4 -> Complex,
        dz0 2 = 0 ->
        (forall i : Fin 4, K4LinRowZ m4v' Z' W' P' dz0 dw0 i = 0) ->
        (forall i : Fin 4, K4LinRowW m4v' Z' W' P' dz0 dw0 i = b0 i) ->
        let K : Real := (k4CoreT3K m4v' Z' W' dz0 dw0 b0 P').re
        ((0 <= A /\ 0 <= C /\ K <= 0 /\ (0 < A \/ 0 < C \/ K < 0)) \/
         (A <= 0 /\ C <= 0 /\ 0 <= K /\ (A < 0 \/ C < 0 \/ 0 < K))) \/
        ((A <= 0 /\ C <= 0 /\ (A < 0 \/ C < 0) /\
          (M4 ^ 2 * (-K) - 10800 * (-A)) ^ 3 < 5467500 * M4 ^ 2 * (-C) ^ 3 /\
          64 * E4 ^ 3 * (-K) <= 3 * (-A) * M4 ^ 3 + 3 * (-C) * E4 * M4 ^ 2) \/
         (0 <= A /\ 0 <= C /\ (0 < A \/ 0 < C) /\
          (M4 ^ 2 * K - 10800 * A) ^ 3 < 5467500 * M4 ^ 2 * C ^ 3 /\
          64 * E4 ^ 3 * K <= 3 * A * M4 ^ 3 + 3 * C * E4 * M4 ^ 2)) \/
        (cr <= 31 / 12 /\
         ((A <= 0 /\ C <= 0 /\ (A < 0 \/ C < 0) /\
           64 * (Q_cr ^ 2 * M4 ^ 2 * (-K) - 3 * (-A) * P_cr ^ 2) ^ 3 <= 27 * Q_cr ^ 2 * M4 ^ 2 * (-C) ^ 3 * P_cr ^ 4) \/
          (0 <= A /\ 0 <= C /\ (0 < A \/ 0 < C) /\
           64 * (Q_cr ^ 2 * M4 ^ 2 * K - 3 * A * P_cr ^ 2) ^ 3 <= 27 * Q_cr ^ 2 * M4 ^ 2 * C ^ 3 * P_cr ^ 4))) \/
        (cr <= 31 / 12 /\ 0 < |A| /\
         Q_cr ^ 2 * M4 ^ 2 * |C| ^ 3 <= 64 * |A| ^ 3 * P_cr ^ 2 /\
         27 * Q_cr ^ 2 * M4 ^ 2 * |C| ^ 3 * P_cr ^ 4 <= 64 * (3 * |A| * P_cr ^ 2 - Q_cr ^ 2 * M4 ^ 2 * |K|) ^ 3)

/-- the regimes of the world `m0 != m5` (plus the all-mass ones). -/
def GoalNe (mv : Fin 4 -> Real) (M4 s4 E4 : Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (y : Fin 4 -> Complex) (alpha : Fin 4 -> Real) : Prop :=
  EEReg1 mv Z W y alpha \/ EERegSOSK mv M4 s4 E4 Z W y alpha \/ EEReg2S W y alpha \/ EERegSS y alpha \/
    EEDeg43 mv Z W y alpha \/ EE49PinK mv Z W P y alpha \/ EE49SignK mv Z W P y alpha \/
    (EE49CrUbK M4 s4 E4 /\ EE49DomK mv M4 s4 E4 Z W P y alpha)

/-- the regimes of the world `m0 = m5` (plus the all-mass ones). -/
def GoalEq (mv : Fin 4 -> Real) (M4 s4 E4 : Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (y : Fin 4 -> Complex) (alpha : Fin 4 -> Real) : Prop :=
  EERegSS y alpha \/ EEDeg43 mv Z W y alpha \/ EEPolyReg mv M4 E4 Z W y alpha P \/ EE49PinK mv Z W P y alpha \/
    EE50K mv M4 s4 E4 Z W P y alpha

/-- the equal-mass cert facts on pure K4 data (`u` = the germ's `Re P05`). -/
def ExtraEq (mv : Fin 4 -> Real) (M4 E4 : Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (y : Fin 4 -> Complex) (alpha : Fin 4 -> Real) : Prop :=
  let m4v' : Fin 4 -> Real := ![mv 0, mv 0, mv 2, mv 3]
  let b0 : Fin 4 -> Complex := fun k => ((m4v' k * alpha k : Real) : Complex) * (y k / Z k)
  let A0 : Real := 2 * mv 0 * alpha 0 * (W 0 * y 0).re +
    mv 2 * alpha 2 * (W 2).re * (y 2).re + mv 3 * alpha 3 * (W 3).re * (y 3).re
  let C0 : Real := 2 * mv 0 * alpha 0 * (y 0 / Z 0).re +
    mv 2 * alpha 2 * ((y 2).re / (Z 2).re) + mv 3 * alpha 3 * ((y 3).re / (Z 3).re)
  exists u : Real, 0 < u /\ (60 <= M4 * u ^ 3 \/ M4 < 4 * E4 * u ^ 2) /\
    exists dz0 dw0 : Fin 4 -> Complex,
      dz0 2 = 0 /\
      (dz0 1 = starRingEnd Complex (dz0 0) /\ dw0 1 = starRingEnd Complex (dw0 0) /\
       (dz0 2).im = 0 /\ (dz0 3).im = 0 /\ (dw0 2).im = 0 /\ (dw0 3).im = 0) /\
      (forall i : Fin 4, K4LinRowZ m4v' Z W P dz0 dw0 i = 0) /\
      (forall i : Fin 4, K4LinRowW m4v' Z W P dz0 dw0 i = b0 i) /\
      (b0 0 * dz0 0 + b0 1 * dz0 1 + b0 2 * dz0 2 + b0 3 * dz0 3 = 0) /\
      (k4CoreT3K m4v' Z W dz0 dw0 b0 P).im = 0 /\
      (3 * A0) * u ^ 6 + ((3 / 4 : Real) * C0) * u ^ 4 - (k4CoreT3K m4v' Z W dz0 dw0 b0 P).re = 0

end R3W5

-- ### R3W5NormV1 (text R3W5NormV1.lean,
--     sha256 93f23fefe3be9653)

namespace R3W5

open Smale6AllMasses.Class127Dziobek C127Asm

/-- **PK4EENe on normalized data.** -/
def PK4EENeN : Prop :=
  forall (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (alpha beta : Fin 4 -> Real), mv 0 = 1 -> Z 2 = 1 ->
    KiteCore mv Z -> HoldC mv P -> NonRealKite Z W P -> ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P ->
    KiteT1Core mv Z y alpha beta 1 -> ResEE mv Z y alpha beta ->
    (k4CoreEnergy mv P).im = 0 -> 0 < (k4CoreEnergy mv P).re ->
    1 < (k4CoreEnergy mv P).re * (mv 0 + mv 1 + mv 2 + mv 3) ^ (Inv.inv ((3 : Nat) : Real)) / R3A3.e2 mv ->
    GoalNe mv (mv 0 + mv 1 + mv 2 + mv 3) (R3A3.e2 mv) (k4CoreEnergy mv P).re Z W P y alpha

/-- **PK4EEEq on normalized data.** -/
def PK4EEEqN : Prop :=
  forall (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (alpha beta : Fin 4 -> Real), mv 0 = 1 -> Z 2 = 1 ->
    KiteCore mv Z -> HoldC mv P -> NonRealKite Z W P -> ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P ->
    KiteT1Core mv Z y alpha beta 1 -> ResEE mv Z y alpha beta ->
    (k4CoreEnergy mv P).im = 0 -> 0 < (k4CoreEnergy mv P).re ->
    1 < (k4CoreEnergy mv P).re * (mv 0 + mv 1 + mv 2 + mv 3) ^ (Inv.inv ((3 : Nat) : Real)) / R3A3.e2 mv ->
    ExtraEq mv (mv 0 + mv 1 + mv 2 + mv 3) (k4CoreEnergy mv P).re Z W P y alpha ->
    GoalEq mv (mv 0 + mv 1 + mv 2 + mv 3) (R3A3.e2 mv) (k4CoreEnergy mv P).re Z W P y alpha

end R3W5

-- ### DC66T4DefV1 (text DC66T4DefV1.lean,
--     sha256 7b1d3d18390ccadd)

namespace DC66

open Smale6AllMasses.Class127Dziobek

/-- z part of the second-order pair term (text of `dzPairQuadZ2`). -/
noncomputable def qzP (Z W P a c : Complex) : Complex :=
  P ^ 3 * Z * ((3 / 8 : Complex) * (a / Z) ^ 2 + (3 / 4 : Complex) * (a / Z) * (c / W) + (15 / 8 : Complex) * (c / W) ^ 2)

/-- w part of the second-order pair term (text of `dzPairQuadW2`). -/
noncomputable def qwP (Z W P a c : Complex) : Complex :=
  P ^ 3 * W * ((15 / 8 : Complex) * (a / Z) ^ 2 + (3 / 4 : Complex) * (a / Z) * (c / W) + (3 / 8 : Complex) * (c / W) ^ 2)

/-- order-4 pair term (text of `dzPairQuarticT4`). -/
noncomputable def qtP (Z W P a c e f : Complex) : Complex :=
  P * ((3 / 4 : Complex) * ((5 * (a / Z) ^ 2 + 2 * (a / Z) * (c / W) + (c / W) ^ 2) * (e / Z) +
      ((a / Z) ^ 2 + 2 * (a / Z) * (c / W) + 5 * (c / W) ^ 2) * (f / W)) -
    (1 / 16 : Complex) * (35 * (a / Z) ^ 4 + 20 * (a / Z) ^ 3 * (c / W) + 18 * (a / Z) ^ 2 * (c / W) ^ 2 +
      20 * (a / Z) * (c / W) ^ 3 + 35 * (c / W) ^ 4))

noncomputable def rhsZ2 (m : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (dz dw : Fin 4 -> Complex) (i : Fin 4) : Complex :=
  Finset.univ.sum (fun j : Fin 4 => if j = i then (0 : Complex) else (m i : Complex) * (m j : Complex) *
    qzP (Z i - Z j) (W i - W j) (P i j) (dz i - dz j) (dw i - dw j))

noncomputable def rhsW2 (m : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (b dz dw : Fin 4 -> Complex) (i : Fin 4) : Complex :=
  Finset.univ.sum (fun j : Fin 4 => if j = i then (0 : Complex) else (m i : Complex) * (m j : Complex) *
    qwP (Z i - Z j) (W i - W j) (P i j) (dz i - dz j) (dw i - dw j)) - (3 / 2 : Complex) * (b i * (dz i / Z i))

noncomputable def pT (Z b : Fin 4 -> Complex) : Complex := b 0 * Z 0 + b 1 * Z 1

noncomputable def q1 (b : Fin 4 -> Complex) : Complex := b 0 + b 1 + b 2 + b 3

noncomputable def q2a (Z b dz : Fin 4 -> Complex) : Complex :=
  -(b 0 * (dz 0 / Z 0)) - b 1 * (dz 1 / Z 1) + b 2 * (dz 2 / Z 2) + b 3 * (dz 3 / Z 3)

noncomputable def q2b (Z W b dz dw : Fin 4 -> Complex) : Complex :=
  -(b 0 * (2 * Z 0 * dw 0 - W 0 * dz 0)) - b 1 * (2 * Z 1 * dw 1 - W 1 * dz 1) +
    b 2 * (2 * Z 2 * dw 2 - W 2 * dz 2) + b 3 * (2 * Z 3 * dw 3 - W 3 * dz 3)

noncomputable def g4 (m : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (dz dw ez ew : Fin 4 -> Complex) : Complex :=
  (m 0 : Complex) * (m 1 : Complex) * qtP (Z 0 - Z 1) (W 0 - W 1) (P 0 1) (dz 0 - dz 1) (dw 0 - dw 1) (ez 0 - ez 1) (ew 0 - ew 1) +
  (m 0 : Complex) * (m 2 : Complex) * qtP (Z 0 - Z 2) (W 0 - W 2) (P 0 2) (dz 0 - dz 2) (dw 0 - dw 2) (ez 0 - ez 2) (ew 0 - ew 2) +
  (m 0 : Complex) * (m 3 : Complex) * qtP (Z 0 - Z 3) (W 0 - W 3) (P 0 3) (dz 0 - dz 3) (dw 0 - dw 3) (ez 0 - ez 3) (ew 0 - ew 3) +
  (m 1 : Complex) * (m 2 : Complex) * qtP (Z 1 - Z 2) (W 1 - W 2) (P 1 2) (dz 1 - dz 2) (dw 1 - dw 2) (ez 1 - ez 2) (ew 1 - ew 2) +
  (m 1 : Complex) * (m 3 : Complex) * qtP (Z 1 - Z 3) (W 1 - W 3) (P 1 3) (dz 1 - dz 3) (dw 1 - dw 3) (ez 1 - ez 3) (ew 1 - ew 3) +
  (m 2 : Complex) * (m 3 : Complex) * qtP (Z 2 - Z 3) (W 2 - W 3) (P 2 3) (dz 2 - dz 3) (dw 2 - dw 3) (ez 2 - ez 3) (ew 2 - ew 3)

noncomputable def q4 (m : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (b dz dw ez ew : Fin 4 -> Complex) : Complex :=
  (3 / 2 : Complex) * (b 0 * Z 0 * (dz 0 / Z 0) * (ez 0 / Z 0) + b 1 * Z 1 * (dz 1 / Z 1) * (ez 1 / Z 1) +
      b 2 * Z 2 * (dz 2 / Z 2) * (ez 2 / Z 2) + b 3 * Z 3 * (dz 3 / Z 3) * (ez 3 / Z 3)) -
    (5 / 4 : Complex) * (b 0 * Z 0 * (dz 0 / Z 0) ^ 3 + b 1 * Z 1 * (dz 1 / Z 1) ^ 3 +
      b 2 * Z 2 * (dz 2 / Z 2) ^ 3 + b 3 * Z 3 * (dz 3 / Z 3) ^ 3) -
    (1 / 2 : Complex) * g4 m Z W P dz dw ez ew

/-- the order-4 number for given positive weights. -/
noncomputable def t4N (m : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex)
    (b dz dw ez ew : Fin 4 -> Complex) (ca cb cc : Real) : Complex :=
  pT Z b * q1 b - (ca : Complex) * q2b Z W b dz dw + (cb : Complex) * q2a Z b dz - (cc : Complex) * q4 m Z W P b dz dw ez ew

/-- **the order-4 condition on K4 data**, in every gauge. -/
def T4S (m : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (b : Fin 4 -> Complex) : Prop :=
  exists ca cb cc : Real, 0 < ca /\ 0 < cb /\ 0 < cc /\ forall k0 : Fin 4, exists dz dw ez ew : Fin 4 -> Complex,
    dz k0 = 0 /\ ez k0 = 0 /\
    (forall i : Fin 4, K4LinRowZ m Z W P dz dw i = 0) /\ (forall i : Fin 4, K4LinRowW m Z W P dz dw i = b i) /\
    (forall i : Fin 4, K4LinRowZ m Z W P ez ew i = rhsZ2 m Z W P dz dw i) /\
    (forall i : Fin 4, K4LinRowW m Z W P ez ew i = rhsW2 m Z W P b dz dw i) /\
    t4N m Z W P b dz dw ez ew ca cb cc = 0

end DC66

-- ### DC66T4GermV1 (text DC66T4GermV1.lean,
--     sha256 5cb83c485a416581)

namespace DC66

open Smale6AllMasses.Class127Dziobek

/-- the order-4 condition at a canonical datum. -/
def T4D (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (al be : Fin 4 -> Real) : Prop :=
  T4S ![mv 0, mv 0, mv 2, mv 3] Z W P (R3A3.b0K mv Z y al be)

end DC66

-- ### DC66T4NormV1 (text DC66T4NormV1.lean,
--     sha256 718cdd99b1ae89d9)

namespace DC66

open Smale6AllMasses.Class127Dziobek C127Asm R3A3

/-- `PK4A3NPC` with the order-4 condition. -/
def PK4A3NPCX : Prop :=
  forall (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (alpha beta : Fin 4 -> Real), mv 0 = 1 -> Z 2 = 1 -> 0 < (Z 0).im ->
    y 2 = 1 -> 0 < (y 3).re -> 0 < (y 0).re -> alpha 0 = 1 -> beta 0 = 1 ->
    KiteCore mv Z -> HoldC mv P -> NonRealKite Z W P -> ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P ->
    KiteT1Core mv Z y alpha beta 1 -> ResOO mv Z y alpha beta ->
    (alpha 0 * beta 0 * alpha 2 * beta 2 = -1 /\ alpha 0 * beta 0 * alpha 3 * beta 3 = -1) ->
    Not ((beta 0 * (y 0).im) * (alpha 2 * (y 2).re) < 0 /\ (beta 0 * (y 0).im) * (alpha 3 * (y 3).re) < 0) ->
    HSol mv Z W P y alpha beta -> T4D mv Z W P y alpha beta ->
    OO50K mv (mv 0 + mv 1 + mv 2 + mv 3) (e2 mv) (k4CoreEnergy mv P).re Z W P y alpha beta

end DC66

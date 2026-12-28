import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # L32Defs: INPUT 32, `MinkK2.Vx.CaseOnF` and every definition below it, over Mathlib alone

Every definition below is copied WORD FOR WORD from the Lean text of the module that holds it in the full proof, in the
SAME namespace, under the SAME name; `C127Asm.epsMT_pmmppp` is added for the last theorem.  No theorem: definitions,
structures and the `open` lines they need.  Changed against the texts, and nothing else:
* `import` lines: only `import Mathlib`;
* `open` lines: namespaces that do not exist over Mathlib alone are left out (`Smale6AllMasses.Open34Closures`,
  `C169Far.DzSign`, `CC6Full`, `L6.F2S`, `GBC127A1.MinkB`, ...); the namespaces that these definitions use stay open;
* comments of the files and their theorems are not copied (doc strings of the copied definitions are).
Each heading names the module of the full proof that holds the definitions, with the first 16 digits of the sha256 of its text
and of its compiled file.
Order: the order of the imports. -/

-- ### Class127UniversalOrderPDef_nc1 (text Class127UniversalOrderPDef_nc1.lean,
--     sha256 483c36383fff1d47; final olean b889282b7c9e0eba)

namespace Smale6AllMasses.Class127Asym

noncomputable def univPairZ (mi mj : Real) (P X dzi dzj dwi dwj : Complex) : Complex :=
  (mi : Complex) * (mj : Complex) *
    ((1 / 2 : Complex) * P ^ 3 * (dzi - dzj) + (3 / 2 : Complex) * P ^ 5 * X ^ 2 * (dwi - dwj))

noncomputable def univPairW (mi mj : Real) (P Y dzi dzj dwi dwj : Complex) : Complex :=
  (mi : Complex) * (mj : Complex) *
    ((3 / 2 : Complex) * P ^ 5 * Y ^ 2 * (dzi - dzj) + (1 / 2 : Complex) * P ^ 3 * (dwi - dwj))

end Smale6AllMasses.Class127Asym

-- ### Class127DziobekOrder4Alg_v1 (text Class127DziobekOrder4Alg_v1.lean,
--     sha256 9b40c85e15528f57; final olean e751919b797ad96b)

namespace Smale6AllMasses.Class127Asym

open PowerSeries

/-- Exact order-2 quadratic RHS contribution to the `z`-force for an inner pair `(Z, W, P)`. -/
noncomputable def dzPairQuadZ2 (Z W P dz1 dw1 : Complex) : Complex :=
  P ^ 3 * Z * ((3 / 8 : Complex) * (dz1 / Z) ^ 2 + (3 / 4 : Complex) * (dz1 / Z) * (dw1 / W) +
    (15 / 8 : Complex) * (dw1 / W) ^ 2)

/-- Exact order-2 quadratic RHS contribution to the `w`-force for an inner pair `(Z, W, P)`. -/
noncomputable def dzPairQuadW2 (Z W P dz1 dw1 : Complex) : Complex :=
  P ^ 3 * W * ((15 / 8 : Complex) * (dz1 / Z) ^ 2 + (3 / 4 : Complex) * (dz1 / Z) * (dw1 / W) +
    (3 / 8 : Complex) * (dw1 / W) ^ 2)

/-- Exact order-3 pairwise Green term `(dz1 * Fw3 + dw1 * Fz3) - (dz3 * Fw1 + dw3 * Fz1)`. -/
noncomputable def dzPairQuarticT4 (Z W P dz1 dw1 dz2 dw2 : Complex) : Complex :=
  let a1 := dz1 / Z
  let b1 := dw1 / W
  let a2 := dz2 / Z
  let b2 := dw2 / W
  P * ((3 / 4 : Complex) * ((5 * a1 ^ 2 + 2 * a1 * b1 + b1 ^ 2) * a2 +
                            (a1 ^ 2 + 2 * a1 * b1 + 5 * b1 ^ 2) * b2) -
       (1 / 16 : Complex) * (35 * a1 ^ 4 + 20 * a1 ^ 3 * b1 + 18 * a1 ^ 2 * b1 ^ 2 +
                             20 * a1 * b1 ^ 3 + 35 * b1 ^ 4))

end Smale6AllMasses.Class127Asym

-- ### Class127DziobekOrder4Elim_v1 (text Class127DziobekOrder4Elim_v1.lean,
--     sha256 865e9a41735a639b; final olean d820a4bf490ca8f1)

namespace Smale6AllMasses.Class127Asym

open PowerSeries

/-- General-RHS 8-row `K4` linear system with the exact order-1 `Universal4BodyLinSys` matrix
`(m1..m4, Z, W, P)` applied to `(dz1..dz4, dw1..dw4)` with explicit RHS `(rz1..rz4, rw1..rw4)`. -/
def Universal4BodyLinSysGen (m1 m2 m3 m4 : Real)
    (Z1 Z2 Z3 Z4 W1 W2 W3 W4 d12 d13 d14 d23 d24 d34 : Complex)
    (rz1 rz2 rz3 rz4 rw1 rw2 rw3 rw4 dz1 dz2 dz3 dz4 dw1 dw2 dw3 dw4 : Complex) : Prop :=
  ((m1 : Complex) * dz1 +
    univPairZ m1 m2 d12 (Z1 - Z2) dz1 dz2 dw1 dw2 +
    univPairZ m1 m3 d13 (Z1 - Z3) dz1 dz3 dw1 dw3 +
    univPairZ m1 m4 d14 (Z1 - Z4) dz1 dz4 dw1 dw4 = rz1) /\
  ((m2 : Complex) * dz2 +
    univPairZ m2 m1 d12 (Z2 - Z1) dz2 dz1 dw2 dw1 +
    univPairZ m2 m3 d23 (Z2 - Z3) dz2 dz3 dw2 dw3 +
    univPairZ m2 m4 d24 (Z2 - Z4) dz2 dz4 dw2 dw4 = rz2) /\
  ((m3 : Complex) * dz3 +
    univPairZ m3 m1 d13 (Z3 - Z1) dz3 dz1 dw3 dw1 +
    univPairZ m3 m2 d23 (Z3 - Z2) dz3 dz2 dw3 dw2 +
    univPairZ m3 m4 d34 (Z3 - Z4) dz3 dz4 dw3 dw4 = rz3) /\
  ((m4 : Complex) * dz4 +
    univPairZ m4 m1 d14 (Z4 - Z1) dz4 dz1 dw4 dw1 +
    univPairZ m4 m2 d24 (Z4 - Z2) dz4 dz2 dw4 dw2 +
    univPairZ m4 m3 d34 (Z4 - Z3) dz4 dz3 dw4 dw3 = rz4) /\
  ((m1 : Complex) * dw1 +
    univPairW m1 m2 d12 (W1 - W2) dz1 dz2 dw1 dw2 +
    univPairW m1 m3 d13 (W1 - W3) dz1 dz3 dw1 dw3 +
    univPairW m1 m4 d14 (W1 - W4) dz1 dz4 dw1 dw4 = rw1) /\
  ((m2 : Complex) * dw2 +
    univPairW m2 m1 d12 (W2 - W1) dz2 dz1 dw2 dw1 +
    univPairW m2 m3 d23 (W2 - W3) dz2 dz3 dw2 dw3 +
    univPairW m2 m4 d24 (W2 - W4) dz2 dz4 dw2 dw4 = rw2) /\
  ((m3 : Complex) * dw3 +
    univPairW m3 m1 d13 (W3 - W1) dz3 dz1 dw3 dw1 +
    univPairW m3 m2 d23 (W3 - W2) dz3 dz2 dw3 dw2 +
    univPairW m3 m4 d34 (W3 - W4) dz3 dz4 dw3 dw4 = rw3) /\
  ((m4 : Complex) * dw4 +
    univPairW m4 m1 d14 (W4 - W1) dz4 dz1 dw4 dw1 +
    univPairW m4 m2 d24 (W4 - W2) dz4 dz2 dw4 dw2 +
    univPairW m4 m3 d34 (W4 - W3) dz4 dz3 dw4 dw3 = rw4)

end Smale6AllMasses.Class127Asym

-- ### Class127ComplexDziobek_v1 (text Class127ComplexDziobek_v1.lean,
--     sha256 da709262e3815f02; final olean 4dfb601fccc21caf)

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

-- ### Class127AllPSubleadingKernelTorque_v1 (text 
--     Class127AllPSubleadingKernelTorque_v1.lean, sha256 5d21c811dd9cfced; final olean a29525166d9b5a77)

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

-- ### Class127ComplexKiteAntiphaseOOAndRealityChain_v1 (text 
--     Class127ComplexKiteAntiphaseOOAndRealityChain_v1.lean, sha256 1baa4e935252c46c; final olean 492f689c20977e27)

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

-- ### C127T3.CoreV2 (text CoreV2.lean, sha256 7f12da8d4eaf6591; final olean 45a2f30f343ffa0a)

namespace C127T3

open Smale6AllMasses.Class127Asym PowerSeries

/-- The number `A`. -/
noncomputable def c6A (m0 m1 m2 m3 m4 m5 : ℂ) (W D0 D5 : Fin 6 → ℂ) : ℂ :=
  -(3 / 2 : ℂ) * (m0 * m1 * D0 1 * W 1 / W 0 + m5 * m1 * D5 1 * W 1 / W 5 +
    (m0 * m2 * D0 2 * W 2 / W 0 + m5 * m2 * D5 2 * W 2 / W 5) +
    (m0 * m3 * D0 3 * W 3 / W 0 + m5 * m3 * D5 3 * W 3 / W 5) +
    (m0 * m4 * D0 4 * W 4 / W 0 + m5 * m4 * D5 4 * W 4 / W 5))

/-- The number `C`. -/
noncomputable def c6C (m0 m1 m2 m3 m4 m5 : ℂ) (Z D0 D5 : Fin 6 → ℂ) : ℂ :=
  -(3 / 2 : ℂ) * (m0 * m1 * D0 1 * Z 0 / Z 1 + m5 * m1 * D5 1 * Z 5 / Z 1 +
    (m0 * m2 * D0 2 * Z 0 / Z 2 + m5 * m2 * D5 2 * Z 5 / Z 2) +
    (m0 * m3 * D0 3 * Z 0 / Z 3 + m5 * m3 * D5 3 * Z 5 / Z 3) +
    (m0 * m4 * D0 4 * Z 0 / Z 4 + m5 * m4 * D5 4 * Z 5 / Z 4))

end C127T3

-- ### C127AsmExcl8A_c116L_v1 (text C127AsmExcl8A_c116L_v1.lean, sha256 d9cf993432ebe947;
--     final olean 87492aa804e1cbc6)

namespace C127Asm

/-- The four oriented areas `Del k = (-1)^k det (1, z_j, w_j)_{j ≠ k}`. -/
noncomputable def Del (z w : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => -w 1 * z 2 + w 1 * z 3 + w 2 * z 1 - w 2 * z 3 - w 3 * z 1 + w 3 * z 2
  | 1 => w 0 * z 2 - w 0 * z 3 - w 2 * z 0 + w 2 * z 3 + w 3 * z 0 - w 3 * z 2
  | 2 => -w 0 * z 1 + w 0 * z 3 + w 1 * z 0 - w 1 * z 3 - w 3 * z 0 + w 3 * z 1
  | 3 => w 0 * z 1 - w 0 * z 2 - w 1 * z 0 + w 1 * z 2 + w 2 * z 0 - w 2 * z 1

end C127Asm

-- ### C127AsmMinkBase_race31a_v1 (text C127AsmMinkBase_race31a_v1.lean, sha256 054c207f66a25eab;
--     final olean 3527288a77aa3648)

namespace C127Asm

/-- The real Minkowski K4 core in chain labels. -/
def MinkChainData (eps : Fin 4 → Fin 4 → ℝ) (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam c0 : ℝ) : Prop :=
  A 0 < A 1 ∧ A 1 < A 2 ∧ A 2 < A 3 ∧ (∀ k, 0 < m k) ∧ 0 < c0 ∧ (∀ k l, P k l = P l k) ∧
    (∀ k l, k ≠ l → P k l ^ 2 * ((A k - A l) * (B k - B l)) = c0) ∧ (∀ k l, k ≠ l → 0 < eps k l * P k l) ∧
    (∀ k, m 0 * (P k 0 ^ 3 - lam) * (A k - A 0) + m 1 * (P k 1 ^ 3 - lam) * (A k - A 1) +
      m 2 * (P k 2 ^ 3 - lam) * (A k - A 2) + m 3 * (P k 3 ^ 3 - lam) * (A k - A 3) = 0) ∧
    (∀ k, m 0 * (P k 0 ^ 3 - lam) * (B k - B 0) + m 1 * (P k 1 ^ 3 - lam) * (B k - B 1) +
      m 2 * (P k 2 ^ 3 - lam) * (B k - B 2) + m 3 * (P k 3 ^ 3 - lam) * (B k - B 3) = 0) ∧
    (∃ k, Del A B k ≠ 0)

end C127Asm

-- ### C127AsmMinkHold_race31a_v1 (text C127AsmMinkHold_race31a_v1.lean, sha256 1a5b511406284174;
--     final olean 8ab6b4ecc419c3a6)

namespace C127Asm

/-- The K4 energy `sum_{k<l} m_k m_l P_kl`. -/
def EK4R (m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) : ℝ :=
  m 0 * m 1 * P 0 1 + m 0 * m 2 * P 0 2 + m 0 * m 3 * P 0 3 + m 1 * m 2 * P 1 2 + m 1 * m 3 * P 1 3 + m 2 * m 3 * P 2 3

/-- HolderE at the core: `0 < E_K4` and `R_K4 < 1`. -/
def HoldR (m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) : Prop :=
  0 < EK4R m P ∧
    (m 0 * m 1 + m 0 * m 2 + m 0 * m 3 + m 1 * m 2 + m 1 * m 3 + m 2 * m 3) ^ 3 < (m 0 + m 1 + m 2 + m 3) * EK4R m P ^ 3

end C127Asm

-- ### C127AsmMinkT1_race31a_v1 (text C127AsmMinkT1_race31a_v1.lean, sha256 9aa3d84c50ba3d43;
--     final olean 00137795362bfca5)

namespace C127Asm

/-- Centre of mass of the `A` coordinates. -/
noncomputable def mBarA (m A : Fin 4 → ℝ) : ℝ :=
  (m 0 * A 0 + m 1 * A 1 + m 2 * A 2 + m 3 * A 3) / (m 0 + m 1 + m 2 + m 3)

/-- (G1): the T1 polygon inequalities in the Z-coordinates. -/
def T1Poly (m A : Fin 4 → ℝ) : Prop :=
  m 0 / Real.sqrt |A 0 - mBarA m A| ≤ m 1 / Real.sqrt |A 1 - mBarA m A| + m 2 / Real.sqrt |A 2 - mBarA m A| +
      m 3 / Real.sqrt |A 3 - mBarA m A| ∧
    m 1 / Real.sqrt |A 1 - mBarA m A| ≤ m 0 / Real.sqrt |A 0 - mBarA m A| + m 2 / Real.sqrt |A 2 - mBarA m A| +
      m 3 / Real.sqrt |A 3 - mBarA m A| ∧
    m 2 / Real.sqrt |A 2 - mBarA m A| ≤ m 0 / Real.sqrt |A 0 - mBarA m A| + m 1 / Real.sqrt |A 1 - mBarA m A| +
      m 3 / Real.sqrt |A 3 - mBarA m A| ∧
    m 3 / Real.sqrt |A 3 - mBarA m A| ≤ m 0 / Real.sqrt |A 0 - mBarA m A| + m 1 / Real.sqrt |A 1 - mBarA m A| +
      m 2 / Real.sqrt |A 2 - mBarA m A|

end C127Asm

-- ### C127AsmMinkSgn_race31a_v2 (text C127AsmMinkSgn_race31a_v2.lean; final olean b60263917d2160fb)

namespace C127Asm

/-- Chain pattern `+--+++` (pairs 12, 34, 13, 24, 14, 23). -/
def epsMT_pmmppp : Fin 4 → Fin 4 → ℝ := ![![0, 1, -1, 1], ![1, 0, 1, 1], ![-1, 1, 0, -1], ![1, 1, -1, 0]]

end C127Asm

-- ### C127AsmCoreD2_c116L_v1 (text C127AsmCoreD2_c116L_v1.lean, sha256 badfbfe8d629417e;
--     final olean 515bc02bbbde53c3)

namespace C127Asm

open Smale6AllMasses.Class127Dziobek

/-- The bridge forcing `b_i = m_i (m0 D0_i + m5 D5_i) / Z_i` (`k4BridgeB` at a germ). -/
noncomputable def bBr (m0 m5 : ℝ) (m4 : Fin 4 → ℝ) (Z D0 D5 : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  (m4 i : ℂ) * ((m0 : ℂ) * D0 i + (m5 : ℂ) * D5 i) / Z i

/-- **H**: the order-p linearised K4 system with forcing `b`, gauge `dz 0 = 0`, and
`Σ b_i dz_i = 0`. -/
def HCore (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (b : Fin 4 → ℂ) : Prop :=
  ∃ dz dw : Fin 4 → ℂ, dz 0 = 0 ∧ (∀ i, K4LinRowZ m4 Z W P dz dw i = 0) ∧
    (∀ i, K4LinRowW m4 Z W P dz dw i = b i) ∧ b 0 * dz 0 + b 1 * dz 1 + b 2 * dz 2 + b 3 * dz 3 = 0

/-- Augmented injectivity (`[L; dT1]` nondegeneracy) at the core. -/
def AugInjCore (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (b : Fin 4 → ℂ) : Prop :=
  ∀ dz dw : Fin 4 → ℂ, dz 0 = 0 → (∀ i, K4LinRowZ m4 Z W P dz dw i = 0) → (∀ i, K4LinRowW m4 Z W P dz dw i = 0) →
    b 0 * dz 0 + b 1 * dz 1 + b 2 * dz 2 + b 3 * dz 3 = 0 → ∀ i, dz i = 0 ∧ dw i = 0

/-- **What a germ gives at its raw order-p K4 core.** -/
structure GermCore127 (m0 m5 : ℝ) (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (W0 W5 : ℂ)
    (D0 D5 : Fin 4 → ℂ) : Prop where
  hm0 : 0 < m0
  hm5 : 0 < m5
  core : Complex4BodyCore m4 Z W P
  hcom : ∑ k, (m4 k : ℂ) * Z k = 0
  hW : (m0 : ℂ) * W0 + (m5 : ℂ) * W5 = 0
  hr0 : ∀ k, D0 k ^ 2 * (-Z k * W0) = 1
  hr5 : ∀ k, D5 k ^ 2 * (-Z k * W5) = 1
  hT1 : ∑ k, (m4 k : ℂ) * ((m0 : ℂ) * D0 k + (m5 : ℂ) * D5 k) = 0
  hH : AugInjCore m4 Z W P (bBr m0 m5 m4 Z D0 D5) → HCore m4 Z W P (bBr m0 m5 m4 Z D0 D5)

end C127Asm

-- ### GBC127A1.MinkSkelV1 (text MinkSkelV1.lean, sha256 57e34edece0a21cf;
--     final olean 90776d223f270c8d)

namespace GBC127A1.MinkSkel

open C127Asm

/-- The census chart point `[r1, r2, t1, t2]` of chain data. -/
noncomputable def cpt (A B : Fin 4 → ℝ) : List ℝ :=
  [(A 1 - A 0) / (A 3 - A 2), (A 2 - A 1) / (A 3 - A 2),
    ((B 1 - B 0) / (B 3 - B 2)) / ((A 1 - A 0) / (A 3 - A 2)),
    ((B 2 - B 1) / (B 3 - B 2)) / ((A 2 - A 1) / (A 3 - A 2))]

end GBC127A1.MinkSkel

-- ### GBC127A1.MinkTH2V1 (text MinkTH2V1.lean, sha256 30874ef3db9293fd;
--     final olean a61d93e1ef095817)

namespace GBC127A1.TH2

open Smale6AllMasses.Class127Dziobek
open C127Asm C127T3

/-- The order-2p torque value `A + C + K_core` at core data `(m4, Z, W, P, D0, D5)`, binary data `(W0, W5, Z0, Z5)` and
the order-2p K4 correction `(dz, dw)` (`C127T3.c6A + C127T3.c6C + k4CoreT3K`, Fin 6 index `0` / `5` = the
binary bodies, `k + 1` = K4 body `k`). -/
noncomputable def coreT3 (m0 m5 : ℝ) (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (W0 W5 Z0 Z5 : ℂ)
    (D0 D5 dz dw : Fin 4 → ℂ) : ℂ :=
  C127T3.c6A (m0 : ℂ) (m4 0 : ℂ) (m4 1 : ℂ) (m4 2 : ℂ) (m4 3 : ℂ) (m5 : ℂ) ![W0, W 0, W 1, W 2, W 3, W5]
      ![0, D0 0, D0 1, D0 2, D0 3, 0] ![0, D5 0, D5 1, D5 2, D5 3, 0] +
    C127T3.c6C (m0 : ℂ) (m4 0 : ℂ) (m4 1 : ℂ) (m4 2 : ℂ) (m4 3 : ℂ) (m5 : ℂ) ![Z0, Z 0, Z 1, Z 2, Z 3, Z5]
      ![0, D0 0, D0 1, D0 2, D0 3, 0] ![0, D5 0, D5 1, D5 2, D5 3, 0] +
    k4CoreT3K m4 Z W dz dw (bBr m0 m5 m4 Z D0 D5) P

end GBC127A1.TH2

-- ### GBC127A1.MinkTH3V1 (text MinkTH3V1.lean, sha256 3717f623fda4674b;
--     final olean fa5b5b8679269ad2)

namespace GBC127A1.TH2

open Smale6AllMasses.Class127Dziobek Smale6AllMasses.Class127Asym
open C127Asm C127T3

/-- `A_k = m_k (m0 D0_k + m5 D5_k)`. -/
noncomputable def cA (m0 m5 : ℝ) (m4 : Fin 4 → ℝ) (D0 D5 : Fin 4 → ℂ) (k : Fin 4) : ℂ :=
  (m4 k : ℂ) * ((m0 : ℂ) * D0 k + (m5 : ℂ) * D5 k)

/-- `Bz_k = m_k (m0 D0_k - m0 D5_k)`. -/
noncomputable def cBz (m0 : ℝ) (m4 : Fin 4 → ℝ) (D0 D5 : Fin 4 → ℂ) (k : Fin 4) : ℂ :=
  (m4 k : ℂ) * ((m0 : ℂ) * D0 k - (m0 : ℂ) * D5 k)

/-- `Bw_k = m_k (m0 D0_k - (m5^2 / m0) D5_k)`. -/
noncomputable def cBw (m0 m5 : ℝ) (m4 : Fin 4 → ℝ) (D0 D5 : Fin 4 → ℂ) (k : Fin 4) : ℂ :=
  (m4 k : ℂ) * ((m0 : ℂ) * D0 k - ((m5 : ℂ) ^ 2 / (m0 : ℂ)) * D5 k)

/-- The six-pair quartic `G6_4`. -/
noncomputable def cG64 (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz1 dw1 dz2t dw2t : Fin 4 → ℂ) : ℂ :=
  (m4 0 : ℂ) * (m4 1 : ℂ) * dzPairQuarticT4 (Z 0 - Z 1) (W 0 - W 1) (P 0 1) (dz1 0 - dz1 1) (dw1 0 - dw1 1) (dz2t 0 - dz2t 1) (dw2t 0 - dw2t 1) +
  (m4 0 : ℂ) * (m4 2 : ℂ) * dzPairQuarticT4 (Z 0 - Z 2) (W 0 - W 2) (P 0 2) (dz1 0 - dz1 2) (dw1 0 - dw1 2) (dz2t 0 - dz2t 2) (dw2t 0 - dw2t 2) +
  (m4 0 : ℂ) * (m4 3 : ℂ) * dzPairQuarticT4 (Z 0 - Z 3) (W 0 - W 3) (P 0 3) (dz1 0 - dz1 3) (dw1 0 - dw1 3) (dz2t 0 - dz2t 3) (dw2t 0 - dw2t 3) +
  (m4 1 : ℂ) * (m4 2 : ℂ) * dzPairQuarticT4 (Z 1 - Z 2) (W 1 - W 2) (P 1 2) (dz1 1 - dz1 2) (dw1 1 - dw1 2) (dz2t 1 - dz2t 2) (dw2t 1 - dw2t 2) +
  (m4 1 : ℂ) * (m4 3 : ℂ) * dzPairQuarticT4 (Z 1 - Z 3) (W 1 - W 3) (P 1 3) (dz1 1 - dz1 3) (dw1 1 - dw1 3) (dz2t 1 - dz2t 3) (dw2t 1 - dw2t 3) +
  (m4 2 : ℂ) * (m4 3 : ℂ) * dzPairQuarticT4 (Z 2 - Z 3) (W 2 - W 3) (P 2 3) (dz1 2 - dz1 3) (dw1 2 - dw1 3) (dz2t 2 - dz2t 3) (dw2t 2 - dw2t 3)

/-- **The order-4 torque** (left side of `psSys_p1_genM05_order4_green_sum`, reindexed). -/
noncomputable def coreT4 (m0 m5 : ℝ) (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (Z0 W0 : ℂ)
    (D0 D5 dz1 dw1 dz2t dw2t : Fin 4 → ℂ) : ℂ :=
  (3 / 2 : ℂ) * (cA m0 m5 m4 D0 D5 0 * (dz1 0 / Z 0) * (dz2t 0 / Z 0) + cA m0 m5 m4 D0 D5 1 * (dz1 1 / Z 1) * (dz2t 1 / Z 1) +
      cA m0 m5 m4 D0 D5 2 * (dz1 2 / Z 2) * (dz2t 2 / Z 2) + cA m0 m5 m4 D0 D5 3 * (dz1 3 / Z 3) * (dz2t 3 / Z 3)) -
    (5 / 4 : ℂ) * (cA m0 m5 m4 D0 D5 0 * (dz1 0 / Z 0) ^ 3 + cA m0 m5 m4 D0 D5 1 * (dz1 1 / Z 1) ^ 3 +
      cA m0 m5 m4 D0 D5 2 * (dz1 2 / Z 2) ^ 3 + cA m0 m5 m4 D0 D5 3 * (dz1 3 / Z 3) ^ 3) -
    3 * (cBz m0 m4 D0 D5 0 * (dz1 0 / Z 0) * (Z0 / Z 0) + cBz m0 m4 D0 D5 1 * (dz1 1 / Z 1) * (Z0 / Z 1) +
      cBz m0 m4 D0 D5 2 * (dz1 2 / Z 2) * (Z0 / Z 2) + cBz m0 m4 D0 D5 3 * (dz1 3 / Z 3) * (Z0 / Z 3)) -
    (cBw m0 m5 m4 D0 D5 0 * (dz1 0 / Z 0) * (W 0 / W0) + cBw m0 m5 m4 D0 D5 1 * (dz1 1 / Z 1) * (W 1 / W0) +
      cBw m0 m5 m4 D0 D5 2 * (dz1 2 / Z 2) * (W 2 / W0) + cBw m0 m5 m4 D0 D5 3 * (dz1 3 / Z 3) * (W 3 / W0)) +
    2 * (cBw m0 m5 m4 D0 D5 0 * (dw1 0 / W0) + cBw m0 m5 m4 D0 D5 1 * (dw1 1 / W0) +
      cBw m0 m5 m4 D0 D5 2 * (dw1 2 / W0) + cBw m0 m5 m4 D0 D5 3 * (dw1 3 / W0)) +
    2 * (((m4 0 : ℂ) * D0 0 + (m4 1 : ℂ) * D0 1 + (m4 2 : ℂ) * D0 2 + (m4 3 : ℂ) * D0 3) / W0) *
      (cA m0 m5 m4 D0 D5 0 / Z 0 + cA m0 m5 m4 D0 D5 1 / Z 1 + cA m0 m5 m4 D0 D5 2 / Z 2 + cA m0 m5 m4 D0 D5 3 / Z 3) -
    (1 / 2 : ℂ) * cG64 m4 Z W P dz1 dw1 dz2t dw2t

/-- `qz_ab`, `qw_ab` of the order-2 system. -/
noncomputable def cqz (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz1 dw1 : Fin 4 → ℂ) (a b : Fin 4) : ℂ :=
  (m4 a : ℂ) * (m4 b : ℂ) * dzPairQuadZ2 (Z a - Z b) (W a - W b) (P a b) (dz1 a - dz1 b) (dw1 a - dw1 b)

noncomputable def cqw (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz1 dw1 : Fin 4 → ℂ) (a b : Fin 4) : ℂ :=
  (m4 a : ℂ) * (m4 b : ℂ) * dzPairQuadW2 (Z a - Z b) (W a - W b) (P a b) (dz1 a - dz1 b) (dw1 a - dw1 b)

/-- **The order-2 shifted system** (`psSys_p1_genM05_order2_linsys_shifted`, reindexed). -/
def ord2Sys (m0 m5 : ℝ) (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (D0 D5 dz1 dw1 dz2t dw2t : Fin 4 → ℂ) :
    Prop :=
  Universal4BodyLinSysGen (m4 0) (m4 1) (m4 2) (m4 3) (Z 0) (Z 1) (Z 2) (Z 3) (W 0) (W 1) (W 2) (W 3)
    (P 0 1) (P 0 2) (P 0 3) (P 1 2) (P 1 3) (P 2 3)
    (cqz m4 Z W P dz1 dw1 0 1 + cqz m4 Z W P dz1 dw1 0 2 + cqz m4 Z W P dz1 dw1 0 3)
    (cqz m4 Z W P dz1 dw1 1 0 + cqz m4 Z W P dz1 dw1 1 2 + cqz m4 Z W P dz1 dw1 1 3)
    (cqz m4 Z W P dz1 dw1 2 0 + cqz m4 Z W P dz1 dw1 2 1 + cqz m4 Z W P dz1 dw1 2 3)
    (cqz m4 Z W P dz1 dw1 3 0 + cqz m4 Z W P dz1 dw1 3 1 + cqz m4 Z W P dz1 dw1 3 2)
    (cqw m4 Z W P dz1 dw1 0 1 + cqw m4 Z W P dz1 dw1 0 2 + cqw m4 Z W P dz1 dw1 0 3 -
      (3 / 2 : ℂ) * cA m0 m5 m4 D0 D5 0 * (dz1 0 / Z 0 ^ 2))
    (cqw m4 Z W P dz1 dw1 1 0 + cqw m4 Z W P dz1 dw1 1 2 + cqw m4 Z W P dz1 dw1 1 3 -
      (3 / 2 : ℂ) * cA m0 m5 m4 D0 D5 1 * (dz1 1 / Z 1 ^ 2))
    (cqw m4 Z W P dz1 dw1 2 0 + cqw m4 Z W P dz1 dw1 2 1 + cqw m4 Z W P dz1 dw1 2 3 -
      (3 / 2 : ℂ) * cA m0 m5 m4 D0 D5 2 * (dz1 2 / Z 2 ^ 2))
    (cqw m4 Z W P dz1 dw1 3 0 + cqw m4 Z W P dz1 dw1 3 1 + cqw m4 Z W P dz1 dw1 3 2 -
      (3 / 2 : ℂ) * cA m0 m5 m4 D0 D5 3 * (dz1 3 / Z 3 ^ 2))
    (dz2t 0) (dz2t 1) (dz2t 2) (dz2t 3) (dw2t 0) (dw2t 1) (dw2t 2) (dw2t 3)

end GBC127A1.TH2

-- ### GBC127A1.MinkTH3V2 (text MinkTH3V2.lean, sha256 4015298c88572f18;
--     final olean b671881a93b0c44c)

namespace GBC127A1.TH3

open Smale6AllMasses.Class127Dziobek Smale6AllMasses.Class127Asym
open C127Asm C127T3 GBC127A1.TH2

/-- The order-1 data of a gauge `k0` with H = 0 and T3 = 0. -/
def T3Data (m0 m5 : ℝ) (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (W0 W5 Z0 Z5 : ℂ) (D0 D5 : Fin 4 → ℂ)
    (k0 : Fin 4) (dz dw : Fin 4 → ℂ) : Prop :=
  dz k0 = 0 ∧ (∀ i, K4LinRowZ m4 Z W P dz dw i = 0) ∧ (∀ i, K4LinRowW m4 Z W P dz dw i = bBr m0 m5 m4 Z D0 D5 i) ∧
    bBr m0 m5 m4 Z D0 D5 0 * dz 0 + bBr m0 m5 m4 Z D0 D5 1 * dz 1 + bBr m0 m5 m4 Z D0 D5 2 * dz 2 +
      bBr m0 m5 m4 Z D0 D5 3 * dz 3 = 0 ∧
    coreT3 m0 m5 m4 Z W P W0 W5 Z0 Z5 D0 D5 dz dw = 0

/-- **The final germ-core data.** -/
structure GermCore127F (m0 m5 : ℝ) (m4 : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (W0 W5 : ℂ)
    (D0 D5 : Fin 4 → ℂ) (Z0 Z5 P05 : ℂ) (e : ℝ) : Prop where
  base : GermCore127 m0 m5 m4 Z W P W0 W5 D0 D5
  hP05 : ((m0 + m5 : ℝ) : ℂ) * P05 ^ 3 = 1
  hr05 : P05 ^ 2 * (Z0 - Z5) * (W0 - W5) = 1
  hcomB : (m0 : ℂ) * Z0 + (m5 : ℂ) * Z5 = 0
  hT3 : AugInjCore m4 Z W P (bBr m0 m5 m4 Z D0 D5) →
    ∀ k0 : Fin 4, ∃ dz dw : Fin 4 → ℂ, T3Data m0 m5 m4 Z W P W0 W5 Z0 Z5 D0 D5 k0 dz dw
  he : 0 < e
  hEeq : ((m0 * m5 : ℝ) : ℂ) * P05 + k4CoreEnergy m4 P = (e : ℂ)
  hHold : (m0 * m4 0 + m0 * m4 1 + m0 * m4 2 + m0 * m4 3 + m0 * m5 + m4 0 * m4 1 + m4 0 * m4 2 + m4 0 * m4 3 +
      m4 0 * m5 + m4 1 * m4 2 + m4 1 * m4 3 + m4 1 * m5 + m4 2 * m4 3 + m4 2 * m5 + m4 3 * m5) ^ 3 ≤
    (m0 + m4 0 + m4 1 + m4 2 + m4 3 + m5) * e ^ 3
  hT4 : AugInjCore m4 Z W P (bBr m0 m5 m4 Z D0 D5) →
    ∀ k0 : Fin 4, ∃ dz1 dw1 dz2t dw2t : Fin 4 → ℂ, T3Data m0 m5 m4 Z W P W0 W5 Z0 Z5 D0 D5 k0 dz1 dw1 ∧
      dz2t k0 = 0 ∧ ord2Sys m0 m5 m4 Z W P D0 D5 dz1 dw1 dz2t dw2t ∧
      coreT4 m0 m5 m4 Z W P Z0 W0 D0 D5 dz1 dw1 dz2t dw2t = 0

end GBC127A1.TH3

-- ### MinkK2.VertexChartV1 (text VertexChartV1.lean, sha256 73e8e8db77baf071;
--     final olean c5ab887ae3d600c5)

namespace MinkK2.Vx

open C127Asm GBC127A1.MinkSkel

/-- `CoreLinkTH` over the frozen core data `GermCore127F` of `GBC127A1.TH3.MinkCoreTH3`. -/
def CoreLinkF (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (c0 : ℝ) : Prop :=
  ∃ (m0 m5 : ℝ) (Z W : Fin 4 → ℂ) (Pc : Fin 4 → Fin 4 → ℂ) (W0 W5 : ℂ) (D0 D5 : Fin 4 → ℂ) (Z0 Z5 P05 : ℂ) (e : ℝ)
    (a b : ℂ) (s κ : ℝ),
    GBC127A1.TH3.GermCore127F m0 m5 m Z W Pc W0 W5 D0 D5 Z0 Z5 P05 e ∧ a ≠ 0 ∧ b ≠ 0 ∧ (∀ k, a * Z k = (A k : ℂ)) ∧
      (s = 1 ∨ s = -1) ∧ (κ : ℂ) = a * b ∧ c0 = s * κ ∧ (∀ k, ((s : ℂ) * b) * W k = (B k : ℂ)) ∧
      (∀ i j, i ≠ j → Pc i j = (P i j : ℂ))

/-- `CaseOn` with the `GermCore127F` link (the case form of the frozen `MinkCoreTH3`). -/
def CaseOnF (eps : Fin 4 → Fin 4 → ℝ) (t0 t1 t2 t3 sK : ℝ) (X : List ℝ → Prop) : Prop :=
  ∀ (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam c0 sig : ℝ), MinkChainData eps A B m P lam c0 →
    lam = 1 / (m 0 + m 1 + m 2 + m 3) → HoldR m P → T1Poly m A →
    (∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * Del A B k * Del A B l) →
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * t0 * Del A B 0 ∧ 0 < ε * t1 * Del A B 1 ∧ 0 < ε * t2 * Del A B 2 ∧
      0 < ε * t3 * Del A B 3) →
    0 < sK * sig → CoreLinkF A B m P c0 → X (cpt A B) → False

end MinkK2.Vx

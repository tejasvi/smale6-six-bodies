import PTMKindLP1NLEKEM_mmkn1_v1
import PTMKindLP1NLEK_spsp1_v1
import PTMSemSym_v1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! KLiftMK1b.L931M.EdgeNodesF0 (kliftMK1b, gen_edge_inv_v2.py): node-local semantics of FP_LP1NLEKEM, nodes 0..116. -/

namespace KLiftMK1b.L931M

open PTM SPSP1.D3PTMN MMKN1.D3PTMN

theorem nF_0 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 0 = (((1152921504606846976 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ 60 := by
  have hk : symAt FP_LP1NLEKEM 0 = (.cst (1152921504606846976) (0) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_1 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 1 = (((576460752303423488 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ 60 := by
  have hk : symAt FP_LP1NLEKEM 1 = (.cst (576460752303423488) (0) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_2 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 2 = p.getD 0 0 := by
  have hk : symAt FP_LP1NLEKEM 2 = (.pv 0 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_3 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 3 = p.getD 1 0 := by
  have hk : symAt FP_LP1NLEKEM 3 = (.pv 1 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_4 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 4 = p.getD 2 0 := by
  have hk : symAt FP_LP1NLEKEM 4 = (.pv 2 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_5 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 5 = semAt 60 b f p FP_LP1NLEKEM 2 * semAt 60 b f p FP_LP1NLEKEM 2 := by
  have hk : symAt FP_LP1NLEKEM 5 = (.mul (symAt FP_LP1NLEKEM 2) (symAt FP_LP1NLEKEM 2) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_6 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 6 = semAt 60 b f p FP_LP1NLEKEM 5 * semAt 60 b f p FP_LP1NLEKEM 2 := by
  have hk : symAt FP_LP1NLEKEM 6 = (.mul (symAt FP_LP1NLEKEM 5) (symAt FP_LP1NLEKEM 2) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_7 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 7 = semAt 60 b f p FP_LP1NLEKEM 0 - semAt 60 b f p FP_LP1NLEKEM 6 := by
  have hk : symAt FP_LP1NLEKEM 7 = (.sub (symAt FP_LP1NLEKEM 0) (symAt FP_LP1NLEKEM 6) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_8 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 8 = semAt 60 b f p FP_LP1NLEKEM 7 * semAt 60 b f p FP_LP1NLEKEM 1 := by
  have hk : symAt FP_LP1NLEKEM 8 = (.mul (symAt FP_LP1NLEKEM 7) (symAt FP_LP1NLEKEM 1) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_9 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 9 = -semAt 60 b f p FP_LP1NLEKEM 1 := by
  have hk : symAt FP_LP1NLEKEM 9 = (.neg (symAt FP_LP1NLEKEM 1) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_10 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 10 = f.getD 0 0 := by
  have hk : symAt FP_LP1NLEKEM 10 = (.fv 0 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_11 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 11 = f.getD 1 0 := by
  have hk : symAt FP_LP1NLEKEM 11 = (.fv 1 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_12 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 12 = f.getD 2 0 := by
  have hk : symAt FP_LP1NLEKEM 12 = (.fv 2 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_13 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 13 = f.getD 3 0 := by
  have hk : symAt FP_LP1NLEKEM 13 = (.fv 3 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_14 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 14 = f.getD 4 0 := by
  have hk : symAt FP_LP1NLEKEM 14 = (.fv 4 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_15 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 15 = f.getD 5 0 := by
  have hk : symAt FP_LP1NLEKEM 15 = (.fv 5 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_16 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 16 = f.getD 6 0 := by
  have hk : symAt FP_LP1NLEKEM 16 = (.fv 6 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_17 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 17 = f.getD 7 0 := by
  have hk : symAt FP_LP1NLEKEM 17 = (.fv 7 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_18 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 18 = f.getD 8 0 := by
  have hk : symAt FP_LP1NLEKEM 18 = (.fv 8 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_19 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 19 = f.getD 9 0 := by
  have hk : symAt FP_LP1NLEKEM 19 = (.fv 9 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_20 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 20 = f.getD 10 0 := by
  have hk : symAt FP_LP1NLEKEM 20 = (.fv 10 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_21 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 21 = f.getD 11 0 := by
  have hk : symAt FP_LP1NLEKEM 21 = (.fv 11 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_22 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 22 = f.getD 12 0 := by
  have hk : symAt FP_LP1NLEKEM 22 = (.fv 12 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_23 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 23 = f.getD 13 0 := by
  have hk : symAt FP_LP1NLEKEM 23 = (.fv 13 : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_24 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 24 = (((1152921504606846976 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ 60 := by
  have hk : symAt FP_LP1NLEKEM 24 = (.cst (1152921504606846976) (0) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_25 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 25 = (((0 : ℤ) : ℂ) + ((1152921504606846976 : ℤ) : ℂ) * Complex.I) / 2 ^ 60 := by
  have hk : symAt FP_LP1NLEKEM 25 = (.cst (0) (1152921504606846976) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_26 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 26 = semAt 60 b f p FP_LP1NLEKEM 2 * semAt 60 b f p FP_LP1NLEKEM 2 := by
  have hk : symAt FP_LP1NLEKEM 26 = (.mul (symAt FP_LP1NLEKEM 2) (symAt FP_LP1NLEKEM 2) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_27 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 27 = semAt 60 b f p FP_LP1NLEKEM 2 * semAt 60 b f p FP_LP1NLEKEM 26 := by
  have hk : symAt FP_LP1NLEKEM 27 = (.mul (symAt FP_LP1NLEKEM 2) (symAt FP_LP1NLEKEM 26) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_28 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 28 = semAt 60 b f p FP_LP1NLEKEM 24 - semAt 60 b f p FP_LP1NLEKEM 27 := by
  have hk : symAt FP_LP1NLEKEM 28 = (.sub (symAt FP_LP1NLEKEM 24) (symAt FP_LP1NLEKEM 27) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_29 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 29 = semAt 60 b f p FP_LP1NLEKEM 28 - semAt 60 b f p FP_LP1NLEKEM 8 := by
  have hk : symAt FP_LP1NLEKEM 29 = (.sub (symAt FP_LP1NLEKEM 28) (symAt FP_LP1NLEKEM 8) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_30 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 30 = -semAt 60 b f p FP_LP1NLEKEM 9 := by
  have hk : symAt FP_LP1NLEKEM 30 = (.neg (symAt FP_LP1NLEKEM 9) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_31 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 31 = -semAt 60 b f p FP_LP1NLEKEM 25 := by
  have hk : symAt FP_LP1NLEKEM 31 = (.neg (symAt FP_LP1NLEKEM 25) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_32 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 32 = semAt 60 b f p FP_LP1NLEKEM 8 * semAt 60 b f p FP_LP1NLEKEM 31 := by
  have hk : symAt FP_LP1NLEKEM 32 = (.mul (symAt FP_LP1NLEKEM 8) (symAt FP_LP1NLEKEM 31) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_33 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 33 = semAt 60 b f p FP_LP1NLEKEM 8 * semAt 60 b f p FP_LP1NLEKEM 4 := by
  have hk : symAt FP_LP1NLEKEM 33 = (.mul (symAt FP_LP1NLEKEM 8) (symAt FP_LP1NLEKEM 4) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_34 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 34 = semAt 60 b f p FP_LP1NLEKEM 9 * semAt 60 b f p FP_LP1NLEKEM 31 := by
  have hk : symAt FP_LP1NLEKEM 34 = (.mul (symAt FP_LP1NLEKEM 9) (symAt FP_LP1NLEKEM 31) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_35 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 35 = semAt 60 b f p FP_LP1NLEKEM 9 * semAt 60 b f p FP_LP1NLEKEM 4 := by
  have hk : symAt FP_LP1NLEKEM 35 = (.mul (symAt FP_LP1NLEKEM 9) (symAt FP_LP1NLEKEM 4) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_36 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 36 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 35 := by
  have hk : symAt FP_LP1NLEKEM 36 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 35) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_37 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 37 = semAt 60 b f p FP_LP1NLEKEM 33 + semAt 60 b f p FP_LP1NLEKEM 34 := by
  have hk : symAt FP_LP1NLEKEM 37 = (.add (symAt FP_LP1NLEKEM 33) (symAt FP_LP1NLEKEM 34) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_38 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 38 = semAt 60 b f p FP_LP1NLEKEM 37 + semAt 60 b f p FP_LP1NLEKEM 36 := by
  have hk : symAt FP_LP1NLEKEM 38 = (.add (symAt FP_LP1NLEKEM 37) (symAt FP_LP1NLEKEM 36) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_39 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 39 = semAt 60 b f p FP_LP1NLEKEM 32 * semAt 60 b f p FP_LP1NLEKEM 10 := by
  have hk : symAt FP_LP1NLEKEM 39 = (.mul (symAt FP_LP1NLEKEM 32) (symAt FP_LP1NLEKEM 10) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_40 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 40 = semAt 60 b f p FP_LP1NLEKEM 32 * semAt 60 b f p FP_LP1NLEKEM 17 := by
  have hk : symAt FP_LP1NLEKEM 40 = (.mul (symAt FP_LP1NLEKEM 32) (symAt FP_LP1NLEKEM 17) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_41 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 41 = semAt 60 b f p FP_LP1NLEKEM 38 * semAt 60 b f p FP_LP1NLEKEM 10 := by
  have hk : symAt FP_LP1NLEKEM 41 = (.mul (symAt FP_LP1NLEKEM 38) (symAt FP_LP1NLEKEM 10) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_42 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 42 = semAt 60 b f p FP_LP1NLEKEM 38 * semAt 60 b f p FP_LP1NLEKEM 17 := by
  have hk : symAt FP_LP1NLEKEM 42 = (.mul (symAt FP_LP1NLEKEM 38) (symAt FP_LP1NLEKEM 17) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_43 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 43 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 42 := by
  have hk : symAt FP_LP1NLEKEM 43 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 42) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_44 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 44 = semAt 60 b f p FP_LP1NLEKEM 40 + semAt 60 b f p FP_LP1NLEKEM 41 := by
  have hk : symAt FP_LP1NLEKEM 44 = (.add (symAt FP_LP1NLEKEM 40) (symAt FP_LP1NLEKEM 41) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_45 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 45 = semAt 60 b f p FP_LP1NLEKEM 44 + semAt 60 b f p FP_LP1NLEKEM 43 := by
  have hk : symAt FP_LP1NLEKEM 45 = (.add (symAt FP_LP1NLEKEM 44) (symAt FP_LP1NLEKEM 43) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_46 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 46 = semAt 60 b f p FP_LP1NLEKEM 25 + semAt 60 b f p FP_LP1NLEKEM 39 := by
  have hk : symAt FP_LP1NLEKEM 46 = (.add (symAt FP_LP1NLEKEM 25) (symAt FP_LP1NLEKEM 39) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_47 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 47 = semAt 60 b f p FP_LP1NLEKEM 4 + semAt 60 b f p FP_LP1NLEKEM 45 := by
  have hk : symAt FP_LP1NLEKEM 47 = (.add (symAt FP_LP1NLEKEM 4) (symAt FP_LP1NLEKEM 45) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_48 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 48 = semAt 60 b f p FP_LP1NLEKEM 29 * semAt 60 b f p FP_LP1NLEKEM 31 := by
  have hk : symAt FP_LP1NLEKEM 48 = (.mul (symAt FP_LP1NLEKEM 29) (symAt FP_LP1NLEKEM 31) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_49 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 49 = semAt 60 b f p FP_LP1NLEKEM 29 * semAt 60 b f p FP_LP1NLEKEM 4 := by
  have hk : symAt FP_LP1NLEKEM 49 = (.mul (symAt FP_LP1NLEKEM 29) (symAt FP_LP1NLEKEM 4) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_50 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 50 = semAt 60 b f p FP_LP1NLEKEM 30 * semAt 60 b f p FP_LP1NLEKEM 31 := by
  have hk : symAt FP_LP1NLEKEM 50 = (.mul (symAt FP_LP1NLEKEM 30) (symAt FP_LP1NLEKEM 31) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_51 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 51 = semAt 60 b f p FP_LP1NLEKEM 30 * semAt 60 b f p FP_LP1NLEKEM 4 := by
  have hk : symAt FP_LP1NLEKEM 51 = (.mul (symAt FP_LP1NLEKEM 30) (symAt FP_LP1NLEKEM 4) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_52 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 52 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 51 := by
  have hk : symAt FP_LP1NLEKEM 52 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 51) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_53 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 53 = semAt 60 b f p FP_LP1NLEKEM 49 + semAt 60 b f p FP_LP1NLEKEM 50 := by
  have hk : symAt FP_LP1NLEKEM 53 = (.add (symAt FP_LP1NLEKEM 49) (symAt FP_LP1NLEKEM 50) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_54 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 54 = semAt 60 b f p FP_LP1NLEKEM 53 + semAt 60 b f p FP_LP1NLEKEM 52 := by
  have hk : symAt FP_LP1NLEKEM 54 = (.add (symAt FP_LP1NLEKEM 53) (symAt FP_LP1NLEKEM 52) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_55 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 55 = semAt 60 b f p FP_LP1NLEKEM 48 * semAt 60 b f p FP_LP1NLEKEM 11 := by
  have hk : symAt FP_LP1NLEKEM 55 = (.mul (symAt FP_LP1NLEKEM 48) (symAt FP_LP1NLEKEM 11) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_56 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 56 = semAt 60 b f p FP_LP1NLEKEM 48 * semAt 60 b f p FP_LP1NLEKEM 18 := by
  have hk : symAt FP_LP1NLEKEM 56 = (.mul (symAt FP_LP1NLEKEM 48) (symAt FP_LP1NLEKEM 18) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_57 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 57 = semAt 60 b f p FP_LP1NLEKEM 54 * semAt 60 b f p FP_LP1NLEKEM 11 := by
  have hk : symAt FP_LP1NLEKEM 57 = (.mul (symAt FP_LP1NLEKEM 54) (symAt FP_LP1NLEKEM 11) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_58 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 58 = semAt 60 b f p FP_LP1NLEKEM 54 * semAt 60 b f p FP_LP1NLEKEM 18 := by
  have hk : symAt FP_LP1NLEKEM 58 = (.mul (symAt FP_LP1NLEKEM 54) (symAt FP_LP1NLEKEM 18) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_59 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 59 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 58 := by
  have hk : symAt FP_LP1NLEKEM 59 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 58) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_60 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 60 = semAt 60 b f p FP_LP1NLEKEM 56 + semAt 60 b f p FP_LP1NLEKEM 57 := by
  have hk : symAt FP_LP1NLEKEM 60 = (.add (symAt FP_LP1NLEKEM 56) (symAt FP_LP1NLEKEM 57) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_61 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 61 = semAt 60 b f p FP_LP1NLEKEM 60 + semAt 60 b f p FP_LP1NLEKEM 59 := by
  have hk : symAt FP_LP1NLEKEM 61 = (.add (symAt FP_LP1NLEKEM 60) (symAt FP_LP1NLEKEM 59) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_62 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 62 = semAt 60 b f p FP_LP1NLEKEM 46 + semAt 60 b f p FP_LP1NLEKEM 55 := by
  have hk : symAt FP_LP1NLEKEM 62 = (.add (symAt FP_LP1NLEKEM 46) (symAt FP_LP1NLEKEM 55) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_63 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 63 = semAt 60 b f p FP_LP1NLEKEM 47 + semAt 60 b f p FP_LP1NLEKEM 61 := by
  have hk : symAt FP_LP1NLEKEM 63 = (.add (symAt FP_LP1NLEKEM 47) (symAt FP_LP1NLEKEM 61) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_64 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 64 = semAt 60 b f p FP_LP1NLEKEM 27 * semAt 60 b f p FP_LP1NLEKEM 27 := by
  have hk : symAt FP_LP1NLEKEM 64 = (.mul (symAt FP_LP1NLEKEM 27) (symAt FP_LP1NLEKEM 27) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_65 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 65 = semAt 60 b f p FP_LP1NLEKEM 27 * semAt 60 b f p FP_LP1NLEKEM 64 := by
  have hk : symAt FP_LP1NLEKEM 65 = (.mul (symAt FP_LP1NLEKEM 27) (symAt FP_LP1NLEKEM 64) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_66 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 66 = semAt 60 b f p FP_LP1NLEKEM 10 * semAt 60 b f p FP_LP1NLEKEM 10 := by
  have hk : symAt FP_LP1NLEKEM 66 = (.mul (symAt FP_LP1NLEKEM 10) (symAt FP_LP1NLEKEM 10) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_67 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 67 = semAt 60 b f p FP_LP1NLEKEM 10 * semAt 60 b f p FP_LP1NLEKEM 17 := by
  have hk : symAt FP_LP1NLEKEM 67 = (.mul (symAt FP_LP1NLEKEM 10) (symAt FP_LP1NLEKEM 17) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_68 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 68 = semAt 60 b f p FP_LP1NLEKEM 17 * semAt 60 b f p FP_LP1NLEKEM 10 := by
  have hk : symAt FP_LP1NLEKEM 68 = (.mul (symAt FP_LP1NLEKEM 17) (symAt FP_LP1NLEKEM 10) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_69 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 69 = semAt 60 b f p FP_LP1NLEKEM 17 * semAt 60 b f p FP_LP1NLEKEM 17 := by
  have hk : symAt FP_LP1NLEKEM 69 = (.mul (symAt FP_LP1NLEKEM 17) (symAt FP_LP1NLEKEM 17) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_70 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 70 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 69 := by
  have hk : symAt FP_LP1NLEKEM 70 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 69) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_71 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 71 = semAt 60 b f p FP_LP1NLEKEM 67 + semAt 60 b f p FP_LP1NLEKEM 68 := by
  have hk : symAt FP_LP1NLEKEM 71 = (.add (symAt FP_LP1NLEKEM 67) (symAt FP_LP1NLEKEM 68) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_72 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 72 = semAt 60 b f p FP_LP1NLEKEM 71 + semAt 60 b f p FP_LP1NLEKEM 70 := by
  have hk : symAt FP_LP1NLEKEM 72 = (.add (symAt FP_LP1NLEKEM 71) (symAt FP_LP1NLEKEM 70) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_73 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 73 = semAt 60 b f p FP_LP1NLEKEM 65 * semAt 60 b f p FP_LP1NLEKEM 66 := by
  have hk : symAt FP_LP1NLEKEM 73 = (.mul (symAt FP_LP1NLEKEM 65) (symAt FP_LP1NLEKEM 66) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_74 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 74 = semAt 60 b f p FP_LP1NLEKEM 65 * semAt 60 b f p FP_LP1NLEKEM 72 := by
  have hk : symAt FP_LP1NLEKEM 74 = (.mul (symAt FP_LP1NLEKEM 65) (symAt FP_LP1NLEKEM 72) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_75 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 75 = semAt 60 b f p FP_LP1NLEKEM 11 * semAt 60 b f p FP_LP1NLEKEM 11 := by
  have hk : symAt FP_LP1NLEKEM 75 = (.mul (symAt FP_LP1NLEKEM 11) (symAt FP_LP1NLEKEM 11) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_76 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 76 = semAt 60 b f p FP_LP1NLEKEM 11 * semAt 60 b f p FP_LP1NLEKEM 18 := by
  have hk : symAt FP_LP1NLEKEM 76 = (.mul (symAt FP_LP1NLEKEM 11) (symAt FP_LP1NLEKEM 18) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_77 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 77 = semAt 60 b f p FP_LP1NLEKEM 18 * semAt 60 b f p FP_LP1NLEKEM 11 := by
  have hk : symAt FP_LP1NLEKEM 77 = (.mul (symAt FP_LP1NLEKEM 18) (symAt FP_LP1NLEKEM 11) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_78 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 78 = semAt 60 b f p FP_LP1NLEKEM 18 * semAt 60 b f p FP_LP1NLEKEM 18 := by
  have hk : symAt FP_LP1NLEKEM 78 = (.mul (symAt FP_LP1NLEKEM 18) (symAt FP_LP1NLEKEM 18) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_79 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 79 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 78 := by
  have hk : symAt FP_LP1NLEKEM 79 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 78) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_80 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 80 = semAt 60 b f p FP_LP1NLEKEM 76 + semAt 60 b f p FP_LP1NLEKEM 77 := by
  have hk : symAt FP_LP1NLEKEM 80 = (.add (symAt FP_LP1NLEKEM 76) (symAt FP_LP1NLEKEM 77) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_81 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 81 = semAt 60 b f p FP_LP1NLEKEM 80 + semAt 60 b f p FP_LP1NLEKEM 79 := by
  have hk : symAt FP_LP1NLEKEM 81 = (.add (symAt FP_LP1NLEKEM 80) (symAt FP_LP1NLEKEM 79) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_82 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 82 = semAt 60 b f p FP_LP1NLEKEM 73 * semAt 60 b f p FP_LP1NLEKEM 75 := by
  have hk : symAt FP_LP1NLEKEM 82 = (.mul (symAt FP_LP1NLEKEM 73) (symAt FP_LP1NLEKEM 75) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_83 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 83 = semAt 60 b f p FP_LP1NLEKEM 73 * semAt 60 b f p FP_LP1NLEKEM 81 := by
  have hk : symAt FP_LP1NLEKEM 83 = (.mul (symAt FP_LP1NLEKEM 73) (symAt FP_LP1NLEKEM 81) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_84 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 84 = semAt 60 b f p FP_LP1NLEKEM 74 * semAt 60 b f p FP_LP1NLEKEM 75 := by
  have hk : symAt FP_LP1NLEKEM 84 = (.mul (symAt FP_LP1NLEKEM 74) (symAt FP_LP1NLEKEM 75) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_85 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 85 = semAt 60 b f p FP_LP1NLEKEM 74 * semAt 60 b f p FP_LP1NLEKEM 81 := by
  have hk : symAt FP_LP1NLEKEM 85 = (.mul (symAt FP_LP1NLEKEM 74) (symAt FP_LP1NLEKEM 81) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_86 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 86 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 85 := by
  have hk : symAt FP_LP1NLEKEM 86 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 85) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_87 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 87 = semAt 60 b f p FP_LP1NLEKEM 83 + semAt 60 b f p FP_LP1NLEKEM 84 := by
  have hk : symAt FP_LP1NLEKEM 87 = (.add (symAt FP_LP1NLEKEM 83) (symAt FP_LP1NLEKEM 84) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_88 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 88 = semAt 60 b f p FP_LP1NLEKEM 87 + semAt 60 b f p FP_LP1NLEKEM 86 := by
  have hk : symAt FP_LP1NLEKEM 88 = (.add (symAt FP_LP1NLEKEM 87) (symAt FP_LP1NLEKEM 86) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_89 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 89 = semAt 60 b f p FP_LP1NLEKEM 8 * semAt 60 b f p FP_LP1NLEKEM 75 := by
  have hk : symAt FP_LP1NLEKEM 89 = (.mul (symAt FP_LP1NLEKEM 8) (symAt FP_LP1NLEKEM 75) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_90 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 90 = semAt 60 b f p FP_LP1NLEKEM 8 * semAt 60 b f p FP_LP1NLEKEM 81 := by
  have hk : symAt FP_LP1NLEKEM 90 = (.mul (symAt FP_LP1NLEKEM 8) (symAt FP_LP1NLEKEM 81) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_91 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 91 = semAt 60 b f p FP_LP1NLEKEM 9 * semAt 60 b f p FP_LP1NLEKEM 75 := by
  have hk : symAt FP_LP1NLEKEM 91 = (.mul (symAt FP_LP1NLEKEM 9) (symAt FP_LP1NLEKEM 75) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_92 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 92 = semAt 60 b f p FP_LP1NLEKEM 9 * semAt 60 b f p FP_LP1NLEKEM 81 := by
  have hk : symAt FP_LP1NLEKEM 92 = (.mul (symAt FP_LP1NLEKEM 9) (symAt FP_LP1NLEKEM 81) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_93 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 93 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 92 := by
  have hk : symAt FP_LP1NLEKEM 93 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 92) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_94 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 94 = semAt 60 b f p FP_LP1NLEKEM 90 + semAt 60 b f p FP_LP1NLEKEM 91 := by
  have hk : symAt FP_LP1NLEKEM 94 = (.add (symAt FP_LP1NLEKEM 90) (symAt FP_LP1NLEKEM 91) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_95 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 95 = semAt 60 b f p FP_LP1NLEKEM 94 + semAt 60 b f p FP_LP1NLEKEM 93 := by
  have hk : symAt FP_LP1NLEKEM 95 = (.add (symAt FP_LP1NLEKEM 94) (symAt FP_LP1NLEKEM 93) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_96 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 96 = semAt 60 b f p FP_LP1NLEKEM 82 + semAt 60 b f p FP_LP1NLEKEM 89 := by
  have hk : symAt FP_LP1NLEKEM 96 = (.add (symAt FP_LP1NLEKEM 82) (symAt FP_LP1NLEKEM 89) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_97 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 97 = semAt 60 b f p FP_LP1NLEKEM 88 + semAt 60 b f p FP_LP1NLEKEM 95 := by
  have hk : symAt FP_LP1NLEKEM 97 = (.add (symAt FP_LP1NLEKEM 88) (symAt FP_LP1NLEKEM 95) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_98 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 98 = semAt 60 b f p FP_LP1NLEKEM 29 * semAt 60 b f p FP_LP1NLEKEM 66 := by
  have hk : symAt FP_LP1NLEKEM 98 = (.mul (symAt FP_LP1NLEKEM 29) (symAt FP_LP1NLEKEM 66) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_99 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 99 = semAt 60 b f p FP_LP1NLEKEM 29 * semAt 60 b f p FP_LP1NLEKEM 72 := by
  have hk : symAt FP_LP1NLEKEM 99 = (.mul (symAt FP_LP1NLEKEM 29) (symAt FP_LP1NLEKEM 72) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_100 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 100 = semAt 60 b f p FP_LP1NLEKEM 30 * semAt 60 b f p FP_LP1NLEKEM 66 := by
  have hk : symAt FP_LP1NLEKEM 100 = (.mul (symAt FP_LP1NLEKEM 30) (symAt FP_LP1NLEKEM 66) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_101 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 101 = semAt 60 b f p FP_LP1NLEKEM 30 * semAt 60 b f p FP_LP1NLEKEM 72 := by
  have hk : symAt FP_LP1NLEKEM 101 = (.mul (symAt FP_LP1NLEKEM 30) (symAt FP_LP1NLEKEM 72) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_102 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 102 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 101 := by
  have hk : symAt FP_LP1NLEKEM 102 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 101) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_103 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 103 = semAt 60 b f p FP_LP1NLEKEM 99 + semAt 60 b f p FP_LP1NLEKEM 100 := by
  have hk : symAt FP_LP1NLEKEM 103 = (.add (symAt FP_LP1NLEKEM 99) (symAt FP_LP1NLEKEM 100) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_104 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 104 = semAt 60 b f p FP_LP1NLEKEM 103 + semAt 60 b f p FP_LP1NLEKEM 102 := by
  have hk : symAt FP_LP1NLEKEM 104 = (.add (symAt FP_LP1NLEKEM 103) (symAt FP_LP1NLEKEM 102) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_105 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 105 = semAt 60 b f p FP_LP1NLEKEM 96 + semAt 60 b f p FP_LP1NLEKEM 98 := by
  have hk : symAt FP_LP1NLEKEM 105 = (.add (symAt FP_LP1NLEKEM 96) (symAt FP_LP1NLEKEM 98) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_106 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 106 = semAt 60 b f p FP_LP1NLEKEM 97 + semAt 60 b f p FP_LP1NLEKEM 104 := by
  have hk : symAt FP_LP1NLEKEM 106 = (.add (symAt FP_LP1NLEKEM 97) (symAt FP_LP1NLEKEM 104) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_107 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 107 = semAt 60 b f p FP_LP1NLEKEM 14 * semAt 60 b f p FP_LP1NLEKEM 14 := by
  have hk : symAt FP_LP1NLEKEM 107 = (.mul (symAt FP_LP1NLEKEM 14) (symAt FP_LP1NLEKEM 14) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_108 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 108 = semAt 60 b f p FP_LP1NLEKEM 14 * semAt 60 b f p FP_LP1NLEKEM 21 := by
  have hk : symAt FP_LP1NLEKEM 108 = (.mul (symAt FP_LP1NLEKEM 14) (symAt FP_LP1NLEKEM 21) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_109 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 109 = semAt 60 b f p FP_LP1NLEKEM 21 * semAt 60 b f p FP_LP1NLEKEM 14 := by
  have hk : symAt FP_LP1NLEKEM 109 = (.mul (symAt FP_LP1NLEKEM 21) (symAt FP_LP1NLEKEM 14) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_110 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 110 = semAt 60 b f p FP_LP1NLEKEM 21 * semAt 60 b f p FP_LP1NLEKEM 21 := by
  have hk : symAt FP_LP1NLEKEM 110 = (.mul (symAt FP_LP1NLEKEM 21) (symAt FP_LP1NLEKEM 21) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_111 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 111 = semAt 60 b f p FP_LP1NLEKEM 3 * semAt 60 b f p FP_LP1NLEKEM 110 := by
  have hk : symAt FP_LP1NLEKEM 111 = (.mul (symAt FP_LP1NLEKEM 3) (symAt FP_LP1NLEKEM 110) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_112 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 112 = semAt 60 b f p FP_LP1NLEKEM 108 + semAt 60 b f p FP_LP1NLEKEM 109 := by
  have hk : symAt FP_LP1NLEKEM 112 = (.add (symAt FP_LP1NLEKEM 108) (symAt FP_LP1NLEKEM 109) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_113 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 113 = semAt 60 b f p FP_LP1NLEKEM 112 + semAt 60 b f p FP_LP1NLEKEM 111 := by
  have hk : symAt FP_LP1NLEKEM 113 = (.add (symAt FP_LP1NLEKEM 112) (symAt FP_LP1NLEKEM 111) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_114 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 114 = semAt 60 b f p FP_LP1NLEKEM 64 * semAt 60 b f p FP_LP1NLEKEM 66 := by
  have hk : symAt FP_LP1NLEKEM 114 = (.mul (symAt FP_LP1NLEKEM 64) (symAt FP_LP1NLEKEM 66) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_115 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 115 = semAt 60 b f p FP_LP1NLEKEM 64 * semAt 60 b f p FP_LP1NLEKEM 72 := by
  have hk : symAt FP_LP1NLEKEM 115 = (.mul (symAt FP_LP1NLEKEM 64) (symAt FP_LP1NLEKEM 72) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
theorem nF_116 (b : ℕ → ℂ) (f p : List ℂ) : semAt 60 b f p FP_LP1NLEKEM 116 = semAt 60 b f p FP_LP1NLEKEM 114 - semAt 60 b f p FP_LP1NLEKEM 24 := by
  have hk : symAt FP_LP1NLEKEM 116 = (.sub (symAt FP_LP1NLEKEM 114) (symAt FP_LP1NLEKEM 24) : SE) := by decide +kernel
  simp only [semAt_eq_eval, hk, SE.eval]
end KLiftMK1b.L931M

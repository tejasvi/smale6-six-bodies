import AL2E3Glue3V1
import WE3PBLc10267k75n039
import AL2E3ZPBLc10267k75n039c0

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! AL2E3BBLc10267k75n039V1 (hpAL2, e3lim/py/e3x_glue_gen_v3.py): hE3 on the box x2 in [295/4096, 37/512], x3 in [7913/32768, 4005/16384]: pinned E3 strip `WE3PBLc10267k75n039.P0` (mode 4)
+ zeta-Pellet tree with the same K; `K3R = K3 WE3PBLc10267k75n039.P0.S.Kset` (compact). Std axioms only. -/

noncomputable section

namespace AL2E3BBLc10267k75n039V1

open Complex HpureE3Zone2 WallE1 AL2E3ZP AL2E3ZPSound AL2E3Glue

def K3R : Set (Fin 6 → ℂ) := K3 WE3PBLc10267k75n039.P0.S.Kset

theorem isCompact_K3R : IsCompact K3R := isCompact_K3 (WStrip.Kset_compact _)

theorem hE3 (x2 x3 : ℝ) (h1 : (295 / 4096 : ℝ) ≤ x2) (h2 : x2 ≤ (37 / 512 : ℝ)) (h3 : (7913 / 32768 : ℝ) ≤ x3) (h4 : x3 ≤ (4005 / 16384 : ℝ)) (Y : Fin 6 → ℂ)
    (hG : ∀ k, H2E3ChartV1.e3G x2 x3 0 Y k = 0) : Y ∈ interior K3R := by
  have hsc := scR_eq
  exact col_tree_interior4 WE3PBLc10267k75n039.P0 WE3PBLc10267k75n039.P0_ok WE3PBLc10267k75n039.P0_int AL2E3ZPBLc10267k75n039c0.T_ok (by decide) (by decide) (by decide) x2 x3 (by rw [hsc]; push_cast; linarith) (by rw [hsc]; push_cast; linarith) (by rw [hsc]; push_cast; linarith) (by rw [hsc]; push_cast; linarith) Y hG

theorem hE3_V4 : ∀ p ∈ DBox (295 / 4096 : ℝ) (37 / 512 : ℝ) (7913 / 32768 : ℝ) (4005 / 16384 : ℝ), HpureHRProjLimitV1.NoE3 p.1 p.2 ∨
    ∀ Y : Fin 6 → ℂ, (∀ k, H2E3ChartV1.e3G p.1 p.2 0 Y k = 0) → Y ∈ interior K3R :=
  hE3_V4_box_of hE3

end AL2E3BBLc10267k75n039V1

#print axioms AL2E3BBLc10267k75n039V1.hE3_V4
#print axioms AL2E3BBLc10267k75n039V1.isCompact_K3R

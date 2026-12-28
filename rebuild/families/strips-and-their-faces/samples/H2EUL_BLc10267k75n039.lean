import H2BXe3_BLc10267k75n039
import H2E3MixHRV1

set_option autoImplicit false

noncomputable section

namespace H2EUL_BLc10267k75n039

open HpureHRProjLimitV1

/-! H2EUL_BLc10267k75n039 (hpH2, gen_eul_v1): hR on e3union1 node c10267k75_n039 = [295/4096, 37/512] x [7913/32768, 4005/16384]: six-cone bands (e3 skipped, H2BXe3_BLc10267k75n039) + the E3 limit
certificate hE3 (hypothesis) + the piece chart-image fact hEU3 (hypothesis). -/

theorem hR_node (K : Set (Fin 6 → ℂ)) (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    (hE3 : ∀ p ∈ (H2CellHRMix.QBox (295/4096 : ℚ) (37/512 : ℚ) (7913/32768 : ℚ) (4005/16384 : ℚ)),
      NoE3 p.1 p.2 ∨ ∀ Y : Fin 6 → ℂ, (∀ k, H2E3ChartV1.e3G p.1 p.2 0 Y k = 0) → Y ∈ interior K)
    (hEU3 : ∀ p ∈ (H2CellHRMix.QBox (295/4096 : ℚ) (37/512 : ℚ) (7913/32768 : ℚ) (4005/16384 : ℚ)), ∀ (h : ℂ) (Y : Fin 6 → ℂ), h ≠ 0 → ‖h‖ ≤ h1 → Y ∈ K →
      (((p.1, p.2), H2E3ChartV1.e3chartMap h Y) : (ℝ × ℝ) × (Fin 7 → ℂ)) ∈ U) :
    H2CellHRMix.HROut (H2CellHRMix.QBox (295/4096 : ℚ) (37/512 : ℚ) (7913/32768 : ℚ) (4005/16384 : ℚ)) U :=
  H2E3MixHR.hrOut_qbox_E3 (by norm_num) H2BXe3_BLc10267k75n039.bt H2BXe3_BLc10267k75n039.bt_ok
    (H2E3MixHR.qbox_sub_rect80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) K h1 hh1 U hE3 hEU3

end H2EUL_BLc10267k75n039

#print axioms H2EUL_BLc10267k75n039.hR_node

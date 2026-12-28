import H2NBXe3_EUc8259k51n000
import H2E3MixHRV1

set_option autoImplicit false

noncomputable section

namespace H2NUL_EUc8259k51n000

open HpureHRProjLimitV1

/-! H2NUL_EUc8259k51n000 (hpH2E3h1, gen_eul_tag_v1 = hpH2 gen_eul_v1 form): hR on E3 union node EUc8259k51n000 = [1, 513/512] x [12133/4096, 3]: six-cone bands (e3 skipped, H2NBXe3_EUc8259k51n000) + the E3 limit
certificate hE3 (hypothesis) + the piece chart-image fact hEU3 (hypothesis). -/

theorem hR_node (K : Set (Fin 6 → ℂ)) (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    (hE3 : ∀ p ∈ (H2CellHRMix.QBox (1 : ℚ) (513/512 : ℚ) (12133/4096 : ℚ) (3 : ℚ)),
      NoE3 p.1 p.2 ∨ ∀ Y : Fin 6 → ℂ, (∀ k, H2E3ChartV1.e3G p.1 p.2 0 Y k = 0) → Y ∈ interior K)
    (hEU3 : ∀ p ∈ (H2CellHRMix.QBox (1 : ℚ) (513/512 : ℚ) (12133/4096 : ℚ) (3 : ℚ)), ∀ (h : ℂ) (Y : Fin 6 → ℂ), h ≠ 0 → ‖h‖ ≤ h1 → Y ∈ K →
      (((p.1, p.2), H2E3ChartV1.e3chartMap h Y) : (ℝ × ℝ) × (Fin 7 → ℂ)) ∈ U) :
    H2CellHRMix.HROut (H2CellHRMix.QBox (1 : ℚ) (513/512 : ℚ) (12133/4096 : ℚ) (3 : ℚ)) U :=
  H2E3MixHR.hrOut_qbox_E3 (by norm_num) H2NBXe3_EUc8259k51n000.bt H2NBXe3_EUc8259k51n000.bt_ok
    (H2E3MixHR.qbox_sub_rect80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) K h1 hh1 U hE3 hEU3

end H2NUL_EUc8259k51n000

#print axioms H2NUL_EUc8259k51n000.hR_node

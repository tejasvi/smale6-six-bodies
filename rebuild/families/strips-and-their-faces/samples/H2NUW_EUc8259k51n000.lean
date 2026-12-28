import H2EUWKitV1
import H2NUL_EUc8259k51n000
import AL2E3BEUc8259k51n000V1
import E3UH_EUc8259k51n000

set_option autoImplicit false

noncomputable section

namespace H2NUW_EUc8259k51n000

/-! H2NUW_EUc8259k51n000 (hpH2E3h1, gen_eulwrap_n16_v2 = hpH2 gen_eulwrap_v2 form): hR on E3 union node EUc8259k51n000 = (H2CellHRMix.QBox (1 : ℚ) (513/512 : ℚ) (12133/4096 : ℚ) (3 : ℚ)): the leaf `H2NUL_EUc8259k51n000.hR_node` with the E3 slot discharged:
K3 = `AL2E3BEUc8259k51n000V1.K3R`, hE3 = `AL2E3BEUc8259k51n000V1.hE3_V4`, hEU3 = `E3UH_EUc8259k51n000.hEU3` (h1 ≤ 1 / 256), both restricted from their DBox to the node box.
Left as hypotheses: the piece containment `E3U_EUc8259k51n000.piece ⊆ U`. -/

theorem hR_node_full (h1 : ℝ) (hh1 : 0 < h1) (hle : h1 ≤ 1 / 256) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    (hU : E3U_EUc8259k51n000.piece ⊆ U) :
    H2CellHRMix.HROut (H2CellHRMix.QBox (1 : ℚ) (513/512 : ℚ) (12133/4096 : ℚ) (3 : ℚ)) U :=
  H2NUL_EUc8259k51n000.hR_node AL2E3BEUc8259k51n000V1.K3R h1 hh1 U
    (fun p hp => AL2E3BEUc8259k51n000V1.hE3_V4 p (H2EUWKit.qbox_sub_dbox (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp))
    (fun p hp h Y h0 hn hY => hU (E3UH_EUc8259k51n000.hEU3 h1 hle p (H2EUWKit.qbox_sub_dbox (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp) h Y h0 hn hY))

theorem hR_node_256 (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) (hU : E3U_EUc8259k51n000.piece ⊆ U) :
    H2CellHRMix.HROut (H2CellHRMix.QBox (1 : ℚ) (513/512 : ℚ) (12133/4096 : ℚ) (3 : ℚ)) U :=
  hR_node_full (1 / 256) (by norm_num) le_rfl U hU

end H2NUW_EUc8259k51n000

end

#print axioms H2NUW_EUc8259k51n000.hR_node_full

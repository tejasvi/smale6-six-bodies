import H2EUWKitV1
import H2EUL_BLc10267k75n039
import AL2E3BBLc10267k75n039V1
import E3UH_BLc10267k75n039

set_option autoImplicit false

noncomputable section

namespace H2EUW_BLc10267k75n039

/-! H2EUW_BLc10267k75n039 (hpH2, gen_eulwrap_v1): hR on e3union1 class-B node BLc10267k75n039 = (H2CellHRMix.QBox (295/4096 : ℚ) (37/512 : ℚ) (7913/32768 : ℚ) (4005/16384 : ℚ)): the leaf `H2EUL_BLc10267k75n039.hR_node` with the E3 slot discharged:
K3 = `AL2E3BBLc10267k75n039V1.K3R`, hE3 = `AL2E3BBLc10267k75n039V1.hE3_V4`, hEU3 = `E3UH_BLc10267k75n039.hEU3` (h1 ≤ (1 / 16 : ℝ)), both restricted from their DBox to the node box.
Left as hypotheses: the piece containment `E3U_BLc10267k75n039.piece ⊆ U`. -/

theorem hR_node_full (h1 : ℝ) (hh1 : 0 < h1) (hle : h1 ≤ (1 / 16 : ℝ)) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))
    (hU : E3U_BLc10267k75n039.piece ⊆ U) :
    H2CellHRMix.HROut (H2CellHRMix.QBox (295/4096 : ℚ) (37/512 : ℚ) (7913/32768 : ℚ) (4005/16384 : ℚ)) U :=
  H2EUL_BLc10267k75n039.hR_node AL2E3BBLc10267k75n039V1.K3R h1 hh1 U
    (fun p hp => AL2E3BBLc10267k75n039V1.hE3_V4 p (H2EUWKit.qbox_sub_dbox (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp))
    (fun p hp h Y h0 hn hY => hU (E3UH_BLc10267k75n039.hEU3 h1 hle p (H2EUWKit.qbox_sub_dbox (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp) h Y h0 hn hY))

end H2EUW_BLc10267k75n039

end

#print axioms H2EUW_BLc10267k75n039.hR_node_full

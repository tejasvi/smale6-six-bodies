import FAH1.T5C50.T45b03mppD
import PTMFahTTMLeaf_t50_b03_mpp_g000_v1

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-! # T45b03mppL (slotAlg1 fah_emit_ttm_v1): TTMLeavesL of T45b03mpp from the emitter-v9 leaf theorems F_<path> (4 of 4 records). -/

namespace FAH1.T5C50.T45b03mpp

open HA1.GK HA1.GK.ACR

theorem lv0 : TTMLeavesL (betaS0 4) (betaS3 4) (betaS4 4) Tb L0 := by
  unfold L0
  exact ⟨tubeFact_congr _ _ _ _ _ _ _ _ (by decide +kernel) PTMFahTTM.t50_b03_mpp_g000.F_O0, ⟨tubeFact_congr _ _ _ _ _ _ _ _ (by decide +kernel) PTMFahTTM.t50_b03_mpp_g000.F_O1, ⟨tubeFact_congr _ _ _ _ _ _ _ _ (by decide +kernel) PTMFahTTM.t50_b03_mpp_g000.F_O2, ⟨tubeFact_congr _ _ _ _ _ _ _ _ (by decide +kernel) PTMFahTTM.t50_b03_mpp_g000.F_O3, trivial⟩⟩⟩⟩

/-- the leaf family of the whole tree -/
theorem leaves : TTMLeaves (betaS0 4) (betaS3 4) (betaS4 4) Tb LB := by
  apply ttmLeaves_of_L
  unfold LB
  exact (lv0)

end FAH1.T5C50.T45b03mpp

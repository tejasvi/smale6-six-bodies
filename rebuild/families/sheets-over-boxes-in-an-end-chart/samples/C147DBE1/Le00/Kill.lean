import C147DBE1.Le00.Sheet

set_option autoImplicit false
set_option maxHeartbeats 0

/-! # C147DBE1.Le00.Kill (c147dbE1): the triangle HOLD at every zero of the glued END tube of class e00 (1 leaves) -/

namespace C147DBE1.Le00.Kill

open Set NKTube NKTube.DC10 GBC127A1.TP C147DBE1

theorem kill : ∀ x ∈ ⋃ k, C147DBE1.Le00.Sheet.Tk k, Z10 x.1 x.2 → TriHoldQ x := by
  intro x hx hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  fin_cases k
  · exact C147DBE1.Le00.T0000.leaf_kill x hk hz

end C147DBE1.Le00.Kill

#print axioms C147DBE1.Le00.Kill.kill

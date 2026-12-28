import EJ1GC.SlabRV1
import EJ1GJ.P0.Tj1
import EJ1GJ.P0.Sl1_000
import EJ1GJ.P0.Sl1_001
import EJ1GJ.P0.Sl1_002
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
/-! EJ1GJ.P0.Tl1 (endJunc1, emitA.py; INPUT 33b, region A1, GROUP C round S(0;2,3), JOIN): sheet j1 with 42 late cells.  Standard axioms only. -/
namespace EJ1GJ.P0
open EJ1GC.RG EJ1GC.CN EJ1GC.SL EJ1GC.TX
open Set
/-- the ranges of x that hold the late cells -/
def Ll1 : List (ℕ × ℕ) := [(154398621696, 193493729280), (236668846080, 239022899200), (239857565696, 276247347200)]
theorem ll1 : inSl Ll1 hpl1 = true := by decide +kernel
/-- **sheet j1 with 42 late cells**: 7939 cells are one part, one zero over every mass, the kill at all zeros -/
theorem Tl1 : CelR (⋃ i : Fin 7939, Mr ((mapG Gl1).get i)) (⋃ i : Fin 7939, (Gl1.get i).Z) := sheet_add Tj1 gej1 hel1 hnl1 nl1 xl1 Ll1 ll1 (List.forall_mem_cons.mpr ⟨Sl1_000, (List.forall_mem_cons.mpr ⟨Sl1_001, (List.forall_mem_cons.mpr ⟨Sl1_002, (by simp)⟩)⟩)⟩)
#print axioms Tl1
end EJ1GJ.P0

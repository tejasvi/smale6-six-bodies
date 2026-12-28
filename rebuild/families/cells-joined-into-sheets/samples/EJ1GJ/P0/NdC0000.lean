import EJ1GC.CelCV1
import EJ1GC.ConFV1
import EJ1GJ.P0.NbF0021
import EJ1GJ.P0.NdF0000
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
/-! EJ1GJ.P0.NdC0000 (endJunc1, emitF.py; INPUT 33b, region A1, GROUP C round S(0;2,3), JOIN): 1 contacts.  Standard axioms only. -/
namespace EJ1GJ.P0
open EJ1GC.RG EJ1GC.CW EJ1GC.CN EJ1GC.SL EJ1GC.TB EJ1GC.CF EJ1GC.CB EJ1ESC.Contact
theorem C25944_23693 : ∃ w, ComW w K25944.it.Z K23693.it.Z := ⟨_, comD (i := 0) (i' := 0) (w := ⟨-983040, 457728, 459375, 2097152⟩) (e := 175 / 256) K25944 K23693xd kd_L kd_L (by decide) (fun _ => Or.inr rfl) (by decide +kernel)⟩
end EJ1GJ.P0

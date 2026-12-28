import T26G5H.G235169C0G5T44
import T26G5H.G235169C0G5T208

set_option Elab.async false
set_option maxHeartbeats 0

namespace T26G5H.G235169C0G5

open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.TM2CheckV1
open Smale6AllMasses.C143NonReal.CollarC.TreeG
open T26E178.FamG5

noncomputable def g5Trees : List SheetTree := [T26G5H.G235169C0G5T44.t44_r, T26G5H.G235169C0G5T208.t208_r]

theorem g5Trees_ok : g5Trees.all (checkSheetTreeG LCG5 1140536605631578112 1125899906842624 836543630784069632 1125899906842624) = true := by
  unfold g5Trees
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨T26G5H.G235169C0G5T44.t44_r_ok, T26G5H.G235169C0G5T208.t208_r_ok⟩

end T26G5H.G235169C0G5

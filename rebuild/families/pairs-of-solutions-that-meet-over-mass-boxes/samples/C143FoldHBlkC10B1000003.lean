import C143FoldHBlock7V3
import C143FoldHConsumer7V1
import C143FoldHP1BL0b0002M1
/-
C143FoldHBlkC10B1000003: block of 1 chart-7 packed fold boxes (pairs B), 1 pieces, 0 point-certificate seeds.
four : Four (pcSet pcs) V (V = union of the pairs foldV ms_p (ayN / SCALE)) via C143FoldHBlock7V2.block_four.
-/
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

noncomputable section

namespace Smale6AllMasses.C143NonReal.C143FoldHBlkC10B1000003

open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.FastArithSound
open Smale6AllMasses.C143NonReal.TM2CheckV1
open Smale6AllMasses.C143NonReal.FoldHPack7
open Smale6AllMasses.C143NonReal.FoldPairCheckC7cV1
open Smale6AllMasses.C143NonReal.CollarC.TreeG
open Smale6AllMasses.C143NonReal.CollarC.FoldCell
open Smale6AllMasses.C143NonReal.FoldHBlock7

def pcs : List (Int × Int × Int × Int) := [(698198679730782208, 140737488355328, 6333186975989760, 140737488355328)]

def ayN : Int := 6192449487634432

def msB : List FoldBoxCert7 := [
  Smale6AllMasses.C143NonReal.C143FoldHP1BL0b0002M1.D.getD 4 dfltBox]

def sdB : List (List SeedRec) := [
  ([] : List SeedRec)]

theorem hseedsB : seedsAll msB sdB 0 = true := by
  unfold sdB
  exact (seedsAll_cons_of rfl (seedsAll_nil _ _))

theorem hlB : blockLight msB sdB pcs ayN = true := by decide +kernel

theorem hmsB : ∀ b, b ∈ msB -> checkFoldBox7 b = true := by
  unfold msB
  exact List.forall_mem_cons.2 ⟨checkFoldBox7_of_all Smale6AllMasses.C143NonReal.C143FoldHP1BL0b0002M1.all_ok (FoldHConsumer7.getD_mem (by decide +kernel : 4 < (Smale6AllMasses.C143NonReal.C143FoldHP1BL0b0002M1.D).length)), List.forall_mem_nil _⟩

theorem fourB : Four (pcSet pcs) (foldV msB ((ayN : Real) / scaleR)) := block_four3 hlB hseedsB hmsB

def V : Set ((Real × Real) × (Fin 6 -> Complex)) := foldV msB ((ayN : Real) / scaleR)

theorem four : Four (pcSet pcs) V := fourB

end Smale6AllMasses.C143NonReal.C143FoldHBlkC10B1000003

#print axioms Smale6AllMasses.C143NonReal.C143FoldHBlkC10B1000003.four

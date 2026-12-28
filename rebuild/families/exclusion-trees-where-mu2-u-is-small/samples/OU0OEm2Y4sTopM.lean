/- OU0OEm2Y4sTopM: from the statements about the boxes of the modules below it to the statement about the whole box; a small tree of cuts says how they fill it. -/
import NSOU0OEmR8LY43Tree_v1
import OU0OEm2Y4s_MG0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.OU0Top.OU0OEm2Y4s

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2

def rootBox : Box := (Box.mk 549755813888 872792330129 960423406862 1385384650998 6908435296822 6908451459643 (-274877906944) 274877906944 (-274877906944) 274877906944)
def topTree : NSTree := .ext
def Lall : List (Prod Box Nat) := (((List.range Smale6AllMasses.CaseIpB2.NSO2.SlabCert.OU0OEm2Y4s_0.NR).map (fun j => (Smale6AllMasses.CaseIpB2.NSO2.SlabCert.OU0OEm2Y4s_0.rootBoxR j, 255))) ++ [])

theorem top_cert : Smale6AllMasses.CaseIpB2.NSO2.ChkOEmR8LY43r2w4.treeCheck 0 rootBox 255 topTree = (true, Lall) := by decide +kernel

theorem fa_nil (P : Prod Box Nat -> Prop) : forall x, x ∈ ([] : List (Prod Box Nat)) -> P x := by
  intro x hx; simp at hx
theorem fa_app (P : Prod Box Nat -> Prop) {l1 l2 : List (Prod Box Nat)} (h1 : forall x, x ∈ l1 -> P x) (h2 : forall x, x ∈ l2 -> P x) :
    forall x, x ∈ l1 ++ l2 -> P x := by
  intro x hx; rcases List.mem_append.mp hx with h | h
  · exact h1 x h
  · exact h2 x h
theorem fa_map (P : Prod Box Nat -> Prop) {n : Nat} {f : Nat -> Prod Box Nat} (h : forall j, j < n -> P (f j)) :
    forall x, x ∈ (List.range n).map f -> P x := by
  intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; exact h j (List.mem_range.mp hj)

theorem hL_all : forall x, x ∈ Lall -> (fun x : Prod Box Nat => Smale6AllMasses.CaseIpB2.NSO2.OU0.KillOKU0O (Smale6AllMasses.CaseIpB2.NSO2.OU0.FibOU8 false) (Smale6AllMasses.CaseIpB2.NSO2.OU0.RegOE8Y4 false (2 / 25)) x.1) x :=
  (fa_app (fun x : Prod Box Nat => Smale6AllMasses.CaseIpB2.NSO2.OU0.KillOKU0O (Smale6AllMasses.CaseIpB2.NSO2.OU0.FibOU8 false) (Smale6AllMasses.CaseIpB2.NSO2.OU0.RegOE8Y4 false (2 / 25)) x.1) (fa_map (fun x : Prod Box Nat => Smale6AllMasses.CaseIpB2.NSO2.OU0.KillOKU0O (Smale6AllMasses.CaseIpB2.NSO2.OU0.FibOU8 false) (Smale6AllMasses.CaseIpB2.NSO2.OU0.RegOE8Y4 false (2 / 25)) x.1) (n := Smale6AllMasses.CaseIpB2.NSO2.SlabCert.OU0OEm2Y4s_0.NR) (f := fun j => (Smale6AllMasses.CaseIpB2.NSO2.SlabCert.OU0OEm2Y4s_0.rootBoxR j, 255))
      (fun j hj => Smale6AllMasses.CaseIpB2.NSO2.SlabCert.OU0OEm2Y4s_0.rootsOK_OU0OEm2Y4s_0 () j hj 0 (by decide)))
    (fa_nil (fun x : Prod Box Nat => Smale6AllMasses.CaseIpB2.NSO2.OU0.KillOKU0O (Smale6AllMasses.CaseIpB2.NSO2.OU0.FibOU8 false) (Smale6AllMasses.CaseIpB2.NSO2.OU0.RegOE8Y4 false (2 / 25)) x.1)))

theorem top_root : Smale6AllMasses.CaseIpB2.NSO2.OU0.KillOKU0O (Smale6AllMasses.CaseIpB2.NSO2.OU0.FibOU8 false) (Smale6AllMasses.CaseIpB2.NSO2.OU0.RegOE8Y4 false (2 / 25)) rootBox :=
  Smale6AllMasses.CaseIpB2.NSO2.OU0.OEmR8LY43w4.treeChunk_OEmR8LY43r2 0 rootBox 255 (by decide) topTree Lall top_cert hL_all

end Smale6AllMasses.CaseIpB2.NSO2.OU0Top.OU0OEm2Y4s

#print axioms Smale6AllMasses.CaseIpB2.NSO2.OU0Top.OU0OEm2Y4s.top_root

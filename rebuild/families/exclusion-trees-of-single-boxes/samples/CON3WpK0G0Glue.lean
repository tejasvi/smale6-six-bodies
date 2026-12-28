/- CON3WpK0G0: from its 1 checks (1 portions) to the statement
   about the box of the tree. -/
import NSO2O1g3NS3WHD_v1
import CON3WpK0G0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.CON3WpK0G0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H3
open Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm

def OK (B : Box) (A : Nat) : Prop :=
  forall (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, ((norm (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.zetaOf true p) <= 4 \/ 3 / 10 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.muOf true p)) \/ Smale6AllMasses.CaseIpB2.NSO2.P3H3.thOf p ≤ Real.pi - 3 / 10) -> Reg p), forall e, Nat.testBit A e = true -> KillOKW0b 6 (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.FibO true) Reg B

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun Reg hReg => Smale6AllMasses.CaseIpB2.NSO2.P3H3.O1pg3NS3WHD.treeCheckAll_sound_NS Reg hReg 0 B A t L hc (fun x hx => hL x hx Reg hReg)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1) 0 1 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 1)) k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem root_CON3WpK0G0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, ((norm (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.zetaOf true p) <= 4 \/ 3 / 10 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.muOf true p)) \/ Smale6AllMasses.CaseIpB2.NSO2.P3H3.thOf p ≤ Real.pi - 3 / 10) -> Reg p) :
    KillOKW0b 6 (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.FibO true) Reg (boxK 0) :=
  have ok_c0 : OK (boxK 0) (aK 0) := Smale6AllMasses.CaseIpB2.NSO2.SlabK.all_ok tcK boxK aK treeK kidsK NCH OK ok_of allK 0 (by decide)
  ok_c0 Reg hReg 0 (by decide)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.CON3WpK0G0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.CON3WpK0G0.root_CON3WpK0G0

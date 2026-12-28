/- PQBb5cts157s10s8s2F0: from its 1 checks (1 portions) to the statement about the box
   of every tree. -/
import NSVBoxHZQx0DFgb_v2
import PQBb5cts157s10s8s2F0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PQBb5cts157s10s8s2F0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSVZQxGB

def OK (B : Box) (A : Nat) : Prop :=
  forall (Dom : NSDFormPoint -> Prop) (Reg : NSDFormPoint -> Prop) (hReg : forall q : NSDFormPoint, HandQZ2 q -> Reg q), forall e, Nat.testBit A e = true -> KillOKZQ Dom 2 (4 / 5) Reg B

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun Dom Reg hReg => Smale6AllMasses.CaseIpB2.NSVZQxGB.BoxHDF2.treeCheckHAll_sound Dom Reg hReg 0 B A t L hc (fun x hx => hL x hx Dom Reg hReg)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1) 0 1 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 1)) k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem allR : forall i, i < NR -> okRoot i = true := fun i hi =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 64) 0 64 rr_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okRoot) 64)) i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (by decide))

theorem rootsOK_PQBb5cts157s10s8s2F0 (Dom : NSDFormPoint -> Prop) (Reg : NSDFormPoint -> Prop) (hReg : forall q : NSDFormPoint, HandQZ2 q -> Reg q) :
    forall i, i < NR -> KillOKZQ Dom 2 (4 / 5) Reg (rootBoxR i) := fun i hi =>
  have ok_c0 : OK (rootBoxR i) 255 := Smale6AllMasses.CaseIpB2.NSO2.SlabK.roots_ok tcK boxK aK treeK kidsK rK rootBoxR NCH NR OK ok_of allK allR i hi
  ok_c0 Dom Reg hReg 0 (by decide)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PQBb5cts157s10s8s2F0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PQBb5cts157s10s8s2F0.rootsOK_PQBb5cts157s10s8s2F0

/- OU0OEp1A4s_MG0: from the checks of 1 modules to the statement about the box of each of their trees. -/
import NSOU0OEpLA43Tree_v1
import OU0OEp1A4s_0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.OU0OEp1A4s_0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.OU0
open Smale6AllMasses.CaseIpB2.NSO2.TriAnti
open Smale6AllMasses.CaseIpB2.NSO2.OU0.OEpLA43w4

def OK (B : Box) (A : Nat) : Prop :=
  forall (u : Unit), forall e, Nat.testBit A e = true -> Smale6AllMasses.CaseIpB2.NSO2.OU0.KillOKU0O (Smale6AllMasses.CaseIpB2.NSO2.OU0.FibOU true) (Smale6AllMasses.CaseIpB2.NSO2.OU0.RegOEA4 true (1 / 25)) B

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun u => Smale6AllMasses.CaseIpB2.NSO2.OU0.OEpLA43w4.treeCheckAll_sound_OEpLA43r1  0 B A t L hc (fun x hx => hL x hx u)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1) 0 1 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 1)) k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem allR : forall i, i < NR -> okRoot i = true := fun i hi =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 64) 0 64 rr_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okRoot) 64)) i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (by decide))

theorem rootsOK_OU0OEp1A4s_0 (u : Unit) :
    forall i, i < NR -> forall e, e < 8 -> Smale6AllMasses.CaseIpB2.NSO2.OU0.KillOKU0O (Smale6AllMasses.CaseIpB2.NSO2.OU0.FibOU true) (Smale6AllMasses.CaseIpB2.NSO2.OU0.RegOEA4 true (1 / 25)) (rootBoxR i) := fun i hi =>
  have ok_c0 : OK (rootBoxR i) 255 := Smale6AllMasses.CaseIpB2.NSO2.SlabK.roots_ok tcK boxK aK treeK kidsK rK rootBoxR NCH NR OK ok_of allK allR i hi
  fun e he => ok_c0 u e (Smale6AllMasses.CaseIpB2.NSO2.OU0.OEpLA43w4.testBit_255 e he)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.OU0OEp1A4s_0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.OU0OEp1A4s_0.rootsOK_OU0OEp1A4s_0

/- VQ2GMC00k0N1J19722: from its 37 checks (37 portions) to the statement about the box
   of every tree. -/
import NSVQ3FDispSC00MXFL_v7
import VQ2GMC00k0N1J19722P000

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.VQ2GMC00k0N1J19722

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSVQ3F.DispD7MXFL.C00
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb

def OK (B : Box) (A : Nat) : Prop :=
  forall qc, qc < 3 -> forall e, Nat.testBit A e = true -> KillOK (Smale6AllMasses.CaseIpB2.NSO2.Bulk.BulkHand9Qi 0 0) 0 0 qc B e

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun qc hqc => Smale6AllMasses.CaseIpB2.NSVQ3F.DispD7MXFL.C00.tcD_soundZ (Smale6AllMasses.CaseIpB2.NSO2.Bulk.BulkHand9Qi 0 0) (fun q h => h) qc B A t L hc (fun x hx => hL x hx qc hqc)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  pk_0 k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem allR : forall i, i < NR -> okRoot i = true := fun i hi =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 64) 0 64 rr_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okRoot) 64)) i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (by decide))

theorem rootsOK_VQ2GMC00k0N1J19722 :
    forall i, i < 1 -> 19722 * 1 + i < (8 * 2 ^ 0 / 8 * 25088) -> forall qc, qc < 3 -> RootOK (Smale6AllMasses.CaseIpB2.NSO2.Bulk.BulkHand9Qi 0 0) 0 0 qc (Smale6AllMasses.CaseIpB2.NSO2.BulkRoots2.rootBoxM 0 0 8 (19722 * 1 + i)) :=
  fun i hi hc => fun qc hqc => 
  have hiR : i < NR := hi
  have ok_r : OK (rootBoxR i) 255 := Smale6AllMasses.CaseIpB2.NSO2.SlabK.roots_ok tcK boxK aK treeK kidsK rK rootBoxR NCH NR OK ok_of allK allR i hiR
  have ok_c0 : OK (Smale6AllMasses.CaseIpB2.NSO2.BulkRoots2.rootBoxM 0 0 8 (19722 * 1 + i)) 255 := ok_r
  fun e he => ok_c0 qc hqc e (Smale6AllMasses.CaseIpB2.NSO2.BoxC00.testBit_255 e he)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.VQ2GMC00k0N1J19722

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.VQ2GMC00k0N1J19722.rootsOK_VQ2GMC00k0N1J19722

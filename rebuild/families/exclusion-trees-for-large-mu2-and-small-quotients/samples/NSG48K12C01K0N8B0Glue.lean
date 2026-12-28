/- NSG48K12C01K0N8B0: from its 1 checks (8 portions) to the statement about the box
   of every tree. -/
import NSG48TreeHC01_v1
import NSG48K12C01K0N8B0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.NSG48K12C01K0N8B0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSG48.IfaceQ

def OK (B : Box) (A : Nat) : Prop :=
  forall e, Nat.testBit A e = true -> KillOKQ (1 / 2) Smale6AllMasses.CaseIpB2.NSG48.Slot.RegR 0 1 B e

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  Smale6AllMasses.CaseIpB2.NSG48.TreeHC01.treeCheckH_sound_G (1 / 2) (by norm_num) Smale6AllMasses.CaseIpB2.NSG48.Slot.RegR (fun q h => Smale6AllMasses.CaseIpB2.NSG48.Slot.regR_of_bulkHand5 0 1 q h) 0 B A t L hc (fun x hx => hL x hx)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 8) 0 8 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 8)) k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem allR : forall i, i < NR -> okRoot i = true := fun i hi =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 64) 0 64 rr_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okRoot) 64)) i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (by decide))

theorem rootsOK_NSG48K12C01K0N8B0 :
    forall i, i < 8 -> 0 * 8 + i < Smale6AllMasses.CaseIpB2.NSG48.Slot.recvCount 0 0 -> RootOKQ (1 / 2) Smale6AllMasses.CaseIpB2.NSG48.Slot.RegR 0 1 (Smale6AllMasses.CaseIpB2.NSG48.Slot2.recvRootBoxS 566935683072 0 0 (0 * 8 + i)) :=
  fun i hi hc => 
  have hiR : i < NR := hi
  have ok_r : OK (rootBoxR i) 255 := Smale6AllMasses.CaseIpB2.NSO2.SlabK.roots_ok tcK boxK aK treeK kidsK rK rootBoxR NCH NR OK ok_of allK allR i hiR
  have ok_c0 : OK (Smale6AllMasses.CaseIpB2.NSG48.Slot2.recvRootBoxS 566935683072 0 0 (0 * 8 + i)) 255 := ok_r
  fun e he => ok_c0 e (Smale6AllMasses.CaseIpB2.NSO2.BoxC01.testBit_255 e he)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.NSG48K12C01K0N8B0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.NSG48K12C01K0N8B0.rootsOK_NSG48K12C01K0N8B0

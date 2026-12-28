/- PD0s1c0: from its 2 checks (5 portions) to the statement about the whole box, over Smale6AllMasses.CaseIpB2.NSVPol.TreeHR3Wa0DFB.treeCheckH_sound.
   W0a+ pch 0 (tests R3Wa0DF, checker v2, kill hints) -/
import NSVTreeHR3Wa0DFB_v1
import PD0s1c0K0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PD0s1c0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSVPol

def OK (B : Box) (A : Nat) : Prop :=
  forall (Reg : NSDFormPoint -> Prop) (hReg : forall p, RegW0aB p -> Reg p), forall e, Nat.testBit A e = true -> KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) FibInvP Reg B

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun Reg hReg => Smale6AllMasses.CaseIpB2.NSVPol.TreeHR3Wa0DFB.treeCheckH_sound Reg hReg 0 B A t L hc (fun x hx => hL x hx Reg hReg)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 8) 0 4 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 8) 4 4 ch_1
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 8))) k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem root_PD0s1c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p, RegW0aB p -> Reg p) :
    KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) FibInvP Reg (boxK 0) :=
  have ok_c0 : OK (boxK 0) (aK 0) := Smale6AllMasses.CaseIpB2.NSO2.SlabK.all_ok tcK boxK aK treeK kidsK NCH OK ok_of allK 0 (by decide)
  ok_c0 Reg hReg 0 (by decide)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PD0s1c0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PD0s1c0.root_PD0s1c0

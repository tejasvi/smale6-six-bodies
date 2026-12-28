/- P3MOmFq2G0: from its 24 checks (48 portions) to the statement
   about the box of the tree. -/
import P3H3OFq2Sound_v1
import P3MOmFq2G0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.P3MOmFq2G0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H3
open Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm

def OK (B : Box) (A : Nat) : Prop :=
  forall (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSO2.P3H3.O1mEg4F.HandOFq2S p -> Reg p), forall e, Nat.testBit A e = true -> KillOKW0b 6 (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.FibO false) Reg B

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun Reg hReg => Smale6AllMasses.CaseIpB2.NSO2.P3H3.O1mEg4F.treeCheckAll_sound_O1mEg4Fq2S Reg hReg 0 B A t L hc (fun x hx => hL x hx Reg hReg)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 0 2 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 2 2 ch_1
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 4 2 ch_2
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 6 2 ch_3
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 8 2 ch_4
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 10 2 ch_5
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 12 2 ch_6
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 14 2 ch_7
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 16 2 ch_8
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 18 2 ch_9
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 20 2 ch_10
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 22 2 ch_11
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 24 2 ch_12
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 26 2 ch_13
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 28 2 ch_14
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 30 2 ch_15
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 32 2 ch_16
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 34 2 ch_17
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 36 2 ch_18
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 38 2 ch_19
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 40 2 ch_20
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 42 2 ch_21
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 44 2 ch_22
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 48) 46 2 ch_23
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 48))))))))))))))))))))))))) k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem root_P3MOmFq2G0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSO2.P3H3.O1mEg4F.HandOFq2S p -> Reg p) :
    KillOKW0b 6 (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.FibO false) Reg (boxK 0) :=
  have ok_c0 : OK (boxK 0) (aK 0) := Smale6AllMasses.CaseIpB2.NSO2.SlabK.all_ok tcK boxK aK treeK kidsK NCH OK ok_of allK 0 (by decide)
  ok_c0 Reg hReg 0 (by decide)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.P3MOmFq2G0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.P3MOmFq2G0.root_P3MOmFq2G0

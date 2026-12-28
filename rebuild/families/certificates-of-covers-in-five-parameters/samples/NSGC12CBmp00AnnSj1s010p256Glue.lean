/- tree NSGC12CBmp00AnnSj1s010p256, joining file Glue: 1 theorems for the pieces c0 to c0: what is left open on each box is settled by its certificate and by the boxes that come out of it
-/
import NSGBoxSoundAllAnnSC12Bmp00_v1
import NSGC12CBmp00AnnSj1s010p256_0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.NSGC12CBmp00AnnSj1s010p256

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.GBSL
open Smale6AllMasses.CaseIpB2.NSO2.GBSL.BoxAllAnnC12Bmp00
open Smale6AllMasses.CaseIpB2.NSO2.GBSL.BoxAnnC12Bmp00
open Smale6AllMasses.CaseIpB2.NSO2.GBSL.BoxAllAnnSC12Bmp00

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hY12 : forall p : NSDFormPoint, norm (1 / p.P - 1) <= 1 / 25 -> Reg p) (hX12 : forall p : NSDFormPoint, Not (norm (1 / p.u - (-1)) <= 1 / 25) -> Reg p) (hWo : forall p : NSDFormPoint, Not (Hand2.HandW0b (1 / 5) p) -> Reg p) (hWi : forall p : NSDFormPoint, Hand2.HandW0b (1 / 20) p -> Reg p) (hQi : forall p : NSDFormPoint, Hand3.HandQh0c (1 / 20) p -> Reg p) (qc : Nat) : forall e, Nat.testBit 255 e = true -> KillOKC12B Reg qc box_c0 e :=
  treeCheckAllS_sound_C12B Reg hY12 hX12 hWo hWi hQi qc box_c0 255 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_NSGC12CBmp00AnnSj1s010p256 (Reg : NSDFormPoint -> Prop) (hY12 : forall p : NSDFormPoint, norm (1 / p.P - 1) <= 1 / 25 -> Reg p) (hX12 : forall p : NSDFormPoint, Not (norm (1 / p.u - (-1)) <= 1 / 25) -> Reg p) (hWo : forall p : NSDFormPoint, Not (Hand2.HandW0b (1 / 5) p) -> Reg p) (hWi : forall p : NSDFormPoint, Hand2.HandW0b (1 / 20) p -> Reg p) (hQi : forall p : NSDFormPoint, Hand3.HandQh0c (1 / 20) p -> Reg p) (qc : Nat) : RootOKC12B Reg qc box_c0 :=
  fun e he => ok_c0 Reg hY12 hX12 hWo hWi hQi qc e (Smale6AllMasses.CaseIpB2.NSO2.GBSL.BoxAnnC12Bmp00.testBit_255 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.NSGC12CBmp00AnnSj1s010p256

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.NSGC12CBmp00AnnSj1s010p256.root_NSGC12CBmp00AnnSj1s010p256

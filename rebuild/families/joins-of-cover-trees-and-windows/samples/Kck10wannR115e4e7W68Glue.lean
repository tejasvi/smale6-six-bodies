/- Kck10wannR115e4e7W68Glue: from the certificates of the tree Kck10wannR115e4e7W68 to the statements about its boxes, from the last piece to the first.
   ok_c<k> is the statement about piece number k. -/
import NSMDispk10wann_v1
import SlotH1LabV1
import SlotH1LabPwannk10V1
import Kck10wannR115e4e7W68_0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10wannR115e4e7W68

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK1 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K1 p -> Reg p) (hRegU0 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSO2.Regions.NSRegFar (1 / 2) p -> norm (((20 : Int) : Complex) * (1 + (p.mu2 : Complex) * p.u) - (((20 : Int) : Complex) + ((0 : Int) : Complex) * Complex.I)) <= ((9 : Int) : Real) -> Reg p) (hRegW : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSO2.Regions.NSRegFar (1 / 2) p -> ((33 : Int) : Real) < norm (((8 : Int) : Complex) * (1 + (p.mu2 : Complex) * p.u) - (((8 : Int) : Complex) + ((0 : Int) : Complex) * Complex.I)) -> Reg p) (hRegK7 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K7 p -> Reg p) (hRegK6 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K6 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC Smale6AllMasses.CaseIpB2.NSO2.Q0C.WannAt (FibQh 1 (1 / 8)) (SlotH1.LabP.wannk10.Lab 546824) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10wann.winTreeSound Reg hReg hRegK1 hRegU0 hRegW hRegK7 hRegK6 546824 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10wannR115e4e7W68 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK1 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K1 p -> Reg p) (hRegU0 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSO2.Regions.NSRegFar (1 / 2) p -> norm (((20 : Int) : Complex) * (1 + (p.mu2 : Complex) * p.u) - (((20 : Int) : Complex) + ((0 : Int) : Complex) * Complex.I)) <= ((9 : Int) : Real) -> Reg p) (hRegW : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSO2.Regions.NSRegFar (1 / 2) p -> ((33 : Int) : Real) < norm (((8 : Int) : Complex) * (1 + (p.mu2 : Complex) * p.u) - (((8 : Int) : Complex) + ((0 : Int) : Complex) * Complex.I)) -> Reg p) (hRegK7 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K7 p -> Reg p) (hRegK6 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K6 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC Smale6AllMasses.CaseIpB2.NSO2.Q0C.WannAt (FibQh 1 (1 / 8)) (SlotH1.LabP.wannk10.Lab 546824) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK1 hRegU0 hRegW hRegK7 hRegK6 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10wannR115e4e7W68

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10wannR115e4e7W68.root_Kck10wannR115e4e7W68

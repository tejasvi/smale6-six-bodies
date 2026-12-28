/- Kck100BR005e0Final: the windows and the tree Kck100BR005e0 together: the statement about its first box.
   ok_c<k> is the statement about piece number k. -/
import Kck100BR005e0Glue
import Kck100BR005e0W0Glue
import Kck100BR005e0W1Glue

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck100BR005e0

open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem kill_w0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : KillOKQ 1 0 4 1 (FibQh 1 (1 / 8)) Reg xbox_0 :=
  SlotH1.Lab.killOK_of_lab (ConeAt 1 0 4 1) (FibQh 1 (1 / 8)) (SlotH1.LabP.«0Bk10».Lab 1665) Reg xbox_0
    (fun p x0 x1 x2 Y _ _ => SlotH1.LabP.«0Bk10».lab_exists 1665 p x0 x1 x2 Y)
    (fun p x0 x1 x2 Y l hl => SlotH1.LabP.«0Bk10».lab_lt 1665 p x0 x1 x2 Y l hl)
    (Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck100BR005e0W0.root_Kck100BR005e0W0 Reg hReg hRegK5)

theorem kill_w1 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : KillOKQ 1 0 4 1 (FibQh 1 (1 / 8)) Reg xbox_1 :=
  SlotH1.Lab.killOK_of_lab (ConeAt 1 0 4 1) (FibQh 1 (1 / 8)) (SlotH1.LabP.«0Bk10».Lab 1665) Reg xbox_1
    (fun p x0 x1 x2 Y _ _ => SlotH1.LabP.«0Bk10».lab_exists 1665 p x0 x1 x2 Y)
    (fun p x0 x1 x2 Y l hl => SlotH1.LabP.«0Bk10».lab_lt 1665 p x0 x1 x2 Y l hl)
    (Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck100BR005e0W1.root_Kck100BR005e0W1 Reg hReg hRegK5)

/-- the cover box is a label-free kill -/
theorem kill_Kck100BR005e0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : KillOKQ 1 0 4 1 (FibQh 1 (1 / 8)) Reg box_c0 :=
  root_Kck100BR005e0 Reg hReg hRegK5 (fun _ _ => kill_w0 Reg hReg hRegK5) (fun _ _ => kill_w1 Reg hReg hRegK5) 0 (by decide)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck100BR005e0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck100BR005e0.kill_Kck100BR005e0

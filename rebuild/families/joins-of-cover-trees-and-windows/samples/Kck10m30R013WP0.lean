/- Kck10m30R013WP0: windows of the tree Kck10m30R013: certificates and joining theorems for boxes that it leaves over. -/
import NSMDispk10m30K_v1
import SlotH1LabV1
import SlotH1LabPm30k10V1

-- Kck10m30R013W0_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 962058930409 996422104750 (-103089523026) (-68726348684))
def tree_c0 : NSTree := (.kill 16727871 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W0
-- Kck10m30R013W0Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W0.root_Kck10m30R013W0
-- Kck10m30R013W1_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W1

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 824633720832 962072674304 473889511571 710834267357 0 215888603272 962058930409 996422104750 (-103089523026) (-85907935855))
def tree_c0 : NSTree := (.kill 50266367 (.split 3 (.region 0) (.kill 50331647 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W1
-- Kck10m30R013W1Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W1

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W1 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W1

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W1.root_Kck10m30R013W1
-- Kck10m30R013W2_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W2

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 996422104750 1030785279092 (-137452697367) (-103089523026))
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W2
-- Kck10m30R013W2Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W2

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W2 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W2

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W2.root_Kck10m30R013W2
-- Kck10m30R013W3_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W3

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 996422104750 1030785279092 (-103089523026) (-68726348684))
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W3
-- Kck10m30R013W3Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W3

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W3 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W3

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W3.root_Kck10m30R013W3
-- Kck10m30R013W4_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W4

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 962058930409 996422104750 (-68726348684) (-34363174342))
def tree_c0 : NSTree := (.kill 16727871 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W4
-- Kck10m30R013W4Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W4

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W4 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W4

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W4.root_Kck10m30R013W4
-- Kck10m30R013W5_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W5

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 996422104750 1030785279092 (-68726348684) (-34363174342))
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W5
-- Kck10m30R013W5Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W5

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W5 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W5

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W5.root_Kck10m30R013W5
-- Kck10m30R013W6_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W6

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 962058930409 996422104750 (-34363174342) 0)
def tree_c0 : NSTree := (.kill 16727871 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W6
-- Kck10m30R013W6Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W6

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W6 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W6

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W6.root_Kck10m30R013W6
-- Kck10m30R013W7_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W7

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 996422104750 1030785279092 (-34363174342) 0)
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W7
-- Kck10m30R013W7Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W7

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W7 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W7

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W7.root_Kck10m30R013W7
-- Kck10m30R013W8_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W8

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 687194767360 824633720832 473889511571 710834267357 647665809816 863554413089 962058930409 1030785279092 (-137452697367) (-68726348684))
def tree_c0 : NSTree := (.kill 16577343 (.kill 33554687 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done))))
theorem cert_c0 : treeCheckW 99361 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W8
-- Kck10m30R013W8Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W8

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99361) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99361 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W8 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99361) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W8

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W8.root_Kck10m30R013W8
-- Kck10m30R013W9_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W9

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 1030785279092 1065148453434 (-137452697367) (-103089523026))
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W9
-- Kck10m30R013W9Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W9

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W9 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W9

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W9.root_Kck10m30R013W9
-- Kck10m30R013W10_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W10

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 1030785279092 1065148453434 (-103089523026) (-68726348684))
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W10
-- Kck10m30R013W10Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W10

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W10 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W10

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W10.root_Kck10m30R013W10
-- Kck10m30R013W11_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W11

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 1065148453434 1099511627776 (-137452697367) (-103089523026))
def tree_c0 : NSTree := (.kill 16531260 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W11
-- Kck10m30R013W11Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W11

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W11 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W11

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W11.root_Kck10m30R013W11
-- Kck10m30R013W12_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W12

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 1065148453434 1099511627776 (-103089523026) (-68726348684))
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W12
-- Kck10m30R013W12Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W12

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W12 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W12

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W12.root_Kck10m30R013W12
-- Kck10m30R013W13_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W13

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 1030785279092 1065148453434 (-68726348684) (-34363174342))
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W13
-- Kck10m30R013W13Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W13

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W13 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W13

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W13.root_Kck10m30R013W13
-- Kck10m30R013W14_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W14

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 1030785279092 1065148453434 (-34363174342) 0)
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W14
-- Kck10m30R013W14Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W14

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W14 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W14

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W14.root_Kck10m30R013W14
-- Kck10m30R013W15_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W15

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1030785279092 1047966866263 (-34363174342) 0)
def tree_c0 : NSTree := (.kill 15360 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W15
-- Kck10m30R013W15Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W15

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W15 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W15

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W15.root_Kck10m30R013W15
-- Kck10m30R013W16_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W16

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1047966866263 1065148453434 (-34363174342) 0)
def tree_c0 : NSTree := (.kill 15360 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W16
-- Kck10m30R013W16Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W16

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W16 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W16

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W16.root_Kck10m30R013W16
-- Kck10m30R013W17_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W17

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 1065148453434 1099511627776 (-68726348684) (-34363174342))
def tree_c0 : NSTree := (.kill 16531263 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W17
-- Kck10m30R013W17Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W17

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W17 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W17

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W17.root_Kck10m30R013W17
-- Kck10m30R013W18_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W18

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1065148453434 1073739247019 (-34363174342) (-25772380757))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W18
-- Kck10m30R013W18Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W18

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W18 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W18

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W18.root_Kck10m30R013W18
-- Kck10m30R013W19_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W19

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1065148453434 1073739247019 (-25772380757) (-17181587171))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W19
-- Kck10m30R013W19Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W19

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W19 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W19

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W19.root_Kck10m30R013W19
-- Kck10m30R013W20_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W20

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1073739247019 1082330040605 (-34363174342) (-25772380757))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W20
-- Kck10m30R013W20Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W20

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W20 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W20

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W20.root_Kck10m30R013W20
-- Kck10m30R013W21_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W21

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1073739247019 1078034643812 (-25772380757) (-17181587171))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W21
-- Kck10m30R013W21Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W21

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W21 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W21

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W21.root_Kck10m30R013W21
-- Kck10m30R013W22_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W22

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1078034643812 1082330040605 (-25772380757) (-17181587171))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W22
-- Kck10m30R013W22Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W22

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W22 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W22

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W22.root_Kck10m30R013W22
-- Kck10m30R013W23_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W23

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1065148453434 1073739247019 (-8590793586) (-4295396793))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W23
-- Kck10m30R013W23Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W23

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W23 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W23

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W23.root_Kck10m30R013W23
-- Kck10m30R013W24_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W24

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1065148453434 1073739247019 (-4295396793) 0)
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W24
-- Kck10m30R013W24Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W24

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W24 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W24

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W24.root_Kck10m30R013W24
-- Kck10m30R013W25_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W25

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1073739247019 1078034643812 (-8590793586) (-4295396793))
def tree_c0 : NSTree := (.kill 3161148 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W25
-- Kck10m30R013W25Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W25

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W25 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W25

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W25.root_Kck10m30R013W25
-- Kck10m30R013W26_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W26

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1073739247019 1078034643812 (-4295396793) 0)
def tree_c0 : NSTree := (.kill 3947580 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W26
-- Kck10m30R013W26Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W26

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W26 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W26

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W26.root_Kck10m30R013W26
-- Kck10m30R013W27_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W27

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1078034643812 1082330040605 (-8590793586) (-4295396793))
def tree_c0 : NSTree := (.kill 3161148 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W27
-- Kck10m30R013W27Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W27

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W27 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W27

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W27.root_Kck10m30R013W27
-- Kck10m30R013W28_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W28

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1078034643812 1082330040605 (-4295396793) 0)
def tree_c0 : NSTree := (.kill 3161148 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 99345 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W28
-- Kck10m30R013W28Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W28

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 99345 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W28 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 99345) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W28

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W28.root_Kck10m30R013W28
-- Kck10m30R013W29_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W29

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1090920834190 1095216230983 (-34363174342) (-25772380757))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W29
-- Kck10m30R013W29Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W29

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W29 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W29

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W29.root_Kck10m30R013W29
-- Kck10m30R013W30_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W30

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 0 431777206544 1095216230983 1099511627776 (-34363174342) (-25772380757))
def tree_c0 : NSTree := (.kill 16777023 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 394257 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W30
-- Kck10m30R013W30Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W30

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 394257) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 394257 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W30 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 394257) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W30

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W30.root_Kck10m30R013W30
-- Kck10m30R013W31_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W31

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1095216230983 1099511627776 (-34363174342) (-25772380757))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W31
-- Kck10m30R013W31Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W31

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W31 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W31

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W31.root_Kck10m30R013W31
-- Kck10m30R013W32_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W32

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1090920834190 1095216230983 (-25772380757) (-21476983964))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W32
-- Kck10m30R013W32Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W32

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W32 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W32

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W32.root_Kck10m30R013W32
-- Kck10m30R013W33_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W33

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1090920834190 1095216230983 (-21476983964) (-17181587171))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 66577 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W33
-- Kck10m30R013W33Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W33

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 66577 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W33 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 66577) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W33

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W33.root_Kck10m30R013W33
-- Kck10m30R013W34_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W34

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1095216230983 1099511627776 (-25772380757) (-21476983964))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W34
-- Kck10m30R013W34Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W34

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W34 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W34

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W34.root_Kck10m30R013W34
-- Kck10m30R013W35_0
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W35

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K

def box_c0 : Box := (Box.mk 549755813888 687194767360 473889511571 710834267357 431777206544 863554413089 1095216230983 1099511627776 (-21476983964) (-17181587171))
def tree_c0 : NSTree := (.kill 15420 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 132113 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W35
-- Kck10m30R013W35Glue
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W35

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall e, Nat.testBit 16777215 e = true -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 e :=
  Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10m30K.winTreeSound Reg hReg hRegK5 132113 0 box_c0 16777215 tree_c0 [] cert_c0 (by intro x hx; simp at hx)

theorem root_Kck10m30R013W35 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, p.mu2 < 64 -> Reg p) (hRegK5 : forall p : NSDFormPoint, Smale6AllMasses.CaseIpB2.NSTop.Far4.K5 p -> Reg p) : forall l, l < 24 -> SlotH1.Lab.KillLabC M30At (FibQh 1 (1 / 8)) (SlotH1.LabP.m30k10.Lab 132113) Reg box_c0 l :=
  fun e he => ok_c0 Reg hReg hRegK5 e (Smale6AllMasses.CaseIpB2.NSO2.MaskK.testBit_all24 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W35

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10m30R013W35.root_Kck10m30R013W35

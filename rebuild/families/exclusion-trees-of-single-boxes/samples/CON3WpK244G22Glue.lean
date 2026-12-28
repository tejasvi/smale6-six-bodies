/- CON3WpK244G22: the statement about the box of the tree,
   from the statement about the smaller trees that fill the same box. -/
import NSO2O1g3NS3WHD_v1
import CON3WpK244G22
import CON3WpRK244G22Top

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.CON3WpK244G22

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H3
open Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm

theorem root_CON3WpK244G22 (Reg : NSDFormPoint -> Prop) (hReg : forall p : NSDFormPoint, ((norm (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.zetaOf true p) <= 4 \/ 3 / 10 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.muOf true p)) \/ Smale6AllMasses.CaseIpB2.NSO2.P3H3.thOf p ≤ Real.pi - 3 / 10) -> Reg p) :
    KillOKW0b 6 (Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm.FibO true) Reg (boxK 0) := by
  have hb : boxK 0 = Box.mk 171798691840 206158430208 1109120423984 1113924822088 1039382085632 1082331758592 0 41231686041 0 41231686041 := by decide
  rw [hb]
  exact Smale6AllMasses.CaseIpB2.NSO2.SlabCert.CON3WpRK244G22Top.root_CON3WpRK244G22 Reg hReg

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.CON3WpK244G22

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.CON3WpK244G22.root_CON3WpK244G22

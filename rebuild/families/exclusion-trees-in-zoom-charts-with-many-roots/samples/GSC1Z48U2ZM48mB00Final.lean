/- GSC1Z48U2ZM48mB00: the statement about every box, under the names that other files use. -/
import GSC1Z48U2ZM48mB00Glue

set_option autoImplicit false

namespace Smale6AllMasses.CaseIpB2.NSO2.GBSL.ZoneCertU2ZM48mB00

open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Z1213.F2.ZM48mU2
open Smale6AllMasses.CaseIpB2.NSO2.Tree

/-- number of roots of the forest and its root boxes (decoded from the slab of GSC1Z48U2ZM48mB00; root i = entry i of the input's roots list) -/
def NRoots : Nat := Smale6AllMasses.CaseIpB2.NSO2.SlabCert.GSC1Z48U2ZM48mB00.NR

noncomputable def rootBox (i : Nat) : Box := Smale6AllMasses.CaseIpB2.NSO2.SlabCert.GSC1Z48U2ZM48mB00.rootBoxR i

theorem NRoots_eq : NRoots = 1285 := rfl

theorem rootsOK : forall Reg : NSDFormPoint -> Prop, (forall p, Smale6AllMasses.CaseIpB2.NSO2.Z1213.F2.ZM48mU2.HandRegZ48u2m p -> Reg p) -> forall qc, forall i, i < NRoots -> Smale6AllMasses.CaseIpB2.NSO2.Z1213.F2.ZM48mU2.RootOKZ Reg qc (rootBox i) :=
  fun Reg hReg qc i hi => Smale6AllMasses.CaseIpB2.NSO2.SlabCert.GSC1Z48U2ZM48mB00.rootsOK_GSC1Z48U2ZM48mB00 Reg hReg qc i hi

end Smale6AllMasses.CaseIpB2.NSO2.GBSL.ZoneCertU2ZM48mB00

#print axioms Smale6AllMasses.CaseIpB2.NSO2.GBSL.ZoneCertU2ZM48mB00.rootsOK

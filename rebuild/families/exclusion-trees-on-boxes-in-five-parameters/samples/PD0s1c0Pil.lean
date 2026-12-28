/- PD0s1c0: the statement with the box written out (W0a+ pch 0):
   root_PD0s1c0 instantiated with Reg := RegW0aB, boxK 0 = pbox by kdecide%. -/
import PD0s1c0Glue

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PD0s1c0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Regions
open Smale6AllMasses.CaseIpB2.NSVPol

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 0, b1 := 137438953472, a2 := 0, b2 := 431777206544, a3 := -1099511627776, b3 := 0, a4 := -1099511627776, b4 := 0 }

theorem boxK0_eq : boxK 0 = pbox := kdecide%

theorem pilot_PD0s1c0 : KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) FibInvP RegW0aB pbox :=
  boxK0_eq ▸ root_PD0s1c0 RegW0aB (fun _ h => h)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PD0s1c0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PD0s1c0.pilot_PD0s1c0

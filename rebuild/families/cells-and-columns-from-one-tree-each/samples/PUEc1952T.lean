/- PUEc1952T: the top box lies inside the root box C -> top_PUEc1952T : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt FibEtaT RegUinfATubeM. -/
import NSVUEXRoot_v2

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSVPol.Top.PUEc1952T

open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol

theorem top_PUEc1952T : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt FibEtaT RegUinfATubeM ({ a0 := 549755813888, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 5181326478536, b2 := 5613103685081, a3 := 0, b3 := 231928233984, a4 := 0, b4 := 231928233984 } : Box) :=
  Smale6AllMasses.CaseIpB2.NSVPol.UFromW.sub_box Smale6AllMasses.CaseIpB2.NSVPol.UFromW.boxC _ Smale6AllMasses.CaseIpB2.NSVPol.UFromW.uinfC_all (by decide)

end Smale6AllMasses.CaseIpB2.NSVPol.Top.PUEc1952T

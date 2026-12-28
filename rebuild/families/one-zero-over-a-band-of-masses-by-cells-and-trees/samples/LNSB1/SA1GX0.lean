import LNSB1.SA1GP0
import LNSB1.SA1GP1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # LNSB1.SA1GX0 (lnConv1, group_v1.py): the pairs of cells across one node of the group LNSB1.SA1GT -/

namespace LNSB1.SA1GX0

open MixHoTM.V0 MixHoTM.Sem MixTM5 MixTMS MixTMKitsW192 PK2 JR4K.BIG JR4K.BIG.TG JR4K.BIG.PC BBX1 NKTube NKTube.DC10 GBC127A1.TP CEDERIV1.C2 LNGRP

theorem x : cross LNSB1.SA1GR.F C0DZQ.inclP LNSB1.SA1GR.fr LNSB1.SA1GP0.t LNSB1.SA1GP1.t = true := by decide +kernel

end LNSB1.SA1GX0

#print axioms LNSB1.SA1GX0.x

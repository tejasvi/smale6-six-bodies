import CEDERIV1.C2.CsebII1_ok
import CEDERIV1.C2.ChartbII1V1
import BBX1.FastV1
import CEDERIV1.C2.RegV1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # CEDB01.Z0919bII1AR (ebpTile2, b01/kit/treeparts_b01_v1.py = bandCells2 treeparts_bc2_v1.py): region and root box of the tree CEDB01.Z0919bII1AT -/

namespace CEDB01.Z0919bII1AR

open MixHoTM.V0 MixHoTM.Sem MixTM5 MixTMS MixTMKitsW192 PK2 JR4K.BIG JR4K.BIG.TG JR4K.BIG.PC BBX1 NKTube NKTube.DC10 GBC127A1.TP CEDERIV1.C2

def reg : RegS mdbII1 := (RegS.both (RegS.both (CEDERIV1.C2.monoLe2 mdbII1 ![0, 3, 3] ![3, 0, 0] 1 1) (monoLe mdbII1 ![3, 15, 0] 1 512)) (monoLe mdbII1 ![0, 18, 3] 1 512))
def root : Bx := ⟨(9115285645797883904, 0, 0), (13186539708940812288, 14757395258967641292, 18446744073709551616)⟩

end CEDB01.Z0919bII1AR

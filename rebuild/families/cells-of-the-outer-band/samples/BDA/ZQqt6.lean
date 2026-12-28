import BDA.ZQqc6_0

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # BDA.ZQqt6 (farS3sL1, bd/py/bd_emit_v3.py; input 33b, outer band BD1, law W, chart LWB0): boxes filled by cells, as trees: `q`, `g` (good), `z` (kill).  Standard axioms only. -/

namespace BDA.ZQq

open MixHoTM.V0 MixHoTM.Sem MixTM5 MixTMS MixTMKitsW192 PK2 NKTube.DC10 GBC127A1.TP PLT1PBox JR4K.BIG JR4K.BIG.TG JR4K.BIG.PC UEF LFAM B3L

noncomputable def q68 : It := ⟨(.leaf C66.L), ⟨(10808639105689190400, 14987979559889010688, 12105675798371893248), (11168927075878830080, 15276209936040722432, 12682136550675316736)⟩⟩

theorem g68 : q68.good (B3L.mkLWB0 LFAM.HBD1) := ⟨(by decide +kernel), C66.ok⟩

theorem z68 : AllZ (killedP (B3L.mkLWB0 LFAM.HBD1) T1P) q68.t := C66.kill

noncomputable def q69 : It := ⟨(.leaf C69.L), ⟨(10808639105689190400, 14987979559889010688, 12682136550675316736), (11168927075878830080, 15276209936040722432, 13835058055282163712)⟩⟩

theorem g69 : q69.good (B3L.mkLWB0 LFAM.HBD1) := ⟨(by decide +kernel), C69.ok⟩

theorem z69 : AllZ (killedP (B3L.mkLWB0 LFAM.HBD1) T1P) q69.t := C69.kill

end BDA.ZQq

#print axioms BDA.ZQq.g68
#print axioms BDA.ZQq.z68
#print axioms BDA.ZQq.g69
#print axioms BDA.ZQq.z69

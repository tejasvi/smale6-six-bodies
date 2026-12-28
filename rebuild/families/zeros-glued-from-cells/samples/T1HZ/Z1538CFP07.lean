import BA2R.ZPartV6
import FKB1.ZPFarWV1
import MWGL.InclFastV2
import FKB1.ZPFar2V1
import FKB1.ZPFar2V2
import BA2RC.V3WZ0463AZ6FARXZ3LB0000
import V32H2C.VV3WZ0463AZ6FARXZ3LH0000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # T1HZ.Z1538CFP07 (fatKillB1, py/zp_glue_emit_v6f.py after bandA2pk1 v6): zero Z1538CF, far chart, one plane tree over its cells, one check per join, kill TriHK. -/

namespace T1HZ.Z1538CFP07
open BA2R.ZPt BA2R.ZPt.Far FKB1.Far2 PK2 PK2.RG
noncomputable section

theorem loc_V3WZ0463AZ6FARXZ3LC00000 : LocP BA2RC.V3WZ0463AZ6FARXZ3LC00000.T PK2.V3WZ0463AZ6FARXZ3LC00000.rinN := fun q y hb hz => PK2.V3WZ0463AZ6FARXZ3LC00000.loc q y hb hz
theorem l_V3WZ0463AZ6FARXZ3LC00000 : PieceKK (MB2 (cbox BA2RC.V3WZ0463AZ6FARXZ3LC00000.c BA2RC.V3WZ0463AZ6FARXZ3LC00000.h)) (ZFB2 BA2RC.V3WZ0463AZ6FARXZ3LC00000.T BA2RC.V3WZ0463AZ6FARXZ3LC00000.c BA2RC.V3WZ0463AZ6FARXZ3LC00000.h) := leafFK2 (V32FK2.ofHeldF2 V32H2C.V3WZ0463AZ6FARXZ3LC00000.held2) BA2RC.V3WZ0463AZ6FARXZ3LC00000.okc rfl
theorem l_V3WZ0463AZ6FARXZ3LC00003 : PieceKK (MB2 (cbox BA2RC.V3WZ0463AZ6FARXZ3LC00003.c BA2RC.V3WZ0463AZ6FARXZ3LC00003.h)) (ZFB2 BA2RC.V3WZ0463AZ6FARXZ3LC00003.T BA2RC.V3WZ0463AZ6FARXZ3LC00003.c BA2RC.V3WZ0463AZ6FARXZ3LC00003.h) := leafFK2 (V32FK2.ofHeldF2 V32H2C.V3WZ0463AZ6FARXZ3LC00003.held2) BA2RC.V3WZ0463AZ6FARXZ3LC00003.okc rfl
abbrev Z_n1 : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := ZFB2 BA2RC.V3WZ0463AZ6FARXZ3LC00000.T BA2RC.V3WZ0463AZ6FARXZ3LC00000.c BA2RC.V3WZ0463AZ6FARXZ3LC00000.h ∪ ZFB2 BA2RC.V3WZ0463AZ6FARXZ3LC00003.T BA2RC.V3WZ0463AZ6FARXZ3LC00003.c BA2RC.V3WZ0463AZ6FARXZ3LC00003.h
theorem n1 : PieceKK (MB2 (((9209861237972664320, -4829055069192192, 1963569437533536256), (9216053687460298752, -4011018418126848, 2010857233620926464)) : IB)) Z_n1 :=
  cutKK2 (j := 1) (m := -4556376185503744) l_V3WZ0463AZ6FARXZ3LC00000 l_V3WZ0463AZ6FARXZ3LC00003 (by decide +kernel) (commonP_ex (commonP_mono (commonFF2 (V32FK2.ofHeldF2 V32H2C.V3WZ0463AZ6FARXZ3LC00000.held2) (V32FK2.ofHeldF2 V32H2C.V3WZ0463AZ6FARXZ3LC00003.held2) BA2RC.V3WZ0463AZ6FARXZ3LC00000.okc BA2RC.V3WZ0463AZ6FARXZ3LC00003.okc rfl loc_V3WZ0463AZ6FARXZ3LC00000 (((32731 / 65536), (-259 / 1048576), (1765 / 16384)) : ℚ × ℚ × ℚ) (by decide +kernel) (MWGL.incl_of_L ((0, 0), (0, 1), (0, 0)) 1 ((0, 0), (1, 1), (0, 0)) 1 6 [(0, 1), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [(0, 1), (0, 0), (1, 1), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 1), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 1), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (1, 1), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 1), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0)] (by decide +kernel))) (fun _ h => h) (fun _ h => h)))
end
end T1HZ.Z1538CFP07

#print axioms T1HZ.Z1538CFP07.n1

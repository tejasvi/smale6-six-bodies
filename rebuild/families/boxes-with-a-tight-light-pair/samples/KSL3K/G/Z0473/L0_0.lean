import GBIPRE.KU2.Z0473
import KSL3.GlueF1V1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

/-! # KSL3K.G.Z0473.L0_0 (kStripK1, l3/py/glue_gen_v2.py): leaf DH0000 (box PK2.KB1Nz0473hi0C0000) of `GBIPRE.KU2.Z0473.piece`: every `Z10` zero of the leaf over its node box with masses in F1u or F2u and `11/20 m3 <= m1^2` (`m0 = 1`) has `EKL1.LeafQ`.
0 own-tube pieces used, 1 ranges of L and the far side. Standard axioms only. -/
namespace KSL3K.G.Z0473.L0_0

open Set PK2 PK2.RG EKP1 EKX1 EKX1.PK NKTube NKTube.DC10 GBC127A1.TP FGRRB1.PC FGRRB1.TG E1K18 E1K18.G KSL3.GF EKL1

noncomputable section

theorem r0 : LK FK (QL 11 20 7 4) GBIPRE.KU2.Z0473.DH0000 GBIPRE.KU2.Z0473.bx_r0_n0 :=
  lq_cover [] (.out 5) 11 20 7 4 (by decide +kernel) (fun K hK => absurd hK (by simp))
theorem rf : LK FK (QF 7 4) GBIPRE.KU2.Z0473.DH0000 GBIPRE.KU2.Z0473.bx_r0_n0 :=
  lf_cover [] (.out 4) 7 4 (by decide +kernel) (fun K hK => absurd hK (by simp))
/-- **the leaf** -/
theorem k : LK FK (QF 11 20) GBIPRE.KU2.Z0473.DH0000 GBIPRE.KU2.Z0473.bx_r0_n0 := lk_far r0 rf

end

end KSL3K.G.Z0473.L0_0

#print axioms KSL3K.G.Z0473.L0_0.k

import JFTC.Cz4P0Z
import BA2RC.MWP04B0014

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # JFTC.Cz4P0Y (brCover1, glueB/py/emit_sub_v1.py): cells at common masses lie in the piece of JFTC.Cz4P0Z.  Standard axioms only. -/

namespace JFTC.Cz4P0Y
open BA2R.ZPt BA2R.ZPt.Far PK2 PK2.RG E1H5CV.GlueConn E1H5CV.GlueWall

/-- the zeros of the cell MWP04C00146 (id p1_m016_k07_z4|49|1) lie in the piece -/
theorem sub_MWP04C00146 : (ZFB BA2RC.MWP04C00146.T BA2RC.MWP04C00146.c BA2RC.MWP04C00146.h : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ))) ⊆ JFTC.Cz4P0Z.Zall := (fun _ h => Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (h)))))))))))

end JFTC.Cz4P0Y

#print axioms JFTC.Cz4P0Y.sub_MWP04C00146

import E3FAD_BLc10267k75n039

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
set_option Elab.async false

/-! E3FAP0_BLc10267k75n039 (c25kp, e3fa_emit_v1.py): Ku-side part decides of E3FAD_BLc10267k75n039. -/

namespace E3FAP0_BLc10267k75n039
open HpureE3Zone2 Complex WallCE WallE1 WallGen WallGenP WallGenPInt WallGenPIntK WallTube WallTube2 WallTube1D WallTubeLoc WallTubeE3AL2 WallE3UnionA

theorem pur_0_0_0_0 : (runL TE3 (cellX (toKF E3FAD_BLc10267k75n039.FU) 0) (hCell (toKF E3FAD_BLc10267k75n039.FU) 0 0) eT (W0u WE3PBLc10267k75n039.P0.S (uSideRe (toKF E3FAD_BLc10267k75n039.FU) WE3PBLc10267k75n039.P0.S.Ku.reLo 0)) (E3FAD_BLc10267k75n039.FU.uReR.getD (iURe (toKF E3FAD_BLc10267k75n039.FU) 0 0 0 0 0) []) && runL TE3 (cellX (toKF E3FAD_BLc10267k75n039.FU) 0) (hCell (toKF E3FAD_BLc10267k75n039.FU) 0 0) eT (W0u WE3PBLc10267k75n039.P0.S (uSideRe (toKF E3FAD_BLc10267k75n039.FU) WE3PBLc10267k75n039.P0.S.Ku.reHi 0)) (E3FAD_BLc10267k75n039.FU.uReR.getD (iURe (toKF E3FAD_BLc10267k75n039.FU) 0 0 0 0 1) [])) = true := by decide +kernel
theorem pur_0_0_0_1 : (runL TE3 (cellX (toKF E3FAD_BLc10267k75n039.FU) 0) (hCell (toKF E3FAD_BLc10267k75n039.FU) 0 1) eT (W0u WE3PBLc10267k75n039.P0.S (uSideRe (toKF E3FAD_BLc10267k75n039.FU) WE3PBLc10267k75n039.P0.S.Ku.reLo 0)) (E3FAD_BLc10267k75n039.FU.uReR.getD (iURe (toKF E3FAD_BLc10267k75n039.FU) 0 0 0 1 0) []) && runL TE3 (cellX (toKF E3FAD_BLc10267k75n039.FU) 0) (hCell (toKF E3FAD_BLc10267k75n039.FU) 0 1) eT (W0u WE3PBLc10267k75n039.P0.S (uSideRe (toKF E3FAD_BLc10267k75n039.FU) WE3PBLc10267k75n039.P0.S.Ku.reHi 0)) (E3FAD_BLc10267k75n039.FU.uReR.getD (iURe (toKF E3FAD_BLc10267k75n039.FU) 0 0 0 1 1) [])) = true := by decide +kernel
theorem pur_0_0_0_2 : (runL TE3 (cellX (toKF E3FAD_BLc10267k75n039.FU) 0) (hCell (toKF E3FAD_BLc10267k75n039.FU) 0 2) eT (W0u WE3PBLc10267k75n039.P0.S (uSideRe (toKF E3FAD_BLc10267k75n039.FU) WE3PBLc10267k75n039.P0.S.Ku.reLo 0)) (E3FAD_BLc10267k75n039.FU.uReR.getD (iURe (toKF E3FAD_BLc10267k75n039.FU) 0 0 0 2 0) []) && runL TE3 (cellX (toKF E3FAD_BLc10267k75n039.FU) 0) (hCell (toKF E3FAD_BLc10267k75n039.FU) 0 2) eT (W0u WE3PBLc10267k75n039.P0.S (uSideRe (toKF E3FAD_BLc10267k75n039.FU) WE3PBLc10267k75n039.P0.S.Ku.reHi 0)) (E3FAD_BLc10267k75n039.FU.uReR.getD (iURe (toKF E3FAD_BLc10267k75n039.FU) 0 0 0 2 1) [])) = true := by decide +kernel
theorem pur_0_0_0_3 : (runL TE3 (cellX (toKF E3FAD_BLc10267k75n039.FU) 0) (hCell (toKF E3FAD_BLc10267k75n039.FU) 0 3) eT (W0u WE3PBLc10267k75n039.P0.S (uSideRe (toKF E3FAD_BLc10267k75n039.FU) WE3PBLc10267k75n039.P0.S.Ku.reLo 0)) (E3FAD_BLc10267k75n039.FU.uReR.getD (iURe (toKF E3FAD_BLc10267k75n039.FU) 0 0 0 3 0) []) && runL TE3 (cellX (toKF E3FAD_BLc10267k75n039.FU) 0) (hCell (toKF E3FAD_BLc10267k75n039.FU) 0 3) eT (W0u WE3PBLc10267k75n039.P0.S (uSideRe (toKF E3FAD_BLc10267k75n039.FU) WE3PBLc10267k75n039.P0.S.Ku.reHi 0)) (E3FAD_BLc10267k75n039.FU.uReR.getD (iURe (toKF E3FAD_BLc10267k75n039.FU) 0 0 0 3 1) [])) = true := by decide +kernel

end E3FAP0_BLc10267k75n039


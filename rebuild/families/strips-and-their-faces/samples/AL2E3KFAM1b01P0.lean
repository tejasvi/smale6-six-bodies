import AL2E3KFAM1b01D

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
set_option Elab.async false

/-! AL2E3KFAM1b01P0 (hpAL2, e3lim/py/e3_kfaces_emit_v2.py): face-run part decides. -/

namespace AL2E3KFAM1b01
open HpureE3Zone2 Complex WallCE WallE1 WallGen WallGenP WallGenPInt WallTube WallTube2 WallTube1D WallTubeLoc WallGenPIntK

theorem KF_hre_0 : AL2E3KFSplit.kHRe WallTubeE3AL2.TE3 WE3PAM1b01.P0.S KF 0 = true := by decide +kernel
theorem KF_him_0 : AL2E3KFSplit.kHIm WallTubeE3AL2.TE3 WE3PAM1b01.P0.S KF 0 = true := by decide +kernel

end AL2E3KFAM1b01


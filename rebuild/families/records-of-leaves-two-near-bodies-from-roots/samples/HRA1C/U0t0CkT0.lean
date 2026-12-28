import HRA1C.U0t0Data

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option Elab.async false

namespace HRA1C.U0t0

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.GK HAL1.LP1 HRA1.RA HRA1.PPN1 HRA1.LP1C

theorem ckT0 : (mkTU (code (groupOf 0)) (leafD 0)).kcheckT = true := by
  decide +kernel

theorem ckT1 : (mkTU (code (groupOf 1)) (leafD 1)).kcheckT = true := by
  decide +kernel

theorem ckT2 : (mkTU (code (groupOf 2)) (leafD 2)).kcheckT = true := by
  decide +kernel

theorem ckT3 : (mkTU (code (groupOf 3)) (leafD 3)).kcheckT = true := by
  decide +kernel

theorem ckT4 : (mkTU (code (groupOf 4)) (leafD 4)).kcheckT = true := by
  decide +kernel

theorem ckT5 : (mkTU (code (groupOf 5)) (leafD 5)).kcheckT = true := by
  decide +kernel

theorem ckT6 : (mkTU (code (groupOf 6)) (leafD 6)).kcheckT = true := by
  decide +kernel

theorem ckT7 : (mkTU (code (groupOf 7)) (leafD 7)).kcheckT = true := by
  decide +kernel

theorem ckT8 : (mkTU (code (groupOf 8)) (leafD 8)).kcheckT = true := by
  decide +kernel

theorem ckT9 : (mkTU (code (groupOf 9)) (leafD 9)).kcheckT = true := by
  decide +kernel

theorem ckT10 : (mkTU (code (groupOf 10)) (leafD 10)).kcheckT = true := by
  decide +kernel

theorem ckT11 : (mkTU (code (groupOf 11)) (leafD 11)).kcheckT = true := by
  decide +kernel

end HRA1C.U0t0

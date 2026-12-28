import HRA1C.U0t0Data

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option Elab.async false

namespace HRA1C.U0t0

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.GK HAL1.LP1 HRA1.RA HRA1.PPN1 HRA1.LP1C

theorem ckU : (mkU udat).kcheckT = true := by
  decide +kernel

theorem ckUs : shapeOK (mkU udat).toKDataA 2 cenU widU = true := by
  decide +kernel

theorem ckIn : allB 144 (fun r => boxInR (mkTU (code (groupOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 0 &&
    boxInR (mkTU (code (groupOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 1) = true := by
  decide +kernel

theorem ckNz : allB 144 (fun r => (mkTU (code (groupOf r)) (leafD r)).toKDataA.nzA 2 &&
    (mkTU (code (groupOf r)) (leafD r)).toKDataA.nzA 3) = true := by
  decide +kernel

end HRA1C.U0t0

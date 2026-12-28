import HRA1C.FZB23o128R1o16a3o32Data

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000
set_option Elab.async false

namespace HRA1C.FZB23o128R1o16a3o32

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1 HAL1.FAR HRA1.RA HRA1.LP1C HRA2.Far HRA1.PPN1 HRA1.PPF

theorem ckU : (mkUF udat).kcheckT = true := by
  decide +kernel

theorem ckUs : shapeOK (mkUF udat).toKDataA 2 cenU widU = true := by
  decide +kernel

theorem ckIn : allB 150 (fun r => boxInR (mkTF8b (famG (grpOf r)) (leafD r)).toKDataA (mkUF udat).toKDataA 0 &&
    boxInR (mkTF8b (famG (grpOf r)) (leafD r)).toKDataA (mkUF udat).toKDataA 1) = true := by
  decide +kernel

theorem ckNz : allB 150 (fun r => nzE (mkTF8b (famG (grpOf r)) (leafD r)).toKDataA (kindsFar8b (famG (grpOf r))).ex &&
    nzE (mkTF8b (famG (grpOf r)) (leafD r)).toKDataA (kindsFar8b (famG (grpOf r))).ey) = true := by
  decide +kernel

end HRA1C.FZB23o128R1o16a3o32

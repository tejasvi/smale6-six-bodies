import HRA1C.FZB23o128R1o16a3o32Data

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000
set_option Elab.async false

namespace HRA1C.FZB23o128R1o16a3o32

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1 HAL1.FAR HRA1.RA HRA1.LP1C HRA2.Far HRA1.PPN1 HRA1.PPF

theorem ckLP0 : allB 150 (fun r' => !decide (0 < r') || !compat 0 r' || pairL 0 r') = true := by
  decide +kernel

theorem ckLP1 : allB 150 (fun r' => !decide (1 < r') || !compat 1 r' || pairL 1 r') = true := by
  decide +kernel

theorem ckLP2 : allB 150 (fun r' => !decide (2 < r') || !compat 2 r' || pairL 2 r') = true := by
  decide +kernel

theorem ckLP3 : allB 150 (fun r' => !decide (3 < r') || !compat 3 r' || pairL 3 r') = true := by
  decide +kernel

theorem ckLP4 : allB 150 (fun r' => !decide (4 < r') || !compat 4 r' || pairL 4 r') = true := by
  decide +kernel

theorem ckLP5 : allB 150 (fun r' => !decide (5 < r') || !compat 5 r' || pairL 5 r') = true := by
  decide +kernel

theorem ckLP6 : allB 150 (fun r' => !decide (6 < r') || !compat 6 r' || pairL 6 r') = true := by
  decide +kernel

theorem ckLP7 : allB 150 (fun r' => !decide (7 < r') || !compat 7 r' || pairL 7 r') = true := by
  decide +kernel

theorem ckLP8 : allB 150 (fun r' => !decide (8 < r') || !compat 8 r' || pairL 8 r') = true := by
  decide +kernel

theorem ckLP9 : allB 150 (fun r' => !decide (9 < r') || !compat 9 r' || pairL 9 r') = true := by
  decide +kernel

theorem ckLP10 : allB 150 (fun r' => !decide (10 < r') || !compat 10 r' || pairL 10 r') = true := by
  decide +kernel

theorem ckLP11 : allB 150 (fun r' => !decide (11 < r') || !compat 11 r' || pairL 11 r') = true := by
  decide +kernel

end HRA1C.FZB23o128R1o16a3o32

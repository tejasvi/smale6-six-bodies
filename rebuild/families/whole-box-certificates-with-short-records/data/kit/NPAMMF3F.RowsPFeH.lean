import PKL.RecX
import NPAP1L.KeyF4
import NPAMMF3F.ChPFe

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000

namespace NPAMMF3F.RowsPFeH

/-- the chart rows of ChPFe are the rows of npaP1Prod1's light key k4 (kfF4X tag 4 = PFe) -/
theorem rows : NPAPK.rowsOK 7 NPAMMF3F.ChPFe.body NPAMMF3F.ChPFe.outB ((List.range 7).map (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAP1L.KeyF4.k4.F r))) = true := by decide +kernel

end NPAMMF3F.RowsPFeH

import C143HRLO1.K18P.S057.L
import C143ESCH.F1.SliceChkIIV1

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace C143HRLO1.K18P.S057

open C143ESC.Pack C143ESC.Pack3 C143HRLO1.ChII

open C143ESC.SliceChkII

theorem sl : sliceOK2 3 (decode (nsII.getD 12 0)) = true := by decide +kernel

theorem hk0 : (decode (nsII.getD 12 0)).kind = 2 := by decide +kernel

end C143HRLO1.K18P.S057

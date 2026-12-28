import B1NL.V449TB.Rows

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace B1NL.V449TB

open B1NL

/-- windows 0..3 (114064 light products) -/
theorem win000 : segAll (allWinsL C) (wcheck C) 0 4 = true := by decide +kernel

end B1NL.V449TB

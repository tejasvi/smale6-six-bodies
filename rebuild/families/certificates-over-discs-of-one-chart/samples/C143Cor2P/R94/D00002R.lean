import C143Cor2P.R94.D00002
import C143Cor2.SplitDefV1

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Smale6AllMasses.C143NonReal.Cor2

namespace Smale6AllMasses.C143NonReal.Cor2.P.R94.D00002

def r0s : List Nat := [163511793, 1355190188, 35081564, 303578861, 287645601, 39460123]

theorem r0ok : checkR0 cert r0s = true := by decide +kernel

end Smale6AllMasses.C143NonReal.Cor2.P.R94.D00002

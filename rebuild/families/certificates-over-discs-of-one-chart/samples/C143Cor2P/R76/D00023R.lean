import C143Cor2P.R76.D00023
import C143Cor2.SplitDefV1

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Smale6AllMasses.C143NonReal.Cor2

namespace Smale6AllMasses.C143NonReal.Cor2.P.R76.D00023

def r0s : List Nat := [4742798564, 97308478934, 1097810785, 8994653667, 8510570748, 831697269]

theorem r0ok : checkR0 cert r0s = true := by decide +kernel

end Smale6AllMasses.C143NonReal.Cor2.P.R76.D00023

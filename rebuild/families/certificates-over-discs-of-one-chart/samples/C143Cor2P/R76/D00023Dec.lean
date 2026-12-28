import C143Cor2P.R76.D00023R
import C143Cor2P.R76.D00023J
import C143Cor2.SplitV1

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Smale6AllMasses.C143NonReal.Cor2

namespace Smale6AllMasses.C143NonReal.Cor2.P.R76.D00023

theorem vok : validDisc2 cert = true := by decide +kernel

theorem cok : contractOK cert.R r0s mbs = true := by decide +kernel

theorem ok : checkDisc2 cert = true := checkDisc2_of_split vok r0ok mbok cok

end Smale6AllMasses.C143NonReal.Cor2.P.R76.D00023

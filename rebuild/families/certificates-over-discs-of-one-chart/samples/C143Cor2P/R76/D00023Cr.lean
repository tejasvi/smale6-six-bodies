import C143Cor2P.R76.D00023
import C143Cor2.CritNRDefV1

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Smale6AllMasses.C143NonReal.Cor2

namespace Smale6AllMasses.C143NonReal.Cor2.P.R76.D00023

def critG : CritTree := CritTree.der

theorem cert_crit : critNROK 3 4 cert critG = true := by decide +kernel

end Smale6AllMasses.C143NonReal.Cor2.P.R76.D00023

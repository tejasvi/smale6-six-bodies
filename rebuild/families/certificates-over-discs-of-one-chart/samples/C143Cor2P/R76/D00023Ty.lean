import C143Cor2P.R76.D00023
import C143Cor2.TypeDefV1

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Smale6AllMasses.C143NonReal.Cor2

namespace Smale6AllMasses.C143NonReal.Cor2.P.R76.D00023

theorem cert_ty : typeOKr 3 4 2 cert = true := by decide +kernel

end Smale6AllMasses.C143NonReal.Cor2.P.R76.D00023

import C143Cor2P.R83.D01699
import C143Cor2.CritNRDefV1

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Smale6AllMasses.C143NonReal.Cor2

namespace Smale6AllMasses.C143NonReal.Cor2.P.R83.D01699.CrS113

/-- subtree 113 of the kind-N tree of C143Cor2P.R83.D01699 (5 of 15931 nodes) on its box -/
def g : CritTree := (CritTree.splitW CritTree.der CritTree.der CritTree.der CritTree.skip)

theorem s : critChk 3 4 (getI Smale6AllMasses.C143NonReal.Cor2.P.R83.D01699.cert.R 5).toNat (p6rows Smale6AllMasses.C143NonReal.Cor2.P.R83.D01699.cert) g 576460752303423488 1152921504606846976 0 576460752303423488 1008806316530991104 1152921504606846976 = true := by decide +kernel

end Smale6AllMasses.C143NonReal.Cor2.P.R83.D01699.CrS113

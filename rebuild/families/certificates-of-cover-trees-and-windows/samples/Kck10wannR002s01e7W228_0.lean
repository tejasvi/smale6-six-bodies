/- certificates of the tree Kck10wannR002s01e7W228, file 0: the boxes c0 to c0 with 2 leaves,
   each with its tree of cases and the smaller boxes that are left over. -/
import NSMDispk10wann_v1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10wannR002s01e7W228

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMk10wann

def box_c0 : Box := (Box.mk 85899345920 103079215104 1494648619008 1580547964928 215888603272 323832904908 1097363929379 1099511627776 0 4295396792)
def tree_c0 : NSTree := (.kill 16711935 (.split 2 (.kill 16777215 .done) (.kill 16777215 .done)))
theorem cert_c0 : treeCheckW 609 0 box_c0 16777215 tree_c0 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.Kck10wannR002s01e7W228

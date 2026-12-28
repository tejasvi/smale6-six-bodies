import PKBR.LeafL
import MixTMKitsW192V1
import PKW.F_w1.RJ
import PKW.F_w1.RJJ

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.F_w1.L (pkBridge2, py/chart_gen_v4.py): check of a certificate of the joined system, setting (6, 3, 8, 6) -/

namespace PKW.F_w1
open MixTM5 PTM PTMCore1 PKBR

noncomputable def okJ (c : CDat) : Bool := PKL.Fast.certOKF MixTMKitsW192.K8 MixTMKitsW192.K6 10 6 96 (monos 6) (monos 3) c.pcs [[], [], [], [], [], [], [], []] [] c.cenSt c.ySt c.radN c.rinN 8 PKW.F_w1.RJ.body PKW.F_w1.RJ.outB PKW.F_w1.RJJ.prog2 PKW.F_w1.RJJ.out2

end PKW.F_w1

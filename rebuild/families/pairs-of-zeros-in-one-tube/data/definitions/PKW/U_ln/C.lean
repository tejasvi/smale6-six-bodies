import PKBR.LeafV1
import PKL.CertFS
import PKLF.KitsV1
import MixTMKitLok192V1
import PKW.U_ln.L
import PKW.U_ln.RUJ_ok

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.U_ln.C (pkBridge2, py/chart_gen_v4.py): root chart, once per chart -/

namespace PKW.U_ln
open MixTM5 MixTMKitsW192 PTM PTMCore1 PKBR

theorem wfU : PK2.wfB (3 + 3) PKW.U_ln.RU.body = true := by decide +kernel
theorem outU : ∀ i < 3, PKW.U_ln.RU.outB.getD i 0 < 3 + 3 + PKW.U_ln.RU.body.length := by decide +kernel
theorem certU {c : CDat} (h : okU c = true) : CertZ MixTMKitsW192.K8 3 96 (monos 6) (monos 3) c.pcs [[], [], []] [] c.cenSt c.radN c.rinN PKW.U_ln.RU.body PKW.U_ln.RU.outB :=
  certZ_of K8_lok K6_lok rfl rfl wfU outU (PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 PKW.U_ln.RUJ.cse h)

end PKW.U_ln

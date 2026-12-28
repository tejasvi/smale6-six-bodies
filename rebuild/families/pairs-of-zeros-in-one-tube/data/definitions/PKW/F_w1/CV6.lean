import PKBR.ShiftV1
import PKW.U_ln.C
import PKW.F_w1.L
import PKW.F_w1.LV6
import PKW.F_w1.SV6
import PKW.F_w1.RJJ_ok
import NPC5.Kinds9E6

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.F_w1.CV6 (pkBridge2, py/chart_gen_v4.py): the chart facts, once per chart and table of kinds -/

namespace PKW.F_w1.CV6
open MixTM5 MixTMKitsW192 PTM PTMCore1 PKBR NPC5.Kinds9E6

theorem wfJ : PK2.wfB (8 + 3) PKW.F_w1.RJ.body = true := by decide +kernel
theorem outJ : ∀ i < 8, PKW.F_w1.RJ.outB.getD i 0 < 8 + 3 + PKW.F_w1.RJ.body.length := by decide +kernel
theorem certJ {c : CDat} (h : PKW.F_w1.okJ c = true) : CertZ MixTMKitsW192.K8 8 96 (monos 6) (monos 3) c.pcs [[], [], [], [], [], [], [], []] [] c.cenSt c.radN c.rinN PKW.F_w1.RJ.body PKW.F_w1.RJ.outB :=
  certZ_of K8_lok K6_lok rfl rfl wfJ outJ (PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 PKW.F_w1.RJJ.cse h)
theorem hL : LayOK NECK1.LAY_n3d9sc96s256 := ⟨NECK1.LAY_n3d9sc96s256_ok, by decide, by decide⟩

theorem lnkU : linkB 96 2 3 K_U.FP K_U.FO PKW.U_ln.RU.body PKW.U_ln.RU.outB = true := by decide +kernel
theorem lnkJ : linkB 96 7 8 PKW.F_w1.FP PKW.F_w1.FO PKW.F_w1.RJ.body PKW.F_w1.RJ.outB = true := by decide +kernel
theorem rcU : rcpCstB K_U.FP = true := by decide +kernel
theorem rcJ : rcpCstB PKW.F_w1.FP = true := by decide +kernel
theorem raU : rcpAllB 2 3 K_U.FP PKW.U_ln.RU.body = true := by decide +kernel
theorem raJ : rcpAllB 7 8 PKW.F_w1.FP PKW.F_w1.RJ.body = true := by decide +kernel

theorem same_W1K : SameD 96 2 5 K_U K_FW1K PKW.F_w1.FP PKW.F_w1.FO (shP 2 K_FW1K.KP) K_FW1K.KO := sameD_shift (by decide +kernel) SV6.su SV6.sf_W1K SV6.pv_W1K
theorem wfK_W1K : PTM.progWFb 3 (shP 2 K_FW1K.KP) = true := by decide +kernel
theorem chart_W1K : ChartOK NECK1.LAY_n3d9sc96s256 MixTMKitsW192.K8 K_U K_FW1K 2 5 3 8 PKW.U_ln.RU.body PKW.U_ln.RU.outB PKW.F_w1.RJ.body PKW.F_w1.RJ.outB PKW.F_w1.FP PKW.F_w1.FO (shP 2 K_FW1K.KP) K_FW1K.KO :=
  ⟨hL, rfl, K8_lok, same_W1K, rfl, rfl, by decide, by decide, PKW.U_ln.wfU, lnkU, rcU, raU, wfJ, lnkJ, rcJ, raJ, wfK_W1K⟩

theorem same_W1R : SameD 96 2 5 K_U K_FW1R PKW.F_w1.FP PKW.F_w1.FO (shP 2 K_FW1R.KP) K_FW1R.KO := sameD_shift (by decide +kernel) SV6.su SV6.sf_W1R SV6.pv_W1R
theorem wfK_W1R : PTM.progWFb 3 (shP 2 K_FW1R.KP) = true := by decide +kernel
theorem chart_W1R : ChartOK NECK1.LAY_n3d9sc96s256 MixTMKitsW192.K8 K_U K_FW1R 2 5 3 8 PKW.U_ln.RU.body PKW.U_ln.RU.outB PKW.F_w1.RJ.body PKW.F_w1.RJ.outB PKW.F_w1.FP PKW.F_w1.FO (shP 2 K_FW1R.KP) K_FW1R.KO :=
  ⟨hL, rfl, K8_lok, same_W1R, rfl, rfl, by decide, by decide, PKW.U_ln.wfU, lnkU, rcU, raU, wfJ, lnkJ, rcJ, raJ, wfK_W1R⟩

end PKW.F_w1.CV6

#print axioms PKW.F_w1.CV6.chart_W1K
#print axioms PKW.F_w1.CV6.chart_W1R

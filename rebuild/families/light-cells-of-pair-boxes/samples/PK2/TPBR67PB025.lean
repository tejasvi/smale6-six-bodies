import PKL.CertFS
import MixTMKitLok192V1
import T9KPL.ChChartT9TipP5WP3H
import T9KPL.ChChartT9TipP5WP3J_ok
import T9PKL.KitsK34
import PK2.TPBR67PB025L
import PK2.ChartT9TipP5WP3
import PK2.XGSingleV1
import PK2.XGMixV1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PK2.TPBR67PB025 (t9kitFE1, py/t9k_tpbbox_v1.py after t9regM1): the cell of tip pair box R67PB025 (hpcs, hcen, hk, tube), from the light
certificate PK2.TPBR67PB025L through PKL.Fast.certOK_of_F and PKL.cert_tube (kt4Fast1, k40Edge3). Statement of `tube` = the one of pk2Widen1's emitter. -/

namespace PK2.TPBR67PB025

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5WP3

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K4 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 20 T9KPL.ChChartT9TipP5WP3.body T9KPL.ChChartT9TipP5WP3.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 T9PKL.kitF_K4 T9KPL.ChChartT9TipP5WP3J.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K4_lok rfl rfl T9KPL.ChChartT9TipP5WP3H.hwf T9KPL.ChChartT9TipP5WP3H.hout okC q

end PK2.TPBR67PB025

#print axioms PK2.TPBR67PB025.tube

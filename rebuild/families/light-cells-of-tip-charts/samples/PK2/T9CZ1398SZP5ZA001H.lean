import PKL.CertFS
import MixTMKitLok192V1
import T9KPL.ChChartT9TipP5ZWH
import T9KPL.ChChartT9TipP5ZWJ_ok
import T9KPL.KitsK34
import PK2.T9CZ1398SZP5ZA001L
import PK2.ChartT9TipP5ZW
import PK2.XGSingleV1
import PK2.XGMixV1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PK2.T9CZ1398SZP5ZA001H (t9regM1, k0030/py/t9k_cells_light_v2.py (t9kitFE1 copy of t9regM1 t9pb_cells_light_v1.py, package T9KPL)): the 10 cells with the names of pk2Widen1's emitter (hpcs, hcen, hk, tube, loc), from the light certificates through PKL.Fast.certOK_of_F, PKL.cert_tube, PKL.cert_loc -/

namespace PK2.T9CZ1398SZP5ZA0010000

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010000

#print axioms PK2.T9CZ1398SZP5ZA0010000.tube
#print axioms PK2.T9CZ1398SZP5ZA0010000.loc

namespace PK2.T9CZ1398SZP5ZA0010001

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010001

#print axioms PK2.T9CZ1398SZP5ZA0010001.tube
#print axioms PK2.T9CZ1398SZP5ZA0010001.loc

namespace PK2.T9CZ1398SZP5ZA0010002

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010002

#print axioms PK2.T9CZ1398SZP5ZA0010002.tube
#print axioms PK2.T9CZ1398SZP5ZA0010002.loc

namespace PK2.T9CZ1398SZP5ZA0010003

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010003

#print axioms PK2.T9CZ1398SZP5ZA0010003.tube
#print axioms PK2.T9CZ1398SZP5ZA0010003.loc

namespace PK2.T9CZ1398SZP5ZA0010004

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010004

#print axioms PK2.T9CZ1398SZP5ZA0010004.tube
#print axioms PK2.T9CZ1398SZP5ZA0010004.loc

namespace PK2.T9CZ1398SZP5ZA0010005

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010005

#print axioms PK2.T9CZ1398SZP5ZA0010005.tube
#print axioms PK2.T9CZ1398SZP5ZA0010005.loc

namespace PK2.T9CZ1398SZP5ZA0010006

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010006

#print axioms PK2.T9CZ1398SZP5ZA0010006.tube
#print axioms PK2.T9CZ1398SZP5ZA0010006.loc

namespace PK2.T9CZ1398SZP5ZA0010007

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010007

#print axioms PK2.T9CZ1398SZP5ZA0010007.tube
#print axioms PK2.T9CZ1398SZP5ZA0010007.loc

namespace PK2.T9CZ1398SZP5ZA0010008

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010008

#print axioms PK2.T9CZ1398SZP5ZA0010008.tube
#print axioms PK2.T9CZ1398SZP5ZA0010008.loc

namespace PK2.T9CZ1398SZP5ZA0010009

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartT9TipP5ZW

theorem hpcs : ∀ i < pcs.length, inMF K8 (pcs.getD i []) = true := by decide +kernel
theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

theorem okC : PKL.certOK K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 10 T9KPL.ChChartT9TipP5ZW.body T9KPL.ChChartT9TipP5ZW.outB = true :=
  PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 T9KPL.ChChartT9TipP5ZWJ.cse okF

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| < radR K8 radN a) := by
  exact PKL.cert_tube K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (cenV K8 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K8.S := by
  exact PKL.cert_loc K8_lok K6_lok rfl rfl T9KPL.ChChartT9TipP5ZWH.hwf T9KPL.ChChartT9TipP5ZWH.hout okC q y hy hz

end PK2.T9CZ1398SZP5ZA0010009

#print axioms PK2.T9CZ1398SZP5ZA0010009.tube
#print axioms PK2.T9CZ1398SZP5ZA0010009.loc


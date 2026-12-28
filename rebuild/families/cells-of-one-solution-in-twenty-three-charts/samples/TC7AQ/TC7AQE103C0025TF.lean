import TC7AR.CellV1
import TC7AQ.TC7AQE103C0025H

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # TC7AQ.TC7AQE103C0025TF: **`TubeFacts` of ONE chart I cell** of the pair 7 (a)
(root group E1a41r20e1, box centre 163/256,87/256,-1/128, half-widths 1/256,1/256,1/128 in (sg, r, eta)), in the kitTC7A chart (`TC7AK.kitTC7A`), from its pair-kit tube
(TC7AQ.TC7AQE103C0025T), its kills on the whole tube (TC7AQ.TC7AQE103C0025H) and the link (TC7AR.DataV1).  Standard axioms only. -/

namespace PK2.TC7AQE103C0025
open PK2.TC7AQ1V1
open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2

def parC : ℕ → ℤ
  | 0 => 11745387828182253568
  | 1 => 6269010681299730432
  | _ => -144115188075855872
def parH : ℕ → ℤ
  | 0 => 72057594037927936
  | 1 => 72057594037927936
  | _ => 144115188075855872

theorem cen1 : ∀ l < 9, (cenSt.getD l []).length = 1 := by decide +kernel
theorem posH : ∀ t < 3, 0 < parH t := by decide +kernel

/-- the box as an abstract plain cell of kitTC7A -/
noncomputable def cellK : FSBPK1.G.CellG TC7AK.kitTC7A := TC7AR.Cell.cellL K8 wd ts6 cenSt radN parC parH

theorem cellOK : FSBPK1.G.CellOKG TC7AK.kitTC7A cellK :=
  TC7AR.Cell.cellOK_of K8 rfl wd ts6 tsY pcs parSt lamSt cenSt radN body outB parC parH rfl rfl rfl cen1 posH TC7AK.TC7AQ1.rows_link tube facts

/-- **`TubeFacts` of the cell** (kitTC7A tube; mass set: base masses whose chart I parameters (sg, r, eta) lie in the box) -/
theorem tubeFacts : GBC127A1.TP.TubeFacts (FSBPK1.G.tubeC TC7AK.kitTC7A cellK)
    (K35SW.G.MsetG TC7AK.kitTC7A cellK.D cellK.P cellK.ea cellK.eb) :=
  FSBPK1.G.tubeFacts_ofC TC7AK.kitTC7A cellK cellOK

end PK2.TC7AQE103C0025
#print axioms PK2.TC7AQE103C0025.tubeFacts

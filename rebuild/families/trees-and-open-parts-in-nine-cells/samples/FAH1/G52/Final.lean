import FAH1.G52.Hcl
import FAH1.G52.B0j0
import FAH1.G52.B0j1
import FAH1.G52.B0j2
import FAH1.G52.B0j3
import FAH1.G52.B0j4
import FAH1.G52.B0j5
import FAH1.G52.B1j0
import FAH1.G52.B1j1
import FAH1.G52.B1j2
import FAH1.G52.B1j3
import FAH1.G52.B1j4
import FAH1.G52.B1j5
import FAH1.G52.B2j0
import FAH1.G52.B2j1
import FAH1.G52.B2j2
import FAH1.G52.B2j3
import FAH1.G52.B2j4
import FAH1.G52.B2j5
import FAH1.G52.B3j0
import FAH1.G52.B3j1
import FAH1.G52.B3j2
import FAH1.G52.B3j3
import FAH1.G52.B3j4
import FAH1.G52.B3j5
import FAH1.G52.B4j0
import FAH1.G52.B4j1
import FAH1.G52.B4j2
import FAH1.G52.B4j3
import FAH1.G52.B4j4
import FAH1.G52.B4j5
import FAH1.G52.B5j0
import FAH1.G52.B5j1
import FAH1.G52.B5j2
import FAH1.G52.B5j3
import FAH1.G52.B5j4
import FAH1.G52.B5j5

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-! # FAH1.G52.Final (slotAlg1 g5x_inst_v1): FA-H row 5, cell (5,2): every KiteSol with `HoleHypR5` and `xi` in the strip of cell (5,2) has real `W2`, `W3` (cone_cell_row5TM2 over the instance d52; 36 data bases, 0 OUT bases). -/

namespace FAH1.G52.Final

open HpureVirialExterior HA1.FaceAHAssemblyV1 HA1.GK HA1.GK.ACR HA1.FahP

theorem hok : ∀ i < 2 * kkOf (45 + 2), ∀ j < 2 * kkOf (45 + 2), d52.BaseOKTM (45 + 2) i j := by
  have e : 2 * kkOf (45 + 2) = 6 := by decide
  rw [e]
  intro i hi j hj
  interval_cases i <;> interval_cases j
  · exact FAH1.G52.B0j0.base_ok
  · exact FAH1.G52.B0j1.base_ok
  · exact FAH1.G52.B0j2.base_ok
  · exact FAH1.G52.B0j3.base_ok
  · exact FAH1.G52.B0j4.base_ok
  · exact FAH1.G52.B0j5.base_ok
  · exact FAH1.G52.B1j0.base_ok
  · exact FAH1.G52.B1j1.base_ok
  · exact FAH1.G52.B1j2.base_ok
  · exact FAH1.G52.B1j3.base_ok
  · exact FAH1.G52.B1j4.base_ok
  · exact FAH1.G52.B1j5.base_ok
  · exact FAH1.G52.B2j0.base_ok
  · exact FAH1.G52.B2j1.base_ok
  · exact FAH1.G52.B2j2.base_ok
  · exact FAH1.G52.B2j3.base_ok
  · exact FAH1.G52.B2j4.base_ok
  · exact FAH1.G52.B2j5.base_ok
  · exact FAH1.G52.B3j0.base_ok
  · exact FAH1.G52.B3j1.base_ok
  · exact FAH1.G52.B3j2.base_ok
  · exact FAH1.G52.B3j3.base_ok
  · exact FAH1.G52.B3j4.base_ok
  · exact FAH1.G52.B3j5.base_ok
  · exact FAH1.G52.B4j0.base_ok
  · exact FAH1.G52.B4j1.base_ok
  · exact FAH1.G52.B4j2.base_ok
  · exact FAH1.G52.B4j3.base_ok
  · exact FAH1.G52.B4j4.base_ok
  · exact FAH1.G52.B4j5.base_ok
  · exact FAH1.G52.B5j0.base_ok
  · exact FAH1.G52.B5j1.base_ok
  · exact FAH1.G52.B5j2.base_ok
  · exact FAH1.G52.B5j3.base_ok
  · exact FAH1.G52.B5j4.base_ok
  · exact FAH1.G52.B5j5.base_ok

/-- **FA-H row 4, top cell (5,2)** -/
theorem cone_cell52 (s : KiteSol) (hs : HoleHypR5 s) (hl : (2 : ℝ) ≤ ((cenv s 1).re - 23 / 16) * 16)
    (hr : ((cenv s 1).re - 23 / 16) * 16 ≤ (2 : ℝ) + 1) : s.W2.im = 0 ∧ s.W3.im = 0 :=
  cone_cell_row5TM2 d52 2 (by norm_num) hok
    (by have e : 2 * kkOf (45 + 2) = 6 := by decide
        rw [e]; exact FAH1.G52.Holes.hz)
    (by have e : 2 * kkOf (45 + 2) = 6 := by decide
        rw [e]; exact FAH1.G52.Hcl.hcl)
    s hs (by exact_mod_cast hl) (by exact_mod_cast hr)

end FAH1.G52.Final

#print axioms FAH1.G52.Final.cone_cell52

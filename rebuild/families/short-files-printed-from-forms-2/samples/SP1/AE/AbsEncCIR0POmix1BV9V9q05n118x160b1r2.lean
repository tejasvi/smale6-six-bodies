import SP1.AE.AbsEncR0POmix1BV9V9q05n118x160b1r2
import K3TG.QIntervalV1

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # SP1.AE.AbsEncCIR0POmix1BV9V9q05n118x160b1r2 (stripPair1, py/sp1_gen_cell_v1.py = tmK2ord1 gen_absenc_ci_v1 with kit `K8`): the kit-zero rect of `PK2.R0POmix1BV9V9q05n118x160b1r2` as
K3TG CI boxes `R l`; **`rectCI`**: every kit zero `y` of the cell satisfies `(R l).mem (y l)` for all `l < 11`. Standard axioms only. -/

namespace SP1.AE.AbsEncCIR0POmix1BV9V9q05n118x160b1r2

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2.ChartR0PCM2V1 PK2.R0POmix1BV9V9q05n118x160b1r2 SP1.AE.AbsEncR0POmix1BV9V9q05n118x160b1r2 K3TG.QIv

theorem hS : K8.S = 64 := rfl

/-- the rational CI box of unknown `l` -/
noncomputable def R (l : ℕ) : CI :=
  ⟨⟨((cRe.getD l 0 - (bRe.getD l 0 : ℤ) : ℤ) : ℚ) / 2 ^ 64, ((cRe.getD l 0 + (bRe.getD l 0 : ℤ) : ℤ) : ℚ) / 2 ^ 64⟩,
   ⟨((cIm.getD l 0 - (bIm.getD l 0 : ℤ) : ℤ) : ℚ) / 2 ^ 64, ((cIm.getD l 0 + (bIm.getD l 0 : ℤ) : ℤ) : ℚ) / 2 ^ 64⟩⟩

theorem box_of_abs {w : ℝ} {c : ℤ} {b : ℕ} (h : |w - (c : ℝ) / 2 ^ 64| ≤ (b : ℝ) / 2 ^ 64) :
    ((((c - (b : ℤ) : ℤ) : ℚ) / 2 ^ 64 : ℚ) : ℝ) ≤ w ∧ w ≤ ((((c + (b : ℤ) : ℤ) : ℚ) / 2 ^ 64 : ℚ) : ℝ) := by
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : ((((c - (b : ℤ) : ℤ) : ℚ) / 2 ^ 64 : ℚ) : ℝ) = (c : ℝ) / 2 ^ 64 - (b : ℝ) / 2 ^ 64 := by push_cast; ring
  have e2 : ((((c + (b : ℤ) : ℤ) : ℚ) / 2 ^ 64 : ℚ) : ℝ) = (c : ℝ) / 2 ^ 64 + (b : ℝ) / 2 ^ 64 := by push_cast; ring
  rw [e1, e2]
  constructor <;> linarith

/-- **every kit zero lies in the CI boxes `R l`** -/
theorem rectCI (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K8 wd ts6 tsY pcs parSt lamSt q)) (radR K8 radN) (cenV K8 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K8 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ l < 11, (R l).mem (y l) := by
  intro l hl
  obtain ⟨h1, h2⟩ := rect q y hy hz l hl
  rw [hS] at h1 h2
  exact ⟨box_of_abs h1, box_of_abs h2⟩

end SP1.AE.AbsEncCIR0POmix1BV9V9q05n118x160b1r2

#print axioms SP1.AE.AbsEncCIR0POmix1BV9V9q05n118x160b1r2.rectCI

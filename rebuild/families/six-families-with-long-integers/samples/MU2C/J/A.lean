import MU2C.X.A
import MU2C.J.Ag0
import MU2C.J.Ag1
import MU2C.J.Ag2
import MU2C.J.Ag3

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # MU2C.J.A (mu2w1, printed by res2l/py/join_emit_v1.py; INPUT 3, hD, core of class 2, range A): THE WHOLE CORE

* `D`: the merge box over this range;  **`cov`**: for every cell inside `D`: tiles of the small root (`|a2|^2 < 1/4`) and the 87 parts cover every solution (`WDL1.CellCovU 2`);
* **`kill`**: every block of every tile set of the parts lies in the one named set `setU` or in its partner set.  Standard axioms only. -/

namespace MU2C.J.A

open MU2C C143L1 WDL1 WT1L GPH1 HDP1 A2FB1.PF

def D : DBox := ⟨81 / 4096, 1 / 20, 4769 / 10000, 2519 / 5000, 257 / 200, 2669 / 2048⟩
theorem D_ok : dwB D 23906980319527578894336 60446290980731458735309 576536723374216653417375 609056827921850178216972 1553469678204798489497436 1575499517847385384419328 = true := by decide +kernel

abbrev Rg : Reg3 := Win 23906980319527578894336 60446290980731458735309 576536723374216653417375 609056827921850178216972 1553469678204798489497436 1575499517847385384419328

section
variable (Wc : ℝ → ℝ → Prop) (Cell : Reg3) (hc : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → InDBox D ρ2 ρ3 τ)
include hc

theorem hw : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → Rg ρ2 ρ3 τ := fun ρ2 ρ3 τ h => win_of_box D_ok (hc ρ2 ρ3 τ h)
theorem hb : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → Base ρ2 ρ3 τ ∧ Rg ρ2 ρ3 τ := fun ρ2 ρ3 τ h => ⟨base_of X.A.win_ok (hw Cell hc ρ2 ρ3 τ h), hw Cell hc ρ2 ρ3 τ h⟩

noncomputable def Lp : List TileU := J.Ag0.Lp Wc Cell (hb Cell hc) ++ J.Ag1.Lp Wc Cell (hb Cell hc) ++ J.Ag2.Lp Wc Cell (hb Cell hc) ++ J.Ag3.Lp Wc Cell (hb Cell hc)
omit hc in
theorem bl_eq : X.A.bl = J.Ag0.bl ++ J.Ag1.bl ++ J.Ag2.bl ++ J.Ag3.bl := rfl

theorem reg_ok : List.Forall₂ (fun (b : LBox) (T : TileU) => T.reg = regT3P Wc 2 (partFam b) 2 Cell) X.A.bl (Lp Wc Cell hc) := by
  rw [bl_eq]
  exact List.rel_append (List.rel_append (List.rel_append (J.Ag0.reg_ok Wc Cell (hb Cell hc)) (J.Ag1.reg_ok Wc Cell (hb Cell hc))) (J.Ag2.reg_ok Wc Cell (hb Cell hc))) (J.Ag3.reg_ok Wc Cell (hb Cell hc))

/-- **the cover** -/
theorem cov (Ls : List TileU) (hs : BranchCovU 2 Wc SmB 1 Ls Cell) : CellCovU 2 Wc (Ls ++ Lp Wc Cell hc) Cell :=
  core_cov2 X.A.win_ok X.A.T0_ok X.A.roots Wc Cell (hw Cell hc) Ls hs (Lp Wc Cell hc) (hp_of X.A.b0 X.A.bl _ (reg_ok Wc Cell hc))
end

/-- all block sets of the core over this range -/
noncomputable def Us : List (Set RG.BK) := J.Ag0.Us ++ J.Ag1.Us ++ J.Ag2.Us ++ J.Ag3.Us
noncomputable def setU : Set RG.BK := unionL Us

/-- **one named set** -/
theorem kill (Wc : ℝ → ℝ → Prop) (Cell : Reg3) (hc : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → InDBox D ρ2 ρ3 τ) : ∀ s ∈ tileSetsU (Lp Wc Cell hc), s ⊆ setU ∨ s ⊆ K03HG.Cover.negSet setU :=
  kill_union (by
    exact List.rel_append (List.rel_append (List.rel_append (J.Ag0.set_ok Wc Cell (hb Cell hc)) (J.Ag1.set_ok Wc Cell (hb Cell hc))) (J.Ag2.set_ok Wc Cell (hb Cell hc))) (J.Ag3.set_ok Wc Cell (hb Cell hc)))

end MU2C.J.A

#print axioms MU2C.J.A.cov
#print axioms MU2C.J.A.kill

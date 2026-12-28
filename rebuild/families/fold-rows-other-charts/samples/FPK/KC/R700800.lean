import FPK.CloseR1
import FPK.R.R700800

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! # FPK.KC.R700800 (e1Free1 fkclose_v2.py; INPUT 3, hD): **the open list of fold row 700800 closed**: 0 single and 0 pair certificates by program boxes, 0 by one evaluation (EKSE), 0 by form A, 0 left as named hypotheses. `all`: every root set of the row (and of the sign partners) lies in the closed set of the class. -/

namespace FPK.KC.R700800

open MixTM5 MixTMKits5

theorem h4 : 4 ≤ K6.L.D := by decide

theorem cl_R700800_0 (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : ∀ x ∈ FPK.P.R700800_0.op, RTHD1.InKW .three x :=
  (FPK.CloseL.app (FPK.CloseL.nil : ∀ x ∈ FPK.P.R700800_0.oSL, RTHD1.InKW .three x) (FPK.CloseL.nil : ∀ x ∈ FPK.P.R700800_0.oSP, RTHD1.InKW .three x))

theorem cl_R700800_1 (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : ∀ x ∈ FPK.P.R700800_1.op, RTHD1.InKW .three x :=
  (FPK.CloseL.app (FPK.CloseL.nil : ∀ x ∈ FPK.P.R700800_1.oSL, RTHD1.InKW .three x) (FPK.CloseL.nil : ∀ x ∈ FPK.P.R700800_1.oSP, RTHD1.InKW .three x))

theorem cl_R700800_2 (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : ∀ x ∈ FPK.P.R700800_2.op, RTHD1.InKW .three x :=
  (FPK.CloseL.app (FPK.CloseL.nil : ∀ x ∈ FPK.P.R700800_2.oSL, RTHD1.InKW .three x) (FPK.CloseL.nil : ∀ x ∈ FPK.P.R700800_2.oSP, RTHD1.InKW .three x))

theorem cr_R700800 (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : ∀ x ∈ FPK.R.R700800.op, RTHD1.InKW .three x :=
  (FPK.CloseL.app (cl_R700800_0 hEq) (FPK.CloseL.app (cl_R700800_1 hEq) (FPK.CloseL.app (cl_R700800_2 hEq) FPK.CloseL.nil)))

/-- **every set of the open list is closed** -/
theorem closed (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : ∀ x ∈ FPK.R.R700800.op, RTHD1.InKW .three x := cr_R700800 hEq

/-- **all root sets of the row lie in the closed set of the class** -/
theorem all (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (Wc : ℝ → ℝ → Prop) {Cell : ℝ → ℝ → ℝ → Prop} (hC : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → A2FB1.PF.InDBox E1FR.F2.RB.R700800.D ρ2 ρ3 τ) (hBr : WT1L.BranchRoots3P Wc 2 E1FR.F2.RB.R700800.BrT Cell) :
    ∀ s ∈ (WDL1.tileSetsU (E1FR.F2.Row.R700800.tiles Wc hC hBr)), s ⊆ HDFIN.KW .three :=
  FPK.split_KW (FPK.R.R700800.kill Wc hC hBr) (closed hEq)

end FPK.KC.R700800

#print axioms FPK.KC.R700800.closed
#print axioms FPK.KC.R700800.all

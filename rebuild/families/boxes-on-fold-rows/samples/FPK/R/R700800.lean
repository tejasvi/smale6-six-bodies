import E1FR.F2.Row.R700800
import FPK.P.R700800_0
import FPK.P.R700800_1
import FPK.P.R700800_2

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! # FPK.R.R700800 (e1Free1 kdpart_v1.py; INPUT 3, hD): **the kills of ALL root sets of fold row 700800** (3 parts): every block of every root set of its tiles, and of the sets of the sign partners, is dead, lies in the size set F2HD.SizeSet (2528 / 10000), or in the set of a certificate without a kill (list `op`). Standard axioms only. -/

namespace FPK.R.R700800

open HDP1.KL2 FPK

/-- the sets of the certificates without a kill -/
noncomputable def op : List (Set RG.BK) := (FPK.P.R700800_0.op ++ (FPK.P.R700800_1.op ++ (FPK.P.R700800_2.op ++ [])))

/-- **the kill of the row**, in the form of the join of hD -/
theorem kill (Wc : ℝ → ℝ → Prop) {Cell : ℝ → ℝ → ℝ → Prop} (hC : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → A2FB1.PF.InDBox E1FR.F2.RB.R700800.D ρ2 ρ3 τ) (hBr : WT1L.BranchRoots3P Wc 2 E1FR.F2.RB.R700800.BrT Cell) :
    WDL1.KillSplitP (WDL1.tileSetsU (E1FR.F2.Row.R700800.tiles Wc hC hBr)) (RO op) :=
  (kt_cons (FPK.P.R700800_0.tileK Wc hC hBr) (kt_cons (FPK.P.R700800_1.tileK Wc hC hBr) (kt_cons (FPK.P.R700800_2.tileK Wc hC hBr) kt_nil)))

end FPK.R.R700800

#print axioms FPK.R.R700800.kill

-- C143ESC.F1 copy: same text as C143ESC.BridgeIV1 with imports moved to the F1 chain (TM drop-in, mulLayers := 1).
import C143ESC.RowsIV1
import C143ESC.F1.PieceV1
import C143ONRA.Esc3aChartIAlgV1

/-!
# C143ESC.BridgeIV1 (c143esctube1, 2026-12-10): the chart-I rows are c143onrA's `H0 .. H5`

`rowsI` (C143ESC.RowsIV1, emitted from py/esc_lib_v1.py) evaluated at `extP (cpar2 6 s t) X` equals
`C143ONRA.Esc3a.H_l (s:ℂ) (X 5) t (X 0) ...` (unknowns `X = (a, c, b12, b13, b23, m3)`). Standard axioms only.
-/

set_option autoImplicit false

namespace C143ESC.BridgeI

open RouteC C116rPC.QpDerivV1 R420O.KrawBox R420O.KrawBox4 C143ESC.Piece C143ESC.Rows C143ONRA.Esc3a

theorem ext6 (s : ℝ) (t : ℂ) (X : Fin 6 → ℂ) :
    extP (cpar2 6 s t) X 0 = X 0 ∧ extP (cpar2 6 s t) X 1 = X 1 ∧ extP (cpar2 6 s t) X 2 = X 2 ∧
    extP (cpar2 6 s t) X 3 = X 3 ∧ extP (cpar2 6 s t) X 4 = X 4 ∧ extP (cpar2 6 s t) X 5 = X 5 ∧
    extP (cpar2 6 s t) X 6 = ((s : ℝ) : ℂ) ∧ extP (cpar2 6 s t) X 7 = t := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [extP_ge' _ _ 6 (lt_irrefl 6), cpar2_n]
  · rw [extP_ge' _ _ 7 (by omega), cpar2_n1]

theorem row_eval (s : ℝ) (t : ℂ) (X : Fin 6 → ℂ) :
    qpeval (rowP rowsI 0) (extP (cpar2 6 s t) X) = H0 ((s : ℝ) : ℂ) (X 5) t (X 0) (X 1) (X 4) ∧
    qpeval (rowP rowsI 1) (extP (cpar2 6 s t) X) = H1 ((s : ℝ) : ℂ) t (X 0) (X 2) ∧
    qpeval (rowP rowsI 2) (extP (cpar2 6 s t) X) = H2 (X 5) t (X 1) (X 3) ∧
    qpeval (rowP rowsI 3) (extP (cpar2 6 s t) X) = H3 t (X 0) (X 1) ∧
    qpeval (rowP rowsI 4) (extP (cpar2 6 s t) X) = H4 ((s : ℝ) : ℂ) (X 5) t (X 0) (X 1) (X 2) (X 3) (X 4) ∧
    qpeval (rowP rowsI 5) (extP (cpar2 6 s t) X) = H5 ((s : ℝ) : ℂ) (X 5) t (X 0) (X 1) (X 2) (X 3) (X 4) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := ext6 s t X
  set w := extP (cpar2 6 s t) X with hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [rowP, rowsI, List.getD_cons_zero, List.getD_cons_succ, qpeval, qmono]
    simp only [Nat.zero_add, Nat.reduceAdd] at *
    simp only [e0, e1, e2, e3, e4, e5, e6, e7]
    simp only [H0, H1, H2, H3, H4, H5]
    push_cast
    ring

end C143ESC.BridgeI

#print axioms C143ESC.BridgeI.row_eval

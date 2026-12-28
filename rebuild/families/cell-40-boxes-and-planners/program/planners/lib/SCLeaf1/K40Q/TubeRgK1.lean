import SCLeaf1.K40Q.TubeRgV1
import K40W.PartV3

set_option autoImplicit false

/-! `SCLeaf1.K40Q.TubeRgK1` (scLeaf1, 2026-12-23): the program of a tube of a checked cell in the form `K40W.RgOk` of k40Leaf1's `K40W.PartV3` -/

namespace SCLeaf1.K40Q.BoxD

/-- **`RgOk` for the tube `j` of the cell `D` on any box `B`** (feed `K40W.runD D.b2 D.b3 (D.wtj j B n) km B l`, `K40W.runD_ok`) -/
theorem wtj_rgok (D : BoxD) (hX : 0 ≤ D.X0) (hHX : 0 ≤ D.HX) (hY : 0 ≤ D.Y0) (hHY : 0 ≤ D.HY) (hS : 0 ≤ D.S0) (hHS : 0 ≤ D.HS)
    (j : Fin 4) (B : K40W.Flt.MBox) (n : ℕ) {A : Type} : K40W.RgOk D.b2 D.b3 (D.tube j) B (D.wtj j B n (A := A)) :=
  D.wtj_ok hX hHX hY hHY hS hHS j B n

end SCLeaf1.K40Q.BoxD

#print axioms SCLeaf1.K40Q.BoxD.wtj_rgok

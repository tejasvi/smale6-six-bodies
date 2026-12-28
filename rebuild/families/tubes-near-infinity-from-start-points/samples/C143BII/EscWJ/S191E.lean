import C143BII.EscWU.S191E
import C143ESC.Prod.S191TB.TBF

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-!
# C143BII.EscWJ.S191E (c143bandII1, 2026-12-17): JOINT W summand of column 191 (type-A extended W summand ∪ type-B family)
`escWJ` is the union (c143tm2h S41 `tm2h_escSetFacts_union`) of
* `C143BII.EscWU.S191E.escUW1` (band, row 181648: my merged chart-II family `C143BII.EscW.S191E.nsIIM` = old nsIIM ++ type-A
  extension pieces, chart II only), and
* `C143ESC.Prod.S191TB.escSet` (c143esctube1, line 134873: c143onrCh3's slice-rep Option-D type-B chart-I family of record,
  kind-4 fold pieces through c143onrA's FoldOptDXA glue),
both on the column frame `C143BII.EscW.S191E.axR / bxR / ayQ / byQ`. The TB frame constants `C143ESC.Prod.S191TB.S0 / HS / ayQ / byQ`
carry the same literals, so `escTB` restates the TB facts on the band constants definitionally.
Consumer: c143onr's band union / c143i5h1's link generator (tm2h_EscSetFacts on the column frame). Standard axioms only.
-/

namespace C143BII.EscWJ.S191E

open C143ONRA.EscTube (chartI chartII)

/-- the type-B family facts on the band column constants (same literals as the TB frame: definitional) -/
theorem escTB : Smale6AllMasses.C143NonReal.TM2Sound.tm2h_EscSetFacts C143BII.EscW.S191E.axR C143BII.EscW.S191E.bxR
    (C143BII.EscW.S191E.ayQ : ℝ) (C143BII.EscW.S191E.byQ : ℝ)
    (C143ONRA.EscTubeG.escTube chartI C143BII.EscW.S191E.axR C143BII.EscW.S191E.bxR (C143BII.EscW.S191E.ayQ : ℝ)
      (C143BII.EscW.S191E.byQ : ℝ) (C143ESC.SlabAsm6.slabPsI6 C143ESC.Prod.S191TB.ns)) :=
  C143ESC.Prod.S191TB.escSet

/-- **set facts of the JOINT W summand of column 191**: extended chart-II W summand ∪ type-B chart-I family -/
theorem escWJ : Smale6AllMasses.C143NonReal.TM2Sound.tm2h_EscSetFacts C143BII.EscW.S191E.axR C143BII.EscW.S191E.bxR
    (C143BII.EscW.S191E.ayQ : ℝ) (C143BII.EscW.S191E.byQ : ℝ)
    ((C143ONRA.EscTubeG.escTube chartII C143BII.EscW.S191E.axR C143BII.EscW.S191E.bxR (C143BII.EscW.S191E.ayQ : ℝ)
      (C143BII.EscW.S191E.byQ : ℝ) (C143HRLO1.ChII.slabPsII18 C143BII.EscW.S191E.nsIIM)) ∪
     (C143ONRA.EscTubeG.escTube chartI C143BII.EscW.S191E.axR C143BII.EscW.S191E.bxR (C143BII.EscW.S191E.ayQ : ℝ)
      (C143BII.EscW.S191E.byQ : ℝ) (C143ESC.SlabAsm6.slabPsI6 C143ESC.Prod.S191TB.ns))) :=
  Smale6AllMasses.C143NonReal.TM2Sound.tm2h_escSetFacts_union C143BII.EscWU.S191E.escUW1 escTB

end C143BII.EscWJ.S191E

#print axioms C143BII.EscWJ.S191E.escWJ

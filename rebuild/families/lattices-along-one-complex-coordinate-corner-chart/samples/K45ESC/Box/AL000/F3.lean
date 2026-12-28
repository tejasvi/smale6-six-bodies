import K45ESC.Box.AL000.A3
import K45ESC.Box.AL000.K
import E39ESC.KillE39V1

/-! # K45ESC.Box.AL000.F3 (c146efg1, e39/e39_emit_boxF_v4.py): chart-39 eps- A-fold escape box AL000 of the K45 zone, dldLean1h2h1's (s, t) chain (s slab, t range).
`fourW`: the escape set's four tube facts over the mass image of the chart box, with ZERO hypotheses; `closedB`: that mass box
is closed. Box Ints m2c 1020065315599417344 h2 1125899906842624 (s slab) m3c 426062073781288960 h3 21903037740089344 (t range) (2^-60), 176 pieces, lattice h = 18014398509481984 / 2^60, NS 7. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

namespace K45ESC.Box.AL000.F3

open K45ESC.Box.AL000
open Smale6AllMasses.C143NonReal.FastArithSound (scaleR)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)
open E39ESC.EscH E39ESC.Inst39

theorem hax : (0 : ℤ) < m2c - h2 := by decide

theorem hay : (0 : ℤ) < m3c - h3 := by decide

/-- **the escape set of box AL000**: four tube facts over the mass box, no hypotheses -/
theorem fourW : Four (massBox chart39 mass39 (((m2c - h2 : Int) : Real) / scaleR) (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR))
    (massTube chart39 mass39 (((m2c - h2 : Int) : Real) / scaleR) (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs ns H)) :=
  E39ESC.Kill39.box_four39_kill m2c h2 m3c h3 ns wit H 7 kcs hax hay hbox hlatN hkc

/-- the mass box is closed -/
theorem closedB : IsClosed (massBox chart39 mass39 (((m2c - h2 : Int) : Real) / scaleR) (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR)) :=
  E39ESC.Kill39.massBox39_closed m2c h2 m3c h3 hax hay

end K45ESC.Box.AL000.F3

#print axioms K45ESC.Box.AL000.F3.fourW
#print axioms K45ESC.Box.AL000.F3.closedB

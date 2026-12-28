import K45ESC.Box.AT000.A3
import K45ESC.Box.AT000.K
import E39R.Wrap39TV1

/-! # K45ESC.Box.AT000.F3 (c146efg1, e39/e39_emit_boxF_v4.py): chart-39 eps- A-fold escape box AT000 of the K45 zone, dldLean1h2h1's slab-t corner chain 39T, BOTTOM box (t slab from 0, s range).
`fourW`: the escape set's four tube facts over the mass image of the chart box, with ZERO hypotheses; `closedB`: that mass box
is closed; `bottomM`: c143onrDL1's bottom member. Box Ints m2c 108086391056891904 h2 108086391056891904 (t slab) m3c 1011553354528063488 h3 2251800350556160 (s range) (2^-60), 115 pieces, lattice h = 18014398509481984 / 2^60, NS 7. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

namespace K45ESC.Box.AT000.F3

open K45ESC.Box.AT000
open Smale6AllMasses.C143NonReal.FastArithSound (scaleR)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)
open E39ESC.EscH E39ESC.Inst39T

theorem h0 : m2c - h2 = 0 := by decide

theorem hh2 : (0 : ℤ) ≤ h2 := by decide

theorem hay : (0 : ℤ) < m3c - h3 := by decide

theorem hh3 : (0 : ℤ) ≤ h3 := by decide

theorem hH : (0 : ℤ) < H := by decide

/-- **the escape set of the bottom box AT000** (t slab [0, (m2c + h2) / 2^60], the point (0, 0) added): four tube facts, no hypotheses -/
theorem fourW : Four (massBox chart39T mass39T 0 (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) ∪ {((0 : ℝ), (0 : ℝ))}) (massTube chart39T mass39T 0 (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs ns H)) :=
  E39ESC.Kill39T.box_four39T0_kill m2c h2 m3c h3 ns wit H 7 kcs h0 hay hH hbox hlatN hkc hxi

/-- the bottom mass box with (0, 0) is closed -/
theorem closedB : IsClosed (massBox chart39T mass39T 0 (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) ∪ {((0 : ℝ), (0 : ℝ))}) :=
  E39R.Wrap39T.massBox39T0_closedI m2c h2 m3c h3 h0 hh2 hay hh3

/-- c143onrDL1's bottom member: the box cut at `ay' <= m3` is closed and carries the four tube facts -/
theorem bottomM (ay' : ℝ) (hay'0 : 0 < ay') :
    IsClosed (massBox chart39T mass39T 0 (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) ∩ {p : ℝ × ℝ | ay' ≤ p.2}) ∧
      Four (massBox chart39T mass39T 0 (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) ∩ {p : ℝ × ℝ | ay' ≤ p.2})
        {q | massTube chart39T mass39T 0 (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs ns H) q ∧ q.1 ∈ massBox chart39T mass39T 0 (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) ∩ {p : ℝ × ℝ | ay' ≤ p.2}} :=
  E39ESC.Kill39T.bottom_member m2c h2 m3c h3 ns wit H 7 kcs h0 hay hh3 hh2 hH hbox hlatN hkc hxi ay' hay'0

end K45ESC.Box.AT000.F3

#print axioms K45ESC.Box.AT000.F3.fourW
#print axioms K45ESC.Box.AT000.F3.closedB
#print axioms K45ESC.Box.AT000.F3.bottomM

import C143NRLEM.EscAbsV1
import C143NRCOV.Tube.G192042C226.PD
import C143NRCOV.Tube.G192042C226.W

/-! # C143NRCOV.Tube.G192042C226.SA (c143nrLem1, py/sa_e2_emit_v1.py = c143nrBand1 sa_e3_emit_v1 for chart 2): SGENERIC IN absorber of the whole-box CHART-2 escape
tube of C143NRCOV.Tube.G192042C226 at the band seed (945395633777625088, 251336888004283328) / 2^60: `T` is literally the set of `C143NRCOV.Tube.G192042C226.W.fourW`; `abSeed` = gbipbnd7h's
`C143NRLEM.EscAbs.absE2D 3` on the literal pieces `C143NRCOV.Tube.G192042C226.PD.ds`; `habsSeed` = `C143NRLEM.EscAbs.habsSeedE2`; `seed_ok<k>`: the PX
leaf z-boxes at the seed are absorbed (decide +kernel). Standard axioms only. -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace C143NRCOV.Tube.G192042C226.SA

open Smale6AllMasses.C143NonReal.FastCheckV2 Smale6AllMasses.C143NonReal.FastArithSound
open Smale6AllMasses.C143NonReal.T0PersistBridge (P_F6 S_F6)
open L8B.Persist (IsZero2 satV2)
open Smale6AllMasses.C143NonReal.TM2Sound (boxSet)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)

noncomputable def a2c : Int := 945395633777625088
noncomputable def a3c : Int := 251336888004283328

/-- the set of `C143NRCOV.Tube.G192042C226.W.fourW` (the whole-box chart-2 escape tube) -/
abbrev T : Set ((Real × Real) × (Fin 6 -> Complex)) :=
  E1ESC.TubeG.escTube E1ESC.Charts.chartE2 (((C143NRCOV.Tube.G192042C226.m2c - C143NRCOV.Tube.G192042C226.h2 : Int) : Real) / scaleR) (((C143NRCOV.Tube.G192042C226.m2c + C143NRCOV.Tube.G192042C226.h2 : Int) : Real) / scaleR) (((C143NRCOV.Tube.G192042C226.m3c - C143NRCOV.Tube.G192042C226.h3 : Int) : Real) / scaleR) (((C143NRCOV.Tube.G192042C226.m3c + C143NRCOV.Tube.G192042C226.h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs C143NRCOV.Tube.G192042C226.ns C143NRCOV.Tube.G192042C226.H)

theorem four : Four (boxSet C143NRCOV.Tube.G192042C226.m2c C143NRCOV.Tube.G192042C226.h2 C143NRCOV.Tube.G192042C226.m3c C143NRCOV.Tube.G192042C226.h3) T := C143NRCOV.Tube.G192042C226.W.fourW

/-- the absorb predicate at the seed -/
noncomputable def abSeed : Vec6CIv -> Bool := C143NRLEM.EscAbs.absE2D 3 C143NRCOV.Tube.G192042C226.PD.ds C143NRCOV.Tube.G192042C226.H 945395633777625088 251336888004283328

/-- **IN soundness at the seed** (SGENERIC habsK shape, conclusion `T`) -/
theorem habsSeed : forall w : Vec6CIv, abSeed w = true -> forall u : Fin 6 -> Complex, vec6Mem w u ->
    IsZero2 P_F6 (Complex.ofReal (((945395633777625088 : Int) : Real) / scaleR)) (Complex.ofReal (((251336888004283328 : Int) : Real) / scaleR)) u ->
    (satV2 S_F6 (Complex.ofReal (((945395633777625088 : Int) : Real) / scaleR)) (Complex.ofReal (((251336888004283328 : Int) : Real) / scaleR)) u = 0 -> False) -> T (((((945395633777625088 : Int) : Real) / scaleR), (((251336888004283328 : Int) : Real) / scaleR)), u) :=
  C143NRLEM.EscAbs.habsSeedE2 3 C143NRCOV.Tube.G192042C226.ns C143NRCOV.Tube.G192042C226.PD.ds C143NRCOV.Tube.G192042C226.PD.keys C143NRCOV.Tube.G192042C226.H C143NRCOV.Tube.G192042C226.m2c C143NRCOV.Tube.G192042C226.h2 C143NRCOV.Tube.G192042C226.m3c C143NRCOV.Tube.G192042C226.h3 945395633777625088 251336888004283328
    (by decide) (by decide) (by decide) (by decide)

/-- PX tree 226 leaf z-box at the seed -/
noncomputable def Z0 : Vec6CIv := ⟨⟨⟨2191070543748528370, 2191070544186742480⟩, ⟨-219107055, 219107055⟩⟩, ⟨⟨10228717055503036711, 10228717057548780123⟩, ⟨-1022871706, 1022871706⟩⟩, ⟨⟨-1417925140070583305, -1417925139786998277⟩, ⟨-141792514, 141792514⟩⟩, ⟨⟨-697542145931175798, -697542145791667368⟩, ⟨-69754215, 69754215⟩⟩, ⟨⟨1433097581783874825, 1433097582070494343⟩, ⟨-143309759, 143309759⟩⟩, ⟨⟨1378007647952068786, 1378007648227670316⟩, ⟨-137800765, 137800765⟩⟩⟩
theorem seed_ok0 : abSeed Z0 = true := by decide +kernel

end C143NRCOV.Tube.G192042C226.SA

#print axioms C143NRCOV.Tube.G192042C226.SA.habsSeed
#print axioms C143NRCOV.Tube.G192042C226.SA.four
#print axioms C143NRCOV.Tube.G192042C226.SA.seed_ok0

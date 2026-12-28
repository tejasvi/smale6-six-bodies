import E1K.SeedAbsV1
import E1K.Box.G143032T229.PD
import E1K.Box.G143032T229.W

/-! # E1K.Box.G143032T229.SA (esc1Eh2, py/tb_seedabs_v1.py): SGENERIC IN absorber of the whole-box chart-3 escape tube of G143032T229 at the band seed
(719423018874676608, 209831713838435648) / 2^60 for c143band1 (C143BAND1.KitV31.hLV_absorbS): `T` is literally the set of `E1K.Box.G143032T229.W.fourW`; `abSeed` = gbipbnd7h's
`ESC1E7H.SeamE3V2.absE3D 3` on the literal pieces `PD.ds`; `habsSeed` = `E1K.SeedAbs.habsSeedE3`; `seed_ok<k>`: the PX leaf z-boxes at the
seed are absorbed (decide +kernel). Standard axioms only. -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace E1K.Box.G143032T229.SA

open Smale6AllMasses.C143NonReal.FastCheckV2 Smale6AllMasses.C143NonReal.FastArithSound
open Smale6AllMasses.C143NonReal.T0PersistBridge (P_F6 S_F6)
open L8B.Persist (IsZero2 satV2)
open Smale6AllMasses.C143NonReal.TM2Sound (boxSet)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)

def a2c : Int := 719423018874676608
def a3c : Int := 209831713838435648

/-- the set of `E1K.Box.G143032T229.W.fourW` (the whole-box chart-3 escape tube) -/
abbrev T : Set ((Real × Real) × (Fin 6 -> Complex)) :=
  E1ESC.GlueE3.escTubeE3 (((E1K.Box.G143032T229.m2c - E1K.Box.G143032T229.h2 : Int) : Real) / scaleR) (((E1K.Box.G143032T229.m2c + E1K.Box.G143032T229.h2 : Int) : Real) / scaleR) (((E1K.Box.G143032T229.m3c - E1K.Box.G143032T229.h3 : Int) : Real) / scaleR) (((E1K.Box.G143032T229.m3c + E1K.Box.G143032T229.h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs E1K.Box.G143032T229.ns E1K.Box.G143032T229.H)

theorem four : Four (boxSet E1K.Box.G143032T229.m2c E1K.Box.G143032T229.h2 E1K.Box.G143032T229.m3c E1K.Box.G143032T229.h3) T := E1K.Box.G143032T229.W.fourW

/-- the absorb predicate at the seed -/
def abSeed : Vec6CIv -> Bool := ESC1E7H.SeamE3V2.absE3D 3 E1K.Box.G143032T229.PD.ds E1K.Box.G143032T229.H 719423018874676608 209831713838435648

/-- **IN soundness at the seed** (SGENERIC habsK shape, conclusion `T`) -/
theorem habsSeed : forall w : Vec6CIv, abSeed w = true -> forall u : Fin 6 -> Complex, vec6Mem w u ->
    IsZero2 P_F6 (Complex.ofReal (((719423018874676608 : Int) : Real) / scaleR)) (Complex.ofReal (((209831713838435648 : Int) : Real) / scaleR)) u ->
    (satV2 S_F6 (Complex.ofReal (((719423018874676608 : Int) : Real) / scaleR)) (Complex.ofReal (((209831713838435648 : Int) : Real) / scaleR)) u = 0 -> False) -> T (((((719423018874676608 : Int) : Real) / scaleR), (((209831713838435648 : Int) : Real) / scaleR)), u) :=
  E1K.SeedAbs.habsSeedE3 3 E1K.Box.G143032T229.ns E1K.Box.G143032T229.PD.ds E1K.Box.G143032T229.PD.keys E1K.Box.G143032T229.H E1K.Box.G143032T229.m2c E1K.Box.G143032T229.h2 E1K.Box.G143032T229.m3c E1K.Box.G143032T229.h3 719423018874676608 209831713838435648
    (by decide) (by decide) (by decide) (by decide)

end E1K.Box.G143032T229.SA

#print axioms E1K.Box.G143032T229.SA.habsSeed
#print axioms E1K.Box.G143032T229.SA.four

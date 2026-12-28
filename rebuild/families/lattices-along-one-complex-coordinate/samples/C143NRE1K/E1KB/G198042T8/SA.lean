import C143NRLEM.EscAbsV1
import C143NRE1K.E1KB.G198042T8.PD
import C143NRE1K.E1KB.G198042T8.W

/-! # C143NRE1K.E1KB.G198042T8.SA (c143nrLem1, py/sa_e2_emit_v1.py = c143nrBand1 sa_e3_emit_v1 for chart 2): SGENERIC IN absorber of the whole-box CHART-2 escape
tube of C143NRE1K.E1KB.G198042T8 at the band seed (975371592897403968, 253642731013497088) / 2^60: `T` is literally the set of `C143NRE1K.E1KB.G198042T8.W.fourW`; `abSeed` = gbipbnd7h's
`C143NRLEM.EscAbs.absE2D 3` on the literal pieces `C143NRE1K.E1KB.G198042T8.PD.ds`; `habsSeed` = `C143NRLEM.EscAbs.habsSeedE2`; `seed_ok<k>`: the PX
leaf z-boxes at the seed are absorbed (decide +kernel). Standard axioms only. -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace C143NRE1K.E1KB.G198042T8.SA

open Smale6AllMasses.C143NonReal.FastCheckV2 Smale6AllMasses.C143NonReal.FastArithSound
open Smale6AllMasses.C143NonReal.T0PersistBridge (P_F6 S_F6)
open L8B.Persist (IsZero2 satV2)
open Smale6AllMasses.C143NonReal.TM2Sound (boxSet)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)

noncomputable def a2c : Int := 975371592897403968
noncomputable def a3c : Int := 253642731013497088

/-- the set of `C143NRE1K.E1KB.G198042T8.W.fourW` (the whole-box chart-2 escape tube) -/
abbrev T : Set ((Real × Real) × (Fin 6 -> Complex)) :=
  E1ESC.TubeG.escTube E1ESC.Charts.chartE2 (((C143NRE1K.E1KB.G198042T8.m2c - C143NRE1K.E1KB.G198042T8.h2 : Int) : Real) / scaleR) (((C143NRE1K.E1KB.G198042T8.m2c + C143NRE1K.E1KB.G198042T8.h2 : Int) : Real) / scaleR) (((C143NRE1K.E1KB.G198042T8.m3c - C143NRE1K.E1KB.G198042T8.h3 : Int) : Real) / scaleR) (((C143NRE1K.E1KB.G198042T8.m3c + C143NRE1K.E1KB.G198042T8.h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs C143NRE1K.E1KB.G198042T8.ns C143NRE1K.E1KB.G198042T8.H)

theorem four : Four (boxSet C143NRE1K.E1KB.G198042T8.m2c C143NRE1K.E1KB.G198042T8.h2 C143NRE1K.E1KB.G198042T8.m3c C143NRE1K.E1KB.G198042T8.h3) T := C143NRE1K.E1KB.G198042T8.W.fourW

/-- the absorb predicate at the seed -/
noncomputable def abSeed : Vec6CIv -> Bool := C143NRLEM.EscAbs.absE2D 3 C143NRE1K.E1KB.G198042T8.PD.ds C143NRE1K.E1KB.G198042T8.H 975371592897403968 253642731013497088

/-- **IN soundness at the seed** (SGENERIC habsK shape, conclusion `T`) -/
theorem habsSeed : forall w : Vec6CIv, abSeed w = true -> forall u : Fin 6 -> Complex, vec6Mem w u ->
    IsZero2 P_F6 (Complex.ofReal (((975371592897403968 : Int) : Real) / scaleR)) (Complex.ofReal (((253642731013497088 : Int) : Real) / scaleR)) u ->
    (satV2 S_F6 (Complex.ofReal (((975371592897403968 : Int) : Real) / scaleR)) (Complex.ofReal (((253642731013497088 : Int) : Real) / scaleR)) u = 0 -> False) -> T (((((975371592897403968 : Int) : Real) / scaleR), (((253642731013497088 : Int) : Real) / scaleR)), u) :=
  C143NRLEM.EscAbs.habsSeedE2 3 C143NRE1K.E1KB.G198042T8.ns C143NRE1K.E1KB.G198042T8.PD.ds C143NRE1K.E1KB.G198042T8.PD.keys C143NRE1K.E1KB.G198042T8.H C143NRE1K.E1KB.G198042T8.m2c C143NRE1K.E1KB.G198042T8.h2 C143NRE1K.E1KB.G198042T8.m3c C143NRE1K.E1KB.G198042T8.h3 975371592897403968 253642731013497088
    (by decide) (by decide) (by decide) (by decide)

/-- PX tree 8 leaf z-box at the seed -/
noncomputable def Z0 : Vec6CIv := ⟨⟨⟨-658395286764810672, -658395286748876270⟩, ⟨138324731778245870, 138324731794180272⟩⟩, ⟨⟨-2676744619542233373, -2676744619485855397⟩, ⟨142154136581134654, 142154136637512630⟩⟩, ⟨⟨-1491005485535980257, -1491005485506024669⟩, ⟨-6773868398776065, -6773868368820477⟩⟩, ⟨⟨-420350686583275229, -420350686561926036⟩, ⟨60932052390999481, 60932052412348673⟩⟩, ⟨⟨2017718080301622335, 2017718080343590301⟩, ⟨80680189937295511, 80680189979263477⟩⟩, ⟨⟨-527669267871295103, -527669267845309489⟩, ⟨98722876430827019, 98722876456812633⟩⟩⟩
theorem seed_ok0 : abSeed Z0 = true := by decide +kernel

end C143NRE1K.E1KB.G198042T8.SA

#print axioms C143NRE1K.E1KB.G198042T8.SA.habsSeed
#print axioms C143NRE1K.E1KB.G198042T8.SA.four
#print axioms C143NRE1K.E1KB.G198042T8.SA.seed_ok0

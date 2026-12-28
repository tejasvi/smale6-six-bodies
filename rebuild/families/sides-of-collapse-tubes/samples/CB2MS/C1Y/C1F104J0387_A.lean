import CB2MS.C1Y.C1F104J0387_A_p0
import CB2MS.C1Y.C1F104J0387_A_p1
import EKSL.CE.ChartR0CollMix2V1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false
set_option linter.deprecated false

/-! # CB2MS.C1Y.C1F104J0387_A (coneBoth2 py/ea_par_v12.py, 2026-12-24; input 3 hRestAll): one collapse side of SMT.C1F104.J038, both end equations, EVERY end mass `T`; 165 pieces in 2 parts. Standard axioms only. -/

/-! tube C1F104J0387, class mix2, side A: join of 4 boxes -/
namespace CB2MS.C1Y.C1F104J0387

open CB2 CB2M CB2O MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.KG MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2

noncomputable section

/-- the census record of the tube -/
abbrev D : EKSL.L.TubeD := EKSL.Ev.C1F104.J038.C1F104J0387.td

/-- **side A, every end mass** -/
theorem sideA (T : ℝ) : RLF1.LeafCloseDXrG T (TOGPK.Join.cside .mix2 D false) (STRC1.O8.ownC .mix2).1 :=
  side_TH T (kill_XV T) .mix2 D EKSL.CE.ChartR0CollMix2V1.collOK false
  (half_uH (x1 := 4578524319430212864) (r1 := 600093703920419584) (x2 := 5778711727271052032) (r2 := 600093703920419584) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (half_uH (x1 := 4278477467470003072) (r1 := 300046851960209792) (x2 := 4878571171390422656) (r2 := 300046851960209792) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CB2MS.C1Y.C1F104J0387.Ap0.lf3)
    (half_uH (x1 := 4728547745410317760) (r1 := 150023425980104896) (x2 := 5028594597370527552) (r2 := 150023425980104896) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CB2MS.C1Y.C1F104J0387.Ap1.lf5)
    (CB2MS.C1Y.C1F104J0387.Ap1.lf6)))
    (CB2MS.C1Y.C1F104J0387.Ap0.lf2))

end

end CB2MS.C1Y.C1F104J0387

#print axioms CB2MS.C1Y.C1F104J0387.sideA

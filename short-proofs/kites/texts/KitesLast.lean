import KProved
import KFin
import HF
import HT

set_option autoImplicit false

/-!
# KitesLast.lean: the last statements of the kites, the full proof's inputs 34, 36, 37, 38, 39

`h34`, `h36ne`, `h36eq`, `h37`, `h38`, `h39`: the six statements from which the full proof takes these inputs, word for word, over the definitions in LKiteDefs.lean.
`hKiteMx`, `hKiteOO`: the inputs 37 and 38 in the form of the full proof. No hypotheses.
-/

namespace KitesV1

/-- **input 34** -/
theorem h34 : DegB2.DegKiteCoreN := KS.deg_of KS.all_ends_proved

/-- **input 36**, `m0 /= m5` -/
theorem h36ne : R3W5.PK4EENeN := KSB.pk4eenen_of KS.all_ends_proved

/-- **input 36**, `m0 = m5` -/
theorem h36eq : R3W5.PK4EEEqN := KSB.pk4eeeqn_of KS.all_ends_proved

open C127CensusGlue in
/-- **input 37** -/
theorem h37 : forall (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (al be : Fin 4 -> Real) (mu : Real), NormMx mv Z W P y al be mu -> False :=
  fun _ _ _ _ _ _ _ _ h => KS.norm_mx_of KS.all_ends_proved h

open C127CensusGlue in
/-- **input 38** -/
theorem h38 : forall (mv : Fin 4 -> Real) (Z W : Fin 4 -> Complex) (P : Fin 4 -> Fin 4 -> Complex) (y : Fin 4 -> Complex)
    (al be : Fin 4 -> Real) (mu : Real), NormOO mv Z W P y al be mu -> False :=
  fun _ _ _ _ _ _ _ _ h => KS.norm_oo_of KS.all_ends_proved h

/-- **input 39** -/
theorem h39 : DC66.PK4A3NPCX := KSB.pk4a3npcx KS.all_ends_proved

/-- input 37 as the full proof states it -/
theorem hKiteMx : ∃ c, GBC127C1.CensusHiMx c ∧ GBC127C1.EndLoMx c :=
  ⟨1, fun mv Z W P y al be mu hn _ => h37 mv Z W P y al be mu hn, fun mv Z W P y al be mu hn _ => h37 mv Z W P y al be mu hn⟩

/-- input 38 as the full proof states it -/
theorem hKiteOO : ∃ c, GBC127C1.CensusHiOO c ∧ GBC127C1.EndLoOO c :=
  ⟨1, fun mv Z W P y al be mu hn _ => h38 mv Z W P y al be mu hn, fun mv Z W P y al be mu hn _ => h38 mv Z W P y al be mu hn⟩

end KitesV1

#print axioms KitesV1.h34
#print axioms KitesV1.h36ne
#print axioms KitesV1.h36eq
#print axioms KitesV1.h37
#print axioms KitesV1.h38
#print axioms KitesV1.h39
#print axioms KitesV1.hKiteMx
#print axioms KitesV1.hKiteOO
#check @KitesV1.h34
#check @KitesV1.h36ne
#check @KitesV1.h36eq
#check @KitesV1.h37
#check @KitesV1.h38
#check @KitesV1.h39
#check @KitesV1.hKiteMx
#check @KitesV1.hKiteOO

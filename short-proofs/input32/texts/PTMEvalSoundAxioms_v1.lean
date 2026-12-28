import PTMEvalSound_v1
import PTMSemMul_v1
noncomputable section

/-!
# Axiom check of S7 (`PTMEvalSoundAxioms_v1.lean`)

`#print axioms` of every final theorem of `PTMEvalSound_v1`, and of the closed form `evalPSoundSpec_closed`
(the six operation statements discharged by the theorems of `PTMSemMul_v1`).
-/

namespace PTM

/-- S7 with the operation statements discharged by `PTMSemMul_v1` -/
theorem evalPSoundSpec_closed : EvalPSoundSpec :=
  evalPSoundSpec_proof holdsMulSpec holdsNormSpec holdsCstSpec holdsBvarSpec holdsRcpSpec rcpNonzeroSpec

end PTM

#print axioms PTM.evalPSoundSpec_proof
#print axioms PTM.evalP_sound
#print axioms PTM.evalP_rcpNZ
#print axioms PTM.evalP_inv
#print axioms PTM.step_sound
#print axioms PTM.evalP_guard_prefix
#print axioms PTM.evalP_length
#print axioms PTM.semP_length
#print axioms PTM.evalPSoundSpec_closed

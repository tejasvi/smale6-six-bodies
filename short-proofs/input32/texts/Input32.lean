import Final
import GoalCX
import GoalRe
noncomputable section

set_option autoImplicit false

/-! # Input32: INPUT 32 (class 127, Minkowski case, row `pmmppp`, areas `(+,-,+,+)`, `sig < 0`) is empty, over the definitions `L32Defs` -/

namespace P32F

theorem input32 : MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1) (fun _ => True) := caseOnF_of_goals goalC goalX goalR

end P32F

#print axioms P32F.input32

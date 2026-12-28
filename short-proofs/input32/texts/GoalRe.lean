import ClsR_pppp
import ClsR_pmpm
import ClsR_mpmp
import ClsR_mmmm
noncomputable section

set_option autoImplicit false

/-! # GoalRe (INPUT 32): the four real classes -/

namespace P32F
open P32T P32L

theorem goalR : GoalR := by
  intro q hQ e2 e3 hv
  rcases hQ.s2 with a | a <;> rcases hQ.s3 with b | b
  · exact clsR_pppp hQ a b (e2 ▸ a) (e3 ▸ b) hv
  · exact clsR_pmpm hQ a b (e2 ▸ a) (e3 ▸ b) hv
  · exact clsR_mpmp hQ a b (e2 ▸ a) (e3 ▸ b) hv
  · exact clsR_mmmm hQ a b (e2 ▸ a) (e3 ▸ b) hv

end P32F

#print axioms P32F.goalR

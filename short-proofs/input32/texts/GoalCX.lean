import Cls_pppm
import Cls_ppmp
import Cls_ppmm
import Cls_pmpp
import Cls_pmmp
import Cls_pmmm
import Cls_mppp
import Cls_mppm
import Cls_mpmm
import Cls_mmpp
import Cls_mmpm
import Cls_mmmp
import Cls_cut
noncomputable section

set_option autoImplicit false

/-! # GoalCX (INPUT 32): the 12 complex classes and the cut by HoldR -/

namespace P32F
open P32T P32L

theorem goalC : GoalC := by
  intro q hQ hn hv
  rcases hQ.s2 with a | a <;> rcases hQ.s3 with b | b <;> rcases hQ.t2 with c | c <;> rcases hQ.t3 with d | d
  · exact absurd ⟨a.trans c.symm, b.trans d.symm⟩ hn  -- pppp
  · exact cls_pppm hQ a b c d hv
  · exact cls_ppmp hQ a b c d hv
  · exact cls_ppmm hQ a b c d hv
  · exact cls_pmpp hQ a b c d hv
  · exact absurd ⟨a.trans c.symm, b.trans d.symm⟩ hn  -- pmpm
  · exact cls_pmmp hQ a b c d hv
  · exact cls_pmmm hQ a b c d hv
  · exact cls_mppp hQ a b c d hv
  · exact cls_mppm hQ a b c d hv
  · exact absurd ⟨a.trans c.symm, b.trans d.symm⟩ hn  -- mpmp
  · exact cls_mpmm hQ a b c d hv
  · exact cls_mmpp hQ a b c d hv
  · exact cls_mmpm hQ a b c d hv
  · exact cls_mmmp hQ a b c d hv
  · exact absurd ⟨a.trans c.symm, b.trans d.symm⟩ hn  -- mmmm

theorem goalX : GoalX := fun q hQ h0 h1 => cls_cut hQ h0 h1

end P32F

#print axioms P32F.goalC
#print axioms P32F.goalX

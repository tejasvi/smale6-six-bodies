import KCov
import CB
import CC
import RF
import CD3

set_option autoImplicit false

/-!
# KProved.lean: **every kite with a T1 relation is at the end of its curve**: covers, root boxes and links put together
-/

namespace KS

/-- the result of all boxes, without hypotheses (KEnd.lean) -/
theorem all_ends_proved : AllEnds :=
  all_ends covers chart_dom KSL.chart1_link KSL.chartC_link KSL.rest_link KSL.rest_link5 KSL.rest_link9

end KS

#print axioms KS.all_ends_proved

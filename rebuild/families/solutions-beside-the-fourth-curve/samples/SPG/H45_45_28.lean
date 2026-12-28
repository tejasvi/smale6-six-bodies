import SPG.UniqV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! written by spg_emit_v2.py (degB2f1h1b): core cell 45_45_28, branch 2: one rectangle `H` with the branch rectangle and all rectangles of `a2` of the pieces of the special zeros (36 labels) inside; at every place of the cell the quartic has at most one root in it. Box = the count's box minus 2^100 -/

namespace SPG.H45_45_28

open FE1S GCHS GCHN

def H : RZ := ⟨(-1573586736910224588), 640027697649339596, 61180601812777120564, 66133026572401539666⟩
/-- the branch rectangle `Rb` minus the offset -/
def Rb0 : RZ := ⟨(-1501529142872296652), 567970103611411660, 61252659406815048500, 65644250245347724492⟩
theorem hRb : leB Rb0 H = true := by decide +kernel
theorem ok : uniqB 111596298512191533680 116150629851478936736 111596298512191533680 116150629851478936736 16140901064495857664 16717361816799281152 H = true := by decide +kernel
theorem uniq {r2 r3 s : ℝ} (a2 : ((111596298512191533680 : ℤ) : ℝ) ≤ r2 * 18446744073709551616) (b2 : r2 * 18446744073709551616 ≤ ((116150629851478936736 : ℤ) : ℝ)) (a3 : ((111596298512191533680 : ℤ) : ℝ) ≤ r3 * 18446744073709551616) (b3 : r3 * 18446744073709551616 ≤ ((116150629851478936736 : ℤ) : ℝ))
    (as : ((16140901064495857664 : ℤ) : ℝ) ≤ s * 18446744073709551616) (bs : s * 18446744073709551616 ≤ ((16717361816799281152 : ℤ) : ℝ)) (a b : ℂ) (ha : H.mem a) (hb : H.mem b)
    (fa : rG0 r2 ((r3 : ℂ) - r2) s a = 0) (fb : rG0 r2 ((r3 : ℂ) - r2) s b = 0) : a = b := uniq_of ok a2 b2 a3 b3 as bs ha hb fa fb

end SPG.H45_45_28

#print axioms SPG.H45_45_28.uniq

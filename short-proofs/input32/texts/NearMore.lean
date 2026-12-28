import NearDefs

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # NearMore: the two parts of `e1`. With letters and forcing times `k` the value `e1a + k e1b` is `k^2 e1` -/

namespace P32N
open P32L
variable {K : Type*} [Field K] (d : Nd K)

def e1a : K := 2 * (d.M * (d.g1 * ((d.Lh + tau d) * N1b d - 2 * ((d.Lh - tau d) * N1a d))
    + e2w d * d.g2 * (A2 d * (N1b d + d.M * b2v d) - 2 * (B2 d * (N1a d + d.M * a2v d)))
    + d.ue3 * d.g3 * (A3 d * (N1b d + d.M * b3v d) - 2 * (B3 d * (N1a d + d.M * a3v d)))))
def e1b : K := 8 * (d.R * d.y0 * (d.Lh - tau d + e2w d * B2 d + d.ue3 * B3 d))

theorem e1_eq : e1 d = e1a d + e1b d := rfl

end P32N

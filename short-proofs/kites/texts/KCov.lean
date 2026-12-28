import KC1
import KC2
import KC3
import KC4
import KC5
import KC7
import KC8
import KC9

set_option autoImplicit false

/-!
# KCov.lean: all covers
-/

namespace KS

/-- **the 40 trees** -/
theorem covers : Covers := ⟨covR1, covR2, covR3, covR4, covR5, covR7, covR8, covR9⟩

end KS

import HD3
import MD4

set_option autoImplicit false

/-!
# HF.lean: the full proof's last statements of the inputs 36 and 39 from `AllEnds`

* `pk4eenen_of`, `pk4eeeqn_of`: the full proof's `PK4EENeN`, `PK4EEEqN` (input 36).
* `pk4a3npcx_of` (HD3.lean): the full proof's `PK4A3NPCX` (input 39), with the two statements `T4Core`, `T4Sw` of the files PT, T4A to T4K.
-/

namespace KSB

open KS KSM

/-- **input 36, `m0 /= m5`**: the full proof's `PK4EENeN`; the first regime `EEReg1` always holds -/
theorem pk4eenen_of (hA : AllEnds) : PK4EENeN := by
  intro mv Z W P y al be _ _ hK hH hN hk hT hR _ _ _
  exact Or.inl (ee_reg_of (box6_of hA) hK hH hN hk hT hR)

/-- **input 36, `m0 = m5`**: the full proof's `PK4EEEqN`; `ExtraEq` has no solution -/
theorem pk4eeeqn_of (hA : AllEnds) : PK4EEEqN := by
  intro mv Z W P y al be _ _ hK hH hN hk hT hR _ _ _ hX
  exact (extraEq_false hA hK hH hN hk hT hR hX).elim

end KSB

#print axioms KSB.pk4eenen_of
#print axioms KSB.pk4eeeqn_of

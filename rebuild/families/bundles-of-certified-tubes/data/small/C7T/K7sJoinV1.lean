import C7T.K7sV1
import C7S.L0V1
import SCO.LeafV2

set_option autoImplicit false

/-!
# C7T.K7sJoinV1 (c1pSeam1, 2026-12-23): THE NAMED STATEMENT K7S OF CLASS 0 IS A THEOREM (48 sides of kind c7 in the seam, every `T`)

`win7_sub`: the window `C7T.Win7` (plain numbers) lies in the region `C7S.RegC7z` of kind c7; `leaf7`: a class 0 leaf on every set of blocks inside the window
(`C7S.killSg_c7`: no end with `m4 ≥ 19 m0`, by `C7S.s00_all` (kind c7 in class 0) and omGrade1's link `OMSC.C7LinkV1`; `SCO.leafCloseDXrG0_of_signs`: from the kill to the leaf);
**`K7S_closed`**: `DBLE0.K7S T` for every `T` (cnTail2's named statement, `C7T.k7s_of`). Standard axioms only (printed in C7T.AxK7sV1).
-/

namespace C7T

theorem win7_sub : Win7 ⊆ C7S.RegC7z := by
  rintro b ⟨h, r2, r3, P, w, e, O⟩
  exact ⟨h, r2, r3, P, w, e, ⟨O.rho2, O.x2, O.x3, O.d25, O.d35, O.d12, O.d13, O.d23, O.he, O.w0, O.w1, O.P0, O.F0⟩,
    ⟨O.h0, O.hh, O.hr, O.r20, O.r34, O.W1, O.Db, O.hb⟩, O.r31⟩

/-- the class 0 leaf on the c7 window -/
theorem leaf7 {T : ℝ} (S : Set RG.BK) (hS : S ⊆ Win7) : RLF1.LeafCloseDXrG T S 0 :=
  SCO.leafCloseDXrG0_of_signs (C7S.killSg_c7 S (hS.trans win7_sub))

/-- **the named statement K7S holds for every `T`** -/
theorem K7S_closed (T : ℝ) : DBLE0.K7S T := k7s_of (fun S hS => leaf7 S hS)

end C7T

#print axioms C7T.K7S_closed

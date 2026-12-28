import C143HRB1.GlueTreeV1

/-!
# G7H4TSeam.FamCommonV1 (gbipbnd7h4T, 2026-12-11): helpers for the generated Agree modules (Route B, c143hrlo1h1)

* `isPreconnected_rect2`: the intersection of two used rectangles is preconnected (the `hE` of
  `C143HRB1.FamilySeam.single_agree_seam`), by the pattern of `C143HRB1.Family.isPreconnected_rect3`.
* `mem_of_get`: a leaf found at position `n` of a list is a member (the `hi` / `hj` of `single_agree_seam`).
-/

set_option autoImplicit false

namespace G7H4TSeam

open C143HRB1.GlueTree

theorem isPreconnected_rect2 (b1 b2 : Int × Int × Int × Int) : IsPreconnected (rectB b1 ∩ rectB b2) :=
  ((convex_rectC _ _ _ _).inter (convex_rectC _ _ _ _)).isPreconnected

theorem mem_of_get {α : Type _} (l : List α) (n : Nat) {a : α} (h : l[n]? = some a) : a ∈ l :=
  List.mem_of_getElem? h

end G7H4TSeam

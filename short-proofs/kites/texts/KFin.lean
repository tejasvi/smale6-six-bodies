import KEnd
import BF

set_option autoImplicit false

/-!
# KFin.lean: from `AllEnds` (KEnd.lean) to the inputs 34, 37 and 38

`box6_of`, `mx_end_of`, `oo_end_of`: the forms that BF.lean asks for. `deg_of`: the full proof's `DegKiteCoreN` (input 34). `norm_mx_of`, `norm_oo_of`: the full proof's `NormMx`, `NormOO` are impossible (37, 38).
-/

namespace KS

theorem t1_of {rel : ℕ} {K : KT} (h : RelP rel K) : KSB.T1Rel K := by
  rcases h with ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩
  · exact Or.inl ⟨1, -1, Or.inl rfl, Or.inr rfl, h⟩
  · exact Or.inl ⟨-1, -1, Or.inr rfl, Or.inr rfl, h⟩
  · exact Or.inl ⟨-1, 1, Or.inr rfl, Or.inl rfl, h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, -1, Or.inl rfl, Or.inr rfl, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨-1, -1, Or.inr rfl, Or.inr rfl, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨-1, 1, Or.inr rfl, Or.inl rfl, h⟩)))

theorem rel_mem {rel : ℕ} {K : KT} (h : RelP rel K) : rel ∈ ({1, 2, 3, 4, 5, 7, 8} : Set ℕ) := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

/-- a kite with `x3 < x2` and a relation has `pi > 0`, the types and the end of its curve -/
theorem end_of (hA : AllEnds) {rel : ℕ} {K : KT} (hx : K.x3 < K.x2) (h : RelP rel K) : 0 < K.pi ∧ Tyr K.toKD ∧ End rel K := by
  rcases lt_or_gt_of_ne K.toKD.pi_ne with h0 | h0
  · exact absurd (t1_of h) (KSB.norel9 ((hA K hx).1 h0))
  · exact ⟨h0, (hA K hx).2 h0 rel (rel_mem h) h⟩

theorem box6_of (hA : AllEnds) : KSB.Box6 := by
  intro K rel hx h
  rcases (end_of hA hx h).2.2 with e | ⟨-, -, e, -⟩
  · exact e.1
  · exact e

theorem mx_end_of (hA : AllEnds) (K : KT) (hx : K.x3 < K.x2) (h : K.Mx) : EndR 3 K := by
  rcases (end_of hA hx (rel := 3) (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))).2.2 with e | ⟨e, -⟩
  · exact e
  · exact absurd e (by simp)

theorem oo_end_of (hA : AllEnds) (K : KT) (hx : K.x3 < K.x2) (h : K.OO) : EndR 4 K := by
  rcases (end_of hA hx (rel := 4) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))).2.2 with e | ⟨e, -⟩
  · exact e
  · exact absurd e (by simp)

/-- **input 34** -/
theorem deg_of (hA : AllEnds) : KSM.DegKiteCoreN := KSB.degKiteCoreN_of (box6_of hA)

/-- **input 37** -/
theorem norm_mx_of (hA : AllEnds) {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ}
    (h : KSM.NormMx mv Z W P y al be mu) : False := KSB.normMx_false (mx_end_of hA) h

/-- **input 38** -/
theorem norm_oo_of (hA : AllEnds) {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ}
    (h : KSM.NormOO mv Z W P y al be mu) : False := KSB.normOO_false (box6_of hA) (oo_end_of hA) h

end KS

#print axioms KS.deg_of
#print axioms KS.norm_mx_of
#print axioms KS.norm_oo_of

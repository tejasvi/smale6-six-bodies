import KES4
import KTRel2
import KEnd

set_option autoImplicit false

/-!
# KES5.lean: a passed leaf at a kite with `H = 0`

`Spot rel T a b`: the tests of mode 6 and the last test (`SpotT` of KEnd.lean) hold over the real numbers at the point. `Cov.spot`: a passed tree of `lfS`.
-/

namespace KS

open PTM PT Finset

variable {z : Fin 3 → ℝ}

def Spot (rel : ℕ) (T a b : ℝ) : Prop := Leaf1 rel 6 T a b ∧ SpotT rel T a b

theorem leafS_sound (hz : ∀ i, |z i| ≤ 1) {T a b : RM} {T' a' b' : ℝ} (hT : Rl z T T') (ha : Rl z a a') (hb : Rl z b b') (rel : ℕ) {m : ℤ} (hm : 0 < m)
    (s : ℕ) (h : leafS rel m s T a b = true) : Spot rel T' a' b' := by
  unfold leafS at h
  obtain ⟨h1, h⟩ := and_t h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl := leaf1_sound hz hT ha hb rel 6 h1
  refine ⟨hl, (m : ℝ) / 2 ^ s, by positivity, fun x y c ex ey ec => ⟨(hl.2 (by norm_num) x y c ex ey ec).1, ?_⟩⟩
  have HL := numRM_rl hz
  obtain ⟨s1, es, h⟩ := bnd_t h
  obtain ⟨X, eX, h⟩ := bnd_t h
  obtain ⟨Y, eY, h⟩ := bnd_t h
  obtain ⟨C, eC, h⟩ := bnd_t h
  obtain ⟨k, ek, h⟩ := bnd_t h
  obtain ⟨l, el, h⟩ := bnd_t h
  have hs : Rl z s1 (T' * T') := by rw [es]; exact hT.mul hz hT
  have hx : SBody.Rl (Rl z) X x := by rw [eX, ex]; exact body_rl HL hs ha
  have hy : SBody.Rl (Rl z) Y y := by rw [eY, ey]; exact body_rl HL hs hb
  have hc : SChA.Rl (Rl z) C c := by rw [eC, ec]; exact chA_rl HL hs ha hb hx hy
  have hk : SKit.Rl (Rl z) k (kit1 numR T' (T' * T') x y c) := by rw [ek]; exact kit1_rl HL hT hs hx hy hc
  have hl' : SKitE.Rl (Rl z) l (kitE1 numR x y a' b') := by rw [el]; exact kitE1_rl HL hx hy ha hb
  exact spot_rl HL rel (Rl.num m s) hk hl' ha hb h

/-- a leaf of chart 1 or the last test at a kite with `H = 0` -/
def AtS (rel : ℕ) (T a b : ℝ) : Prop := At1 rel T a b ∨ Spot rel T a b

theorem Cov.oneS {rel n x : ℕ} {b : Bx} (h : runOk (lf1 rel) n x b = true) : Cov (AtS rel) b := (Cov.one h).mono fun _ _ _ => Or.inl

theorem Cov.spot {rel n x s : ℕ} {m : ℤ} (hm : 0 < m) {b : Bx} (h : runOk (lfS rel m s) n x b = true) : Cov (AtS rel) b := by
  intro T a b' hp
  obtain ⟨md, b1, h1, h2, h3⟩ := runOk_sound h hp
  have h2' : (cond (Nat.beq md 7) (leafS rel m s (RM.var 0 b1.c0 b1.h0) (RM.var 1 b1.c1 b1.h1) (RM.var 2 b1.c2 b1.h2)) (lf1 rel md b1)) = true := h2
  cases h4 : Nat.beq md 7
  · rw [h4] at h2'
    exact Or.inl ⟨md, lf1_sound rel md h2' h3⟩
  · rw [h4] at h2'
    obtain ⟨z, hz, e0, e1, e2⟩ := h3.pt
    exact Or.inr (leafS_sound hz e0 e1 e2 rel hm s h2')

end KS

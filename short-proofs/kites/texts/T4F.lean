import T4E

set_option autoImplicit false

/-!
# T4F.lean: the exchange of the bodies 2 and 3 in `T4S`; the test `four` as equations

* `t4s_sw`: `T4S` for `(m0, m0, m2, m3)` gives `T4S` for `(m0, m0, m3, m2)` with the bodies 2 and 3 exchanged.
* `four_st`: a passed test `four numR` gives the numbers of its stages, their equations and the four signs.
-/

namespace KST.Ty

open KSM KS KSB KSL

variable {Z W b : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

theorem rhsZ2_sw {m m' : Fin 4 → ℝ} (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz dw : Fin 4 → ℂ) (s : Equiv.Perm (Fin 4)) (hm : ∀ i, m (s i) = m' i) (i : Fin 4) :
    rhsZ2 m' (fun i => Z (s i)) (fun i => W (s i)) (fun i j => P (s i) (s j)) (fun i => dz (s i)) (fun i => dw (s i)) i = rhsZ2 m Z W P dz dw (s i) := by
  unfold rhsZ2
  rw [← Equiv.sum_comp s (fun j => if j = s i then (0 : ℂ) else _)]
  simp only [hm, s.injective.eq_iff]

theorem rhsW2_sw {m m' : Fin 4 → ℝ} (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (b dz dw : Fin 4 → ℂ) (s : Equiv.Perm (Fin 4)) (hm : ∀ i, m (s i) = m' i) (i : Fin 4) :
    rhsW2 m' (fun i => Z (s i)) (fun i => W (s i)) (fun i j => P (s i) (s j)) (fun i => b (s i)) (fun i => dz (s i)) (fun i => dw (s i)) i = rhsW2 m Z W P b dz dw (s i) := by
  unfold rhsW2
  rw [← Equiv.sum_comp s (fun j => if j = s i then (0 : ℂ) else _)]
  simp only [hm, s.injective.eq_iff]

theorem t4n_sw (hs : ∀ i j, P i j = P j i) (m0 m2 m3 : ℝ) (dz dw ez ew : Fin 4 → ℂ) (ca cb cc : ℝ) :
    t4N ![m0, m0, m3, m2] (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i j => P (sw23 i) (sw23 j)) (fun i => b (sw23 i)) (fun i => dz (sw23 i)) (fun i => dw (sw23 i))
      (fun i => ez (sw23 i)) (fun i => ew (sw23 i)) ca cb cc = t4N ![m0, m0, m2, m3] Z W P b dz dw ez ew ca cb cc := by
  have h := qt_neg (Z 2 - Z 3) (W 2 - W 3) (P 2 3) (dz 2 - dz 3) (dw 2 - dw 3) (ez 2 - ez 3) (ew 2 - ew 3)
  rw [neg_sub, neg_sub, neg_sub, neg_sub, neg_sub, neg_sub] at h
  have m0' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 0 = m0 := rfl
  have m1' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 1 = m0 := rfl
  have m2' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 2 = m2 := rfl
  have m3' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 3 = m3 := rfl
  have n0' : (![m0, m0, m3, m2] : Fin 4 → ℝ) 0 = m0 := rfl
  have n1' : (![m0, m0, m3, m2] : Fin 4 → ℝ) 1 = m0 := rfl
  have n2' : (![m0, m0, m3, m2] : Fin 4 → ℝ) 2 = m3 := rfl
  have n3' : (![m0, m0, m3, m2] : Fin 4 → ℝ) 3 = m2 := rfl
  have e1 : pT (fun i => Z (sw23 i)) (fun i => b (sw23 i)) = pT Z b := by unfold pT; simp only [s23_0, s23_1]
  have e2 : q1 (fun i => b (sw23 i)) = q1 b := by unfold q1; simp only [s23_0, s23_1, s23_2, s23_3]; ring
  have e3 : q2b (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i => b (sw23 i)) (fun i => dz (sw23 i)) (fun i => dw (sw23 i)) = q2b Z W b dz dw := by
    unfold q2b; simp only [s23_0, s23_1, s23_2, s23_3]; ring
  have e4 : q2a (fun i => Z (sw23 i)) (fun i => b (sw23 i)) (fun i => dz (sw23 i)) = q2a Z b dz := by unfold q2a; simp only [s23_0, s23_1, s23_2, s23_3]; ring
  have e5 : g4 ![m0, m0, m3, m2] (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i j => P (sw23 i) (sw23 j)) (fun i => dz (sw23 i)) (fun i => dw (sw23 i)) (fun i => ez (sw23 i))
      (fun i => ew (sw23 i)) = g4 ![m0, m0, m2, m3] Z W P dz dw ez ew := by
    unfold g4
    simp only [s23_0, s23_1, s23_2, s23_3, m0', m1', m2', m3', n0', n1', n2', n3']
    rw [hs 3 2, h]
    ring
  have e6 : q4 ![m0, m0, m3, m2] (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i j => P (sw23 i) (sw23 j)) (fun i => b (sw23 i)) (fun i => dz (sw23 i)) (fun i => dw (sw23 i))
      (fun i => ez (sw23 i)) (fun i => ew (sw23 i)) = q4 ![m0, m0, m2, m3] Z W P b dz dw ez ew := by
    unfold q4
    rw [e5]
    simp only [s23_0, s23_1, s23_2, s23_3]
    ring
  unfold t4N
  rw [e1, e2, e3, e4, e6]

/-- **the order four condition for the exchanged bodies 2 and 3** -/
theorem t4s_sw (hs : ∀ i j, P i j = P j i) {m0 m2 m3 : ℝ} (h : T4S ![m0, m0, m2, m3] Z W P b) :
    T4S ![m0, m0, m3, m2] (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i j => P (sw23 i) (sw23 j)) (fun i => b (sw23 i)) := by
  obtain ⟨ca, cb, cc, h1, h2, h3, H⟩ := h
  refine ⟨ca, cb, cc, h1, h2, h3, fun k0 => ?_⟩
  obtain ⟨dz, dw, ez, ew, a1, a2, a3, a4, a5, a6, a7⟩ := H (sw23 k0)
  have hm := mv_sw m0 m2 m3
  refine ⟨fun i => dz (sw23 i), fun i => dw (sw23 i), fun i => ez (sw23 i), fun i => ew (sw23 i), a1, a2, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rw [linZ_sw Z W P dz dw sw23 hm i]; exact a3 _
  · rw [linW_sw Z W P dz dw sw23 hm i]; exact a4 _
  · rw [linZ_sw Z W P ez ew sw23 hm i, rhsZ2_sw Z W P dz dw sw23 hm i]; exact a5 _
  · rw [linW_sw Z W P ez ew sw23 hm i, rhsW2_sw Z W P b dz dw sw23 hm i]; exact a6 _
  · rw [t4n_sw hs]; exact a7

/-- **a passed test `four`** -/
theorem four_st {cr ci c2 c3 : ℝ} {k : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {g : SForm ℝ} {n : SFr ℝ} {e : SSo ℝ} {d : SDi ℝ} {z : SCu ℝ}
    (H : four numR cr ci c2 c3 k l f j a g n e d z) :
    ∃ (t : SRa ℝ) (b : SSe ℝ) (y : SLi ℝ) (h : SDi ℝ) (yr : SRa ℝ) (o : ST4 ℝ), Era j n d t ∧ Ese cr ci c2 c3 k f j a n e d t z b ∧
      Eli b.f2 b.f3 b.f0 b.g2 b.g3 k l f j a g n d y ∧ Edi y.e01 y.r2 y.j2 y.r3 y.j3 k l f j a n h ∧ Era j n h yr ∧ Et4 cr ci c2 c3 k f j a n e z d t b h yr o ∧
      (o.t1 < 0 ∧ (o.t2 < 0 ∧ (o.t3 < 0 ∧ 0 < o.t4))) :=
  ⟨_, _, _, _, _, _, ra_E _ _ _, se_E _ _ _ _ _ _ _ _ _ _ _ _ _, li_E _ _ _ _ _ _ _ _ _ _ _ _ _, di_E _ _ _ _ _ _ _ _ _ _ _, ra_E _ _ _, t4_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, H⟩

end KST.Ty

#print axioms KST.Ty.t4s_sw

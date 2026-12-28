import T1
import MD2

set_option autoImplicit false

/-!
# BF.lean: the full proof's last statements from what the boxes prove

`Box6`: every kite with `x3 < x2` and a relation of the seven trees satisfies `EndR6` (mode 6: `D3 /= 0`, `Abr > 0`, no relation 5). Then
* `degKiteCoreN_of` (input 34, the full proof's `DegKiteCoreN`);
* `ee_reg_of` (input 36, `m0 /= m5`): `EEReg1`, the first case of the full proof's `GoalNe`.
With `EndR 3`, `EndR 4` (mode 5): `normMx_false`, `normOO_false` (inputs 37, 38).
`ee_exc`, `anti_exc` (input 36 with `m0 = m5`, input 39): a datum of the full proof gives a kite `x3 < x2` of the tree 1 or 2 (7 or 8) with `HH = 0`; with `EndR` this is a contradiction.
-/

namespace KSB

open KS KSM

/-- mode 6 on every kite -/
def Box6 : Prop := ∀ (K : KT) (rel : ℕ), K.x3 < K.x2 → RelP rel K → EndR6 rel K

theorem D3_of (hB : Box6) {K : KT} (h : T1Rel K) : K.toKD.D3 ≠ 0 := by
  rcases x_lt_or K.toKD with hx | hx
  · obtain ⟨rel, -, hr⟩ := relP_of h
    exact (hB K rel hx hr).1
  · obtain ⟨rel, -, hr⟩ := relP_of (t1rel_swap h)
    have h1 := (hB K.swap rel hx hr).1
    rwa [K.swap_D3] at h1

/-- **input 34**: the full proof's `DegKiteCoreN` -/
theorem degKiteCoreN_of (hB : Box6) : DegKiteCoreN := by
  intro mv Z W P y al be mu hmu m0 _ _ h0 hK hH hN hk hT dz dw hZ hW _
  rw [← m0] at hk
  obtain ⟨K, c, c', q, km, kn, hmv, hF⟩ := link hK hH hN hk h0
  obtain ⟨hy, hy1, hy2, hy3, hal, hbe, hPs⟩ := hT
  obtain ⟨r, σ0, σ2, σ3, hr0, hrc, hR⟩ := roots hF hy hy1
  rw [hmv] at hPs hZ hW
  have hD := D3_of hB (t1_rel hF.hm0 hr0 hR hmu hal hbe hPs)
  obtain ⟨t, ht⟩ := lin_inj hF hD hZ hW
  exact ⟨t, fun i => ⟨(ht i).1, by rw [(ht i).2]; ring⟩⟩

theorem ny3_pos (K : KT) : 0 < K.n * K.y3 := mul_pos K.hn K.hy3
theorem my2_pos (K : KT) : 0 < K.m * K.y2 := mul_pos K.hm K.hy2

/-- the two sign patterns of the class EE for `x3 < x2`, with `Abr > 0` -/
theorem ee_pat (hB : Box6) {K : KT} (hx : K.x3 < K.x2) {s2 s3 : ℝ} (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) (h : K.EE s2 s3) :
    ((s2 = 1 ∧ s3 = -1 ∧ RelP 1 K) ∨ (s2 = -1 ∧ s3 = -1 ∧ RelP 2 K)) ∧ 0 < K.Abr s2 s3 := by
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · exfalso; unfold KT.EE at h; linarith [K.hp, ny3_pos K, my2_pos K]
  · have hr : RelP 1 K := Or.inl ⟨rfl, h⟩
    exact ⟨Or.inl ⟨rfl, rfl, hr⟩, (hB K 1 hx hr).2.1 rfl⟩
  · exfalso
    have h1 := ((hB K 2 hx (Or.inr (Or.inl ⟨rfl, Or.inr h⟩))).2.2.1 rfl).1
    unfold KT.EE at h h1; linarith [ny3_pos K]
  · have hr : RelP 2 K := Or.inr (Or.inl ⟨rfl, Or.inl h⟩)
    exact ⟨Or.inr ⟨rfl, rfl, hr⟩, ((hB K 2 hx hr).2.2.1 rfl).2⟩

/-- **input 36, `m0 /= m5`**: the full proof's regime `EEReg1` holds on every core of the class EE -/
theorem ee_reg_of (hB : Box6) {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ}
    (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P) (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P)
    (hT : KiteT1Core mv Z y al be mu) (hR : ResEE mv Z y al be) : EEReg1 mv Z W y al := by
  obtain ⟨K, s2, s3, hx, -, h2, h3, hE, hreg, -⟩ := ee_main_lt hK hH hN hk hT hR
  obtain ⟨hp, hA⟩ := ee_pat hB hx h2 h3 hE
  refine hreg ?_ hA.le
  rcases hp with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact h

/-- **input 36, `m0 = m5`**: the solution in the full proof's `ExtraEq` gives a kite of the tree 1 or 2 with `HH = 0` -/
theorem ee_exc (hB : Box6) {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ}
    (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P) (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P)
    (hT : KiteT1Core mv Z y al be mu) (hR : ResEE mv Z y al be) {dz dw : Fin 4 → ℂ} (hZ : ∀ i, K4LinRowZ ![mv 0, mv 0, mv 2, mv 3] Z W P dz dw i = 0)
    (hW : ∀ i, K4LinRowW ![mv 0, mv 0, mv 2, mv 3] Z W P dz dw i = b0E mv Z y al i)
    (hS : b0E mv Z y al 0 * dz 0 + b0E mv Z y al 1 * dz 1 + b0E mv Z y al 2 * dz 2 + b0E mv Z y al 3 * dz 3 = 0) :
    ∃ (K : KT) (s2 : ℝ), K.x3 < K.x2 ∧ ((K.m = mv 2 / mv 0 ∧ K.n = mv 3 / mv 0) ∨ (K.m = mv 3 / mv 0 ∧ K.n = mv 2 / mv 0)) ∧
      ((s2 = 1 ∧ RelP 1 K) ∨ (s2 = -1 ∧ RelP 2 K)) ∧ K.EE s2 (-1) ∧ K.HH (K.bEE s2 (-1)) (K.bEE s2 (-1)) = 0 := by
  obtain ⟨K, s2, s3, hx, hm, h2, h3, hE, -, hH0⟩ := ee_main_lt hK hH hN hk hT hR
  obtain ⟨hp, -⟩ := ee_pat hB hx h2 h3 hE
  have hD : K.toKD.D3 ≠ 0 := D3_of hB (Or.inl ⟨s2, s3, h2, h3, hE⟩)
  have h0 := hH0 hD dz dw hZ hW hS
  rcases hp with ⟨e2, e3, hr⟩ | ⟨e2, e3, hr⟩
  · rw [e3] at hE h0; exact ⟨K, s2, hx, hm, Or.inl ⟨e2, hr⟩, hE, h0⟩
  · rw [e3] at hE h0; exact ⟨K, s2, hx, hm, Or.inr ⟨e2, hr⟩, hE, h0⟩

/-- **input 39**: a datum of the full proof's `PK4A3NPCX` gives a kite of the tree 7 or 8 with `HH = 0` -/
theorem anti_exc (hB : Box6) {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} (h0 : 0 < (Z 0).im)
    (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P) (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P)
    (hT : KiteT1Core mv Z y al be 1) (hR : ResOO mv Z y al be) (hy2p : 0 < (y 2).re) (hy3p : 0 < (y 3).re) (hy0p : 0 < (y 0).re) (hb0 : be 0 = 1)
    (hS : HSol mv Z W P y al be) :
    ∃ (K : KT) (s2 : ℝ), K.x3 < K.x2 ∧ ((K.m = mv 2 / mv 0 ∧ K.n = mv 3 / mv 0 ∧ al 2 = s2 ∧ al 3 = -1) ∨ (K.m = mv 3 / mv 0 ∧ K.n = mv 2 / mv 0 ∧ al 3 = s2 ∧ al 2 = -1)) ∧
      ((s2 = 1 ∧ RelP 7 K) ∨ (s2 = -1 ∧ RelP 8 K)) ∧ K.Anti s2 (-1) ∧ K.HH (K.bAnti s2 (-1)) (K.bAnti s2 (-1)) = 0 := by
  obtain ⟨K, s2, s3, hx, hm, h2, h3, hE, hH0⟩ := anti_main_lt h0 hK hH hN hk hT hR hy2p hy3p hy0p hb0 hS
  have hD : K.toKD.D3 ≠ 0 := D3_of hB (Or.inr (Or.inr (Or.inr (Or.inr ⟨s2, s3, h2, h3, hE⟩))))
  have h1 := hH0 hD
  have hp : s3 = -1 ∧ ((s2 = 1 ∧ RelP 7 K) ∨ (s2 = -1 ∧ RelP 8 K)) := by
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · exfalso; unfold KT.Anti at hE; linarith [K.hq, ny3_pos K, my2_pos K]
    · exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hE⟩)))))⟩⟩
    · exfalso
      have h4 := (hB K 8 hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr hE⟩))))))).2.2.2.1 rfl
      unfold KT.Anti at hE h4; linarith [ny3_pos K]
    · exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hE⟩)))))⟩⟩
  obtain ⟨e3, hp⟩ := hp
  rw [e3] at hE h1
  refine ⟨K, s2, hx, ?_, hp, hE, h1⟩
  rcases hm with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · exact Or.inl ⟨a1, a2, a3.symm, by rw [← a4, e3]⟩
  · exact Or.inr ⟨a1, a2, a3.symm, by rw [← a4, e3]⟩

/-- **input 37** -/
theorem normMx_false (h5 : ∀ K : KT, K.x3 < K.x2 → K.Mx → EndR 3 K) {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ}
    (h : NormMx mv Z W P y al be mu) : False := by
  obtain ⟨K, s2, s3, -, -, hnm, h2, h3, hM, hD⟩ := mx_main h
  have E := h5 K (mx_lt hM hnm) hM
  obtain ⟨e1, e2⟩ := hD E.1.1
  rcases E.2.2.2.2.2.1 rfl s2 s3 h2 h3 with u | u
  · exact u e1
  · exact u e2

/-- **input 38**: relation 4 on the kite or relation 5 on the exchanged kite -/
theorem normOO_false (hB : Box6) (h5 : ∀ K : KT, K.x3 < K.x2 → K.OO → EndR 4 K) {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ}
    (h : NormOO mv Z W P y al be mu) : False := by
  obtain ⟨K, s2, s3, -, -, h2, h3, hM, hD⟩ := oo_main h
  rcases x_lt_or K.toKD with hx | hx
  · have E := h5 K hx hM
    obtain ⟨e1, e2⟩ := hD E.1.1
    rcases E.2.2.2.2.2.2 rfl s2 s3 h2 h3 with u | u
    · exact u e1
    · exact u e2
  · have hr : RelP 5 K.swap := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hM⟩))))
    exact (hB K.swap 5 hx hr).2.2.2.2 rfl

end KSB

#print axioms KSB.degKiteCoreN_of
#print axioms KSB.ee_reg_of
#print axioms KSB.ee_exc
#print axioms KSB.anti_exc
#print axioms KSB.normMx_false
#print axioms KSB.normOO_false

import K40SF.RegV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1600000

/-!
# `K40SF.JacV1` (k40Cov1, 2026-12-23): the sign pair tests with differences for all scales

`p4R`, `j7R` = `K40G.p4`, `K40G.j7` with `subR`, `subOR`, `subTR` (the first versions give nothing when a small number minus a large one has scales exactly 33 digits apart).
-/

namespace K40SF

open K40G K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

/-- the four numbers `a ± b ± c` are not 0 -/
def p4R (a b c : FR) : Option Bool :=
  addG a b fun p => addG p c fun x => onlyIf (nz x) (subR p c fun x => onlyIf (nz x) (subR a b fun m => addG m c fun x => onlyIf (nz x) (subR m c fun x => onlyIf (nz x) (some true))))

theorem p4R_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {a b c : FR} {x y' z : ℂ} (h : p4R a b c = some true) (ha : Ho μ a x) (hb : Ho μ b y') (hc : Ho μ c z) (s s' : Bool) : x + sgn s * y' + sgn s' * z ≠ 0 := by
  have m : ∀ _ : Unit, Mo y μ := fun _ => hμ
  unfold p4R at h
  obtain ⟨p, h, H1⟩ := addG_ok h
  obtain ⟨x1, h, H2⟩ := addG_ok h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨x2, h, H3⟩ := subR_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  obtain ⟨q, h, H4⟩ := subR_ok h
  obtain ⟨x3, h, H5⟩ := addG_ok h
  obtain ⟨c3, h⟩ := onlyIf_ok h
  obtain ⟨x4, h, H6⟩ := subR_ok h
  obtain ⟨c4, -⟩ := onlyIf_ok h
  have g1 := H1 (fun _ : Unit => μ) m _ _ ha hb
  have g4 := H4 (fun _ : Unit => μ) m _ _ ha hb
  have k1 := nz_ok hμ (H2 (fun _ : Unit => μ) m _ _ g1 hc) c1
  have k2 := nz_ok hμ (H3 (fun _ : Unit => μ) m _ _ g1 hc) c2
  have k3 := nz_ok hμ (H5 (fun _ : Unit => μ) m _ _ g4 hc) c3
  have k4 := nz_ok hμ (H6 (fun _ : Unit => μ) m _ _ g4 hc) c4
  cases s <;> cases s' <;> simp only [sgn, Bool.cond_true, Bool.cond_false, one_mul, neg_mul]
  · exact fun h0 => k4 (by linear_combination h0)
  · exact fun h0 => k3 (by linear_combination h0)
  · exact fun h0 => k2 (by linear_combination h0)
  · exact fun h0 => k1 (by linear_combination h0)

theorem p4R_al {μ : ℕ → ℂ} (hμ : Mo y μ) {a b c : FR} {x y' z : ℂ} (h : p4R a b c = some true) (ha : Ho μ a x) (hb : Ho μ b y') (hc : Ho μ c z) : ¬ AlT (cC x) (cC y') (cC z) := by
  rintro ⟨s, s', h0⟩
  refine p4R_ok hμ h ha hb hc s s' ?_
  rw [fst_add, fst_add, fst_mul, fst_mul] at h0
  exact h0

section JT

variable {A : Type} {r : A}

/-- the number `J` -/
def jjTR (R Dd N : TR) (K : Option FR → Option A) : Option A :=
  mulO N.v Dd.d2 fun a => mulO Dd.v N.d2 fun b => subOR a b fun F2 => mulOO R.d1 F2 fun p => mulO N.v Dd.d1 fun a' => mulO Dd.v N.d1 fun b' => subOR a' b' fun F1 => mulOO R.d2 F1 fun p' => subOR p p' K

theorem jjTR_ok {R Dd N : TR} {K : Option FR → Option A} (h : jjTR R Dd N K = some r) : ∃ o, K o = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a d n : D2, HoT μ R a → HoT μ Dd d → HoT μ N n → HoO μ o (JJ a d n) := by
  unfold jjTR at h
  obtain ⟨z1, h, H1⟩ := mulO_ok h
  obtain ⟨z2, h, H2⟩ := mulO_ok h
  obtain ⟨z3, h, H3⟩ := subOR_ok h
  obtain ⟨z4, h, H4⟩ := mulOO_ok h
  obtain ⟨z5, h, H5⟩ := mulO_ok h
  obtain ⟨z6, h, H6⟩ := mulO_ok h
  obtain ⟨z7, h, H7⟩ := subOR_ok h
  obtain ⟨z8, h, H8⟩ := mulOO_ok h
  obtain ⟨z9, h, H9⟩ := subOR_ok h
  refine ⟨z9, h, fun μ hμ a d n ha hd hn => ?_⟩
  have g := H9 μ hμ _ _ (H4 μ hμ _ _ ha.d1 (H3 μ hμ _ _ (H1 μ hμ _ _ hn.v hd.d2) (H2 μ hμ _ _ hd.v hn.d2))) (H8 μ hμ _ _ ha.d2 (H7 μ hμ _ _ (H5 μ hμ _ _ hn.v hd.d1) (H6 μ hμ _ _ hd.v hn.d1)))
  have e : JJ a d n = a.snd.1 * (n.fst * d.snd.2 - d.fst * n.snd.2) - a.snd.2 * (n.fst * d.snd.1 - d.fst * n.snd.1) := by unfold JJ; ring
  rw [e]; exact g

/-- one sign pair is dead: the relation is not 0, or `J` is not 0 -/
def pJR (R Dd : TR) (N : (TR → Option Bool) → Option Bool) (K : Option Bool) : Option Bool :=
  bsel (nz R.v) K (N fun N => jjTR R Dd N fun o => match o with | none => none | some j => onlyIf (nz j) K)

theorem pJR_ok {R Dd : TR} {N : (TR → Option Bool) → Option Bool} {K : Option Bool} (h : pJR R Dd N K = some true) {P : (ℕ → ℂ) → D2 → Prop}
    (hN : ∀ k, N k = some true → ∃ t, k t = some true ∧ ∀ μ, Mo y μ → ∀ n, P μ n → HoT μ t n) : K = some true ∧ ∀ μ, Mo y μ → ∀ a d n : D2, HoT μ R a → HoT μ Dd d → P μ n → ¬ (a.fst = 0 ∧ JJ a d n = 0) := by
  unfold pJR at h
  cases c : nz R.v with
  | true => rw [c, bsel_t] at h; exact ⟨h, fun μ hμ a d n ha _ _ h0 => nz_ok hμ ha.v c h0.1⟩
  | false =>
    rw [c, bsel_f] at h
    obtain ⟨t, h, H⟩ := hN _ h
    obtain ⟨o, h, H'⟩ := jjTR_ok h
    cases o with
    | none => exact absurd h (by simp)
    | some j =>
      obtain ⟨c1, h⟩ := onlyIf_ok (show onlyIf (nz j) K = some true from h)
      exact ⟨h, fun μ hμ a d n ha hd hn h0 => nz_ok hμ (H' μ hμ a d n ha hd (H μ hμ n hn)) c1 h0.2⟩

/-- two sign pairs: `R ± T`, `N ± M` -/
def pJ2R (R T N M Dd : TR) (K : Option Bool) : Option Bool :=
  addT R T fun x => pJR x Dd (addT N M) (subTR R T fun x => pJR x Dd (subTR N M) K)

theorem pJ2R_ok {R T N M Dd : TR} {K : Option Bool} (h : pJ2R R T N M Dd K = some true) : K = some true ∧ ∀ μ, Mo y μ → ∀ a t n m d : D2, HoT μ R a → HoT μ T t → HoT μ N n → HoT μ M m → HoT μ Dd d →
    ¬ ((a + t).fst = 0 ∧ JJ (a + t) d (n + m) = 0) ∧ ¬ ((a - t).fst = 0 ∧ JJ (a - t) d (n - m) = 0) := by
  unfold pJ2R at h
  obtain ⟨x, h, H1⟩ := addT_ok h
  obtain ⟨h, H2⟩ := pJR_ok h (P := fun μ z => ∃ n m, HoT μ N n ∧ HoT μ M m ∧ z = n + m) (fun k hk => by
    obtain ⟨t, hk, H⟩ := addT_ok hk
    exact ⟨t, hk, fun μ hμ z hz => by obtain ⟨n, m, h1, h2, rfl⟩ := hz; exact H μ hμ _ _ h1 h2⟩)
  obtain ⟨x', h, H3⟩ := subTR_ok h
  obtain ⟨h, H4⟩ := pJR_ok h (P := fun μ z => ∃ n m, HoT μ N n ∧ HoT μ M m ∧ z = n - m) (fun k hk => by
    obtain ⟨t, hk, H⟩ := subTR_ok hk
    exact ⟨t, hk, fun μ hμ z hz => by obtain ⟨n, m, h1, h2, rfl⟩ := hz; exact H μ hμ _ _ h1 h2⟩)
  exact ⟨h, fun μ hμ a t n m d ha ht hn hm hd => ⟨H2 μ hμ _ _ _ (H1 μ hμ _ _ ha ht) hd ⟨n, m, hn, hm, rfl⟩, H4 μ hμ _ _ _ (H3 μ hμ _ _ ha ht) hd ⟨n, m, hn, hm, rfl⟩⟩⟩

/-- the fold test on seven registers -/
def j7R (a b c u v w d : TR) : Option Bool := addT a b fun p => addT u v fun q => pJ2R p c q w d (subTR a b fun p' => subTR u v fun q' => pJ2R p' c q' w d (some true))

theorem j7R_ok {a b c u v w d : TR} (h : j7R a b c u v w d = some true) {μ : ℕ → ℂ} (hμ : Mo y μ) {za zb zc zu zv zw zd : D2} (ha : HoT μ a za) (hb : HoT μ b zb) (hc : HoT μ c zc) (hu : HoT μ u zu) (hv : HoT μ v zv) (hw : HoT μ w zw)
    (hd : HoT μ d zd) : ¬ AlJ za zb zc zu zv zw zd := by
  unfold j7R at h
  obtain ⟨p, h, H1⟩ := addT_ok h
  obtain ⟨q, h, H2⟩ := addT_ok h
  obtain ⟨h, H3⟩ := pJ2R_ok h
  obtain ⟨p', h, H4⟩ := subTR_ok h
  obtain ⟨q', h, H5⟩ := subTR_ok h
  obtain ⟨-, H6⟩ := pJ2R_ok h
  obtain ⟨k1, k2⟩ := H3 μ hμ _ _ _ _ _ (H1 μ hμ _ _ ha hb) hc (H2 μ hμ _ _ hu hv) hw hd
  obtain ⟨k3, k4⟩ := H6 μ hμ _ _ _ _ _ (H4 μ hμ _ _ ha hb) hc (H5 μ hμ _ _ hu hv) hw hd
  rintro ⟨s, s', h0⟩
  cases s <;> cases s' <;> simp only [sg2_t, sg2_f] at h0
  · exact k4 (by rw [show za - zb - zc = za + -zb + -zc by ring, show zu - zv - zw = zu + -zv + -zw by ring]; exact h0)
  · exact k3 (by rw [show za - zb + zc = za + -zb + zc by ring, show zu - zv + zw = zu + -zv + zw by ring]; exact h0)
  · exact k2 (by rw [show za + zb - zc = za + zb + -zc by ring, show zu + zv - zw = zu + zv + -zw by ring]; exact h0)
  · exact k1 h0

end JT

end K40SF

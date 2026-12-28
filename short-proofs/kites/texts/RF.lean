import RE

set_option autoImplicit false

/-!
# RF.lean: the links after the charts

`rest_link : RestLink`: a passed test says that the kite is at the end of its curve with the last signs. `rest_link5`: the modes 1 to 4 are impossible at a kite with a relation. `rest_link9 : RestLink9`: for `pi < 0` a passed test says `m y2 + 2 p - 2 q < n y3`.
-/

namespace KSL

open KS

theorem beq_f {m n : ℕ} (h : m ≠ n) : Nat.beq m n = false := by
  cases h1 : Nat.beq m n
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h1) h

/-- the five kinds of the test -/
theorem rest_cases {rel md : ℕ} {ng : Bool} {q : SKit ℝ} {l : SKitE ℝ} (f : SPrF ℝ) (hf : f = cond (Nat.beq rel 9) (prFn numR q) (prF numR q))
    (j : SPrK ℝ) (hj : j = cond ng (prKn numR q f) (prK numR q f)) (H : rest numR rel md ng q l) :
    (q.ka - ((1 : ℤ) : ℝ) / 2 ^ 2 < 0 ∨ (q.S22 < 0 ∨ q.B3 < 0)) ∨ (0 < f.F ∨ f.F < 0) ∨ ((prW numR q f j).z3 < 0 ∨ noW numR rel j (prW numR q f j)) ∨
      (0 < f.om ∧ (j.kz < 0 ∨ noG numR rel q f j (prM numR q f j))) ∨
      ((md ≠ 1 ∧ md ≠ 2 ∧ md ≠ 3 ∧ md ≠ 4) ∧ 0 < f.om ∧ cond (or (Nat.beq rel 5) (Nat.beq rel 9)) (0 < ((0 : ℤ) : ℝ) / 2 ^ 0)
        (endP numR rel (Nat.beq md 5) q l f j (prM numR q f j) (prR numR j (prM numR q f j)))) := by
  subst hf hj
  by_cases h1 : md = 1
  · subst h1; exact Or.inl H
  by_cases h2 : md = 2
  · subst h2; exact Or.inr (Or.inl H)
  by_cases h4 : md = 4
  · subst h4; exact Or.inr (Or.inr (Or.inl H))
  by_cases h3 : md = 3
  · subst h3; exact Or.inr (Or.inr (Or.inr (Or.inl H)))
  · unfold rest at H
    rw [beq_f h1, beq_f h2, beq_f h4, beq_f h3] at H
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h1, h2, h3, h4⟩, H⟩)))

variable {k : KT} {q : SKit ℝ} {l : SKitE ℝ} {xi S : ℝ}

theorem no0 {x : ℝ} (h : x = 0) : ¬(0 < x ∨ x < 0) := by rintro (h1 | h1) <;> rw [h] at h1 <;> exact lt_irrefl 0 h1

/-- mode 1 is impossible -/
theorem no1 (hT : Tyr k.toKD) (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) : ¬(q.ka - ((1 : ℤ) : ℝ) / 2 ^ 2 < 0 ∨ (q.S22 < 0 ∨ q.B3 < 0)) := by
  rintro (h1 | h1 | h1)
  · have h2 : (1 : ℝ) / 4 < 1 / k.toKD.K := one_div_lt_one_div_of_lt h.K0 hT.hK
    have h3 : ((1 : ℤ) : ℝ) / 2 ^ 2 = 1 / 4 := by norm_num
    rw [hq.ka, h3] at h1; linarith
  · have h2 : 0 ≤ k.toKD.S22 := by rw [← h.S2]; exact sq_nonneg S
    rw [hq.S22] at h1; linarith
  · rw [hq.B3] at h1; linarith [h.B3]

theorem no00 : ¬((0 : ℝ) < ((0 : ℤ) : ℝ) / 2 ^ 0) := by norm_num

/-- for the relations 1 to 8 only the last tests can be passed -/
theorem link_gen {rel md : ℕ} {ng : Bool} (hT : Tyr k.toKD) (hp : 0 < k.pi) (hq : IsKit k.toKD q) (hl : IsKitE k.toKD l) (h9 : Nat.beq rel 9 = false)
    (hG : ∀ (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ), PM k.toKD f j a → PR k (prR numR j a) → relG numR rel j a = 0)
    (hW : ∀ (xi : ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (w : SPrW ℝ), PK k.toKD xi f j → PW k.toKD w → relW numR rel j w = 0) (H : rest numR rel md ng q l) :
    (Nat.beq rel 5 = false ∧ md ≠ 1 ∧ md ≠ 2 ∧ md ≠ 3 ∧ md ≠ 4) ∧ ∃ (xi : ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (g : SForm ℝ) (c : SCol ℝ), Fx k.toKD xi (Real.sqrt k.toKD.S22) ∧ PK k.toKD xi f j ∧
      PM k.toKD f j a ∧ PR k r ∧ PC k.toKD c ∧ k.toKD.D3 ≠ 0 ∧ cond (Nat.beq rel 3) (endM numR q a r c) (cond (Nat.beq rel 4) (endO numR q a r c) (endE numR rel (Nat.beq md 5) q j a r g c)) := by
  obtain ⟨xi, hx⟩ := facts (br_of_tyr hT)
  obtain ⟨f, hf⟩ : ∃ f, f = cond (Nat.beq rel 9) (prFn numR q) (prF numR q) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = cond ng (prKn numR q f) (prK numR q f) := ⟨_, rfl⟩
  have H1 := rest_cases f hf j hj H
  have pF : PF k.toKD (Real.sqrt k.toKD.S22) f := by rw [hf, h9]; exact pf hp hx hq (prF_E q)
  have pJ : PK k.toKD xi f j := by
    rw [hj]; cases ng
    · exact pk hx hq pF (prK_E q f)
    · exact pkn hx hq pF (prKn_E q f)
  have pA := pm hx hq pF pJ (prM_E q f j)
  have pR := pr pJ pA (prR_E j (prM numR q f j))
  have z3 : 0 < k.toKD.z3 := k.kz3
  rcases H1 with H1 | H1 | H1 | H1 | H1
  · exact absurd H1 (no1 hT hx hq)
  · exact absurd H1 (no0 pF.F)
  · exfalso
    have pw := pw_of hx hq pF pJ (prW_E q f j)
    rcases H1 with h | h
    · rw [pw.z3] at h; linarith
    · have h' : 0 < relW numR rel j (prW numR q f j) ∨ relW numR rel j (prW numR q f j) < 0 := by unfold noW at h; rw [h9] at h; exact h
      exact no0 (hW xi f j _ pJ pw) h'
  · exfalso
    obtain ⟨-, h | h⟩ := H1
    · rw [pA.kz] at h; linarith [mul_pos pF.om0 z3]
    · have h' : 0 < relG numR rel j (prM numR q f j) ∨ relG numR rel j (prM numR q f j) < 0 := by unfold noG at h; rw [h9] at h; exact h
      exact no0 (hG f j _ pA pR) h'
  · obtain ⟨hmd, -, h⟩ := H1
    rw [h9] at h
    cases h5 : Nat.beq rel 5
    · rw [h5] at h
      have pG := pg hx hq hl hp pF pA (form_E q l f (prM numR q f j))
      have pC := pc hx hq hl pF pJ pA pG (form_E q l f (prM numR q f j)) (col_E q l f j (prM numR q f j) (form numR q l f (prM numR q f j)))
      have h' : 0 < (form numR q l f (prM numR q f j)).Dh ∧ cond (Nat.beq rel 3) (endM numR q (prM numR q f j) (prR numR j (prM numR q f j)) (col numR q l f j (prM numR q f j) (form numR q l f (prM numR q f j))))
        (cond (Nat.beq rel 4) (endO numR q (prM numR q f j) (prR numR j (prM numR q f j)) (col numR q l f j (prM numR q f j) (form numR q l f (prM numR q f j))))
          (endE numR rel (Nat.beq md 5) q j (prM numR q f j) (prR numR j (prM numR q f j)) (form numR q l f (prM numR q f j)) (col numR q l f j (prM numR q f j) (form numR q l f (prM numR q f j))))) := h
      obtain ⟨hD, hr⟩ := h'
      refine ⟨⟨rfl, hmd⟩, xi, f, j, _, _, _, _, hx, pJ, pA, pR, pC, ?_, hr⟩
      rw [D3_eq pG (form_E q l f (prM numR q f j))]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero hx.K0.ne' hx.t0.ne)) (pow_ne_zero 2 k.hT)) hD.ne'
    · rw [h5] at h
      exact absurd h no00

theorem no {p : Prop} {m n : ℕ} (h : m ≠ n) : m = n → p := fun e => absurd e h

/-- **the link after the charts** -/
theorem rest_link : RestLink := by
  intro k rel md ng q l hT hp hq hl _ hR H
  have sg : md = 5 → Nat.beq md 5 = true := fun h => by rw [h]; rfl
  rcases hR with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨-, xi, f, j, a, r, g, c, hx, pJ, pA, pR, pC, hD, He⟩ := link_gen (rel := 1) hT hp hq hl rfl (fun f j a ha hr => (g1_zero h ha hr (g1_E a _)).2) (fun xi f j w hj hw => w1_zero h hj hw (w1_E j w)) H
    obtain ⟨u1, u2⟩ := endE_1 hx hq pJ pA pR pC h (Nat.beq md 5) He
    have E6 : EndR6 1 k := ⟨hD, fun _ => u1, no (by decide), no (by decide), by decide⟩
    exact ⟨fun h5 => ⟨E6, fun _ => u2 (sg h5), no (by decide), no (by decide), no (by decide), no (by decide), no (by decide)⟩, fun _ => E6⟩
  · obtain ⟨-, xi, f, j, a, r, g, c, hx, pJ, pA, pR, pC, hD, He⟩ := link_gen (rel := 2) hT hp hq hl rfl (fun f j a ha hr => (g2_zero h ha hr (g2_E a _)).2) (fun xi f j w hj hw => w2_zero h hj hw (w2_E j w)) H
    obtain ⟨u0, u1, u2⟩ := endE_2 hx hq pJ pA pR pC h (Nat.beq md 5) He
    have E6 : EndR6 2 k := ⟨hD, no (by decide), fun _ => ⟨u0, u1⟩, no (by decide), by decide⟩
    exact ⟨fun h5 => ⟨E6, no (by decide), fun _ => u2 (sg h5), no (by decide), no (by decide), no (by decide), no (by decide)⟩, fun _ => E6⟩
  · obtain ⟨-, xi, f, j, a, r, g, c, hx, pJ, pA, pR, pC, hD, He⟩ := link_gen (rel := 3) hT hp hq hl rfl (fun f j a ha hr => g3_zero h ha (g3_E a)) (fun xi f j w hj hw => w3_zero h hw (w3_E j w)) H
    have u := endM_3 hx hq pA pR pC h He
    have E6 : EndR6 3 k := ⟨hD, no (by decide), no (by decide), no (by decide), by decide⟩
    exact ⟨fun h5 => ⟨E6, no (by decide), no (by decide), no (by decide), no (by decide), fun _ => u, no (by decide)⟩, fun _ => E6⟩
  · obtain ⟨-, xi, f, j, a, r, g, c, hx, pJ, pA, pR, pC, hD, He⟩ := link_gen (rel := 4) hT hp hq hl rfl (fun f j a ha hr => g4_zero h ha hr (g4_E a _)) (fun xi f j w hj hw => w4_zero h hj hw (w4_E j w)) H
    have u := endO_4 hx hq pA pR pC h He
    have E6 : EndR6 4 k := ⟨hD, no (by decide), no (by decide), no (by decide), by decide⟩
    exact ⟨fun h5 => ⟨E6, no (by decide), no (by decide), no (by decide), no (by decide), no (by decide), fun _ => u⟩, fun _ => E6⟩
  · obtain ⟨⟨h5, -⟩, -⟩ := link_gen (rel := 5) hT hp hq hl rfl (fun f j a ha hr => g5_zero h ha hr (g5_E a _)) (fun xi f j w hj hw => w5_zero h hj hw (w5_E j w)) H
    exact absurd h5 (by decide)
  · obtain ⟨-, xi, f, j, a, r, g, c, hx, pJ, pA, pR, pC, hD, He⟩ := link_gen (rel := 7) hT hp hq hl rfl (fun f j a ha hr => (g7_zero h ha hr (g7_E a _)).2) (fun xi f j w hj hw => w7_zero h hj hw (w7_E j w)) H
    have u2 := endE_7 hx hq pA pR pC h (Nat.beq md 5) He
    have E6 : EndR6 7 k := ⟨hD, no (by decide), no (by decide), no (by decide), by decide⟩
    exact ⟨fun h5 => ⟨E6, no (by decide), no (by decide), fun _ => u2 (sg h5), no (by decide), no (by decide), no (by decide)⟩, fun _ => E6⟩
  · obtain ⟨-, xi, f, j, a, r, g, c, hx, pJ, pA, pR, pC, hD, He⟩ := link_gen (rel := 8) hT hp hq hl rfl (fun f j a ha hr => (g8_zero h ha hr (g8_E a _)).2) (fun xi f j w hj hw => w8_zero h hj hw (w8_E j w)) H
    obtain ⟨u0, u2⟩ := endE_8 hx hq pA pR pC h (Nat.beq md 5) He
    have E6 : EndR6 8 k := ⟨hD, no (by decide), no (by decide), fun _ => u0, by decide⟩
    exact ⟨fun h5 => ⟨E6, no (by decide), no (by decide), no (by decide), fun _ => u2 (sg h5), no (by decide), no (by decide)⟩, fun _ => E6⟩

/-- the modes 1 to 4 are impossible at a kite with the relation -/
theorem rest_md {rel md : ℕ} {ng : Bool} (hT : Tyr k.toKD) (hp : 0 < k.pi) (hq : IsKit k.toKD q) (hl : IsKitE k.toKD l) (hR : RelP rel k) (H : rest numR rel md ng q l) :
    md ≠ 1 ∧ md ≠ 2 ∧ md ≠ 3 ∧ md ≠ 4 := by
  rcases hR with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact (link_gen (rel := 1) hT hp hq hl rfl (fun f j a ha hr => (g1_zero h ha hr (g1_E a _)).2) (fun xi f j w hj hw => w1_zero h hj hw (w1_E j w)) H).1.2
  · exact (link_gen (rel := 2) hT hp hq hl rfl (fun f j a ha hr => (g2_zero h ha hr (g2_E a _)).2) (fun xi f j w hj hw => w2_zero h hj hw (w2_E j w)) H).1.2
  · exact (link_gen (rel := 3) hT hp hq hl rfl (fun f j a ha hr => g3_zero h ha (g3_E a)) (fun xi f j w hj hw => w3_zero h hw (w3_E j w)) H).1.2
  · exact (link_gen (rel := 4) hT hp hq hl rfl (fun f j a ha hr => g4_zero h ha hr (g4_E a _)) (fun xi f j w hj hw => w4_zero h hj hw (w4_E j w)) H).1.2
  · exact (link_gen (rel := 5) hT hp hq hl rfl (fun f j a ha hr => g5_zero h ha hr (g5_E a _)) (fun xi f j w hj hw => w5_zero h hj hw (w5_E j w)) H).1.2
  · exact (link_gen (rel := 7) hT hp hq hl rfl (fun f j a ha hr => (g7_zero h ha hr (g7_E a _)).2) (fun xi f j w hj hw => w7_zero h hj hw (w7_E j w)) H).1.2
  · exact (link_gen (rel := 8) hT hp hq hl rfl (fun f j a ha hr => (g8_zero h ha hr (g8_E a _)).2) (fun xi f j w hj hw => w8_zero h hj hw (w8_E j w)) H).1.2

/-- **a passed test of a mode 1 to 5 has mode 5** and gives all last signs -/
theorem rest_link5 (k : KT) (rel md : ℕ) (ng : Bool) (q : SKit ℝ) (l : SKitE ℝ) : Tyr k.toKD → 0 < k.pi → IsKit k.toKD q → IsKitE k.toKD l →
    rel ∈ ({1, 2, 3, 4, 5, 7, 8} : Set ℕ) → RelP rel k → 1 ≤ md → md ≤ 5 → rest numR rel md ng q l → md = 5 ∧ EndR rel k := by
  intro hT hp hq hl hr hR h1 h5 H
  obtain ⟨n1, n2, n3, n4⟩ := rest_md hT hp hq hl hR H
  have e : md = 5 := by omega
  exact ⟨e, (rest_link k rel md ng q l hT hp hq hl hr hR H).1 e⟩

/-- **`pi < 0`** -/
theorem rest_link9 : RestLink9 := by
  intro k md ng q l hT hp hq H
  obtain ⟨xi, hx⟩ := facts (br_of_tyr hT)
  obtain ⟨f, hf⟩ : ∃ f, f = cond (Nat.beq 9 9) (prFn numR q) (prF numR q) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = cond ng (prKn numR q f) (prK numR q f) := ⟨_, rfl⟩
  have H1 := rest_cases f hf j hj H
  have pF : PF k.toKD (Real.sqrt k.toKD.S22) f := by rw [hf]; exact pfn hp hx hq (prFn_E q)
  have pJ : PK k.toKD xi f j := by
    rw [hj]; cases ng
    · exact pk hx hq pF (prK_E q f)
    · exact pkn hx hq pF (prKn_E q f)
  have pA := pm hx hq pF pJ (prM_E q f j)
  have pR := pr pJ pA (prR_E j (prM numR q f j))
  have z3 : 0 < k.toKD.z3 := k.kz3
  rcases H1 with H1 | H1 | H1 | H1 | H1
  · exact absurd H1 (no1 hT hx hq)
  · exact absurd H1 (no0 pF.F)
  · have pw := pw_of hx hq pF pJ (prW_E q f j)
    rcases H1 with h | h
    · rw [pw.z3] at h; linarith
    · have h' : 0 < (w9 numR j (prW numR q f j)).G := h
      exact w9_lt pJ pw (w9_E j _) h'
  · obtain ⟨-, h | h⟩ := H1
    · rw [pA.kz] at h; linarith [mul_pos pF.om0 z3]
    · have h' : 0 < (hol numR q f (prM numR q f j)).Hc ∨ 0 < (g9 numR (prM numR q f j) (prR numR j (prM numR q f j))).G := h
      rcases h' with h' | h'
      · linarith [hol_neg hp hx hq pF pA (hol_E q f (prM numR q f j))]
      · exact g9_lt pA pR (g9_E _ _) h'
  · obtain ⟨-, -, h⟩ := H1
    have h' : (0 : ℝ) < ((0 : ℤ) : ℝ) / 2 ^ 0 := h
    exact absurd h' no00

end KSL

#print axioms KSL.rest_link
#print axioms KSL.rest_link5
#print axioms KSL.rest_link9

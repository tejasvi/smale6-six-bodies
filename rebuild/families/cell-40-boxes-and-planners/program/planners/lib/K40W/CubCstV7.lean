import K40W.CubCstV5

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.CubCstV7` (k40Leaf1, 2026-12-23): both records of a chart where the light body 3 (or 2 and 3) is small

For small `η` the records of `K40W.CubCstV5` do not exist on any box: `|κ| = |w_q / w_p|` passes 64 in the charts of the light body (rough value of `κ` in the region test), and the scale of the group `A` in the record of T2 is a few digits too fine where `|A3| < .0005`.
* `rgkF`: the rough value of `κ / 2 ^ e` (the region test with it is weaker, but right); `CubOkK`: `CubOk` with this `e`; `cub1K`, **`cub1K_ok`**;
* `qaL`: the scale of the group `A`, lowered until the scales of the group `W` are not negative; `cub2N`, **`cub2N_ok`**: statement of `cub2_ok`.
-/

namespace K40W

open PT PT.L35 K40W.Flt K40F K40COV

/-- **what the record of T1 satisfies at a point**, rough value of `κ / 2 ^ e` for some `e` -/
def CubOkK (c : Fin 6) (M : T1b.MB1) (s : ℂ) (μ : ℕ → ℂ) (A2 A3 w2 w3 α1 α2 α3 : ℂ) : Prop :=
  T1b.InB M μ (-wP c w2 w3 * (wJ c w2 w3)⁻¹) (-wQ c w2 w3 * (wJ c w2 w3)⁻¹) (s * (oP c α1 α2 α3 * oP c 1 A2 A3 * oJ c 1 A2 A3)) (s * (oP c α1 α2 α3 * oP c 1 A2 A3 * oQ c 1 A2 A3)) (s * (oQ c α1 α2 α3 * oQ c 1 A2 A3 * oP c 1 A2 A3)) (s * (oQ c α1 α2 α3 * oQ c 1 A2 A3 * oJ c 1 A2 A3)) (s * (oJ c α1 α2 α3 * oJ c 1 A2 A3 * oQ c 1 A2 A3)) (s * (oJ c α1 α2 α3 * oJ c 1 A2 A3 * oP c 1 A2 A3)) ∧ wJ c w2 w3 ≠ 0 ∧ wP c w2 w3 ≠ 0 ∧ ∃ e : ℕ, ∀ κ : ℂ, wP c w2 w3 * κ = wQ c w2 w3 → ‖κ / 2 ^ e * 2 ^ 10 - ((((M.kc1 : ℤ) - 65536 : ℤ) : ℂ) + (((M.kc2 : ℤ) - 65536 : ℤ) : ℂ) * Complex.I)‖ ≤ M.dk

end K40W

namespace K40W.Flt

open PT PT.L35 K40W RGC.K40B.Curve K40F K40COV

section Prg

variable {A : Type}

/-- the least `e` with `t <= 2 ^ e b`, at most `n` -/
def kE : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, t, b => bsel (Nat.ble t b) 0 (Nat.succ (kE n t (Nat.add b b)))

/-- rough value of `x / 2 ^ e` -/
def rgkF (x : FR) (K : ℕ → ℕ → ℕ → Option A) : Option A := frc (kE 14 (tm x.m) (Nat.shiftLeft (nat_lit 1) (Nat.add x.q 6))) fun e => rghF ⟨x.a, x.b, x.m, Nat.add x.q e⟩ K

theorem rgkF_ok {x : FR} {K : ℕ → ℕ → ℕ → Option A} {r : A} (h : rgkF x K = some r) : ∃ k1 k2 d e : ℕ, K k1 k2 d = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ f : P → ℂ, HolF μ x f →
      ∀ p, ‖f p / 2 ^ e * 2 ^ 10 - ((((k1 : ℤ) - 65536 : ℤ) : ℂ) + (((k2 : ℤ) - 65536 : ℤ) : ℂ) * Complex.I)‖ ≤ d := by
  unfold rgkF at h
  obtain ⟨e, he⟩ : ∃ e, e = kE 14 (tm x.m) (Nat.shiftLeft (nat_lit 1) (Nat.add x.q 6)) := ⟨_, rfl⟩
  rw [← he, frc_eq] at h
  obtain ⟨k1, k2, d, hK, H⟩ := rghF_ok h
  refine ⟨k1, k2, d, e, hK, fun μ hμ f hf p => H μ hμ (fun p => f p / 2 ^ e) (fun p => ⟨?_, (hf p).2⟩) p⟩
  refine (hf p).1.cast (q' := x.q + e) ?_
  rw [pow_add]; field_simp

def cub1L (lc1 lc2 ys : ℕ) (wp wq iJ iP q1 q2 q3 q4 q5 q6 : FR) (K : T1b.MB1 → Option A) : Option A :=
  mulF (ngF wp) iJ fun g0 => mulF (ngF wq) iJ fun g1 => toR 30 g0 fun G0 => toR 30 g1 fun G1 =>
  frc (mn (mn (mn q1.q q2.q) (mn q3.q q4.q)) (mn q5.q q6.q)) fun q => toR q q1 fun Q1 => toR q q2 fun Q2 => toR q q3 fun Q3 => toR q q4 fun Q4 => toR q q5 fun Q5 => toR q q6 fun Q6 =>
  mulF wq iP fun ka => rgkF ka fun k1 k2 d =>
    K ⟨G0.a, G0.b, G0.m, G1.a, G1.b, G1.m, Q1.a, Q1.b, Q1.m, Q2.a, Q2.b, Q2.m, Q3.a, Q3.b, Q3.m, Q4.a, Q4.b, Q4.m, Q5.a, Q5.b, Q5.m, Q6.a, Q6.b, Q6.m, lc1, lc2, ys, k1, k2, d⟩

theorem cub1L_ok {lc1 lc2 ys : ℕ} {wp wq iJ iP q1 q2 q3 q4 q5 q6 : FR} {K : T1b.MB1 → Option A} {r : A} (h : cub1L lc1 lc2 ys wp wq iJ iP q1 q2 q3 q4 q5 q6 K = some r) :
    ∃ (M : T1b.MB1) (s : ℂ) (e : ℕ), K M = some r ∧ M.lc1 = lc1 ∧ M.lc2 = lc2 ∧ s ≠ 0 ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ fwp fwq fiJ fiP f1 f2 f3 f4 f5 f6 : P → ℂ, HolF μ wp fwp → HolF μ wq fwq → HolF μ iJ fiJ → HolF μ iP fiP →
      HolF μ q1 f1 → HolF μ q2 f2 → HolF μ q3 f3 → HolF μ q4 f4 → HolF μ q5 f5 → HolF μ q6 f6 → ∀ p,
        T1b.InB M (μ p) (-fwp p * fiJ p) (-fwq p * fiJ p) (s * f1 p) (s * f2 p) (s * f3 p) (s * f4 p) (s * f5 p) (s * f6 p) ∧
        ‖fwq p * fiP p / 2 ^ e * 2 ^ 10 - ((((M.kc1 : ℤ) - 65536 : ℤ) : ℂ) + (((M.kc2 : ℤ) - 65536 : ℤ) : ℂ) * Complex.I)‖ ≤ M.dk := by
  unfold cub1L at h
  obtain ⟨g0, h, H3⟩ := mulF_ok h
  obtain ⟨g1, h, H5⟩ := mulF_ok h
  obtain ⟨G0, h, e0, H6⟩ := toR_ok h
  obtain ⟨G1, h, e1, H7⟩ := toR_ok h
  obtain ⟨q, hq⟩ : ∃ q, q = mn (mn (mn q1.q q2.q) (mn q3.q q4.q)) (mn q5.q q6.q) := ⟨_, rfl⟩
  rw [← hq, frc_eq] at h
  obtain ⟨Q1, h, g1', L1⟩ := toR_ok h
  obtain ⟨Q2, h, g2, L2⟩ := toR_ok h
  obtain ⟨Q3, h, g3, L3⟩ := toR_ok h
  obtain ⟨Q4, h, g4, L4⟩ := toR_ok h
  obtain ⟨Q5, h, g5, L5⟩ := toR_ok h
  obtain ⟨Q6, h, g6, L6⟩ := toR_ok h
  obtain ⟨ka, h, N2⟩ := mulF_ok h
  obtain ⟨k1, k2, d, e, h, N3⟩ := rgkF_ok h
  have h2 : (2 : ℂ) ^ 30 ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨_, 2 ^ q / 2 ^ 30, e, h, rfl, rfl, div_ne_zero (pow_ne_zero _ two_ne_zero) h2, fun μ hμ fwp fwq fiJ fiP f1 f2 f3 f4 f5 f6 swp swq siJ siP s1 s2 s3 s4 s5 s6 p => ?_⟩
  have t6 := (H6 _ hμ _ (H3 _ hμ _ _ (ngF_ok hμ swp) siJ)) p
  have t7 := (H7 _ hμ _ (H5 _ hμ _ _ (ngF_ok hμ swq) siJ)) p
  have v1 := (L1 _ hμ _ s1).at30 p
  have v2 := (L2 _ hμ _ s2).at30 p
  have v3 := (L3 _ hμ _ s3).at30 p
  have v4 := (L4 _ hμ _ s4).at30 p
  have v5 := (L5 _ hμ _ s5).at30 p
  have v6 := (L6 _ hμ _ s6).at30 p
  have u2 := N3 _ hμ _ (N2 _ hμ _ _ swq siP) p
  rw [e0] at t6; rw [e1] at t7
  rw [g1'] at v1; rw [g2] at v2; rw [g3] at v3; rw [g4] at v4; rw [g5] at v5; rw [g6] at v6
  exact ⟨⟨t6.1, t7.1, v1.1, v2.1, v3.1, v4.1, v5.1, v6.1, t7.2, v1.2, v2.2, v3.2, v4.2, v5.2, v6.2⟩, u2⟩

/-- the record of T1 for the chart `c` -/
def cub1K (c : Fin 6) (lc1 lc2 ys : ℕ) (R : MR2) (K : T1b.MB1 → Option A) : Option A :=
  cub1L lc1 lc2 ys (oP c oneF R.w2 R.w3) (oQ c oneF R.w2 R.w3) (oJ c oneF R.j2 R.j3) (oP c oneF R.j2 R.j3) (sQ1 c R) (sQ2 c R) (sQ3 c R) (sQ4 c R) (sQ5 c R) (sQ6 c R) K

/-- **the record of T1** as in `K40W.CubCstV2` -/
theorem cub1K_ok {c : Fin 6} {lc1 lc2 ys : ℕ} {R : MR2} {K : T1b.MB1 → Option A} {r : A} (h : cub1K c lc1 lc2 ys R K = some r) : ∃ (M : T1b.MB1) (s : ℂ), K M = some r ∧ M.lc1 = lc1 ∧ M.lc2 = lc2 ∧ s ≠ 0 ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ v : MW, R.Ok μ v → ∀ p, CubOkK c M s (μ p) v.A2 v.A3 v.w2 v.w3 (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3) := by
  unfold cub1K at h
  obtain ⟨M, s, e0, hK, l1, l2, hs, H⟩ := cub1L_ok h
  refine ⟨M, s, hK, l1, l2, hs, fun μ hμ v O p => ?_⟩
  have V := O.vl
  have o1 := oneF_ok hμ
  obtain ⟨g1, g4⟩ := H _ hμ _ _ _ _ _ _ _ _ _ _ (oP_hol c o1 O.hw2 O.hw3) (oQ_hol c o1 O.hw2 O.hw3) (oJ_hol c o1 O.hj2 O.hj3) (oP_hol c o1 O.hj2 O.hj3) (sQ1_ok hμ V c) (sQ2_ok hμ V c) (sQ3_ok hμ V c) (sQ4_ok hμ V c)
    (sQ5_ok hμ V c) (sQ6_ok hμ V c) p
  have n2 := O.good.n2
  have n3 := O.good.n3
  have one1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have nJ : wJ c v.w2 v.w3 ≠ 0 := by fin_cases c <;> assumption
  have nP : wP c v.w2 v.w3 ≠ 0 := by fin_cases c <;> assumption
  rw [oP_inv, ← oP_w, ← oQ_w] at g4
  rw [oJ_inv, ← oP_w, ← oQ_w, ← oJ_w] at g1
  refine ⟨g1, nJ, nP, e0, fun κ hκ => ?_⟩
  have e : κ = wQ c v.w2 v.w3 * (wP c v.w2 v.w3)⁻¹ := by rw [← hκ]; field_simp
  rw [e]; exact g4

/-- the scale of the group `A`: at most the scales of its members, and so low that the scales of the group `W` are not negative -/
def qaL (a1 a2 a3 c1 e1 c2 e2 c3 e3 qP qD : ℕ) : ℕ := mn (mn (mn a1 a2) a3) (Nat.sub (Nat.add (mn (mn (mn c1 e1) (mn c2 e2)) (mn c3 e3)) (Nat.add qP qD)) 30)

/-- **the record of T2 from 23 registers** -/
def cub2L (H : HNum) (xP1 xP2 xP3 xD0 xD1 xap xaq xaj xlp xlq xlj xnp xnq xnj xCp xEp xWp xCq xEq xWq xCj xEj xWj : FR) (K : T2c.MB2 → Option A) : Option A :=
  frc (mn (mn xP1.q xP2.q) xP3.q) fun qP => frc (mn xD0.q xD1.q) fun qD => frc (qaL xap.q xaq.q xaj.q xCp.q xEp.q xCq.q xEq.q xCj.q xEj.q qP qD) fun qa => frc (mn (mn xlp.q xlq.q) xlj.q) fun ql => frc (mn (mn xnp.q xnq.q) xnj.q) fun qn =>
  frc (qtF xCp.q xEp.q xWp.q qP qD qa) fun qtp => frc (qtF xCq.q xEq.q xWq.q qP qD qa) fun qtq => frc (qtF xCj.q xEj.q xWj.q qP qD qa) fun qtj =>
  onlyIf (Nat.ble (Nat.add qa 30) (Nat.add qtp (Nat.add qP qD)) && (Nat.ble (Nat.add qa 30) (Nat.add qtq (Nat.add qP qD)) && Nat.ble (Nat.add qa 30) (Nat.add qtj (Nat.add qP qD)))) <|
  onlyIf (Nat.ble (Nat.add qa ql) (Nat.add (Nat.add qP qD) 40) && (Nat.ble (Nat.add (Nat.mul 2 (Nat.add qtp ql)) (Nat.mul 3 qn)) 310 && (Nat.ble (Nat.add (Nat.mul 2 (Nat.add qtq ql)) (Nat.mul 3 qn)) 310 &&
    Nat.ble (Nat.add (Nat.mul 2 (Nat.add qtj ql)) (Nat.mul 3 qn)) 310))) <|
  frc (Nat.sub (Nat.add qtp (Nat.add qP qD)) (Nat.add qa 30)) fun qwp => frc (Nat.sub (Nat.add qtq (Nat.add qP qD)) (Nat.add qa 30)) fun qwq => frc (Nat.sub (Nat.add qtj (Nat.add qP qD)) (Nat.add qa 30)) fun qwj =>
  frc (Nat.sub (Nat.add (Nat.add qP qD) 40) (Nat.add qa ql)) fun b1 => frc (Nat.sub 310 (Nat.add (Nat.mul 2 (Nat.add qtp ql)) (Nat.mul 3 qn))) fun b2p =>
  frc (Nat.sub 310 (Nat.add (Nat.mul 2 (Nat.add qtq ql)) (Nat.mul 3 qn))) fun b2q => frc (Nat.sub 310 (Nat.add (Nat.mul 2 (Nat.add qtj ql)) (Nat.mul 3 qn))) fun b2j =>
  toR qP xP1 fun rP1 =>
  toR qP xP2 fun rP2 =>
  toR qP xP3 fun rP3 =>
  toR qD xD0 fun rD0 =>
  toR qD xD1 fun rD1 =>
  toR qa xap fun rap =>
  toR qa xaq fun raq =>
  toR qa xaj fun raj =>
  toR ql xlp fun rlp =>
  toR ql xlq fun rlq =>
  toR ql xlj fun rlj =>
  toR qn xnp fun rnp =>
  toR qn xnq fun rnq =>
  toR qn xnj fun rnj =>
  toR qtp xCp fun rCp =>
  toR qtp xEp fun rEp =>
  toR qwp xWp fun rWp =>
  toR qtq xCq fun rCq =>
  toR qtq xEq fun rEq =>
  toR qwq xWq fun rWq =>
  toR qtj xCj fun rCj =>
  toR qtj xEj fun rEj =>
  toR qwj xWj fun rWj =>
    K ⟨rP1.a, rP1.b, rP1.m, rP2.a, rP2.b, rP2.m, rP3.a, rP3.b, rP3.m, rD0.a, rD0.b, rD0.m, rD1.a, rD1.b, rD1.m, rap.a, rap.b, rap.m, raq.a, raq.b, raq.m, raj.a, raj.b, raj.m, rlp.a, rlp.b, rlp.m, rlq.a, rlq.b, rlq.m, rlj.a, rlj.b, rlj.m, rnp.a, rnp.b, rnp.m, rnq.a, rnq.b, rnq.m, rnj.a, rnj.b, rnj.m, rCp.a, rCp.b, rCp.m, rEp.a, rEp.b, rEp.m, rWp.a, rWp.b, rWp.m, rCq.a, rCq.b, rCq.m, rEq.a, rEq.b, rEq.m, rWq.a, rWq.b, rWq.m, rCj.a, rCj.b, rCj.m, rEj.a, rEj.b, rEj.m, rWj.a, rWj.b, rWj.m, H.S0, H.K0, H.K1, H.M0, H.M1, H.P0, b1, b2p, b2q, b2j⟩

theorem cub2L_ok {H : HNum} {xP1 xP2 xP3 xD0 xD1 xap xaq xaj xlp xlq xlj xnp xnq xnj xCp xEp xWp xCq xEq xWq xCj xEj xWj : FR} {K : T2c.MB2 → Option A} {r : A} (h : cub2L H xP1 xP2 xP3 xD0 xD1 xap xaq xaj xlp xlq xlj xnp xnq xnj xCp xEp xWp xCq xEq xWq xCj xEj xWj K = some r) :
    ∃ (c : T2c.MB2) (qP qD qa ql qn qtp qtq qtj qwp qwq qwj : ℕ), K c = some r ∧ Scs H c qP qD qa ql qn qtp qtq qtj qwp qwq qwj ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ fP1 fP2 fP3 fD0 fD1 fap faq faj flp flq flj fnp fnq fnj fCp fEp fWp fCq fEq fWq fCj fEj fWj : P → ℂ,
      HolF μ xP1 fP1 → HolF μ xP2 fP2 → HolF μ xP3 fP3 → HolF μ xD0 fD0 → HolF μ xD1 fD1 → HolF μ xap fap → HolF μ xaq faq → HolF μ xaj faj → HolF μ xlp flp → HolF μ xlq flq → HolF μ xlj flj → HolF μ xnp fnp → HolF μ xnq fnq → HolF μ xnj fnj → HolF μ xCp fCp → HolF μ xEp fEp → HolF μ xWp fWp → HolF μ xCq fCq → HolF μ xEq fEq → HolF μ xWq fWq → HolF μ xCj fCj → HolF μ xEj fEj → HolF μ xWj fWj → ∀ p,
        T2c.InR c (μ p) (2 ^ qP / 2 ^ 30 * fP1 p) (2 ^ qP / 2 ^ 30 * fP2 p) (2 ^ qP / 2 ^ 30 * fP3 p) (2 ^ qD / 2 ^ 30 * fD0 p) (2 ^ qD / 2 ^ 30 * fD1 p) (2 ^ qa / 2 ^ 30 * fap p) (2 ^ qa / 2 ^ 30 * faq p) (2 ^ qa / 2 ^ 30 * faj p) (2 ^ ql / 2 ^ 30 * flp p) (2 ^ ql / 2 ^ 30 * flq p) (2 ^ ql / 2 ^ 30 * flj p) (2 ^ qn / 2 ^ 30 * fnp p) (2 ^ qn / 2 ^ 30 * fnq p) (2 ^ qn / 2 ^ 30 * fnj p) (2 ^ qtp / 2 ^ 30 * fCp p) (2 ^ qtp / 2 ^ 30 * fEp p) (2 ^ qwp / 2 ^ 30 * fWp p) (2 ^ qtq / 2 ^ 30 * fCq p) (2 ^ qtq / 2 ^ 30 * fEq p) (2 ^ qwq / 2 ^ 30 * fWq p) (2 ^ qtj / 2 ^ 30 * fCj p) (2 ^ qtj / 2 ^ 30 * fEj p) (2 ^ qwj / 2 ^ 30 * fWj p) := by
  unfold cub2L at h
  obtain ⟨qP, hqP⟩ : ∃ q, q = mn (mn xP1.q xP2.q) xP3.q := ⟨_, rfl⟩
  obtain ⟨qD, hqD⟩ : ∃ q, q = mn xD0.q xD1.q := ⟨_, rfl⟩
  obtain ⟨qa, hqa⟩ : ∃ q, q = qaL xap.q xaq.q xaj.q xCp.q xEp.q xCq.q xEq.q xCj.q xEj.q qP qD := ⟨_, rfl⟩
  obtain ⟨ql, hql⟩ : ∃ q, q = mn (mn xlp.q xlq.q) xlj.q := ⟨_, rfl⟩
  obtain ⟨qn, hqn⟩ : ∃ q, q = mn (mn xnp.q xnq.q) xnj.q := ⟨_, rfl⟩
  rw [← hqP, frc_eq, ← hqD, frc_eq, ← hqa, frc_eq, ← hql, frc_eq, ← hqn, frc_eq] at h
  obtain ⟨qtp, hqtp⟩ : ∃ q, q = qtF xCp.q xEp.q xWp.q qP qD qa := ⟨_, rfl⟩
  obtain ⟨qtq, hqtq⟩ : ∃ q, q = qtF xCq.q xEq.q xWq.q qP qD qa := ⟨_, rfl⟩
  obtain ⟨qtj, hqtj⟩ : ∃ q, q = qtF xCj.q xEj.q xWj.q qP qD qa := ⟨_, rfl⟩
  rw [← hqtp, ← hqtq, ← hqtj, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨k1, h⟩ := onlyIf_ok h
  obtain ⟨k2, h⟩ := onlyIf_ok h
  rw [frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  simp only [Bool.and_eq_true] at k1 k2
  obtain ⟨u1, u2, u3⟩ := k1
  obtain ⟨u4, u5, u6, u7⟩ := k2
  have v1 : qa + 30 ≤ qtp + (qP + qD) := Nat.le_of_ble_eq_true u1
  have v2 : qa + 30 ≤ qtq + (qP + qD) := Nat.le_of_ble_eq_true u2
  have v3 : qa + 30 ≤ qtj + (qP + qD) := Nat.le_of_ble_eq_true u3
  have v4 : qa + ql ≤ qP + qD + 40 := Nat.le_of_ble_eq_true u4
  have v5 : 2 * (qtp + ql) + 3 * qn ≤ 310 := Nat.le_of_ble_eq_true u5
  have v6 : 2 * (qtq + ql) + 3 * qn ≤ 310 := Nat.le_of_ble_eq_true u6
  have v7 : 2 * (qtj + ql) + 3 * qn ≤ 310 := Nat.le_of_ble_eq_true u7
  clear u1 u2 u3 u4 u5 u6 u7 hqP hqD hqa hql hqn hqtp hqtq hqtj
  obtain ⟨rP1, h, gP1, HP1⟩ := toR_ok h
  obtain ⟨rP2, h, gP2, HP2⟩ := toR_ok h
  obtain ⟨rP3, h, gP3, HP3⟩ := toR_ok h
  obtain ⟨rD0, h, gD0, HD0⟩ := toR_ok h
  obtain ⟨rD1, h, gD1, HD1⟩ := toR_ok h
  obtain ⟨rap, h, gap, Hap⟩ := toR_ok h
  obtain ⟨raq, h, gaq, Haq⟩ := toR_ok h
  obtain ⟨raj, h, gaj, Haj⟩ := toR_ok h
  obtain ⟨rlp, h, glp, Hlp⟩ := toR_ok h
  obtain ⟨rlq, h, glq, Hlq⟩ := toR_ok h
  obtain ⟨rlj, h, glj, Hlj⟩ := toR_ok h
  obtain ⟨rnp, h, gnp, Hnp⟩ := toR_ok h
  obtain ⟨rnq, h, gnq, Hnq⟩ := toR_ok h
  obtain ⟨rnj, h, gnj, Hnj⟩ := toR_ok h
  obtain ⟨rCp, h, gCp, HCp⟩ := toR_ok h
  obtain ⟨rEp, h, gEp, HEp⟩ := toR_ok h
  obtain ⟨rWp, h, gWp, HWp⟩ := toR_ok h
  obtain ⟨rCq, h, gCq, HCq⟩ := toR_ok h
  obtain ⟨rEq, h, gEq, HEq⟩ := toR_ok h
  obtain ⟨rWq, h, gWq, HWq⟩ := toR_ok h
  obtain ⟨rCj, h, gCj, HCj⟩ := toR_ok h
  obtain ⟨rEj, h, gEj, HEj⟩ := toR_ok h
  obtain ⟨rWj, h, gWj, HWj⟩ := toR_ok h
  refine ⟨_, qP, qD, qa, ql, qn, qtp, qtq, qtj, _, _, _, h, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.sub_add_cancel v1, Nat.sub_add_cancel v2, Nat.sub_add_cancel v3, Nat.add_sub_cancel' v4, Nat.add_sub_cancel' v5, Nat.add_sub_cancel' v6, Nat.add_sub_cancel' v7⟩, ?_⟩
  intro P μ hμ fP1 fP2 fP3 fD0 fD1 fap faq faj flp flq flj fnp fnq fnj fCp fEp fWp fCq fEq fWq fCj fEj fWj hP1 hP2 hP3 hD0 hD1 hap haq haj hlp hlq hlj hnp hnq hnj hCp hEp hWp hCq hEq hWq hCj hEj hWj p
  have tP1 := (HP1 μ hμ _ hP1).at30 p
  rw [gP1] at tP1
  have tP2 := (HP2 μ hμ _ hP2).at30 p
  rw [gP2] at tP2
  have tP3 := (HP3 μ hμ _ hP3).at30 p
  rw [gP3] at tP3
  have tD0 := (HD0 μ hμ _ hD0).at30 p
  rw [gD0] at tD0
  have tD1 := (HD1 μ hμ _ hD1).at30 p
  rw [gD1] at tD1
  have tap := (Hap μ hμ _ hap).at30 p
  rw [gap] at tap
  have taq := (Haq μ hμ _ haq).at30 p
  rw [gaq] at taq
  have taj := (Haj μ hμ _ haj).at30 p
  rw [gaj] at taj
  have tlp := (Hlp μ hμ _ hlp).at30 p
  rw [glp] at tlp
  have tlq := (Hlq μ hμ _ hlq).at30 p
  rw [glq] at tlq
  have tlj := (Hlj μ hμ _ hlj).at30 p
  rw [glj] at tlj
  have tnp := (Hnp μ hμ _ hnp).at30 p
  rw [gnp] at tnp
  have tnq := (Hnq μ hμ _ hnq).at30 p
  rw [gnq] at tnq
  have tnj := (Hnj μ hμ _ hnj).at30 p
  rw [gnj] at tnj
  have tCp := (HCp μ hμ _ hCp).at30 p
  rw [gCp] at tCp
  have tEp := (HEp μ hμ _ hEp).at30 p
  rw [gEp] at tEp
  have tWp := (HWp μ hμ _ hWp).at30 p
  rw [gWp] at tWp
  have tCq := (HCq μ hμ _ hCq).at30 p
  rw [gCq] at tCq
  have tEq := (HEq μ hμ _ hEq).at30 p
  rw [gEq] at tEq
  have tWq := (HWq μ hμ _ hWq).at30 p
  rw [gWq] at tWq
  have tCj := (HCj μ hμ _ hCj).at30 p
  rw [gCj] at tCj
  have tEj := (HEj μ hμ _ hEj).at30 p
  rw [gEj] at tEj
  have tWj := (HWj μ hμ _ hWj).at30 p
  rw [gWj] at tWj
  exact ⟨tP1.1, tP1.2, tP2.1, tP2.2, tP3.1, tP3.2, tD0.1, tD0.2, tD1.1, tD1.2, tap.1, tap.2, taq.1, taq.2, taj.1, taj.2, tlp.1, tlp.2, tlq.1, tlq.2, tlj.1, tlj.2, tnp.1, tnp.2, tnq.1, tnq.2, tnj.1, tnj.2, tCp.1, tCp.2, tEp.1, tEp.2, tWp.1, tWp.2, tCq.1, tCq.2, tEq.1, tEq.2, tWq.1, tWq.2, tCj.1, tCj.2, tEj.1, tEj.2, tWj.1, tWj.2⟩

def cub2N (c : Fin 6) (H : HNum) (R : MR2) (K : T2c.MB2 → Option A) : Option A := cub2L H (sP1 c R) (sP2 c R) (sP3 c R) (sD0 c R) (sD1 c R) (sap c R) (saq c R) (saj c R) (slp c R) (slq c R) (slj c R) (snp c R) (snq c R) (snj c R) (sCp c R) (sEp c R) (sWp c R) (sCq c R) (sEq c R) (sWq c R) (sCj c R) (sEj c R) (sWj c R) K

theorem cub2N_ok {c : Fin 6} {H : HNum} {R : MR2} {K : T2c.MB2 → Option A} {r : A} (h : cub2N c H R K = some r) : ∃ (M : T2c.MB2) (κ : T2c.Scl), K M = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ (v : MW) (S N g : ℝ), R.Ok μ v → H.Ok S N g → ∀ p,
      T2c.InB2 M (μ p) (ccOf c v.x v.y v.w2 v.w3 v.z2 v.z3 v.A2 v.A3) (oI c * oP c (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3)) (oI c * oQ c (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3)) (oI c * oJ c (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3)) κ S N g := by
  unfold cub2N at h
  obtain ⟨M, qP, qD, qa, ql, qn, qtp, qtq, qtj, qwp, qwq, qwj, hK, sc, HR⟩ := cub2L_ok h
  obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩, w1, w2, w3, b1, b2p, b2q, b2j⟩ := sc
  refine ⟨M, ⟨pw qP, pw qD, pw qa, pw ql, pw qn, pw qtp, pw qtq, pw qtj⟩, hK, fun μ hμ v S N g O HH p => ?_⟩
  have V := O.vl
  have G := O.good
  have a2 := V.nA2; have a3 := V.nA3
  have r := HR μ hμ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sP1_ok hμ V c) (sP2_ok hμ V c) (sP3_ok hμ V c) (sD0_ok hμ V c) (sD1_ok hμ V c) (sap_ok hμ V c) (saq_ok hμ V c) (saj_ok hμ V c) (slp_ok hμ V c) (slq_ok hμ V c) (slj_ok hμ V c) (snp_ok hμ V c) (snq_ok hμ V c) (snj_ok hμ V c) (sCp_ok hμ V c) (sEp_ok hμ V c) (sWp_ok hμ V c) (sCq_ok hμ V c) (sEq_ok hμ V c) (sWq_ok hμ V c) (sCj_ok hμ V c) (sEj_ok hμ V c) (sWj_ok hμ V c) p
  obtain ⟨C, hC⟩ : ∃ C, C = ccOf c v.x v.y v.w2 v.w3 v.z2 v.z3 v.A2 v.A3 := ⟨_, rfl⟩
  rw [← hC] at r ⊢
  have one1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have nA : C.Ap ≠ 0 ∧ C.Aq ≠ 0 ∧ C.Aj ≠ 0 := by
    rw [hC]; fin_cases c <;> exact ⟨by assumption, by assumption, by assumption⟩
  have nM : C.M ≠ 0 := by rw [hC]; exact mul_ne_zero G.nx G.ny
  -- the exponents
  have E (q : ℕ) : (0 : ℝ) < 2 ^ q := by positivity
  have hb2 {qt b : ℕ} (e : 2 * (qt + ql) + 3 * qn + b = 310) : (2 : ℝ) ^ 100 = pw qt ^ 2 * pw ql ^ 2 * pw qn ^ 3 * 2 ^ b := by
    have e1 : (2 : ℝ) ^ 310 = (2 ^ qt) ^ 2 * (2 ^ ql) ^ 2 * (2 ^ qn) ^ 3 * 2 ^ b := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← e]; congr 1; ring
    have e2 : pw qt ^ 2 * pw ql ^ 2 * pw qn ^ 3 * 2 ^ b = (2 ^ qt) ^ 2 * (2 ^ ql) ^ 2 * (2 ^ qn) ^ 3 * 2 ^ b / 2 ^ 210 := by unfold pw; ring
    rw [e2, ← e1, eq_div_iff (by positivity), ← pow_add]
  have hb1 : pw qP * pw qD * 2 ^ 40 = pw qa * pw ql * 2 ^ M.b1 := by
    have e1 : (2 : ℝ) ^ qa * 2 ^ ql * 2 ^ M.b1 = 2 ^ qP * 2 ^ qD * 2 ^ 40 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, b1]
    have e2 : pw qa * pw ql * 2 ^ M.b1 = 2 ^ qa * 2 ^ ql * 2 ^ M.b1 / 2 ^ 60 := by unfold pw; ring
    have e3 : pw qP * pw qD * 2 ^ 40 = 2 ^ qP * 2 ^ qD * 2 ^ 40 / 2 ^ 60 := by unfold pw; ring
    rw [e2, e3, e1]
  refine ⟨⟨⟨pw_pos _, pw_pos _, pw_pos _, pw_pos _⟩, pw_pos _, pw_pos _, pw_pos _, pw_pos _⟩, ⟨nM, nA⟩, ?_, by rw [s1]; exact HH.S0, by rw [s2]; exact HH.K0, by rw [s3]; exact HH.K1, by rw [s4]; exact HH.M0, by rw [s5]; exact HH.M1,
    by rw [s6]; exact HH.P0, hb1, hb2 b2p, hb2 b2q, hb2 b2j⟩
  have c1 : ((pw qtp : ℝ) : ℂ) * (((pw qP : ℝ) : ℂ) * ((pw qD : ℝ) : ℂ) / ((pw qa : ℝ) : ℂ)) = 2 ^ qwp / 2 ^ 30 := by rw [← pw_c, ← pw_w w1]; push_cast; ring
  have c2 : ((pw qtq : ℝ) : ℂ) * (((pw qP : ℝ) : ℂ) * ((pw qD : ℝ) : ℂ) / ((pw qa : ℝ) : ℂ)) = 2 ^ qwq / 2 ^ 30 := by rw [← pw_c, ← pw_w w2]; push_cast; ring
  have c3 : ((pw qtj : ℝ) : ℂ) * (((pw qP : ℝ) : ℂ) * ((pw qD : ℝ) : ℂ) / ((pw qa : ℝ) : ℂ)) = 2 ^ qwj / 2 ^ 30 := by rw [← pw_c, ← pw_w w3]; push_cast; ring
  rw [mul_neg, mul_neg] at r
  dsimp only
  rw [c1, c2, c3]
  simp only [pw_c]
  exact r

/-! ## the record of T1 from the same constants -/

end Prg

end K40W.Flt

#print axioms K40W.Flt.cub1K_ok
#print axioms K40W.Flt.cub2N_ok

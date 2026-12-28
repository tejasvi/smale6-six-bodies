import K40W.FilV6

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FilV7` (k40Leaf1, 2026-12-23): the relation in registers, and a filter that is a SET of tests

* `relV`: the relation of the three letters of a datum (`K40W.ValO.R`); `rlF`: it is not 0 for a class, in registers (no floor of 1 percent as in the packed first test; needed next to `u = 0`); **`rlF_ok`**;
* `T6 = T5` or the relation is not 0; **`kil6`**;
* `setF z`: the tests of the set `z` one after the other: 1 = `rlF`, 2 = `mixA`, 4 = `bigJ`, 8 = `bigQ`, 16 = `bigF`, 32 = `folF`; every test sees the classes that are dead already; **`setF_ok`**.
`setM z`: the same without the fold (no numbers of the fold needed); **`setM_ok`**.
-/

namespace K40W

open K40F K40COV PT PT.L35

/-- the relation of the letters `hp, hq, hj` of a datum -/
def relV (C : CC) (u v hp hq hj : ℂ) : ℂ :=
  C.Ap * (C.Aj * v ^ 2 - C.Aq * u ^ 2) * (u * v) * hp + C.Aq * (C.Ap - C.Aj * v ^ 2) * v * hq + C.Aj * (C.Aq * u ^ 2 - C.Ap) * u * hj

namespace Flt

variable {A : Type}

/-- one class: `x + X2` or `x - X2` is not 0; `s`: skip it -/
def rlC (s t : Bool) (x X2 : FR) (K : Bool → Option A) : Option A := bsel s (K false) (pmF t x X2 fun y => nzF y K)

/-- **the relation is not 0**, for the four classes; `d` = classes that are dead already -/
def rlF (c : Fin 6) (R : MR2) (d : ℕ) (N : NR) : Option ℕ :=
  mulF (sP1 c R) N.v2 fun a => mulF (sP2 c R) N.u2 fun b => subF a b fun B => mulF (sP3 c R) N.v2 fun e => subF (sP2 c R) e fun C => mulF (sP3 c R) N.u2 fun g => subF g (sP1 c R) fun G =>
    mulF N.u N.v fun w => mulF w N.hp fun w1 => mulF B w1 fun X0 => mulF N.v N.hq fun w2 => mulF C w2 fun X2 => mulF N.u N.hj fun w3 => mulF G w3 fun X1 => addF X0 X1 fun p => subF X0 X1 fun m =>
      rlC (ddB d 0) true p X2 fun b0 => rlC (ddB d 1) false p X2 fun b1 => rlC (ddB d 2) true m X2 fun b2 => rlC (ddB d 3) false m X2 fun b3 => some (bits b0 b1 b2 b3)

section Snd

variable {c : Fin 6} {R : MR2} {N : NR} {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 : ℂ}

theorem rlC_ok {s t : Bool} {p X2 : FR} {K : Bool → Option A} {r : A} (h : rlC s t p X2 K = some r) : ∃ b : Bool, K b = some r ∧
    (b = true → ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a b : ℂ}, Ho μ p a → Ho μ X2 b → a + sgn t * b ≠ 0) := by
  unfold rlC at h
  cases s with
  | true => rw [bsel_t] at h; exact ⟨false, h, fun hb => absurd hb (by simp)⟩
  | false =>
    rw [bsel_f] at h
    obtain ⟨z, h, H1⟩ := pmH h
    obtain ⟨b, h, H2⟩ := nzH h
    exact ⟨b, h, fun hb μ hμ _ _ ha hx => H2 hb hμ (H1 hμ ha hx)⟩

/-- **the test of the relation at a point of a node** -/
theorem rlF_ok {d m : ℕ} (h : rlF c R d N = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) {u v hp hq hj : ℂ}
    (O : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) :
    ∀ i < 4, m.testBit i = true → relV (ccOf c x y w2 w3 z2 z3 A2 A3) u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) ≠ 0 := by
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  generalize hC : ccOf c x y w2 w3 z2 z3 A2 A3 = C
  unfold rlF at h
  obtain ⟨a, h, A1⟩ := mulH h
  obtain ⟨b, h, A2'⟩ := mulH h
  obtain ⟨B, h, A3'⟩ := subH h
  obtain ⟨e, h, A4⟩ := mulH h
  obtain ⟨C', h, A5⟩ := subH h
  obtain ⟨g, h, A6⟩ := mulH h
  obtain ⟨G, h, A7⟩ := subH h
  obtain ⟨w, h, A8⟩ := mulH h
  obtain ⟨w1, h, A9⟩ := mulH h
  obtain ⟨X0, h, A10⟩ := mulH h
  obtain ⟨w2', h, A11⟩ := mulH h
  obtain ⟨X2, h, A12⟩ := mulH h
  obtain ⟨w3', h, A13⟩ := mulH h
  obtain ⟨X1, h, A14⟩ := mulH h
  obtain ⟨p, h, A15⟩ := addH h
  obtain ⟨m', h, A16⟩ := subH h
  obtain ⟨b0, h, K0⟩ := rlC_ok h
  obtain ⟨b1, h, K1⟩ := rlC_ok h
  obtain ⟨b2, h, K2⟩ := rlC_ok h
  obtain ⟨b3, h, K3⟩ := rlC_ok h
  rw [Option.some.injEq] at h
  have s1 : Ho μ (sP1 c R) (C.Ap * C.Aj) := by rw [← hC]; exact sP1_ok hU V c
  have s2 : Ho μ (sP2 c R) (C.Ap * C.Aq) := by rw [← hC]; exact sP2_ok hU V c
  have s3 : Ho μ (sP3 c R) (C.Aq * C.Aj) := by rw [← hC]; exact sP3_ok hU V c
  have o1 : Ho μ N.u u := O.u
  have o2 : Ho μ N.v v := O.v
  have o3 : Ho μ N.u2 (u ^ 2) := O.u2
  have o4 : Ho μ N.v2 (v ^ 2) := O.v2
  have o5 : Ho μ N.hp hp := O.hp
  have o6 : Ho μ N.hq hq := O.hq
  have o7 : Ho μ N.hj hj := O.hj
  have x0 := A10 hμ (A3' hμ (A1 hμ s1 o4) (A2' hμ s2 o3)) (A9 hμ (A8 hμ o1 o2) o5)
  have x2 := A12 hμ (A5 hμ s2 (A4 hμ s3 o4)) (A11 hμ o2 o6)
  have x1 := A14 hμ (A7 hμ (A6 hμ s3 o3) s1) (A13 hμ o1 o7)
  have xp := A15 hμ x0 x1
  have xm := A16 hμ x0 x1
  have bt : ∀ b0 b1 b2 b3 : Bool, (bits b0 b1 b2 b3).testBit 0 = b0 ∧ (bits b0 b1 b2 b3).testBit 1 = b1 ∧ (bits b0 b1 b2 b3).testBit 2 = b2 ∧ (bits b0 b1 b2 b3).testBit 3 = b3 := by decide
  obtain ⟨t0, t1, t2, t3⟩ := bt b0 b1 b2 b3
  have s0 : T2c.e2 0 = sgn true ∧ T2c.e2 2 = sgn true ∧ T2c.e2 1 = sgn false ∧ T2c.e2 3 = sgn false ∧ T2c.e3 0 = 1 ∧ T2c.e3 1 = 1 ∧ T2c.e3 2 = -1 ∧ T2c.e3 3 = -1 := by
    unfold T2c.e2 T2c.e3 sgn; norm_num
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := s0
  rw [← h]
  refine T2c.lt4 ?_ ?_ ?_ ?_
  · intro hi; rw [t0] at hi; rw [u1, u5]; have := K0 hi hμ xp x2; intro h0; apply this; unfold relV at h0; linear_combination h0
  · intro hi; rw [t1] at hi; rw [u3, u6]; have := K1 hi hμ xp x2; intro h0; apply this; unfold relV at h0; linear_combination h0
  · intro hi; rw [t2] at hi; rw [u2, u7]; have := K2 hi hμ xm x2; intro h0; apply this; unfold relV at h0; linear_combination h0
  · intro hi; rw [t3] at hi; rw [u4, u8]; have := K3 hi hμ xm x2; intro h0; apply this; unfold relV at h0; linear_combination h0

/-! ## a set of tests -/

/-- one test of the set: `m` = new dead classes so far -/
def stepF (b : Bool) (f : ℕ → Option ℕ) (d m : ℕ) (K : ℕ → Option ℕ) : Option ℕ := frc (bsel b (Nat.lor m (orZ (f (Nat.lor d m)))) m) K

theorem stepF_ok {P : ℕ → Prop} {b : Bool} {f : ℕ → Option ℕ} {d m r : ℕ} {K : ℕ → Option ℕ} (h : stepF b f d m K = some r) (hf : ∀ {d' m' : ℕ}, f d' = some m' → ∀ i < 4, m'.testBit i = true → P i) (hm : ∀ i < 4, m.testBit i = true → P i) :
    ∃ m1, K m1 = some r ∧ ∀ i < 4, m1.testBit i = true → P i := by
  unfold stepF at h
  rw [frc_eq] at h
  cases b with
  | false => rw [bsel_f] at h; exact ⟨m, h, hm⟩
  | true =>
    rw [bsel_t] at h
    refine ⟨_, h, fun i hi hb => ?_⟩
    rcases lor_bit hb with hb | hb
    · exact hm i hi hb
    · obtain ⟨m', h1, h2⟩ := orZ_bit hb
      exact hf h1 i hi h2

/-- **the tests of the set `z` without the fold** -/
def setM (z : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  stepF (ddB z 0) (fun d => rlF c R d N) d 0 fun m => stepF (ddB z 1) (fun d => mixA c R H d N) d m fun m => stepF (ddB z 2) (fun d => bigJ c R H d N) d m fun m => stepF (ddB z 3) (fun d => bigQ c R H d N) d m fun m =>
    stepF (ddB z 4) (fun d => bigF c R H d N) d m fun m => some m

/-- **the tests of the set `z`** -/
def setF (z : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : FC) (d : ℕ) (N : NR) : Option ℕ :=
  stepF (ddB z 0) (fun d => rlF c R d N) d 0 fun m => stepF (ddB z 1) (fun d => mixA c R H d N) d m fun m => stepF (ddB z 2) (fun d => bigJ c R H d N) d m fun m => stepF (ddB z 3) (fun d => bigQ c R H d N) d m fun m =>
    stepF (ddB z 4) (fun d => bigF c R H d N) d m fun m => stepF (ddB z 5) (fun d => folF c R F d N) d m fun m => some m

end Snd

end Flt

open Flt

section Kil6

variable {c : Fin 6} {x y s g : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 : ℂ}

/-- the statement of `setF`: that of `fil5`, or the relation of the letters is not 0 -/
def T6 (c : Fin 6) (x y g : ℝ) (A2 A3 w2 w3 z2 z3 u v hp hq hj : ℂ) : Prop := T5 c x y g A2 A3 w2 w3 z2 z3 u v hp hq hj ∨ relV (ccOf c x y w2 w3 z2 z3 A2 A3) u v hp hq hj ≠ 0

/-- the letters of a datum satisfy the relation: a pair for which it is not 0 is dead -/
theorem dead_rel {u v ρp ρq ρj : ℂ} {σ : Sig} {l : Lam} (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3)
    (r1 : RootOf l.l1 (v ^ 2 - u ^ 2) ρp) (r2 : RootOf l.l2 (1 - v ^ 2) ρq) (r3 : RootOf l.l3 (u ^ 2 - 1) ρj) {i : Fin 4}
    (H : relV (ccOf c x y w2 w3 z2 z3 A2 A3) u v (oI c * oP c α1 α2 α3 * ρp) (sgn (e2of i) * (oI c * oQ c α1 α2 α3 * ρq)) (sgn (e3of i) * (oI c * oJ c α1 α2 α3 * ρj)) ≠ 0) : pairOf l σ ≠ i := by
  intro hi
  apply H
  obtain ⟨-, -, -, -, τ1, τ2, τ3, e1, e2, e3, G⟩ := id h
  have h3 := (G.valO hx.ne' hy.ne' hz2 hz3).R
  rw [oP_cube, oQ_cube, oJ_cube, ← e1, ← e2, ← e3] at h3
  have ep : sgn (sb l.l1 σ.σ1) * (oI c * oP c α1 α2 α3 * σ.σ1 ^ 3) = oI c * oP c α1 α2 α3 * ρp := by
    rw [r1 _ h.1.dp]; linear_combination (oI c * oP c α1 α2 α3 * ρp) * sgn_sq (sb l.l1 σ.σ1)
  have eq' : sgn (sb l.l1 σ.σ1) * (oI c * oQ c α1 α2 α3 * σ.σ2 ^ 3) = sgn (e2of i) * (oI c * oQ c α1 α2 α3 * ρq) := by
    rw [r2 _ h.1.dq, ← hi, e2_pairOf, ← sgn_mul]; ring
  have ej' : sgn (sb l.l1 σ.σ1) * (oI c * oJ c α1 α2 α3 * σ.σ3 ^ 3) = sgn (e3of i) * (oI c * oJ c α1 α2 α3 * ρj) := by
    rw [r3 _ h.1.dj, ← hi, e3_pairOf, ← sgn_mul]; ring
  rw [← ep, ← eq', ← ej']
  unfold relV
  linear_combination sgn (sb l.l1 σ.σ1) * h3

/-- **a pair with the statement `T6` is dead** -/
theorem kil6 (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g) (k2 : A2 * w2 ^ 2 = (x : ℂ) ^ 2) (k3 : A3 * w3 ^ 2 = (y : ℂ) ^ 2)
    (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1) (hL : L ^ 3 * wJ c w2 w3 = -wP c w2 w3) :
    Kil c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 (T6 c x y g A2 A3 w2 w3 z2 z3) := by
  intro u κ r ρp ρq ρj σ l i G h r1 r2 r3 H
  rcases H with H | H
  · exact kil5 hx hy hz2 hz3 hg k2 k3 a1 a2 a3 hL G h r1 r2 r3 H
  · exact dead_rel h hx hy hz2 hz3 r1 r2 r3 H

/-- **the set without the fold is right at a point** -/
theorem setM_ok {z : ℕ} {R : MR2} {H : HNum} {μ : ℕ → ℂ} (hx : 0 < x) (hy : 0 < y) (hg : 0 ≤ g) (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3)
    (HO : H.Ok (x + y + x * y) (1 + x + y) g) : FlOk μ (setM z c R H) (T6 c x y g A2 A3 w2 w3 z2 z3) := by
  intro k N m h u v hp hq hj O nu nv
  unfold setM at h
  obtain ⟨m1, h, H1⟩ := stepF_ok (P := fun i => T6 c x y g A2 A3 w2 w3 z2 z3 u v hp (T2c.e2 i * hq) (T2c.e3 i * hj)) h (fun h1 i hi h2 => Or.inr (rlF_ok h1 hμ V O i hi h2)) (fun i _ hb => absurd hb (by simp))
  obtain ⟨m2, h, H2⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (mixA_ok h1 hμ hpr V O nu nv HO i hi h2))) H1
  obtain ⟨m3, h, H3⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigJ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H2
  obtain ⟨m4, h, H4⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigQ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H3
  obtain ⟨m5, h, H5⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigF_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H4
  rw [Option.some.injEq] at h
  rw [← h]; exact H5

/-- **the set is right at a point** -/
theorem setF_ok {z : ℕ} {R : MR2} {H : HNum} {F : FC} {μ : ℕ → ℂ} (hx : 0 < x) (hy : 0 < y) (hg : 0 ≤ g) (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3)
    (HO : H.Ok (x + y + x * y) (1 + x + y) g) (G : ∃ δ2 δ3 la1 la2 la3 : ℂ, FS (x : ℂ) (y : ℂ) A2 A3 δ2 δ3 la1 la2 la3 ∧ F.Ok μ (ccOf c x y w2 w3 z2 z3 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3)) :
    FlOk μ (setF z c R H F) (T6 c x y g A2 A3 w2 w3 z2 z3) := by
  intro k N m h u v hp hq hj O nu nv
  unfold setF at h
  obtain ⟨m1, h, H1⟩ := stepF_ok (P := fun i => T6 c x y g A2 A3 w2 w3 z2 z3 u v hp (T2c.e2 i * hq) (T2c.e3 i * hj)) h (fun h1 i hi h2 => Or.inr (rlF_ok h1 hμ V O i hi h2)) (fun i _ hb => absurd hb (by simp))
  obtain ⟨m2, h, H2⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (mixA_ok h1 hμ hpr V O nu nv HO i hi h2))) H1
  obtain ⟨m3, h, H3⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigJ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H2
  obtain ⟨m4, h, H4⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigQ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H3
  obtain ⟨m5, h, H5⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigF_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H4
  obtain ⟨m6, h, H6⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (by
    obtain ⟨δ2, δ3, la1, la2, la3, S, G⟩ := G
    exact Or.inr ⟨δ2, δ3, la1, la2, la3, S, folF_ok h1 hμ V O G i hi h2⟩)) H5
  rw [Option.some.injEq] at h
  rw [← h]; exact H6

end Kil6

end K40W

#print axioms K40W.kil6
#print axioms K40W.setM_ok
#print axioms K40W.setF_ok

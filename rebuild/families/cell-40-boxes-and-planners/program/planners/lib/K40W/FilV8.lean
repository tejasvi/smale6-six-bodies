import K40W.FilV7

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FilV8` (k40Leaf1, 2026-12-23): the set of tests of `K40W.FilV7` with a sharper test of the relation

`rkF` tests `v ^ 2 R` instead of `R` (`R` = `K40W.relV`): its parts are the smooth products `v^3 hp`, `v^3 hq`, `u^3 hj`, so the registers are sharper next to `v = 0`; **`rkF_ok`** has the statement of `rlF_ok`.
`setN z`, `setG z`: `setM z`, `setF z` with `rkF` for the number 1; **`setN_ok`**, **`setG_ok`**.
-/

namespace K40W

open K40F K40COV PT PT.L35

namespace Flt

variable {A : Type}

/-- **the relation is not 0**, for the four classes, in the form `v ^ 2 R` with the smooth products `v^3 hp`, `v^3 hq`, `u^3 hj` (sharper registers than `rlF`); `d` = classes that are dead already -/
def rkF (c : Fin 6) (R : MR2) (d : ℕ) (N : NR) : Option ℕ :=
  mulF (sP1 c R) N.v2 fun a => mulF (sP2 c R) N.u2 fun b => subF a b fun B => mulF (sP3 c R) N.v2 fun e => subF (sP2 c R) e fun C =>
    mulF N.v3 N.hp fun kp => mulF N.u kp fun k1 => mulF B k1 fun X0 => mulF N.u N.hj fun j1 => mulF B j1 fun j2 => mulF N.u3 N.hj fun tj => mulF C tj fun j3 => addF j2 j3 fun X1 =>
      mulF N.v3 N.hq fun tq => mulF C tq fun X2 => subF X0 X1 fun m => addF X0 X1 fun p =>
        rlC (ddB d 0) true m X2 fun b0 => rlC (ddB d 1) false m X2 fun b1 => rlC (ddB d 2) true p X2 fun b2 => rlC (ddB d 3) false p X2 fun b3 => some (bits b0 b1 b2 b3)

section Snd

variable {c : Fin 6} {R : MR2} {N : NR} {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 : ℂ}

/-- **the test of the relation at a point of a node** -/
theorem rkF_ok {d m : ℕ} (h : rkF c R d N = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) {u v hp hq hj : ℂ}
    (O : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) :
    ∀ i < 4, m.testBit i = true → relV (ccOf c x y w2 w3 z2 z3 A2 A3) u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) ≠ 0 := by
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  generalize hC : ccOf c x y w2 w3 z2 z3 A2 A3 = C
  unfold rkF at h
  obtain ⟨a, h, A1⟩ := mulH h
  obtain ⟨b, h, A2'⟩ := mulH h
  obtain ⟨B, h, A3'⟩ := subH h
  obtain ⟨e, h, A4⟩ := mulH h
  obtain ⟨C', h, A5⟩ := subH h
  obtain ⟨kp, h, A6⟩ := mulH h
  obtain ⟨k1, h, A7⟩ := mulH h
  obtain ⟨X0, h, A8⟩ := mulH h
  obtain ⟨j1, h, A9⟩ := mulH h
  obtain ⟨j2, h, A10⟩ := mulH h
  obtain ⟨tj, h, A11⟩ := mulH h
  obtain ⟨j3, h, A12⟩ := mulH h
  obtain ⟨X1, h, A13⟩ := addH h
  obtain ⟨tq, h, A14⟩ := mulH h
  obtain ⟨X2, h, A15⟩ := mulH h
  obtain ⟨m', h, A16⟩ := subH h
  obtain ⟨p, h, A17⟩ := addH h
  obtain ⟨b0, h, K0⟩ := rlC_ok h
  obtain ⟨b1, h, K1⟩ := rlC_ok h
  obtain ⟨b2, h, K2⟩ := rlC_ok h
  obtain ⟨b3, h, K3⟩ := rlC_ok h
  rw [Option.some.injEq] at h
  have s1 : Ho μ (sP1 c R) (C.Ap * C.Aj) := by rw [← hC]; exact sP1_ok hU V c
  have s2 : Ho μ (sP2 c R) (C.Ap * C.Aq) := by rw [← hC]; exact sP2_ok hU V c
  have s3 : Ho μ (sP3 c R) (C.Aq * C.Aj) := by rw [← hC]; exact sP3_ok hU V c
  have o1 : Ho μ N.u u := O.u
  have o3 : Ho μ N.u2 (u ^ 2) := O.u2
  have o4 : Ho μ N.v2 (v ^ 2) := O.v2
  have o5 : Ho μ N.hp hp := O.hp
  have o6 : Ho μ N.hq hq := O.hq
  have o7 : Ho μ N.hj hj := O.hj
  have o8 : Ho μ N.u3 (u ^ 3) := O.u3
  have o9 : Ho μ N.v3 (v ^ 3) := O.v3
  have kB := A3' hμ (A1 hμ s1 o4) (A2' hμ s2 o3)
  have kC := A5 hμ s2 (A4 hμ s3 o4)
  have x0 := A8 hμ kB (A7 hμ o1 (A6 hμ o9 o5))
  have x1 := A13 hμ (A10 hμ kB (A9 hμ o1 o7)) (A12 hμ kC (A11 hμ o8 o7))
  have x2 := A15 hμ kC (A14 hμ o9 o6)
  have xm := A16 hμ x0 x1
  have xp := A17 hμ x0 x1
  obtain ⟨t0, t1, t2, t3⟩ := bits_ok b0 b1 b2 b3
  have s0 : T2c.e2 0 = sgn true ∧ T2c.e2 2 = sgn true ∧ T2c.e2 1 = sgn false ∧ T2c.e2 3 = sgn false ∧ T2c.e3 0 = 1 ∧ T2c.e3 1 = 1 ∧ T2c.e3 2 = -1 ∧ T2c.e3 3 = -1 := by
    unfold T2c.e2 T2c.e3 sgn; norm_num
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := s0
  rw [← h]
  refine T2c.lt4 ?_ ?_ ?_ ?_
  · intro hi; rw [t0] at hi; rw [u1, u5]; have := K0 hi hμ xm x2; intro h0; apply this; unfold relV at h0; linear_combination v ^ 2 * h0
  · intro hi; rw [t1] at hi; rw [u3, u6]; have := K1 hi hμ xm x2; intro h0; apply this; unfold relV at h0; linear_combination v ^ 2 * h0
  · intro hi; rw [t2] at hi; rw [u2, u7]; have := K2 hi hμ xp x2; intro h0; apply this; unfold relV at h0; linear_combination v ^ 2 * h0
  · intro hi; rw [t3] at hi; rw [u4, u8]; have := K3 hi hμ xp x2; intro h0; apply this; unfold relV at h0; linear_combination v ^ 2 * h0

/-- **the tests of the set `z` without the fold** -/
def setN (z : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  stepF (ddB z 0) (fun d => rkF c R d N) d 0 fun m => stepF (ddB z 1) (fun d => mixA c R H d N) d m fun m => stepF (ddB z 2) (fun d => bigJ c R H d N) d m fun m => stepF (ddB z 3) (fun d => bigQ c R H d N) d m fun m =>
    stepF (ddB z 4) (fun d => bigF c R H d N) d m fun m => some m

/-- **the tests of the set `z`** -/
def setG (z : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : FC) (d : ℕ) (N : NR) : Option ℕ :=
  stepF (ddB z 0) (fun d => rkF c R d N) d 0 fun m => stepF (ddB z 1) (fun d => mixA c R H d N) d m fun m => stepF (ddB z 2) (fun d => bigJ c R H d N) d m fun m => stepF (ddB z 3) (fun d => bigQ c R H d N) d m fun m =>
    stepF (ddB z 4) (fun d => bigF c R H d N) d m fun m => stepF (ddB z 5) (fun d => folF c R F d N) d m fun m => some m

end Snd

end Flt

open Flt

section Kil8

variable {c : Fin 6} {x y s g : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 : ℂ}

/-- **the set without the fold is right at a point** -/
theorem setN_ok {z : ℕ} {R : MR2} {H : HNum} {μ : ℕ → ℂ} (hx : 0 < x) (hy : 0 < y) (hg : 0 ≤ g) (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3)
    (HO : H.Ok (x + y + x * y) (1 + x + y) g) : FlOk μ (setN z c R H) (T6 c x y g A2 A3 w2 w3 z2 z3) := by
  intro k N m h u v hp hq hj O nu nv
  unfold setN at h
  obtain ⟨m1, h, H1⟩ := stepF_ok (P := fun i => T6 c x y g A2 A3 w2 w3 z2 z3 u v hp (T2c.e2 i * hq) (T2c.e3 i * hj)) h (fun h1 i hi h2 => Or.inr (rkF_ok h1 hμ V O i hi h2)) (fun i _ hb => absurd hb (by simp))
  obtain ⟨m2, h, H2⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (mixA_ok h1 hμ hpr V O nu nv HO i hi h2))) H1
  obtain ⟨m3, h, H3⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigJ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H2
  obtain ⟨m4, h, H4⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigQ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H3
  obtain ⟨m5, h, H5⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigF_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H4
  rw [Option.some.injEq] at h
  rw [← h]; exact H5

/-- **the set is right at a point** -/
theorem setG_ok {z : ℕ} {R : MR2} {H : HNum} {F : FC} {μ : ℕ → ℂ} (hx : 0 < x) (hy : 0 < y) (hg : 0 ≤ g) (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3)
    (HO : H.Ok (x + y + x * y) (1 + x + y) g) (G : ∃ δ2 δ3 la1 la2 la3 : ℂ, FS (x : ℂ) (y : ℂ) A2 A3 δ2 δ3 la1 la2 la3 ∧ F.Ok μ (ccOf c x y w2 w3 z2 z3 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3)) :
    FlOk μ (setG z c R H F) (T6 c x y g A2 A3 w2 w3 z2 z3) := by
  intro k N m h u v hp hq hj O nu nv
  unfold setG at h
  obtain ⟨m1, h, H1⟩ := stepF_ok (P := fun i => T6 c x y g A2 A3 w2 w3 z2 z3 u v hp (T2c.e2 i * hq) (T2c.e3 i * hj)) h (fun h1 i hi h2 => Or.inr (rkF_ok h1 hμ V O i hi h2)) (fun i _ hb => absurd hb (by simp))
  obtain ⟨m2, h, H2⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (mixA_ok h1 hμ hpr V O nu nv HO i hi h2))) H1
  obtain ⟨m3, h, H3⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigJ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H2
  obtain ⟨m4, h, H4⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigQ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H3
  obtain ⟨m5, h, H5⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigF_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H4
  obtain ⟨m6, h, H6⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (by
    obtain ⟨δ2, δ3, la1, la2, la3, S, G⟩ := G
    exact Or.inr ⟨δ2, δ3, la1, la2, la3, S, folF_ok h1 hμ V O G i hi h2⟩)) H5
  rw [Option.some.injEq] at h
  rw [← h]; exact H6

end Kil8

end K40W

#print axioms K40W.Flt.rkF_ok
#print axioms K40W.setN_ok
#print axioms K40W.setG_ok

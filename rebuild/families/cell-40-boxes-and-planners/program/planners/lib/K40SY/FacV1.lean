import K40SY.NearJ1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.FacV1` (k40Leaf1, 2026-12-24): Newton steps for the quartic of the rows BY FACTORS

`P(w) = (k0 + K2 w)^2 (w^2 + x^3) + y^3 K3^2 w^2`. At a root both terms are of the size `y^3`, and `k0 + K2 w = - K3 w3` is small; the sums with the coefficients `c4 .. c0` (terms of size 1 to 3) lose that, and the rest of `w2` stops at
(error of the value) / `|P'|`, about `.0003` where two solutions are near each other, on boxes of any size. By factors the value has an error of about `1e-9`.
* `stepL`, `stepL_ok`: one step `w - P / P'` with the registers of `1 / P'`, of half the second and a sixth of the third derivative (conclusion as `SCLeaf1.K40Q.Sh.stepF_ok`); `nwL`, `nwL_ok`: `n` steps (as `K40SY.nwR`);
* `facF`: the registers of the factors on a box; **`polL`, `polL_ok`**: a register that holds `w2` is improved by `n` steps, started from its own polynomial and rest; `wfL`, **`wL_rg`**: any program for the register of `w2` followed by `n` such steps.
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE K40G RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

section Fac

variable {A : Type}

/-- one Newton step for `(k0 + k2 w)^2 (w^2 + x3) + M w^2`; `k22 = k2^2` -/
def stepL (k0 k2 k22 x3 M w : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  mulF k2 w fun h1 => addF k0 h1 fun L => mulF w w fun ww => addF ww x3 fun S => mulF L L fun LL => mulF LL S fun t1 => mulF M ww fun t2 => addF t1 t2 fun pw =>
  mulF L k2 fun Lk => mulF Lk S fun e1 => mulF LL w fun e2 => mulF M w fun e3 => addF e1 e2 fun e4 => addF e4 e3 fun e5 => addF e5 e5 fun dp =>
  invF dp fun ig => mulF pw ig fun u => subF w u fun W =>
  mulF k22 S fun f1 => mulF Lk w fun f2 => addF f2 f2 fun f3 => addF f3 f3 fun f4 => addF f1 f4 fun f5 => addF f5 LL fun f6 => addF f6 M fun p2 =>
  mulF k22 w fun g1 => addF g1 Lk fun g2 => addF g2 g2 fun p3 => K W ig p2 p3

/-- the registers of the factors, and the coefficients they stand for -/
structure FacH {P : Type} (μ : P → ℕ → ℂ) (k0 k2 k22 x3 M : FR) (C4 C3 C2 C1 C0 : P → ℂ) : Prop where
  h4 : HolF μ k22 C4
  ex : ∃ K0 K2 X3 MM : P → ℂ, HolF μ k0 K0 ∧ HolF μ k2 K2 ∧ HolF μ x3 X3 ∧ HolF μ M MM ∧ ∀ p, C4 p = K2 p * K2 p ∧ C3 p = K0 p * K2 p + K0 p * K2 p ∧
    C2 p = K0 p * K0 p + X3 p * (K2 p * K2 p) + MM p ∧ C1 p = X3 p * (K0 p * K2 p) + X3 p * (K0 p * K2 p) ∧ C0 p = X3 p * (K0 p * K0 p)

theorem stepL_ok {k0 k2 k22 x3 M w : FR} {K : FR → FR → FR → FR → Option A} {r : A} (h : stepL k0 k2 k22 x3 M w K = some r) :
    ∃ W ig p2 p3 : FR, K W ig p2 p3 = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 a : P → ℂ, FacH μ k0 k2 k22 x3 M C4 C3 C2 C1 C0 → HolF μ w a →
      (∀ p, qd (C4 p) (C3 p) (C2 p) (C1 p) (a p) ≠ 0) ∧ HolF μ ig (fun p => (qd (C4 p) (C3 p) (C2 p) (C1 p) (a p))⁻¹) ∧
      HolF μ W (fun p => a p - SCLeaf1.K40Q.Sh.qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (a p) * (qd (C4 p) (C3 p) (C2 p) (C1 p) (a p))⁻¹) ∧
      HolF μ p2 (fun p => q2 (C4 p) (C3 p) (C2 p) (a p)) ∧ HolF μ p3 (fun p => q3 (C4 p) (C3 p) (a p)) := by
  unfold stepL at h
  obtain ⟨h1, h, H1⟩ := mulF_ok h
  obtain ⟨L, h, H2⟩ := addF_ok h
  obtain ⟨ww, h, H3⟩ := mulF_ok h
  obtain ⟨S, h, H4⟩ := addF_ok h
  obtain ⟨LL, h, H5⟩ := mulF_ok h
  obtain ⟨t1, h, H6⟩ := mulF_ok h
  obtain ⟨t2, h, H7⟩ := mulF_ok h
  obtain ⟨pw, h, H8⟩ := addF_ok h
  obtain ⟨Lk, h, H9⟩ := mulF_ok h
  obtain ⟨e1, h, H10⟩ := mulF_ok h
  obtain ⟨e2, h, H11⟩ := mulF_ok h
  obtain ⟨e3, h, H12⟩ := mulF_ok h
  obtain ⟨e4, h, H13⟩ := addF_ok h
  obtain ⟨e5, h, H14⟩ := addF_ok h
  obtain ⟨dp, h, H15⟩ := addF_ok h
  obtain ⟨ig, h, H16⟩ := invF_ok h
  obtain ⟨u, h, H17⟩ := mulF_ok h
  obtain ⟨W, h, H18⟩ := subF_ok h
  obtain ⟨f1, h, H19⟩ := mulF_ok h
  obtain ⟨f2, h, H20⟩ := mulF_ok h
  obtain ⟨f3, h, H21⟩ := addF_ok h
  obtain ⟨f4, h, H22⟩ := addF_ok h
  obtain ⟨f5, h, H23⟩ := addF_ok h
  obtain ⟨f6, h, H24⟩ := addF_ok h
  obtain ⟨p2, h, H25⟩ := addF_ok h
  obtain ⟨g1, h, H26⟩ := mulF_ok h
  obtain ⟨g2, h, H27⟩ := addF_ok h
  obtain ⟨p3, h, H28⟩ := addF_ok h
  refine ⟨W, ig, p2, p3, h, fun μ hμ C4 C3 C2 C1 C0 a G Ga => ?_⟩
  obtain ⟨g4, K0, K2, X3, MM, G0, G2, GX, GM, E⟩ := G
  have s1 := H1 μ hμ _ _ G2 Ga
  have s2 := H2 μ hμ _ _ G0 s1
  have s3 := H3 μ hμ _ _ Ga Ga
  have s4 := H4 μ hμ _ _ s3 GX
  have s5 := H5 μ hμ _ _ s2 s2
  have s6 := H6 μ hμ _ _ s5 s4
  have s7 := H7 μ hμ _ _ GM s3
  have s8 := H8 μ hμ _ _ s6 s7
  have s9 := H9 μ hμ _ _ s2 G2
  have s10 := H10 μ hμ _ _ s9 s4
  have s11 := H11 μ hμ _ _ s5 Ga
  have s12 := H12 μ hμ _ _ GM Ga
  have s13 := H13 μ hμ _ _ s10 s11
  have s14 := H14 μ hμ _ _ s13 s12
  have s15 := (H15 μ hμ _ _ s14 s14).congr (g := fun p => qd (C4 p) (C3 p) (C2 p) (C1 p) (a p)) fun p => by
    obtain ⟨q4, q3', q2', q1, q0⟩ := E p; unfold qd; rw [q4, q3', q2', q1]; ring
  have s8' := s8.congr (g := fun p => SCLeaf1.K40Q.Sh.qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (a p)) fun p => by
    obtain ⟨q4, q3', q2', q1, q0⟩ := E p; unfold SCLeaf1.K40Q.Sh.qv; rw [q4, q3', q2', q1, q0]; ring
  obtain ⟨n0, s16⟩ := H16 μ hμ _ s15
  have s17 := H17 μ hμ _ _ s8' s16
  have s18 := H18 μ hμ _ _ Ga s17
  have s19 := H19 μ hμ _ _ g4 s4
  have s20 := H20 μ hμ _ _ s9 Ga
  have s21 := H21 μ hμ _ _ s20 s20
  have s22 := H22 μ hμ _ _ s21 s21
  have s23 := H23 μ hμ _ _ s19 s22
  have s24 := H24 μ hμ _ _ s23 s5
  have s25 := H25 μ hμ _ _ s24 GM
  have s26 := H26 μ hμ _ _ g4 Ga
  have s27 := H27 μ hμ _ _ s26 s9
  have s28 := H28 μ hμ _ _ s27 s27
  refine ⟨n0, s16, s18, s25.congr fun p => ?_, s28.congr fun p => ?_⟩
  · obtain ⟨q4, q3', q2', q1, q0⟩ := E p; unfold q2; rw [q4, q3', q2']; ring
  · obtain ⟨q4, q3', q2', q1, q0⟩ := E p; unfold q3; rw [q4, q3']; ring

/-- `n` Newton steps by factors with pure restarts (as `nwR`) -/
def nwL (k0 k2 k22 x3 M : FR) (QE : ℕ) : ℕ → FR → ℕ → (FR → ℕ → Option A) → Option A
  | 0, w, en, K => K w en
  | n + 1, w, en, K => stepL k0 k2 k22 x3 M w fun W ig p2 p3 => subF W w fun D =>
      frc (itD ig p2 p3 k22 QE (supE D QE) 12 en) fun x => frc (errB ig p2 p3 k22 x QE + restE W QE) fun en' => nwL k0 k2 k22 x3 M QE n (purF W) en' K

theorem nwL_ok {k0 k2 k22 x3 M : FR} {QE : ℕ} : ∀ (n : ℕ) {w : FR} {en : ℕ} {K : FR → ℕ → Option A} {r : A},
    nwL k0 k2 k22 x3 M QE n w en K = some r → ∃ (W : FR) (en' : ℕ), K W en' = some r ∧
      ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 a w2 : P → ℂ,
        FacH μ k0 k2 k22 x3 M C4 C3 C2 C1 C0 → HolF μ w a →
        (∀ p, SCLeaf1.K40Q.Sh.qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (w2 p) = 0) → (∀ p, ‖w2 p - a p‖ * 2 ^ QE ≤ en) →
        ∃ N : P → ℂ, HolF μ W N ∧ ∀ p, ‖w2 p - N p‖ * 2 ^ QE ≤ en'
  | 0, w, en, K, r, h => ⟨w, en, h, fun _ _ _ _ _ _ _ a _ _ Ga _ hb => ⟨a, Ga, hb⟩⟩
  | n + 1, w, en, K, r, h => by
      unfold nwL at h
      obtain ⟨W, ig, p2, p3, h, H⟩ := stepL_ok h
      obtain ⟨D, h, HD⟩ := subF_ok h
      have h' : nwL k0 k2 k22 x3 M QE n (purF W) (errB ig p2 p3 k22 (itD ig p2 p3 k22 QE (supE D QE) 12 en) QE + restE W QE) K = some r := h
      obtain ⟨W', en', hK, H'⟩ := nwL_ok n h'
      refine ⟨W', en', hK, fun μ hμ C4 C3 C2 C1 C0 a w2 GH Ga hw hb => ?_⟩
      obtain ⟨n0, gi, gW, g2, g3⟩ := H μ hμ C4 C3 C2 C1 C0 a GH Ga
      have gD := HD μ hμ _ _ gW Ga
      obtain ⟨g, Gg, hg⟩ := purF_ok gW
      refine H' μ hμ C4 C3 C2 C1 C0 g w2 GH Gg hw fun p => ?_
      have ne := newton_err (hw p) (n0 p)
      have tg := tot (hμ p) (gi p).1 (by norm_num)
      have t2 := tot (hμ p) (g2 p).1 (by norm_num)
      have t3 := tot (hμ p) (g3 p).1 (by norm_num)
      have t4 := tot (hμ p) (GH.h4 p).1 (by norm_num)
      have tD := tot (hμ p) (gD p).1 (by norm_num)
      have eb (x : ℕ) (hx : ‖w2 p - a p‖ * 2 ^ QE ≤ x) := errB_ge (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) tg t2 t3 t4 hx
      set N1 := a p - SCLeaf1.K40Q.Sh.qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (a p) * (SCLeaf1.K40Q.Sh.qd (C4 p) (C3 p) (C2 p) (C1 p) (a p))⁻¹ with hN1
      have s0 (x : ℕ) (hx : ‖w2 p - a p‖ * 2 ^ QE ≤ x) : ‖w2 p - N1‖ * 2 ^ QE ≤ (errB ig p2 p3 k22 x QE : ℝ) :=
        (mul_le_mul_of_nonneg_right ne (by positivity)).trans (eb x hx)
      have sD : ‖N1 - a p‖ * 2 ^ QE ≤ (supE D QE : ℝ) := supE_ge QE tD
      have hx : ‖w2 p - a p‖ * 2 ^ QE ≤ ((itD ig p2 p3 k22 QE (supE D QE) 12 en : ℕ) : ℝ) := itD_ok (fun x hx => by
        have tri : ‖w2 p - a p‖ ≤ ‖w2 p - N1‖ + ‖N1 - a p‖ := by
          have := norm_add_le (w2 p - N1) (N1 - a p)
          rwa [sub_add_sub_cancel] at this
        have k := mul_le_mul_of_nonneg_right tri (by positivity : (0 : ℝ) ≤ 2 ^ QE)
        have k2 := s0 x hx
        push_cast
        linarith) 12 en (hb p)
      have s1 := s0 _ hx
      have s2 : ‖N1 - g p‖ * 2 ^ W.q ≤ ((Nat.shiftRight W.m 320 : ℕ) : ℝ) := hg p
      have s3 : ‖N1 - g p‖ * 2 ^ QE ≤ (restE W QE : ℝ) := by
        have d := div_le_succ (Nat.shiftRight W.m 320 * 2 ^ QE) (2 ^ W.q) (by positivity)
        have e : ‖N1 - g p‖ * 2 ^ QE ≤ ((Nat.shiftRight W.m 320 : ℕ) : ℝ) * 2 ^ QE / 2 ^ W.q := by
          rw [le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right s2 (by positivity : (0 : ℝ) ≤ 2 ^ QE)
          linarith
        unfold restE
        push_cast at d ⊢
        linarith
      have tri : ‖w2 p - g p‖ ≤ ‖w2 p - N1‖ + ‖N1 - g p‖ := by
        have := norm_add_le (w2 p - N1) (N1 - g p)
        rwa [sub_add_sub_cancel] at this
      have k := mul_le_mul_of_nonneg_right tri (by positivity : (0 : ℝ) ≤ 2 ^ QE)
      push_cast
      linarith

/-! ## the factors on a box -/

/-- `k0`, `K2`, `K2^2`, `x^3`, `y^3 K3^2` (as `SCLeaf1.K40Q.Sh.coefF`) -/
def facF (B : MBox) (b2 b3 : Bool) (K : FR → FR → FR → FR → FR → Option A) : Option A :=
  coF B.k1 B.i1 tF1 fun rX => coF B.k2 B.i2 tF2 fun rY => coF B.k3 B.i3 tF3 fun rS =>
  mulF rX rX fun rx => mulF rY rY fun ry => mulF rx rx fun rxx => mulF rxx rx fun rx3 => mulF ry ry fun ryy => mulF ryy ry fun ry3 =>
  cstF 0 0 1 0 0 fun rI => mulF rI rS fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
  mulF (selF b2 kk kb) (selF b2 kk kb) fun k22 => mulF (selF b3 kk kb) (selF b3 kk kb) fun K33 => mulF ry3 K33 fun M => K kk (selF b2 kk kb) k22 rx3 M

theorem facF_ok {B : MBox} {b2 b3 : Bool} {K : FR → FR → FR → FR → FR → Option A} {r : A} (h : facF B b2 b3 K = some r) :
    ∃ k0 k2 k22 x3 M : FR, K k0 k2 k22 x3 M = some r ∧ ∀ {P : Type} (π : P → Pnt),
      FacH (fun p => (π p).mu) k0 k2 k22 x3 M (fun p => C4f B b2 (π p)) (fun p => C3f B b2 (π p)) (fun p => C2f B b2 b3 (π p)) (fun p => C1f B b2 (π p)) (fun p => C0f B (π p)) := by
  unfold facF at h
  obtain ⟨X, h, HX⟩ := coF_ok h
  obtain ⟨Y, h, HY⟩ := coF_ok h
  obtain ⟨s, h, HS⟩ := coF_ok h
  obtain ⟨x, h, H1⟩ := mulF_ok h
  obtain ⟨y1, h, H2⟩ := mulF_ok h
  obtain ⟨xx, h, H3⟩ := mulF_ok h
  obtain ⟨x3, h, H4⟩ := mulF_ok h
  obtain ⟨yy, h, H5⟩ := mulF_ok h
  obtain ⟨y3, h, H6⟩ := mulF_ok h
  obtain ⟨I, h, H7⟩ := cstF_ok h
  obtain ⟨iS, h, H8⟩ := mulF_ok h
  obtain ⟨kp, h, H9⟩ := addF_ok h
  obtain ⟨km, h, H10⟩ := subF_ok h
  obtain ⟨kk, h, H11⟩ := mulF_ok h
  obtain ⟨kb, h, H12⟩ := mulF_ok h
  obtain ⟨k22, h, H13⟩ := mulF_ok h
  obtain ⟨k33, h, H14⟩ := mulF_ok h
  obtain ⟨M, h, H15⟩ := mulF_ok h
  refine ⟨kk, _, k22, x3, M, h, fun {P} π => ?_⟩
  have hμ : ∀ p, Mo L35.y ((fun p => (π p).mu) p) := fun p => (π p).mo
  have kX := HX _ hμ (fun p => (π p).t1) (tF1_ok π)
  have kY := HY _ hμ (fun p => (π p).t2) (tF2_ok π)
  have kS := HS _ hμ (fun p => (π p).t3) (tF3_ok π)
  have k1 := H1 _ hμ _ _ kX kX
  have k2 := H2 _ hμ _ _ kY kY
  have k4 := H4 _ hμ _ _ (H3 _ hμ _ _ k1 k1) k1
  have k6 := H6 _ hμ _ _ (H5 _ hμ _ _ k2 k2) k2
  have eI : cstV 0 0 1 0 0 = Complex.I := by unfold cstV; push_cast; ring
  have k8 := H8 _ hμ _ _ (H7 _ hμ) kS
  have k9 := H9 _ hμ _ _ (oneF_ok hμ) k8
  have k10 := H10 _ hμ _ _ (oneF_ok hμ) k8
  have k11 : HolF (fun p => (π p).mu) kk (fun p => kapP (B.S (π p)) ^ 2) := (H11 _ hμ _ _ k9 k9).congr fun p => by rw [eI]; unfold kapP MBox.S; ring
  have k12 : HolF (fun p => (π p).mu) kb (fun p => kapM (B.S (π p)) ^ 2) := (H12 _ hμ _ _ k10 k10).congr fun p => by rw [eI]; unfold kapM MBox.S; ring
  have sel (b : Bool) : HolF (fun p => (π p).mu) (selF b kk kb) (fun p => Kc b (B.S (π p))) := by cases b; exacts [k12, k11]
  have k13 := H13 _ hμ _ _ (sel b2) (sel b2)
  have k14 := H14 _ hμ _ _ (sel b3) (sel b3)
  have k15 := H15 _ hμ _ _ k6 k14
  refine ⟨k13, fun p => kapP (B.S (π p)) ^ 2, fun p => Kc b2 (B.S (π p)), _, _, k11, sel b2, k4, k15, fun p => ⟨rfl, rfl, ?_, ?_, ?_⟩⟩
  · unfold C2f C4f MBox.X MBox.Y; push_cast; ring
  · unfold C1f MBox.X; push_cast; ring
  · unfold C0f MBox.X; push_cast; ring

/-- **`n` steps for a register `W0` of `w2`**, from its own polynomial and rest -/
def polL (b2 b3 : Bool) (n : ℕ) (B : MBox) (W0 : FR) (K : FR → Option A) : Option A :=
  facF B b2 b3 fun k0 k2 k22 x3 M => nwL k0 k2 k22 x3 M 64 n (purF W0) (restE W0 64) fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K

theorem polL_ok {b2 b3 : Bool} {n : ℕ} {B : MBox} {W0 : FR} {K : FR → Option A} {r : A} (h : polL b2 b3 n B W0 K = some r) : ∃ W : FR, K W = some r ∧
    ∀ {P : Type} (π : P → Pnt) (w2 w3 : P → ℂ), HolF (fun p => (π p).mu) W0 w2 → (∀ p, RowL (kapP (B.S (π p)) ^ 2) (Kc b2 (B.S (π p))) (Kc b3 (B.S (π p))) (w2 p) (w3 p)) →
      (∀ p, RowC ((B.X (π p) ^ 2 : ℝ) : ℂ) ((B.Y (π p) ^ 2 : ℝ) : ℂ) (w2 p) (w3 p)) → HolF (fun p => (π p).mu) W w2 := by
  unfold polL at h
  obtain ⟨k0, k2, k22, x3, M, h, HF⟩ := facF_ok h
  obtain ⟨W, en, h, HN⟩ := nwL_ok _ h
  obtain ⟨Wf, hK, HSl⟩ := slkF_ok h
  refine ⟨Wf, hK, fun π w2 w3 hw hL hC => ?_⟩
  have hμ : ∀ p, Mo L35.y ((fun p => (π p).mu) p) := fun p => (π p).mo
  obtain ⟨g, Gg, hg⟩ := purF_ok hw
  have hb : ∀ p, ‖w2 p - g p‖ * 2 ^ 64 ≤ ((restE W0 64 : ℕ) : ℝ) := fun p => by
    have s2 := hg p
    have d := div_le_succ (Nat.shiftRight W0.m 320 * 2 ^ 64) (2 ^ W0.q) (by positivity)
    have e : ‖w2 p - g p‖ * 2 ^ 64 ≤ ((Nat.shiftRight W0.m 320 : ℕ) : ℝ) * 2 ^ 64 / 2 ^ W0.q := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right s2 (by positivity : (0 : ℝ) ≤ 2 ^ 64)
      linarith
    unfold restE
    push_cast at d ⊢
    linarith
  obtain ⟨N, GN, hN⟩ := HN _ hμ _ _ _ _ _ _ w2 (HF π) Gg (fun p => rows_qv (hL p) (hC p)) hb
  exact HSl _ hμ N w2 GN fun q => by
    have t := hN q
    have e2 : (en : ℝ) * 2 ^ W.q / 2 ^ 64 ≤ ((en * 2 ^ W.q / 2 ^ 64 + 1 : ℕ) : ℝ) := by
      have := div_le_succ (en * 2 ^ W.q) (2 ^ 64) (by positivity)
      push_cast at this ⊢
      linarith
    have t' : ‖w2 q - N q‖ * 2 ^ W.q ≤ (en : ℝ) * 2 ^ W.q / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right t (by positivity : (0 : ℝ) ≤ 2 ^ W.q)
      linarith
    linarith

end Fac

/-- **a program for the register of `w2` followed by `n` steps by factors** -/
def wfL {A : Type} (b2 b3 : Bool) (n : ℕ) (B : MBox) (wf : (FR → Option A) → Option A) (K : FR → Option A) : Option A := wf fun W0 => polL b2 b3 n B W0 K

theorem wL_rg {A : Type} {b2 b3 : Bool} {P : Cnd} {B : MBox} {wf : (FR → Option A) → Option A} (h : RgOk b2 b3 P B wf) (n : ℕ) : RgOk b2 b3 P B (wfL b2 b3 n B wf) := by
  intro K r hr
  obtain ⟨W0, h1, H⟩ := h _ _ hr
  obtain ⟨W, h2, HW⟩ := polL_ok h1
  refine ⟨W, h2, fun p w2 w3 hL hC hP => ?_⟩
  exact HW (P := Unit) (fun _ => p) (fun _ => w2) (fun _ => w3) (fun _ => H p w2 w3 hL hC hP) (fun _ => hL) (fun _ => hC) ()

end K40SY

#print axioms K40SY.stepL_ok
#print axioms K40SY.nwL_ok
#print axioms K40SY.polL_ok
#print axioms K40SY.wL_rg

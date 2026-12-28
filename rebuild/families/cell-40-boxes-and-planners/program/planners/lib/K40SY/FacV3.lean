import K40SY.FacV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.FacV3` (k40Leaf1, 2026-12-24; written by py/mk_fac3_v1.py): the start "nearest" with the value of the quartic by factors

Where two roots are only .005 apart the first bound of the distance, sixteen times `|P(a)| / (|c4| s1 s2 s3)`, was as large as that distance, because the value of the quartic had an error of `1e-5` (`K40SY.nearQ`, five coefficients); the polynomials themselves are exact to about `1e-6` there. By factors the value has an error of about `1e-9`.
* `stepG`, `stepG_ok`: value, derivative, half the second and a sixth of the third derivative by factors; **`nearL`, `nearL_ok`**: as `nearQ`, `nearQ_ok`; `wLr`, `wLr_ok`, `tubL`, `tubL_ok`: the register, `m` steps by factors after the distance is known;
* **`wT14`, `wT14_ok`**: the register for the start `S : SN`: `tubL` with two steps; only if its rest is not below `2 ^ -17`, the better one of it and of `wT13`;
* **`wB`, `wB_ok`**: `wA` with `wT14` for the start "nearest".
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE K40G RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

section Prg

variable {A : Type}

/-- value, derivative, half the second and a sixth of the third derivative of `(k0 + k2 w)^2 (w^2 + x3) + M w^2` at `w` -/
def stepG (k0 k2 k22 x3 M w : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  mulF k2 w fun h1 => addF k0 h1 fun L => mulF w w fun ww => addF ww x3 fun S => mulF L L fun LL => mulF LL S fun t1 => mulF M ww fun t2 => addF t1 t2 fun pw =>
  mulF L k2 fun Lk => mulF Lk S fun e1 => mulF LL w fun e2 => mulF M w fun e3 => addF e1 e2 fun e4 => addF e4 e3 fun e5 => addF e5 e5 fun dp =>
  mulF k22 S fun f1 => mulF Lk w fun f2 => addF f2 f2 fun f3 => addF f3 f3 fun f4 => addF f1 f4 fun f5 => addF f5 LL fun f6 => addF f6 M fun p2 =>
  mulF k22 w fun g1 => addF g1 Lk fun g2 => addF g2 g2 fun p3 => K pw dp p2 p3

theorem stepG_ok {k0 k2 k22 x3 M w : FR} {K : FR → FR → FR → FR → Option A} {r : A} (h : stepG k0 k2 k22 x3 M w K = some r) :
    ∃ pw dp p2 p3 : FR, K pw dp p2 p3 = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 a : P → ℂ, FacH μ k0 k2 k22 x3 M C4 C3 C2 C1 C0 → HolF μ w a →
      HolF μ pw (fun p => (((C4 p * a p + C3 p) * a p + C2 p) * a p + C1 p) * a p + C0 p) ∧ HolF μ dp (fun p => 4 * C4 p * a p ^ 3 + 3 * C3 p * a p ^ 2 + 2 * C2 p * a p + C1 p) ∧
      HolF μ p2 (fun p => 6 * C4 p * a p ^ 2 + 3 * C3 p * a p + C2 p) ∧ HolF μ p3 (fun p => 4 * C4 p * a p + C3 p) := by
  unfold stepG at h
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
  refine ⟨pw, dp, p2, p3, h, fun μ hμ C4 C3 C2 C1 C0 a G Ga => ?_⟩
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
  have s15 := (H15 μ hμ _ _ s14 s14).congr (g := fun p => 4 * C4 p * a p ^ 3 + 3 * C3 p * a p ^ 2 + 2 * C2 p * a p + C1 p) fun p => by
    obtain ⟨q4, q3', q2', q1, q0⟩ := E p; rw [q4, q3', q2', q1]; ring
  have s8' := s8.congr (g := fun p => (((C4 p * a p + C3 p) * a p + C2 p) * a p + C1 p) * a p + C0 p) fun p => by
    obtain ⟨q4, q3', q2', q1, q0⟩ := E p; rw [q4, q3', q2', q1, q0]; ring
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
  refine ⟨s8', s15, s25.congr fun p => ?_, s28.congr fun p => ?_⟩
  · obtain ⟨q4, q3', q2', q1, q0⟩ := E p; rw [q4, q3', q2']; ring
  · obtain ⟨q4, q3', q2', q1, q0⟩ := E p; rw [q4, q3']; ring

/-- **the distance of the root nearest to `a`** (as `nearQ`, the value and the derivatives by factors) -/
def nearL (k0 k2 k22 x3 M a b1 b2 b3 : FR) (K : ℕ → Option A) : Option A :=
  stepG k0 k2 k22 x3 M a fun pw dp p2 p3 => subG a b1 fun d1 => subG a b2 fun d2 => subG a b3 fun d3 =>
  mulF d1 d2 fun x12 => mulF x12 d3 fun x123 => mulF d1 d3 fun x13 => mulF d2 d3 fun x23 => addG x12 x13 fun y1 => addG y1 x23 fun y2 => addG d1 d2 fun z1 => addG z1 d3 fun z2 =>
  mulF k22 x123 fun f1 => mulF k22 y2 fun f2 => mulF k22 z2 fun f3 => subG f1 dp fun e1 => subG f2 p2 fun e2 => subG f3 p3 fun e3 =>
  frc (supE pw 64) fun R => frc (supE e1 64) fun E1 => frc (supE e2 64) fun E2 => frc (supE e3 64) fun E3 => frc (lowE k22 64) fun c => frc (lowE d1 64) fun s1 => frc (lowE d2 64) fun s2 => frc (lowE d3 64) fun s3 =>
  onlyIf (nrc c E1 E2 E3 s1 s2 s3) (frc (nr0 c R s1 s2 s3) fun x0 => frc (nr2 c R E1 E2 E3 s1 s2 s3 48 x0) fun x1 => frc (nr1 c R E1 E2 E3 s1 s2 s3 x1) fun x2 => frc (nr1 c R E1 E2 E3 s1 s2 s3 x2) K)

theorem nearL_ok {k0 k2 k22 x3 M a b1 b2 b3 : FR} {K : ℕ → Option A} {r : A} (h : nearL k0 k2 k22 x3 M a b1 b2 b3 K = some r) : ∃ x : ℕ, K x = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 fa f1 f2 f3 w : P → ℂ, FacH μ k0 k2 k22 x3 M C4 C3 C2 C1 C0 →
      HolF μ a fa → HolF μ b1 f1 → HolF μ b2 f2 → HolF μ b3 f3 → (∀ p, SCLeaf1.K40Q.Sh.qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (w p) = 0) →
      (∀ p, ‖w p - fa p‖ ≤ ‖w p - f1 p‖ ∧ ‖w p - fa p‖ ≤ ‖w p - f2 p‖ ∧ ‖w p - fa p‖ ≤ ‖w p - f3 p‖) → ∀ p, ‖w p - fa p‖ * 2 ^ 64 ≤ (x : ℝ) := by
  unfold nearL at h
  obtain ⟨pw, dp, p2, p3, h, H0⟩ := stepG_ok h
  obtain ⟨d1, h, H1⟩ := subG_ok h
  obtain ⟨d2, h, H2⟩ := subG_ok h
  obtain ⟨d3, h, H3⟩ := subG_ok h
  obtain ⟨x12, h, H4⟩ := mulF_ok h
  obtain ⟨x123, h, H5⟩ := mulF_ok h
  obtain ⟨x13, h, H6⟩ := mulF_ok h
  obtain ⟨x23, h, H7⟩ := mulF_ok h
  obtain ⟨y1, h, H8⟩ := addG_ok h
  obtain ⟨y2, h, H9⟩ := addG_ok h
  obtain ⟨z1, h, H10⟩ := addG_ok h
  obtain ⟨z2, h, H11⟩ := addG_ok h
  obtain ⟨g1, h, H12⟩ := mulF_ok h
  obtain ⟨g2, h, H13⟩ := mulF_ok h
  obtain ⟨g3, h, H14⟩ := mulF_ok h
  obtain ⟨e1, h, H15⟩ := subG_ok h
  obtain ⟨e2, h, H16⟩ := subG_ok h
  obtain ⟨e3, h, H17⟩ := subG_ok h
  rw [frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨hc, h⟩ := onlyIf_ok h
  rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
  refine ⟨_, h, fun {P} μ hμ C4 C3 C2 C1 C0 fa f1 f2 f3 w GH ka kb1 kb2 kb3 hw hn p => ?_⟩
  obtain ⟨s0, s1, s2, s3⟩ := H0 μ hμ _ _ _ _ _ _ GH ka
  have t1 := H1 μ hμ _ _ ka kb1
  have t2 := H2 μ hμ _ _ ka kb2
  have t3 := H3 μ hμ _ _ ka kb3
  have t4 := H4 μ hμ _ _ t1 t2
  have t5 := H5 μ hμ _ _ t4 t3
  have t6 := H6 μ hμ _ _ t1 t3
  have t7 := H7 μ hμ _ _ t2 t3
  have t8 := H8 μ hμ _ _ t4 t6
  have t9 := H9 μ hμ _ _ t8 t7
  have t10 := H10 μ hμ _ _ t1 t2
  have t11 := H11 μ hμ _ _ t10 t3
  have t12 := H12 μ hμ _ _ GH.h4 t5
  have t13 := H13 μ hμ _ _ GH.h4 t9
  have t14 := H14 μ hμ _ _ GH.h4 t11
  have t15 := H15 μ hμ _ _ t12 s1
  have t16 := H16 μ hμ _ _ t13 s2
  have t17 := H17 μ hμ _ _ t14 s3
  have up {x : FR} {f : P → ℂ} (g : HolF μ x f) : ‖f p‖ * 2 ^ 64 ≤ (supE x 64 : ℝ) := supE_ge 64 (tot (hμ p) (g p).1 (by norm_num))
  have lw {x : FR} {f : P → ℂ} (g : HolF μ x f) : ((lowE x 64 : ℕ) : ℝ) ≤ ‖f p‖ * 2 ^ 64 := lowE_le 64 (Miss.lo_le (hμ p) (g p).1 (by norm_num) (g p).2)
  obtain ⟨n1, n2, n3⟩ := hn p
  have tri (b : ℂ) : ‖fa p - b‖ - ‖w p - fa p‖ ≤ ‖w p - b‖ := by
    have := norm_sub_le (w p - b) (w p - fa p)
    rw [sub_sub_sub_cancel_left] at this
    linarith
  have N : NrD (lowE k22 64) (supE pw 64) (supE e1 64) (supE e2 64) (supE e3 64) (lowE d1 64) (lowE d2 64) (lowE d3 64) ‖C4 p‖ ‖(((C4 p * fa p + C3 p) * fa p + C2 p) * fa p + C1 p) * fa p + C0 p‖
      ‖C4 p * ((fa p - f1 p) * (fa p - f2 p) * (fa p - f3 p)) - (4 * C4 p * fa p ^ 3 + 3 * C3 p * fa p ^ 2 + 2 * C2 p * fa p + C1 p)‖
      ‖C4 p * ((fa p - f1 p) * (fa p - f2 p) + (fa p - f1 p) * (fa p - f3 p) + (fa p - f2 p) * (fa p - f3 p)) - (6 * C4 p * fa p ^ 2 + 3 * C3 p * fa p + C2 p)‖
      ‖C4 p * ((fa p - f1 p) + (fa p - f2 p) + (fa p - f3 p)) - (4 * C4 p * fa p + C3 p)‖ ‖w p - fa p‖ ‖w p - f1 p‖ ‖w p - f2 p‖ ‖w p - f3 p‖ ‖fa p - f1 p‖ ‖fa p - f2 p‖ ‖fa p - f3 p‖ := by
    refine ⟨lw GH.h4, up s0, up t15, up t16, up t17, lw t1, lw t2, lw t3, norm_nonneg _, n1, n2, n3, tri _, tri _, tri _, ?_⟩
    have e := congrArg norm (prodE (b1 := f1 p) (b2 := f2 p) (b3 := f3 p) (a := fa p) (hw p))
    rw [norm_mul, norm_mul, norm_mul, norm_mul] at e
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have c0 : 0 < lowE k22 64 := Nat.pos_of_ne_zero fun e => by
    simp only [nrc, Bool.and_eq_true] at hc
    have := Nat.le_of_ble_eq_true hc.1
    rw [e, zero_mul] at this
    omega
  exact nr1_ok N c0 (nr1_ok N c0 (nr2_ok N c0 48 _ (nr0_ok N hc)))

/-- the register of the root nearest to the polynomial `i`; `j1`, `j2`, `j3` = the others -/
def wLr (D : BoxD) (i j1 j2 j3 : Fin 4) (B : MBox) (m : ℕ) (K : FR → Option A) : Option A :=
  facF B D.b2 D.b3 fun k0 k2 k22 x3 M =>
  coF B.k1 B.i1 tF1 fun rX => coF B.k2 B.i2 tF2 fun rY => coF B.k3 B.i3 tF3 fun rS =>
  mulF rX rX fun rx => mulF rY rY fun ry =>
  uF rx D.X0.toNat D.HX.toNat D.QX fun u1 => uF ry D.Y0.toNat D.HY.toNat D.QY fun u2 => uF rS D.S0.toNat D.HS.toNat D.QS fun u3 =>
  powF u1 fun p1 => powF u2 fun p2 => powF u3 fun p3 =>
  sumG D.QA p1 p2 p3 (D.tA i) zeF fun a => sumG D.QA p1 p2 p3 (D.tA j1) zeF fun b1 => sumG D.QA p1 p2 p3 (D.tA j2) zeF fun b2 => sumG D.QA p1 p2 p3 (D.tA j3) zeF fun b3 =>
  nearL k0 k2 k22 x3 M a b1 b2 b3 fun x => nwL k0 k2 k22 x3 M 64 m a x fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K

theorem wLr_ok (D : BoxD) (hX : 0 ≤ D.X0) (hHX : 0 ≤ D.HX) (hY : 0 ≤ D.Y0) (hHY : 0 ≤ D.HY) (hS : 0 ≤ D.S0) (hHS : 0 ≤ D.HS) (i j1 j2 j3 : Fin 4) (B : MBox) (m : ℕ) :
    RgOk D.b2 D.b3 (cndN D i) B (A := A) (fun K => wLr D i j1 j2 j3 B m K) := by
  intro K r h
  replace h : wLr D i j1 j2 j3 B m K = some r := h
  unfold wLr at h
  obtain ⟨k0, k2, k22, x3, M, h, HC⟩ := facF_ok h
  obtain ⟨rX, h, HX1⟩ := coF_ok h
  obtain ⟨rY, h, HY1⟩ := coF_ok h
  obtain ⟨rS, h, HS1⟩ := coF_ok h
  obtain ⟨rx, h, Hx⟩ := mulF_ok h
  obtain ⟨ry, h, Hy⟩ := mulF_ok h
  obtain ⟨u1, h, Hu1⟩ := uF_ok h
  obtain ⟨u2, h, Hu2⟩ := uF_ok h
  obtain ⟨u3, h, Hu3⟩ := uF_ok h
  obtain ⟨p1, h, Hp1⟩ := powF_ok h
  obtain ⟨p2, h, Hp2⟩ := powF_ok h
  obtain ⟨p3, h, Hp3⟩ := powF_ok h
  obtain ⟨a, h, Ha⟩ := sumG_ok _ h
  obtain ⟨b1, h, Hb1⟩ := sumG_ok _ h
  obtain ⟨b2, h, Hb2⟩ := sumG_ok _ h
  obtain ⟨b3, h, Hb3⟩ := sumG_ok _ h
  obtain ⟨x, h, HQ⟩ := nearL_ok h
  obtain ⟨W, en, h, HN⟩ := nwL_ok _ h
  obtain ⟨Wf, hK, HSl⟩ := slkF_ok h
  refine ⟨Wf, hK, fun p w2 w3 hL hC hd => ?_⟩
  let P := {q : Pnt × ℂ × ℂ // RowL (kapP (B.S q.1) ^ 2) (Kc D.b2 (B.S q.1)) (Kc D.b3 (B.S q.1)) q.2.1 q.2.2 ∧
    RowC ((B.X q.1 ^ 2 : ℝ) : ℂ) ((B.Y q.1 ^ 2 : ℝ) : ℂ) q.2.1 q.2.2 ∧ cndN D i (B.X q.1) (B.Y q.1) (B.S q.1) q.2.1}
  let π : P → Pnt := fun q => q.1.1
  have hμ : ∀ q : P, Mo y ((π q).mu) := fun q => (π q).mo
  have GH := HC π
  have gX : HolF (fun q : P => (π q).mu) rX (fun q => ((B.X (π q) : ℝ) : ℂ)) := HX1 _ hμ _ (tF1_ok π)
  have gY : HolF (fun q : P => (π q).mu) rY (fun q => ((B.Y (π q) : ℝ) : ℂ)) := HY1 _ hμ _ (tF2_ok π)
  have gS : HolF (fun q : P => (π q).mu) rS (fun q => ((B.S (π q) : ℝ) : ℂ)) := HS1 _ hμ _ (tF3_ok π)
  have gx : HolF (fun q : P => (π q).mu) rx (fun q => ((B.X (π q) * B.X (π q) : ℝ) : ℂ)) :=
    (Hx _ hμ _ _ gX gX).congr fun q => by push_cast; ring
  have gy : HolF (fun q : P => (π q).mu) ry (fun q => ((B.Y (π q) * B.Y (π q) : ℝ) : ℂ)) :=
    (Hy _ hμ _ _ gY gY).congr fun q => by push_cast; ring
  have P1 := Hp1 _ hμ _ (Hu1 _ hμ _ gx)
  have P2 := Hp2 _ hμ _ (Hu2 _ hμ _ gy)
  have P3 := Hp3 _ hμ _ (Hu3 _ hμ _ gS)
  have c1 : ((D.X0.toNat : ℕ) : ℝ) = (D.X0 : ℝ) := by have := Int.toNat_of_nonneg hX; exact_mod_cast this
  have c2 : ((D.HX.toNat : ℕ) : ℝ) = (D.HX : ℝ) := by have := Int.toNat_of_nonneg hHX; exact_mod_cast this
  have c3 : ((D.Y0.toNat : ℕ) : ℝ) = (D.Y0 : ℝ) := by have := Int.toNat_of_nonneg hY; exact_mod_cast this
  have c4 : ((D.HY.toNat : ℕ) : ℝ) = (D.HY : ℝ) := by have := Int.toNat_of_nonneg hHY; exact_mod_cast this
  have c5 : ((D.S0.toNat : ℕ) : ℝ) = (D.S0 : ℝ) := by have := Int.toNat_of_nonneg hS; exact_mod_cast this
  have c6 : ((D.HS.toNat : ℕ) : ℝ) = (D.HS : ℝ) := by have := Int.toNat_of_nonneg hHS; exact_mod_cast this
  -- the four polynomials
  have val (j : Fin 4) (q : P) : (0 : ℂ) + lv (uX B D.X0.toNat D.HX.toNat D.QX (π q)) (uY B D.Y0.toNat D.HY.toNat D.QY (π q)) (uS B D.S0.toNat D.HS.toNat D.QS (π q)) (D.tA j) / 2 ^ D.QA = aT D j (B.X (π q)) (B.Y (π q)) (B.S (π q)) := by
    rw [zero_add]; unfold aT uX uY uS; rw [c1, c2, c3, c4, c5, c6]
  have ga := (Ha _ hμ (fun q => uX B D.X0.toNat D.HX.toNat D.QX (π q)) (fun q => uY B D.Y0.toNat D.HY.toNat D.QY (π q)) (fun q => uS B D.S0.toNat D.HS.toNat D.QS (π q)) (fun _ => 0) P1 P2 P3 (zeF_ok hμ)).congr (val i)
  have gb1 := (Hb1 _ hμ (fun q => uX B D.X0.toNat D.HX.toNat D.QX (π q)) (fun q => uY B D.Y0.toNat D.HY.toNat D.QY (π q)) (fun q => uS B D.S0.toNat D.HS.toNat D.QS (π q)) (fun _ => 0) P1 P2 P3 (zeF_ok hμ)).congr (val j1)
  have gb2 := (Hb2 _ hμ (fun q => uX B D.X0.toNat D.HX.toNat D.QX (π q)) (fun q => uY B D.Y0.toNat D.HY.toNat D.QY (π q)) (fun q => uS B D.S0.toNat D.HS.toNat D.QS (π q)) (fun _ => 0) P1 P2 P3 (zeF_ok hμ)).congr (val j2)
  have gb3 := (Hb3 _ hμ (fun q => uX B D.X0.toNat D.HX.toNat D.QX (π q)) (fun q => uY B D.Y0.toNat D.HY.toNat D.QY (π q)) (fun q => uS B D.S0.toNat D.HS.toNat D.QS (π q)) (fun _ => 0) P1 P2 P3 (zeF_ok hμ)).congr (val j3)
  have hroot : ∀ q : P, SCLeaf1.K40Q.Sh.qv (C4f B D.b2 (π q)) (C3f B D.b2 (π q)) (C2f B D.b2 D.b3 (π q)) (C1f B D.b2 (π q)) (C0f B (π q)) q.1.2.1 = 0 :=
    fun q => rows_qv q.2.1 q.2.2.1
  have hb := HQ _ hμ _ _ _ _ _ _ _ _ _ (fun q : P => q.1.2.1) GH ga gb1 gb2 gb3 hroot (fun q => ⟨q.2.2.2 j1, q.2.2.2 j2, q.2.2.2 j3⟩)
  obtain ⟨N, GN, hN⟩ := HN (fun q : P => (π q).mu) hμ _ _ _ _ _ _ (fun q => q.1.2.1) GH ga hroot hb
  have Gf := HSl (fun q : P => (π q).mu) hμ N (fun q => q.1.2.1) GN fun q => by
    have t := hN q
    have e2 : (en : ℝ) * 2 ^ W.q / 2 ^ 64 ≤ ((en * 2 ^ W.q / 2 ^ 64 + 1 : ℕ) : ℝ) := by
      have := div_le_succ (en * 2 ^ W.q) (2 ^ 64) (by positivity)
      push_cast at this ⊢
      linarith
    have t' : ‖q.1.2.1 - N q‖ * 2 ^ W.q ≤ (en : ℝ) * 2 ^ W.q / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right t (by positivity : (0 : ℝ) ≤ 2 ^ W.q)
      linarith
    linarith
  exact Gf ⟨(p, w2, w3), hL, hC, hd⟩

end Prg

/-- the program, only if the tube box belongs to the pattern -/
def tubL (b2 b3 : Bool) (T : BoxD) (i j1 j2 j3 : Fin 4) (m : ℕ) (B : MBox) {A : Type} (K : FR → Option A) : Option A := cond (G2.tubOK b2 b3 T) (wLr T i j1 j2 j3 B m K) none

theorem tubL_ok (b2 b3 : Bool) (T : BoxD) (i j1 j2 j3 : Fin 4) (m : ℕ) (B : MBox) {A : Type} : RgOk b2 b3 (cndN T i) B (A := A) (fun K => tubL b2 b3 T i j1 j2 j3 m B K) := by
  intro K r h
  have h : cond (G2.tubOK b2 b3 T) (wLr T i j1 j2 j3 B m K) none = some r := h
  cases ht : G2.tubOK b2 b3 T with
  | false => rw [ht] at h; exact absurd h (by simp)
  | true =>
    rw [ht, Bool.cond_true] at h
    simp only [G2.tubOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨e2, e3⟩, ⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := ht
    have := wLr_ok T a1 a2 a3 a4 a5 a6 i j1 j2 j3 B m K r h
    rw [e2, e3] at this
    exact this

/-- **the register of `w2` on a box** for the start "nearest" -/
def wT14 (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} (K : FR → Option A) : Option A :=
  twoR (tubL b2 b3 S.T S.i S.j1 S.j2 S.j3 2 B fun W => some W) (fun _ => wT13 b2 b3 S B fun W => some W) K

theorem wT14_ok (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => wT14 b2 b3 S B K) := by
  intro K r h
  have z : ∀ W, (wT13 b2 b3 S B fun W => some W : Option FR) = some W → RQ b2 b3 (S.cnd b2 b3) B W := fun W hW => reg_of (wT13_ok b2 b3 S B) (W := W) hW
  have v : ∀ W, (tubL b2 b3 S.T S.i S.j1 S.j2 S.j3 2 B fun W => some W : Option FR) = some W → RQ b2 b3 (S.cnd b2 b3) B W := fun W hW => reg_of (tubL_ok b2 b3 S.T S.i S.j1 S.j2 S.j3 2 B) (W := W) hW
  have h : twoR (tubL b2 b3 S.T S.i S.j1 S.j2 S.j3 2 B fun W => some W) (fun _ => wT13 b2 b3 S B fun W => some W) K = some r := h
  obtain ⟨o, ho⟩ : ∃ o : Option FR, o = (tubL b2 b3 S.T S.i S.j1 S.j2 S.j3 2 B fun W => some W) := ⟨_, rfl⟩
  obtain ⟨o', ho'⟩ : ∃ o : Option FR, o = (wT13 b2 b3 S B fun W => some W) := ⟨_, rfl⟩
  rw [← ho, ← ho'] at h; rw [← ho'] at z; rw [← ho] at v
  exact twoR_ok (Q := RQ b2 b3 (S.cnd b2 b3) B) h v z

/-- **the register of `w2` on a box** for a start `S : SA` -/
def wB (b2 b3 : Bool) (S : SA) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match S with
  | .old S => w13 b2 b3 S B K
  | .near S => wT14 b2 b3 S B K

theorem wB_ok (b2 b3 : Bool) (S : SA) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => wB b2 b3 S B K) := by
  cases S with
  | old S => exact w13_ok b2 b3 S B
  | near S => exact wT14_ok b2 b3 S B

end K40SY

#print axioms K40SY.nearL_ok
#print axioms K40SY.wT14_ok
#print axioms K40SY.wB_ok

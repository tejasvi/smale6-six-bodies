import K40W.MassV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `SCLeaf1.K40Q.SharpV1` (scLeaf1, 2026-12-23): cell 40 (inputs 30 / 31), the SHARPENING of `w2` in k40Leaf1's floating registers

Order of cell40lead3 in the form 1 of k40Leaf1: from ONE constant disc per
solution, fixed for the whole cell (a property of the solution `w2`, so it stays true on every smaller box), a register that holds `w2` at every point
of any box `B : K40W.Flt.MBox` (masses `x = X ^ 2`, `y = Y ^ 2`). No register is handed from a box to its halves.
* `coefF`: the five coefficients `c4 = K2 ^ 2`, `c3 = 2 k0 K2`, `c2 = k0 ^ 2 + x ^ 3 K2 ^ 2 + y ^ 3 K3 ^ 2`, `c1 = 2 x ^ 3 k0 K2`, `c0 = x ^ 3 k0 ^ 2` of the quartic of the
  two rows (`RGC.K40B.Curve.quart_eval`, `k0 = kapP s ^ 2`, `K2 = Kc b2 s`, `K3 = Kc b3 s`);
* `stepF`: one Newton step `W = a - P(a) / P'(a)` with the registers of `1 / P'(a)`, `P''(a) / 2`, `P'''(a) / 6` (`newton_err`: a root within `e` of `a` lies within
  `|1/P'(a)| (|P2| e ^ 2 + |P3| e ^ 3 + |c4| e ^ 4)` of `W`); `errB`: that bound in integers from the bound words (`PT.tot`);
* `nwF`: `n` steps; **`wF`**: the disc `‖w2 - cstV a1 a2 c1 c2 20‖ ≤ r / 2 ^ 20`, three steps, then the rest enlarged by the final error (`slkF`);
* **`wF_ok`**: if `wF B b2 b3 a1 a2 c1 c2 r K = some z`, there is `W` with `K W = some z` that holds `w2` (`PT.Rg` with count 1, window clean) at every point `p`
  of the box, for every `w2, w3` with the rows `L`, `C` at `p` and `w2` in the disc.
-/

namespace SCLeaf1.K40Q.Sh

open K40W K40W.Flt PT PT.L35 RGC.K40B.Curve

variable {A : Type}

/-! ## 1. the coefficients -/

def coefF (B : MBox) (b2 b3 : Bool) (K : FR → FR → FR → FR → FR → Option A) : Option A :=
  coF B.k1 B.i1 tF1 fun rX => coF B.k2 B.i2 tF2 fun rY => coF B.k3 B.i3 tF3 fun rS =>
  mulF rX rX fun rx => mulF rY rY fun ry => mulF rx rx fun rxx => mulF rxx rx fun rx3 => mulF ry ry fun ryy => mulF ryy ry fun ry3 =>
  cstF 0 0 1 0 0 fun rI => mulF rI rS fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
  mulF kk (selF b2 kk kb) fun k0K2 => mulF (selF b2 kk kb) (selF b2 kk kb) fun c4 => mulF kk kk fun k0k0 =>
  mulF (selF b3 kk kb) (selF b3 kk kb) fun K33 => addF k0K2 k0K2 fun c3 =>
  mulF rx3 c4 fun u1 => mulF ry3 K33 fun u2 => addF k0k0 u1 fun u3 => addF u3 u2 fun c2 =>
  mulF rx3 k0K2 fun u4 => addF u4 u4 fun c1 => mulF rx3 k0k0 fun c0 => K c4 c3 c2 c1 c0

/-- the coefficient functions -/
noncomputable def C4f (B : MBox) (b2 : Bool) (p : Pnt) : ℂ := Kc b2 (B.S p) * Kc b2 (B.S p)
noncomputable def C3f (B : MBox) (b2 : Bool) (p : Pnt) : ℂ := kapP (B.S p) ^ 2 * Kc b2 (B.S p) + kapP (B.S p) ^ 2 * Kc b2 (B.S p)
noncomputable def C2f (B : MBox) (b2 b3 : Bool) (p : Pnt) : ℂ :=
  kapP (B.S p) ^ 2 * kapP (B.S p) ^ 2 + (B.X p : ℂ) * (B.X p : ℂ) * ((B.X p : ℂ) * (B.X p : ℂ)) * ((B.X p : ℂ) * (B.X p : ℂ)) * C4f B b2 p +
    (B.Y p : ℂ) * (B.Y p : ℂ) * ((B.Y p : ℂ) * (B.Y p : ℂ)) * ((B.Y p : ℂ) * (B.Y p : ℂ)) * (Kc b3 (B.S p) * Kc b3 (B.S p))
noncomputable def C1f (B : MBox) (b2 : Bool) (p : Pnt) : ℂ :=
  (B.X p : ℂ) * (B.X p : ℂ) * ((B.X p : ℂ) * (B.X p : ℂ)) * ((B.X p : ℂ) * (B.X p : ℂ)) * (kapP (B.S p) ^ 2 * Kc b2 (B.S p)) +
    (B.X p : ℂ) * (B.X p : ℂ) * ((B.X p : ℂ) * (B.X p : ℂ)) * ((B.X p : ℂ) * (B.X p : ℂ)) * (kapP (B.S p) ^ 2 * Kc b2 (B.S p))
noncomputable def C0f (B : MBox) (p : Pnt) : ℂ :=
  (B.X p : ℂ) * (B.X p : ℂ) * ((B.X p : ℂ) * (B.X p : ℂ)) * ((B.X p : ℂ) * (B.X p : ℂ)) * (kapP (B.S p) ^ 2 * kapP (B.S p) ^ 2)

theorem coefF_ok {B : MBox} {b2 b3 : Bool} {K : FR → FR → FR → FR → FR → Option A} {r : A} (h : coefF B b2 b3 K = some r) :
    ∃ c4 c3 c2 c1 c0 : FR, K c4 c3 c2 c1 c0 = some r ∧ ∀ {P : Type} (π : P → Pnt),
      HolF (fun p => (π p).mu) c4 (fun p => C4f B b2 (π p)) ∧ HolF (fun p => (π p).mu) c3 (fun p => C3f B b2 (π p)) ∧
      HolF (fun p => (π p).mu) c2 (fun p => C2f B b2 b3 (π p)) ∧ HolF (fun p => (π p).mu) c1 (fun p => C1f B b2 (π p)) ∧
      HolF (fun p => (π p).mu) c0 (fun p => C0f B (π p)) := by
  unfold coefF at h
  obtain ⟨rX, h, H1⟩ := coF_ok h
  obtain ⟨rY, h, H2⟩ := coF_ok h
  obtain ⟨rS, h, H3⟩ := coF_ok h
  obtain ⟨rx, h, H4⟩ := mulF_ok h
  obtain ⟨ry, h, H5⟩ := mulF_ok h
  obtain ⟨rxx, h, H6⟩ := mulF_ok h
  obtain ⟨rx3, h, H7⟩ := mulF_ok h
  obtain ⟨ryy, h, H8⟩ := mulF_ok h
  obtain ⟨ry3, h, H9⟩ := mulF_ok h
  obtain ⟨rI, h, H10⟩ := cstF_ok h
  obtain ⟨iS, h, H11⟩ := mulF_ok h
  obtain ⟨kp, h, H12⟩ := addF_ok h
  obtain ⟨km, h, H13⟩ := subF_ok h
  obtain ⟨kk, h, H14⟩ := mulF_ok h
  obtain ⟨kb, h, H15⟩ := mulF_ok h
  obtain ⟨k0K2, h, H16⟩ := mulF_ok h
  obtain ⟨c4, h, H17⟩ := mulF_ok h
  obtain ⟨k0k0, h, H18⟩ := mulF_ok h
  obtain ⟨K33, h, H19⟩ := mulF_ok h
  obtain ⟨c3, h, H20⟩ := addF_ok h
  obtain ⟨u1, h, H21⟩ := mulF_ok h
  obtain ⟨u2, h, H22⟩ := mulF_ok h
  obtain ⟨u3, h, H23⟩ := addF_ok h
  obtain ⟨c2, h, H24⟩ := addF_ok h
  obtain ⟨u4, h, H25⟩ := mulF_ok h
  obtain ⟨c1, h, H26⟩ := addF_ok h
  obtain ⟨c0, h, H27⟩ := mulF_ok h
  refine ⟨c4, c3, c2, c1, c0, h, fun {P} π => ?_⟩
  have hμ : ∀ p, Mo y ((π p).mu) := fun p => (π p).mo
  have gX : HolF (fun p => (π p).mu) rX (fun p => ((B.X (π p) : ℝ) : ℂ)) := H1 _ hμ _ (tF1_ok π)
  have gY : HolF (fun p => (π p).mu) rY (fun p => ((B.Y (π p) : ℝ) : ℂ)) := H2 _ hμ _ (tF2_ok π)
  have gS : HolF (fun p => (π p).mu) rS (fun p => ((B.S (π p) : ℝ) : ℂ)) := H3 _ hμ _ (tF3_ok π)
  have gx := H4 _ hμ _ _ gX gX
  have gy := H5 _ hμ _ _ gY gY
  have gxx := H6 _ hμ _ _ gx gx
  have gx3 := H7 _ hμ _ _ gxx gx
  have gyy := H8 _ hμ _ _ gy gy
  have gy3 := H9 _ hμ _ _ gyy gy
  have eI : cstV 0 0 1 0 0 = Complex.I := by unfold cstV; push_cast; ring
  have gI := H10 _ hμ
  have giS := H11 _ hμ _ _ gI gS
  have gkp := H12 _ hμ _ _ (oneF_ok hμ) giS
  have gkm := H13 _ hμ _ _ (oneF_ok hμ) giS
  have gkk : HolF (fun p => (π p).mu) kk (fun p => kapP (B.S (π p)) ^ 2) :=
    (H14 _ hμ _ _ gkp gkp).congr fun p => by rw [eI]; unfold kapP; ring
  have gkb : HolF (fun p => (π p).mu) kb (fun p => kapM (B.S (π p)) ^ 2) :=
    (H15 _ hμ _ _ gkm gkm).congr fun p => by rw [eI]; unfold kapM; ring
  have sel : ∀ b : Bool, HolF (fun p => (π p).mu) (selF b kk kb) (fun p => Kc b (B.S (π p))) := fun b => by
    cases b
    · exact gkb
    · exact gkk
  have gk0K2 := H16 _ hμ _ _ gkk (sel b2)
  have gc4 := H17 _ hμ _ _ (sel b2) (sel b2)
  have gk0k0 := H18 _ hμ _ _ gkk gkk
  have gK33 := H19 _ hμ _ _ (sel b3) (sel b3)
  have gc3 := H20 _ hμ _ _ gk0K2 gk0K2
  have gu1 := H21 _ hμ _ _ gx3 gc4
  have gu2 := H22 _ hμ _ _ gy3 gK33
  have gu3 := H23 _ hμ _ _ gk0k0 gu1
  have gc2 := H24 _ hμ _ _ gu3 gu2
  have gu4 := H25 _ hμ _ _ gx3 gk0K2
  have gc1 := H26 _ hμ _ _ gu4 gu4
  have gc0 := H27 _ hμ _ _ gx3 gk0k0
  exact ⟨gc4, gc3, gc2, gc1, gc0⟩

/-! ## 2. one Newton step -/

/-- the quartic, its derivative and its Taylor coefficients, in the order of the registers -/
noncomputable def qv (C4 C3 C2 C1 C0 a : ℂ) : ℂ := (((C4 * a + C3) * a + C2) * a + C1) * a + C0
noncomputable def qd (C4 C3 C2 C1 a : ℂ) : ℂ := ((((C4 + C4) + (C4 + C4)) * a + ((C3 + C3) + C3)) * a + (C2 + C2)) * a + C1
noncomputable def q2 (C4 C3 C2 a : ℂ) : ℂ := ((((C4 + C4) + (C4 + C4)) + (C4 + C4)) * a + ((C3 + C3) + C3)) * a + C2
noncomputable def q3 (C4 C3 a : ℂ) : ℂ := ((C4 + C4) + (C4 + C4)) * a + C3

theorem qv_taylor (C4 C3 C2 C1 C0 a d : ℂ) :
    qv C4 C3 C2 C1 C0 (a + d) = qv C4 C3 C2 C1 C0 a + qd C4 C3 C2 C1 a * d + q2 C4 C3 C2 a * d ^ 2 + q3 C4 C3 a * d ^ 3 + C4 * d ^ 4 := by
  unfold qv qd q2 q3; ring

/-- **the error of one Newton step** -/
theorem newton_err {C4 C3 C2 C1 C0 a w : ℂ} (hw : qv C4 C3 C2 C1 C0 w = 0) (hd : qd C4 C3 C2 C1 a ≠ 0) :
    ‖w - (a - qv C4 C3 C2 C1 C0 a * (qd C4 C3 C2 C1 a)⁻¹)‖ ≤
      ‖(qd C4 C3 C2 C1 a)⁻¹‖ * (‖q2 C4 C3 C2 a‖ * ‖w - a‖ ^ 2 + ‖q3 C4 C3 a‖ * ‖w - a‖ ^ 3 + ‖C4‖ * ‖w - a‖ ^ 4) := by
  have ht := qv_taylor C4 C3 C2 C1 C0 a (w - a)
  have e0 : a + (w - a) = w := by ring
  rw [e0, hw] at ht
  have hg : (qd C4 C3 C2 C1 a)⁻¹ * qd C4 C3 C2 C1 a = 1 := inv_mul_cancel₀ hd
  have hq : qv C4 C3 C2 C1 C0 a = -(qd C4 C3 C2 C1 a * (w - a) + (q2 C4 C3 C2 a * (w - a) ^ 2 + q3 C4 C3 a * (w - a) ^ 3 + C4 * (w - a) ^ 4)) := by
    linear_combination -ht
  have e : w - (a - qv C4 C3 C2 C1 C0 a * (qd C4 C3 C2 C1 a)⁻¹) =
      -((qd C4 C3 C2 C1 a)⁻¹ * (q2 C4 C3 C2 a * (w - a) ^ 2 + q3 C4 C3 a * (w - a) ^ 3 + C4 * (w - a) ^ 4)) := by
    rw [hq]
    linear_combination (-(w - a)) * hg
  rw [e, norm_neg, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have t1 := norm_add_le (q2 C4 C3 C2 a * (w - a) ^ 2 + q3 C4 C3 a * (w - a) ^ 3) (C4 * (w - a) ^ 4)
  have t2 := norm_add_le (q2 C4 C3 C2 a * (w - a) ^ 2) (q3 C4 C3 a * (w - a) ^ 3)
  simp only [norm_mul, norm_pow] at t1 t2
  linarith

def stepF (c4 c3 c2 c1 c0 w : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  mulF c4 w fun h1 => addF h1 c3 fun h2 => mulF h2 w fun h3 => addF h3 c2 fun h4 => mulF h4 w fun h5 => addF h5 c1 fun h6 =>
  mulF h6 w fun h7 => addF h7 c0 fun pw =>
  addF c4 c4 fun d2 => addF d2 d2 fun d4 => addF c3 c3 fun e2 => addF e2 c3 fun e3 => addF c2 c2 fun f2 =>
  mulF d4 w fun g1 => addF g1 e3 fun g2 => mulF g2 w fun g3 => addF g3 f2 fun g4 => mulF g4 w fun g5 => addF g5 c1 fun dp =>
  invF dp fun ig => mulF pw ig fun u => subF w u fun W =>
  addF d4 d2 fun d6 => mulF d6 w fun k1 => addF k1 e3 fun k2 => mulF k2 w fun k3 => addF k3 c2 fun p2 =>
  mulF d4 w fun m1 => addF m1 c3 fun p3 => K W ig p2 p3

theorem stepF_ok {c4 c3 c2 c1 c0 w : FR} {K : FR → FR → FR → FR → Option A} {r : A} (h : stepF c4 c3 c2 c1 c0 w K = some r) :
    ∃ W ig p2 p3 : FR, K W ig p2 p3 = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 a : P → ℂ,
      HolF μ c4 C4 → HolF μ c3 C3 → HolF μ c2 C2 → HolF μ c1 C1 → HolF μ c0 C0 → HolF μ w a →
      (∀ p, qd (C4 p) (C3 p) (C2 p) (C1 p) (a p) ≠ 0) ∧ HolF μ ig (fun p => (qd (C4 p) (C3 p) (C2 p) (C1 p) (a p))⁻¹) ∧
      HolF μ W (fun p => a p - qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (a p) * (qd (C4 p) (C3 p) (C2 p) (C1 p) (a p))⁻¹) ∧
      HolF μ p2 (fun p => q2 (C4 p) (C3 p) (C2 p) (a p)) ∧ HolF μ p3 (fun p => q3 (C4 p) (C3 p) (a p)) := by
  unfold stepF at h
  obtain ⟨h1, h, H1⟩ := mulF_ok h
  obtain ⟨h2, h, H2⟩ := addF_ok h
  obtain ⟨h3, h, H3⟩ := mulF_ok h
  obtain ⟨h4, h, H4⟩ := addF_ok h
  obtain ⟨h5, h, H5⟩ := mulF_ok h
  obtain ⟨h6, h, H6⟩ := addF_ok h
  obtain ⟨h7, h, H7⟩ := mulF_ok h
  obtain ⟨pw, h, H8⟩ := addF_ok h
  obtain ⟨d2, h, H9⟩ := addF_ok h
  obtain ⟨d4, h, H10⟩ := addF_ok h
  obtain ⟨e2, h, H11⟩ := addF_ok h
  obtain ⟨e3, h, H12⟩ := addF_ok h
  obtain ⟨f2, h, H13⟩ := addF_ok h
  obtain ⟨g1, h, H14⟩ := mulF_ok h
  obtain ⟨g2, h, H15⟩ := addF_ok h
  obtain ⟨g3, h, H16⟩ := mulF_ok h
  obtain ⟨g4, h, H17⟩ := addF_ok h
  obtain ⟨g5, h, H18⟩ := mulF_ok h
  obtain ⟨dp, h, H19⟩ := addF_ok h
  obtain ⟨ig, h, H20⟩ := invF_ok h
  obtain ⟨u, h, H21⟩ := mulF_ok h
  obtain ⟨W, h, H22⟩ := subF_ok h
  obtain ⟨d6, h, H23⟩ := addF_ok h
  obtain ⟨k1, h, H24⟩ := mulF_ok h
  obtain ⟨k2, h, H25⟩ := addF_ok h
  obtain ⟨k3, h, H26⟩ := mulF_ok h
  obtain ⟨p2, h, H27⟩ := addF_ok h
  obtain ⟨m1, h, H28⟩ := mulF_ok h
  obtain ⟨p3, h, H29⟩ := addF_ok h
  refine ⟨W, ig, p2, p3, h, fun μ hμ C4 C3 C2 C1 C0 a G4 G3 G2 G1 G0 Ga => ?_⟩
  have s1 := H1 μ hμ _ _ G4 Ga
  have s2 := H2 μ hμ _ _ s1 G3
  have s3 := H3 μ hμ _ _ s2 Ga
  have s4 := H4 μ hμ _ _ s3 G2
  have s5 := H5 μ hμ _ _ s4 Ga
  have s6 := H6 μ hμ _ _ s5 G1
  have s7 := H7 μ hμ _ _ s6 Ga
  have s8 := H8 μ hμ _ _ s7 G0
  have s9 := H9 μ hμ _ _ G4 G4
  have s10 := H10 μ hμ _ _ s9 s9
  have s11 := H11 μ hμ _ _ G3 G3
  have s12 := H12 μ hμ _ _ s11 G3
  have s13 := H13 μ hμ _ _ G2 G2
  have s14 := H14 μ hμ _ _ s10 Ga
  have s15 := H15 μ hμ _ _ s14 s12
  have s16 := H16 μ hμ _ _ s15 Ga
  have s17 := H17 μ hμ _ _ s16 s13
  have s18 := H18 μ hμ _ _ s17 Ga
  have s19 := H19 μ hμ _ _ s18 G1
  obtain ⟨n20, s20⟩ := H20 μ hμ _ s19
  have s21 := H21 μ hμ _ _ s8 s20
  have s22 := H22 μ hμ _ _ Ga s21
  have s23 := H23 μ hμ _ _ s10 s9
  have s24 := H24 μ hμ _ _ s23 Ga
  have s25 := H25 μ hμ _ _ s24 s12
  have s26 := H26 μ hμ _ _ s25 Ga
  have s27 := H27 μ hμ _ _ s26 G2
  have s28 := H28 μ hμ _ _ s10 Ga
  have s29 := H29 μ hμ _ _ s28 G3
  exact ⟨n20, s20, s22, s27, s29⟩

/-! ## 3. the error in integers -/

/-- `‖g‖ (‖p2‖ e ^ 2 + ‖p3‖ e ^ 3 + ‖c4‖ e ^ 4)` times `2 ^ QE`, rounded up, from the bound words (`e = en / 2 ^ QE`) -/
def errB (ig p2 p3 c4 : FR) (en QE : ℕ) : ℕ :=
  (tm ig.m * (tm p2.m * en ^ 2 * 2 ^ (p3.q + c4.q + 2 * QE) + tm p3.m * en ^ 3 * 2 ^ (p2.q + c4.q + QE) + tm c4.m * en ^ 4 * 2 ^ (p2.q + p3.q))) /
    2 ^ (ig.q + p2.q + p3.q + c4.q + 3 * QE) + 1

theorem div_le_succ (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  have h : a < b * (a / b) + b := by omega
  have h' : (a : ℝ) < ((b * (a / b) + b : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  have e : (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) = (b : ℝ) * ((a / b : ℕ) : ℝ) + b := by ring
  linarith

theorem errB_ge {ig p2 p3 c4 : FR} {en QE : ℕ} {g a2 a3 a4 δ : ℝ} (hg0 : 0 ≤ g) (h20 : 0 ≤ a2) (h30 : 0 ≤ a3) (h40 : 0 ≤ a4) (hδ0 : 0 ≤ δ)
    (hg : g * 2 ^ ig.q ≤ tm ig.m) (h2 : a2 * 2 ^ p2.q ≤ tm p2.m) (h3 : a3 * 2 ^ p3.q ≤ tm p3.m) (h4 : a4 * 2 ^ c4.q ≤ tm c4.m) (hδ : δ * 2 ^ QE ≤ en) :
    g * (a2 * δ ^ 2 + a3 * δ ^ 3 + a4 * δ ^ 4) * 2 ^ QE ≤ errB ig p2 p3 c4 en QE := by
  have pg : g ≤ (tm ig.m : ℝ) / 2 ^ ig.q := by rw [le_div_iff₀ (by positivity)]; exact hg
  have p2' : a2 ≤ (tm p2.m : ℝ) / 2 ^ p2.q := by rw [le_div_iff₀ (by positivity)]; exact h2
  have p3' : a3 ≤ (tm p3.m : ℝ) / 2 ^ p3.q := by rw [le_div_iff₀ (by positivity)]; exact h3
  have p4' : a4 ≤ (tm c4.m : ℝ) / 2 ^ c4.q := by rw [le_div_iff₀ (by positivity)]; exact h4
  have pδ : δ ≤ (en : ℝ) / 2 ^ QE := by rw [le_div_iff₀ (by positivity)]; exact hδ
  have m2 : a2 * δ ^ 2 ≤ (tm p2.m : ℝ) / 2 ^ p2.q * ((en : ℝ) / 2 ^ QE) ^ 2 :=
    mul_le_mul p2' (pow_le_pow_left₀ hδ0 pδ 2) (by positivity) (h20.trans p2')
  have m3 : a3 * δ ^ 3 ≤ (tm p3.m : ℝ) / 2 ^ p3.q * ((en : ℝ) / 2 ^ QE) ^ 3 :=
    mul_le_mul p3' (pow_le_pow_left₀ hδ0 pδ 3) (by positivity) (h30.trans p3')
  have m4 : a4 * δ ^ 4 ≤ (tm c4.m : ℝ) / 2 ^ c4.q * ((en : ℝ) / 2 ^ QE) ^ 4 :=
    mul_le_mul p4' (pow_le_pow_left₀ hδ0 pδ 4) (by positivity) (h40.trans p4')
  have ms : a2 * δ ^ 2 + a3 * δ ^ 3 + a4 * δ ^ 4 ≤ (tm p2.m : ℝ) / 2 ^ p2.q * ((en : ℝ) / 2 ^ QE) ^ 2 +
      (tm p3.m : ℝ) / 2 ^ p3.q * ((en : ℝ) / 2 ^ QE) ^ 3 + (tm c4.m : ℝ) / 2 ^ c4.q * ((en : ℝ) / 2 ^ QE) ^ 4 := by linarith
  have mg := mul_le_mul pg ms (by positivity) (hg0.trans pg)
  have key : (tm ig.m : ℝ) / 2 ^ ig.q * ((tm p2.m : ℝ) / 2 ^ p2.q * ((en : ℝ) / 2 ^ QE) ^ 2 +
      (tm p3.m : ℝ) / 2 ^ p3.q * ((en : ℝ) / 2 ^ QE) ^ 3 + (tm c4.m : ℝ) / 2 ^ c4.q * ((en : ℝ) / 2 ^ QE) ^ 4) * 2 ^ QE =
      ((tm ig.m * (tm p2.m * en ^ 2 * 2 ^ (p3.q + c4.q + 2 * QE) + tm p3.m * en ^ 3 * 2 ^ (p2.q + c4.q + QE) + tm c4.m * en ^ 4 * 2 ^ (p2.q + p3.q)) : ℕ) : ℝ) /
        ((2 ^ (ig.q + p2.q + p3.q + c4.q + 3 * QE) : ℕ) : ℝ) := by
    rw [eq_div_iff (by positivity)]
    push_cast
    field_simp
    ring
  calc g * (a2 * δ ^ 2 + a3 * δ ^ 3 + a4 * δ ^ 4) * 2 ^ QE ≤ (tm ig.m : ℝ) / 2 ^ ig.q * ((tm p2.m : ℝ) / 2 ^ p2.q * ((en : ℝ) / 2 ^ QE) ^ 2 +
        (tm p3.m : ℝ) / 2 ^ p3.q * ((en : ℝ) / 2 ^ QE) ^ 3 + (tm c4.m : ℝ) / 2 ^ c4.q * ((en : ℝ) / 2 ^ QE) ^ 4) * 2 ^ QE :=
        mul_le_mul_of_nonneg_right mg (by positivity)
    _ = _ := key
    _ ≤ _ := div_le_succ _ _ (by positivity)

/-! ## 4. several steps -/

def nwF (c4 c3 c2 c1 c0 : FR) (QE : ℕ) : ℕ → FR → ℕ → (FR → ℕ → Option A) → Option A
  | 0, w, en, K => K w en
  | n + 1, w, en, K => stepF c4 c3 c2 c1 c0 w fun W ig p2 p3 => frc (errB ig p2 p3 c4 en QE) fun en' => nwF c4 c3 c2 c1 c0 QE n W en' K

theorem nwF_ok {c4 c3 c2 c1 c0 : FR} {QE : ℕ} : ∀ (n : ℕ) {w : FR} {en : ℕ} {K : FR → ℕ → Option A} {r : A},
    nwF c4 c3 c2 c1 c0 QE n w en K = some r → ∃ (W : FR) (en' : ℕ), K W en' = some r ∧
      ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 a w2 : P → ℂ,
        HolF μ c4 C4 → HolF μ c3 C3 → HolF μ c2 C2 → HolF μ c1 C1 → HolF μ c0 C0 → HolF μ w a →
        (∀ p, qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (w2 p) = 0) → (∀ p, ‖w2 p - a p‖ * 2 ^ QE ≤ en) →
        ∃ N : P → ℂ, HolF μ W N ∧ ∀ p, ‖w2 p - N p‖ * 2 ^ QE ≤ en'
  | 0, w, en, K, r, h => ⟨w, en, h, fun _ _ _ _ _ _ _ a _ _ _ _ _ _ Ga _ hb => ⟨a, Ga, hb⟩⟩
  | n + 1, w, en, K, r, h => by
      unfold nwF at h
      obtain ⟨W, ig, p2, p3, h, H⟩ := stepF_ok h
      have h' : nwF c4 c3 c2 c1 c0 QE n W (errB ig p2 p3 c4 en QE) K = some r := h
      obtain ⟨W', en', hK, H'⟩ := nwF_ok n h'
      refine ⟨W', en', hK, fun μ hμ C4 C3 C2 C1 C0 a w2 G4 G3 G2 G1 G0 Ga hw hb => ?_⟩
      obtain ⟨n0, gi, gW, g2, g3⟩ := H μ hμ C4 C3 C2 C1 C0 a G4 G3 G2 G1 G0 Ga
      refine H' μ hμ C4 C3 C2 C1 C0 _ w2 G4 G3 G2 G1 G0 gW hw fun p => ?_
      have ne := newton_err (hw p) (n0 p)
      have tg := tot (hμ p) (gi p).1 (by norm_num)
      have t2 := tot (hμ p) (g2 p).1 (by norm_num)
      have t3 := tot (hμ p) (g3 p).1 (by norm_num)
      have t4 := tot (hμ p) (G4 p).1 (by norm_num)
      have eb := errB_ge (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) tg t2 t3 t4 (hb p)
      calc ‖w2 p - (a p - qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (a p) * (qd (C4 p) (C3 p) (C2 p) (C1 p) (a p))⁻¹)‖ * 2 ^ QE ≤ ‖(qd (C4 p) (C3 p) (C2 p) (C1 p) (a p))⁻¹‖ * (‖q2 (C4 p) (C3 p) (C2 p) (a p)‖ * ‖w2 p - a p‖ ^ 2 +
            ‖q3 (C4 p) (C3 p) (a p)‖ * ‖w2 p - a p‖ ^ 3 + ‖C4 p‖ * ‖w2 p - a p‖ ^ 4) * 2 ^ QE :=
          mul_le_mul_of_nonneg_right ne (by positivity)
        _ ≤ _ := eb

/-! ## 5. the register of `w2` on a box, from a disc -/

/-- **sharpening**: from the disc `‖w2 - cstV a1 a2 c1 c2 20‖ ≤ r / 2 ^ 20`, three Newton steps on the box `B` -/
def wF (B : MBox) (b2 b3 : Bool) (a1 a2 c1 c2 r : ℕ) (K : FR → Option A) : Option A :=
  coefF B b2 b3 fun k4 k3 k2 k1 k0 => cstF a1 a2 c1 c2 20 fun w0 =>
    nwF k4 k3 k2 k1 k0 64 3 w0 (r * 2 ^ 44) fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K

theorem rows_qv {B : MBox} {b2 b3 : Bool} {p : Pnt} {w2 w3 : ℂ} (hL : RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3)
    (hC : RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3) :
    qv (C4f B b2 p) (C3f B b2 p) (C2f B b2 b3 p) (C1f B b2 p) (C0f B p) w2 = 0 := by
  have h := quart_root hL hC
  rw [quart_eval] at h
  unfold qv C2f C4f C3f C1f C0f
  push_cast at h
  linear_combination h

/-- **the register of `w2`** -/
theorem wF_ok {B : MBox} {b2 b3 : Bool} {a1 a2 c1 c2 r : ℕ} {K : FR → Option A} {z : A} (h : wF B b2 b3 a1 a2 c1 c2 r K = some z) :
    ∃ W : FR, K W = some z ∧ ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
      RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 → ‖w2 - cstV a1 a2 c1 c2 20‖ ≤ (r : ℝ) / 2 ^ 20 →
      Rg y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0 := by
  unfold wF at h
  obtain ⟨k4, k3, k2, k1, k0, h, HC⟩ := coefF_ok h
  obtain ⟨w0, h, H0⟩ := cstF_ok h
  obtain ⟨W, en, h, HN⟩ := nwF_ok _ h
  obtain ⟨Wf, hK, HS⟩ := slkF_ok h
  refine ⟨Wf, hK, fun p w2 w3 hL hC hd => ?_⟩
  -- the points of the statement
  let P := {q : Pnt × ℂ × ℂ // RowL (kapP (B.S q.1) ^ 2) (Kc b2 (B.S q.1)) (Kc b3 (B.S q.1)) q.2.1 q.2.2 ∧
    RowC ((B.X q.1 ^ 2 : ℝ) : ℂ) ((B.Y q.1 ^ 2 : ℝ) : ℂ) q.2.1 q.2.2 ∧ ‖q.2.1 - cstV a1 a2 c1 c2 20‖ ≤ (r : ℝ) / 2 ^ 20}
  let π : P → Pnt := fun q => q.1.1
  have hμ : ∀ q : P, Mo y ((π q).mu) := fun q => (π q).mo
  obtain ⟨G4, G3, G2, G1, G0⟩ := HC π
  have Gw := H0 (fun q : P => (π q).mu) hμ
  have hroot : ∀ q : P, qv (C4f B b2 (π q)) (C3f B b2 (π q)) (C2f B b2 b3 (π q)) (C1f B b2 (π q)) (C0f B (π q)) q.1.2.1 = 0 :=
    fun q => rows_qv q.2.1 q.2.2.1
  have hb : ∀ q : P, ‖q.1.2.1 - cstV a1 a2 c1 c2 20‖ * 2 ^ 64 ≤ ((r * 2 ^ 44 : ℕ) : ℝ) := fun q => by
    have d := q.2.2.2
    have e : ((r * 2 ^ 44 : ℕ) : ℝ) = (r : ℝ) / 2 ^ 20 * 2 ^ 64 := by push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right d (by positivity)
  obtain ⟨N, GN, hN⟩ := HN (fun q : P => (π q).mu) hμ _ _ _ _ _ _ (fun q => q.1.2.1) G4 G3 G2 G1 G0 Gw hroot hb
  have Gf := HS (fun q : P => (π q).mu) hμ N (fun q => q.1.2.1) GN fun q => by
    have t := hN q
    have e : (en : ℝ) * 2 ^ W.q / 2 ^ 64 ≤ ((en * 2 ^ W.q / 2 ^ 64 + 1 : ℕ) : ℝ) := by
      have := div_le_succ (en * 2 ^ W.q) (2 ^ 64) (by positivity)
      push_cast at this ⊢
      linarith
    have t' : ‖q.1.2.1 - N q‖ * 2 ^ W.q ≤ (en : ℝ) * 2 ^ W.q / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right t (by positivity : (0 : ℝ) ≤ 2 ^ W.q)
      linarith
    linarith
  exact Gf ⟨(p, w2, w3), hL, hC, hd⟩

end SCLeaf1.K40Q.Sh

#print axioms SCLeaf1.K40Q.Sh.coefF_ok
#print axioms SCLeaf1.K40Q.Sh.stepF_ok
#print axioms SCLeaf1.K40Q.Sh.nwF_ok
#print axioms SCLeaf1.K40Q.Sh.wF_ok

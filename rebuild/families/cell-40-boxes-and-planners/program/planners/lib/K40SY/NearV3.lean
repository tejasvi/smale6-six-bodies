import K40SY.NearV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.NearV3` (k40Leaf1, 2026-12-24): a start without radius: the root of the rows nearest to one of the four polynomials of a tube box

* `nearP`, **`nearP_ok`**: the distance of the root nearest to the register `a`, from four registers;
* `aT`, **`cndN D i`**: the condition "`w2` is nearest to the polynomial `i` of `D`"; `cndN_ex`: every number satisfies one of the four;
* `wNr`, `wNr_ok`, `tubN`, `tubN_ok`: the register under this condition (`m` Newton steps after the distance is known);
* **`wN`, `wN_ok`**: two Newton steps and 16 steps in the small weight; if the rest is not below `2 ^ -16`, the best of several numbers of steps.
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE K40G RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

section Prg

variable {A : Type}

/-- **the distance of the root nearest to `a`** (units `2 ^ -64`), `b1`, `b2`, `b3` = the other approximate roots -/
def nearP (c4 c3 c2 c1 c0 a b1 b2 b3 : FR) (K : ℕ → Option A) : Option A :=
  stepH c4 c3 c2 c1 c0 a fun pw dp p2 p3 => subG a b1 fun d1 => subG a b2 fun d2 => subG a b3 fun d3 =>
  mulF d1 d2 fun x12 => mulF x12 d3 fun x123 => mulF d1 d3 fun x13 => mulF d2 d3 fun x23 => addG x12 x13 fun y1 => addG y1 x23 fun y2 => addG d1 d2 fun z1 => addG z1 d3 fun z2 =>
  mulF c4 x123 fun f1 => mulF c4 y2 fun f2 => mulF c4 z2 fun f3 => subG f1 dp fun e1 => subG f2 p2 fun e2 => subG f3 p3 fun e3 =>
  frc (supE pw 64) fun R => frc (supE e1 64) fun E1 => frc (supE e2 64) fun E2 => frc (supE e3 64) fun E3 => frc (lowE c4 64) fun c => frc (lowE d1 64) fun s1 => frc (lowE d2 64) fun s2 => frc (lowE d3 64) fun s3 =>
  onlyIf (nrc c E1 E2 E3 s1 s2 s3) (frc (nr0 c R s1 s2 s3) fun x0 => frc (nr1 c R E1 E2 E3 s1 s2 s3 x0) fun x1 => frc (nr1 c R E1 E2 E3 s1 s2 s3 x1) fun x2 => frc (nr1 c R E1 E2 E3 s1 s2 s3 x2) K)

theorem nearP_ok {c4 c3 c2 c1 c0 a b1 b2 b3 : FR} {K : ℕ → Option A} {r : A} (h : nearP c4 c3 c2 c1 c0 a b1 b2 b3 K = some r) : ∃ x : ℕ, K x = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 fa f1 f2 f3 w : P → ℂ, HolF μ c4 C4 → HolF μ c3 C3 → HolF μ c2 C2 → HolF μ c1 C1 → HolF μ c0 C0 →
      HolF μ a fa → HolF μ b1 f1 → HolF μ b2 f2 → HolF μ b3 f3 → (∀ p, SCLeaf1.K40Q.Sh.qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (w p) = 0) →
      (∀ p, ‖w p - fa p‖ ≤ ‖w p - f1 p‖ ∧ ‖w p - fa p‖ ≤ ‖w p - f2 p‖ ∧ ‖w p - fa p‖ ≤ ‖w p - f3 p‖) → ∀ p, ‖w p - fa p‖ * 2 ^ 64 ≤ (x : ℝ) := by
  unfold nearP at h
  obtain ⟨pw, dp, p2, p3, h, H0⟩ := stepH_ok h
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
  refine ⟨_, h, fun {P} μ hμ C4 C3 C2 C1 C0 fa f1 f2 f3 w k4 k3 k2 k1 k0 ka kb1 kb2 kb3 hw hn p => ?_⟩
  obtain ⟨s0, s1, s2, s3⟩ := H0 μ hμ _ _ _ _ _ _ k4 k3 k2 k1 k0 ka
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
  have t12 := H12 μ hμ _ _ k4 t5
  have t13 := H13 μ hμ _ _ k4 t9
  have t14 := H14 μ hμ _ _ k4 t11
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
  have N : NrD (lowE c4 64) (supE pw 64) (supE e1 64) (supE e2 64) (supE e3 64) (lowE d1 64) (lowE d2 64) (lowE d3 64) ‖C4 p‖ ‖(((C4 p * fa p + C3 p) * fa p + C2 p) * fa p + C1 p) * fa p + C0 p‖
      ‖C4 p * ((fa p - f1 p) * (fa p - f2 p) * (fa p - f3 p)) - (4 * C4 p * fa p ^ 3 + 3 * C3 p * fa p ^ 2 + 2 * C2 p * fa p + C1 p)‖
      ‖C4 p * ((fa p - f1 p) * (fa p - f2 p) + (fa p - f1 p) * (fa p - f3 p) + (fa p - f2 p) * (fa p - f3 p)) - (6 * C4 p * fa p ^ 2 + 3 * C3 p * fa p + C2 p)‖
      ‖C4 p * ((fa p - f1 p) + (fa p - f2 p) + (fa p - f3 p)) - (4 * C4 p * fa p + C3 p)‖ ‖w p - fa p‖ ‖w p - f1 p‖ ‖w p - f2 p‖ ‖w p - f3 p‖ ‖fa p - f1 p‖ ‖fa p - f2 p‖ ‖fa p - f3 p‖ := by
    refine ⟨lw k4, up s0, up t15, up t16, up t17, lw t1, lw t2, lw t3, norm_nonneg _, n1, n2, n3, tri _, tri _, tri _, ?_⟩
    have e := congrArg norm (prodE (b1 := f1 p) (b2 := f2 p) (b3 := f3 p) (a := fa p) (hw p))
    rw [norm_mul, norm_mul, norm_mul, norm_mul] at e
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have c0 : 0 < lowE c4 64 := Nat.pos_of_ne_zero fun e => by
    simp only [nrc, Bool.and_eq_true] at hc
    have := Nat.le_of_ble_eq_true hc.1
    rw [e, zero_mul] at this
    omega
  exact nr1_ok N c0 (nr1_ok N c0 (nr1_ok N c0 (nr0_ok N hc)))

end Prg

/-! ## the condition -/

/-- the value of the polynomial `i` of the tube box `D` -/
noncomputable def aT (D : BoxD) (i : Fin 4) (ξ η s : ℝ) : ℂ := lv ((ξ * ξ * 2 ^ D.QX - D.X0) / D.HX) ((η * η * 2 ^ D.QY - D.Y0) / D.HY) ((s * 2 ^ D.QS - D.S0) / D.HS) (D.tA i) / 2 ^ D.QA

/-- **`w2` is nearest to the polynomial `i`** -/
def cndN (D : BoxD) (i : Fin 4) : Cnd := fun ξ η s w => ∀ j : Fin 4, ‖w - aT D i ξ η s‖ ≤ ‖w - aT D j ξ η s‖

/-- every number is nearest to one of the four -/
theorem cndN_ex (D : BoxD) (ξ η s : ℝ) (w : ℂ) : ∃ i, cndN D i ξ η s w := Finite.exists_min fun i => ‖w - aT D i ξ η s‖

section Prg2

variable {A : Type}

/-- the register of the root nearest to the polynomial `i`; `j1`, `j2`, `j3` = the others -/
def wNr (D : BoxD) (i j1 j2 j3 : Fin 4) (B : MBox) (m : ℕ) (K : FR → Option A) : Option A :=
  coefF B D.b2 D.b3 fun k4 k3 k2 k1 k0 =>
  coF B.k1 B.i1 tF1 fun rX => coF B.k2 B.i2 tF2 fun rY => coF B.k3 B.i3 tF3 fun rS =>
  mulF rX rX fun rx => mulF rY rY fun ry =>
  uF rx D.X0.toNat D.HX.toNat D.QX fun u1 => uF ry D.Y0.toNat D.HY.toNat D.QY fun u2 => uF rS D.S0.toNat D.HS.toNat D.QS fun u3 =>
  powF u1 fun p1 => powF u2 fun p2 => powF u3 fun p3 =>
  sumG D.QA p1 p2 p3 (D.tA i) zeF fun a => sumG D.QA p1 p2 p3 (D.tA j1) zeF fun b1 => sumG D.QA p1 p2 p3 (D.tA j2) zeF fun b2 => sumG D.QA p1 p2 p3 (D.tA j3) zeF fun b3 =>
  nearP k4 k3 k2 k1 k0 a b1 b2 b3 fun x => nwR k4 k3 k2 k1 k0 64 m a x fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K

theorem wNr_ok (D : BoxD) (hX : 0 ≤ D.X0) (hHX : 0 ≤ D.HX) (hY : 0 ≤ D.Y0) (hHY : 0 ≤ D.HY) (hS : 0 ≤ D.S0) (hHS : 0 ≤ D.HS) (i j1 j2 j3 : Fin 4) (B : MBox) (m : ℕ) :
    RgOk D.b2 D.b3 (cndN D i) B (A := A) (fun K => wNr D i j1 j2 j3 B m K) := by
  intro K r h
  replace h : wNr D i j1 j2 j3 B m K = some r := h
  unfold wNr at h
  obtain ⟨k4, k3, k2, k1, k0, h, HC⟩ := coefF_ok h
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
  obtain ⟨x, h, HQ⟩ := nearP_ok h
  obtain ⟨W, en, h, HN⟩ := nwR_ok _ h
  obtain ⟨Wf, hK, HSl⟩ := slkF_ok h
  refine ⟨Wf, hK, fun p w2 w3 hL hC hd => ?_⟩
  let P := {q : Pnt × ℂ × ℂ // RowL (kapP (B.S q.1) ^ 2) (Kc D.b2 (B.S q.1)) (Kc D.b3 (B.S q.1)) q.2.1 q.2.2 ∧
    RowC ((B.X q.1 ^ 2 : ℝ) : ℂ) ((B.Y q.1 ^ 2 : ℝ) : ℂ) q.2.1 q.2.2 ∧ cndN D i (B.X q.1) (B.Y q.1) (B.S q.1) q.2.1}
  let π : P → Pnt := fun q => q.1.1
  have hμ : ∀ q : P, Mo y ((π q).mu) := fun q => (π q).mo
  obtain ⟨G4, G3, G2, G1, G0⟩ := HC π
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
  have hb := HQ _ hμ _ _ _ _ _ _ _ _ _ (fun q : P => q.1.2.1) G4 G3 G2 G1 G0 ga gb1 gb2 gb3 hroot (fun q => ⟨q.2.2.2 j1, q.2.2.2 j2, q.2.2.2 j3⟩)
  obtain ⟨N, GN, hN⟩ := HN (fun q : P => (π q).mu) hμ _ _ _ _ _ _ (fun q => q.1.2.1) G4 G3 G2 G1 G0 ga hroot hb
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

end Prg2

/-- the program, only if the tube box belongs to the pattern -/
def tubN (b2 b3 : Bool) (T : BoxD) (i j1 j2 j3 : Fin 4) (m : ℕ) (B : MBox) {A : Type} (K : FR → Option A) : Option A := cond (G2.tubOK b2 b3 T) (wNr T i j1 j2 j3 B m K) none

theorem tubN_ok (b2 b3 : Bool) (T : BoxD) (i j1 j2 j3 : Fin 4) (m : ℕ) (B : MBox) {A : Type} : RgOk b2 b3 (cndN T i) B (A := A) (fun K => tubN b2 b3 T i j1 j2 j3 m B K) := by
  intro K r h
  have h : cond (G2.tubOK b2 b3 T) (wNr T i j1 j2 j3 B m K) none = some r := h
  cases ht : G2.tubOK b2 b3 T with
  | false => rw [ht] at h; exact absurd h (by simp)
  | true =>
    rw [ht, Bool.cond_true] at h
    simp only [G2.tubOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨e2, e3⟩, ⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := ht
    have := wNr_ok T a1 a2 a3 a4 a5 a6 i j1 j2 j3 B m K r h
    rw [e2, e3] at this
    exact this

/-- a start: the tube box, the number of the polynomial, the three others with growing distance -/
structure SN where
  T : BoxD
  i : Fin 4
  j1 : Fin 4
  j2 : Fin 4
  j3 : Fin 4

/-- the condition of a start -/
def SN.cnd (S : SN) (_ _ : Bool) : Cnd := cndN S.T S.i

/-- `m` Newton steps, then `n` steps in the small weight -/
def tubO (b2 b3 : Bool) (S : SN) (m n : ℕ) (B : MBox) : Option FR := K40W.wfS b2 b3 n B (fun K => tubN b2 b3 S.T S.i S.j1 S.j2 S.j3 m B K) fun W => some W

/-- **the register of `w2` on a box** under the condition of the start -/
def wN (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match tubO b2 b3 S 2 16 B with
  | some V => cond (finR V) (K V) (pkF (btF (some V) (btF (tubO b2 b3 S 1 16 B) (btF (tubO b2 b3 S 0 16 B) (btF (tubO b2 b3 S 2 0 B) (tubO b2 b3 S 3 0 B))))) K fun _ => none)
  | none => pkF (btF (tubO b2 b3 S 1 16 B) (btF (tubO b2 b3 S 0 16 B) (btF (tubO b2 b3 S 2 0 B) (btF (tubO b2 b3 S 1 0 B) (tubO b2 b3 S 0 0 B))))) K fun _ => none

theorem wN_ok (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => wN b2 b3 S B K) := by
  intro K r h
  have u (m n : ℕ) := fun W hW => reg_of (wS_rg (P := cndN S.T S.i) (wf := fun K => tubN b2 b3 S.T S.i S.j1 S.j2 S.j3 m B K) (tubN_ok b2 b3 S.T S.i S.j1 S.j2 S.j3 m B) n) (W := W) hW
  replace h : (match tubO b2 b3 S 2 16 B with
    | some V => cond (finR V) (K V) (pkF (btF (some V) (btF (tubO b2 b3 S 1 16 B) (btF (tubO b2 b3 S 0 16 B) (btF (tubO b2 b3 S 2 0 B) (tubO b2 b3 S 3 0 B))))) K fun _ => none)
    | none => pkF (btF (tubO b2 b3 S 1 16 B) (btF (tubO b2 b3 S 0 16 B) (btF (tubO b2 b3 S 2 0 B) (btF (tubO b2 b3 S 1 0 B) (tubO b2 b3 S 0 0 B))))) K fun _ => none) = some r := h
  split at h
  · rename_i V hV
    cases c : finR V with
    | true => rw [c, Bool.cond_true] at h; exact ⟨V, h, u 2 16 V hV⟩
    | false =>
      rw [c, Bool.cond_false] at h
      exact pkF_ok h (btF_ok (fun X hX => by rw [← Option.some.inj hX]; exact u 2 16 V hV) (btF_ok (u 1 16) (btF_ok (u 0 16) (btF_ok (u 2 0) (u 3 0))))) fun h => absurd h (by simp)
  · exact pkF_ok h (btF_ok (u 1 16) (btF_ok (u 0 16) (btF_ok (u 2 0) (btF_ok (u 1 0) (u 0 0))))) fun h => absurd h (by simp)

end K40SY

#print axioms K40SY.nearP_ok
#print axioms K40SY.wN_ok

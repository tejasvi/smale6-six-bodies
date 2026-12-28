import SCLeaf1.K40Q.SharpTV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `SCLeaf1.K40Q.SharpTV2` (scLeaf1, 2026-12-23): cell 40, the sharpening from the tube, version 2 (`wT2`)

`SharpTV1.wT` gives `none` on every cell: `K40W.Flt.cstF` takes constants with at most 32 binary digits (`a1 + a2 + b1 + b2 < 2 ^ 32`),
and the coefficients of the tube polynomial `a_j(u)` have up to 50 digits at the scale `2 ^ 48`. Here the constant of a term is cut into
a high part (scale `2 ^ (q - 24)`) and a low part (`< 2 ^ 24`, scale `2 ^ q`), recursively (`cstR`, at most 3 cuts), and added by `addF`;
everything else is `wT`. **`wT2_ok` has the same statement as `wT_ok`.**
-/

namespace SCLeaf1.K40Q.Sh

open K40W K40W.Flt PT PT.L35 RGC.K40B.Curve

variable {A : Type}

/-! ## 1. constants with many digits -/

/-- the constant `(re + i im) / 2 ^ q` (at most 32 digits together) -/
def cstZ (q : ℕ) (re im : ℤ) (K : FR → Option A) : Option A :=
  cstF re.toNat (-re).toNat im.toNat (-im).toNat q K

theorem cstZ_ok {q : ℕ} {re im : ℤ} {K : FR → Option A} {r : A} (h : cstZ q re im K = some r) : ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → HolF μ z (fun _ => ((re : ℂ) + (im : ℂ) * Complex.I) / 2 ^ q) := by
  unfold cstZ at h
  obtain ⟨z, hz, H⟩ := cstF_ok h
  refine ⟨z, hz, fun μ hμ => (H μ hμ).congr fun p => ?_⟩
  unfold cstV
  have e1 : ((re.toNat : ℤ) - ((-re).toNat : ℤ)) = re := by omega
  have e2 : ((im.toNat : ℤ) - ((-im).toNat : ℤ)) = im := by omega
  rw [e1, e2]

/-- the constant `(re + i im) / 2 ^ q`, cut into parts of 24 digits (`f` cuts at most) -/
def cstR : ℕ → ℕ → ℤ → ℤ → (FR → Option A) → Option A
  | 0, q, re, im, K => cstZ q re im K
  | f + 1, q, re, im, K => cond (Nat.ble (re.natAbs + im.natAbs) 0xffffffff) (cstZ q re im K)
      (onlyIf (Nat.ble 24 q) (cstR f (q - 24) (re / 16777216) (im / 16777216) fun h =>
        cstZ q (re % 16777216) (im % 16777216) fun l => addF h l K))

theorem cstR_ok : ∀ (f q : ℕ) (re im : ℤ) {K : FR → Option A} {r : A}, cstR f q re im K = some r → ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → HolF μ z (fun _ => ((re : ℂ) + (im : ℂ) * Complex.I) / 2 ^ q)
  | 0, q, re, im, K, r, h => cstZ_ok h
  | f + 1, q, re, im, K, r, h => by
      simp only [cstR] at h
      cases hb : Nat.ble (re.natAbs + im.natAbs) 0xffffffff
      · rw [hb, cond_false] at h
        obtain ⟨c24, h⟩ := onlyIf_ok h
        have hq : 24 ≤ q := Nat.le_of_ble_eq_true c24
        obtain ⟨zh, h, Hh⟩ := cstR_ok f (q - 24) (re / 16777216) (im / 16777216) h
        obtain ⟨zl, h, Hl⟩ := cstZ_ok h
        obtain ⟨z, h, Hz⟩ := addF_ok h
        refine ⟨z, h, fun μ hμ => (Hz μ hμ _ _ (Hh μ hμ) (Hl μ hμ)).congr fun p => ?_⟩
        have hq2 : (2 : ℂ) ^ q = 2 ^ (q - 24) * 16777216 := by
          rw [show (16777216 : ℂ) = 2 ^ 24 by norm_num, ← pow_add, Nat.sub_add_cancel hq]
        have hre : (re : ℂ) = ((re / 16777216 : ℤ) : ℂ) * 16777216 + ((re % 16777216 : ℤ) : ℂ) := by
          have k : re = re / 16777216 * 16777216 + re % 16777216 := by omega
          exact_mod_cast k
        have him : (im : ℂ) = ((im / 16777216 : ℤ) : ℂ) * 16777216 + ((im % 16777216 : ℤ) : ℂ) := by
          have k : im = im / 16777216 * 16777216 + im % 16777216 := by omega
          exact_mod_cast k
        have h1 : (2 : ℂ) ^ (q - 24) ≠ 0 := pow_ne_zero _ two_ne_zero
        rw [hq2, hre, him]
        field_simp
        try ring
      · rw [hb, cond_true] at h
        exact cstZ_ok h

/-- the constant `(re + i im) / 2 ^ q` of a term, any number of digits up to `2 ^ (32 + 72)` -/
def tcst2 (q : ℕ) (e : SCLeaf1.K40Q.Term) (K : FR → Option A) : Option A := cstR 3 q e.2.1 e.2.2 K

theorem tcst2_ok {q : ℕ} {e : SCLeaf1.K40Q.Term} {K : FR → Option A} {r : A} (h : tcst2 q e K = some r) : ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → HolF μ z (fun _ => SCLeaf1.K40Q.cv e / 2 ^ q) := by
  unfold tcst2 at h
  obtain ⟨z, hz, H⟩ := cstR_ok 3 q e.2.1 e.2.2 h
  exact ⟨z, hz, fun μ hμ => (H μ hμ).congr fun p => by unfold SCLeaf1.K40Q.cv; rfl⟩

/-! ## 2. terms, sums -/

/-- one term: constant times `u1 ^ e1 u2 ^ e2 u3 ^ e3` -/
def termF2 (q : ℕ) (e : SCLeaf1.K40Q.Term) (p1 p2 p3 : FR × FR × FR × FR) (K : FR → Option A) : Option A :=
  onlyIf (Nat.ble e.1.1 3 && Nat.ble e.1.2.1 3 && Nat.ble e.1.2.2 3)
    (tcst2 q e fun c => mulF (pick e.1.1 p1.1 p1.2.1 p1.2.2.1 p1.2.2.2) (pick e.1.2.1 p2.1 p2.2.1 p2.2.2.1 p2.2.2.2) fun m12 =>
      mulF m12 (pick e.1.2.2 p3.1 p3.2.1 p3.2.2.1 p3.2.2.2) fun m => mulF c m K)

theorem termF2_ok {q : ℕ} {e : SCLeaf1.K40Q.Term} {p1 p2 p3 : FR × FR × FR × FR} {K : FR → Option A} {r : A} (h : termF2 q e p1 p2 p3 K = some r) :
    ∃ z : FR, K z = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ (t1 t2 t3 : P → ℝ),
      (HolF μ p1.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p1.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p1.2.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p1.2.2.2 (fun p => ((t1 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p2.2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p2.2.2.2 (fun p => ((t2 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p3.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p3.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p3.2.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p3.2.2.2 (fun p => ((t3 p : ℝ) : ℂ) ^ 3)) →
      HolF μ z (fun p => SCLeaf1.K40Q.tv (t1 p) (t2 p) (t3 p) e / 2 ^ q) := by
  unfold termF2 at h
  obtain ⟨c0, h⟩ := onlyIf_ok h
  simp only [Bool.and_eq_true, Nat.ble_eq] at c0
  obtain ⟨⟨b1, b2⟩, b3⟩ := c0
  obtain ⟨c, h, Hc⟩ := tcst2_ok h
  obtain ⟨m12, h, H1⟩ := mulF_ok h
  obtain ⟨m, h, H2⟩ := mulF_ok h
  obtain ⟨z, h, H3⟩ := mulF_ok h
  refine ⟨z, h, fun μ hμ t1 t2 t3 P1 P2 P3 => ?_⟩
  have g1 := pick_ok P1.1 P1.2.1 P1.2.2.1 P1.2.2.2 b1
  have g2 := pick_ok P2.1 P2.2.1 P2.2.2.1 P2.2.2.2 b2
  have g3 := pick_ok P3.1 P3.2.1 P3.2.2.1 P3.2.2.2 b3
  refine (H3 μ hμ _ _ (Hc μ hμ) (H2 μ hμ _ _ (H1 μ hμ _ _ g1 g2) g3)).congr fun p => ?_
  unfold SCLeaf1.K40Q.tv SCLeaf1.K40Q.mval
  ring

/-- the sum of the terms, added to `acc` -/
def sumF2 (q : ℕ) (p1 p2 p3 : FR × FR × FR × FR) : List SCLeaf1.K40Q.Term → FR → (FR → Option A) → Option A
  | [], acc, K => K acc
  | e :: L, acc, K => termF2 q e p1 p2 p3 fun t => addF acc t fun acc' => sumF2 q p1 p2 p3 L acc' K

theorem sumF2_ok {q : ℕ} {p1 p2 p3 : FR × FR × FR × FR} : ∀ (L : List SCLeaf1.K40Q.Term) {acc : FR} {K : FR → Option A} {r : A},
    sumF2 q p1 p2 p3 L acc K = some r → ∃ z : FR, K z = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ (t1 t2 t3 : P → ℝ) (a : P → ℂ),
      (HolF μ p1.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p1.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p1.2.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p1.2.2.2 (fun p => ((t1 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p2.2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p2.2.2.2 (fun p => ((t2 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p3.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p3.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p3.2.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p3.2.2.2 (fun p => ((t3 p : ℝ) : ℂ) ^ 3)) →
      HolF μ acc a → HolF μ z (fun p => a p + SCLeaf1.K40Q.lv (t1 p) (t2 p) (t3 p) L / 2 ^ q)
  | [], acc, K, r, h => ⟨acc, h, fun μ hμ t1 t2 t3 a _ _ _ ha => ha.congr fun p => by simp [SCLeaf1.K40Q.lv]⟩
  | e :: L, acc, K, r, h => by
      unfold sumF2 at h
      obtain ⟨t, h, Ht⟩ := termF2_ok h
      obtain ⟨acc', h, Ha⟩ := addF_ok h
      obtain ⟨z, hz, Hz⟩ := sumF2_ok L h
      refine ⟨z, hz, fun μ hμ t1 t2 t3 a P1 P2 P3 ha => ?_⟩
      have g := Ha μ hμ _ _ ha (Ht μ hμ t1 t2 t3 P1 P2 P3)
      refine (Hz μ hμ t1 t2 t3 _ P1 P2 P3 g).congr fun p => ?_
      rw [SCLeaf1.K40Q.lv_cons]
      ring

/-! ## 3. the sharpening from the tube -/

/-- **sharpening from the tube** `‖w2 - lv u A / 2 ^ QA‖ ≤ e / 2 ^ QE` (`QE ≤ 64`) on the box `B`, `n` Newton steps with pure restarts -/
def wT2 (B : MBox) (b2 b3 : Bool) (X0 HX QX Y0 HY QY S0 HS QS QA : ℕ) (Al : List SCLeaf1.K40Q.Term) (e QE n : ℕ) (K : FR → Option A) : Option A :=
  coefF B b2 b3 fun k4 k3 k2 k1 k0 =>
  coF B.k1 B.i1 tF1 fun rX => coF B.k2 B.i2 tF2 fun rY => coF B.k3 B.i3 tF3 fun rS =>
  mulF rX rX fun rx => mulF rY rY fun ry =>
  uF rx X0 HX QX fun u1 => uF ry Y0 HY QY fun u2 => uF rS S0 HS QS fun u3 =>
  powF u1 fun p1 => powF u2 fun p2 => powF u3 fun p3 =>
  sumF2 QA p1 p2 p3 Al zeF fun w0 =>
  onlyIf (Nat.ble QE 64)
    (nwP k4 k3 k2 k1 k0 64 n w0 (e * 2 ^ (64 - QE)) fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K)

/-- **the register of `w2` from the tube** (same statement as `wT_ok`) -/
theorem wT2_ok {B : MBox} {b2 b3 : Bool} {X0 HX QX Y0 HY QY S0 HS QS QA : ℕ} {Al : List SCLeaf1.K40Q.Term} {e QE n : ℕ} {K : FR → Option A} {z : A}
    (h : wT2 B b2 b3 X0 HX QX Y0 HY QY S0 HS QS QA Al e QE n K = some z) :
    ∃ W : FR, K W = some z ∧ ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
      RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 →
      ‖w2 - SCLeaf1.K40Q.lv (uX B X0 HX QX p) (uY B Y0 HY QY p) (uS B S0 HS QS p) Al / 2 ^ QA‖ ≤ (e : ℝ) / 2 ^ QE →
      Rg y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0 := by
  unfold wT2 at h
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
  obtain ⟨w0, h, Hw0⟩ := sumF2_ok Al h
  obtain ⟨cq, h⟩ := onlyIf_ok h
  have hQE : QE ≤ 64 := Nat.le_of_ble_eq_true cq
  obtain ⟨W, en, h, HN⟩ := nwP_ok _ h
  obtain ⟨Wf, hK, HSl⟩ := slkF_ok h
  refine ⟨Wf, hK, fun p w2 w3 hL hC hd => ?_⟩
  let P := {q : Pnt × ℂ × ℂ // RowL (kapP (B.S q.1) ^ 2) (Kc b2 (B.S q.1)) (Kc b3 (B.S q.1)) q.2.1 q.2.2 ∧
    RowC ((B.X q.1 ^ 2 : ℝ) : ℂ) ((B.Y q.1 ^ 2 : ℝ) : ℂ) q.2.1 q.2.2 ∧
    ‖q.2.1 - SCLeaf1.K40Q.lv (uX B X0 HX QX q.1) (uY B Y0 HY QY q.1) (uS B S0 HS QS q.1) Al / 2 ^ QA‖ ≤ (e : ℝ) / 2 ^ QE}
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
  have g1 := Hu1 _ hμ _ gx
  have g2 := Hu2 _ hμ _ gy
  have g3 := Hu3 _ hμ _ gS
  have P1 := Hp1 _ hμ _ g1
  have P2 := Hp2 _ hμ _ g2
  have P3 := Hp3 _ hμ _ g3
  have gw := Hw0 _ hμ (fun q => uX B X0 HX QX (π q)) (fun q => uY B Y0 HY QY (π q)) (fun q => uS B S0 HS QS (π q)) (fun _ => 0) P1 P2 P3 (zeF_ok hμ)
  have hroot : ∀ q : P, qv (C4f B b2 (π q)) (C3f B b2 (π q)) (C2f B b2 b3 (π q)) (C1f B b2 (π q)) (C0f B (π q)) q.1.2.1 = 0 :=
    fun q => rows_qv q.2.1 q.2.2.1
  have hb : ∀ q : P, ‖q.1.2.1 - (0 + SCLeaf1.K40Q.lv (uX B X0 HX QX (π q)) (uY B Y0 HY QY (π q)) (uS B S0 HS QS (π q)) Al / 2 ^ QA)‖ * 2 ^ 64 ≤
      ((e * 2 ^ (64 - QE) : ℕ) : ℝ) := fun q => by
    have d := q.2.2.2
    rw [zero_add]
    have ee : ((e * 2 ^ (64 - QE) : ℕ) : ℝ) = (e : ℝ) / 2 ^ QE * 2 ^ 64 := by
      have p2 : (2 : ℝ) ^ 64 = 2 ^ (64 - QE) * 2 ^ QE := by rw [← pow_add, Nat.sub_add_cancel hQE]
      rw [p2]; push_cast; field_simp
    rw [ee]
    exact mul_le_mul_of_nonneg_right d (by positivity)
  obtain ⟨N, GN, hN⟩ := HN (fun q : P => (π q).mu) hμ _ _ _ _ _ _ (fun q => q.1.2.1) G4 G3 G2 G1 G0 gw hroot hb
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

end SCLeaf1.K40Q.Sh

#print axioms SCLeaf1.K40Q.Sh.cstR_ok
#print axioms SCLeaf1.K40Q.Sh.sumF2_ok
#print axioms SCLeaf1.K40Q.Sh.wT2_ok

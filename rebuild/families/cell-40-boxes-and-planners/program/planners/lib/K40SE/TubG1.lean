import K40FE.TreeZ1
import K40G.SumV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40SE.TubG1` (stripLow1, 2026-12-24): the register of `w2` from a tube, with sums for all scales

`SCLeaf1.K40Q.Sh.wT2` adds the terms of the tube polynomial with `K40W.Flt.addF`, which gives nothing if the scales of the two numbers differ by more than
32 digits. One coefficient below about `2 ^ 15` (at the scale `2 ^ 48`) then costs the whole register, on every box: 11 to 17 percent of the solutions of the
tube parts of cell 40 had no register. Here the same program with `K40G.addG` (sum for all scales); where `addF` answers, the numbers are the same.
* `cstG`, `termG`, `sumG`, `wTG`, `wTG_ok`: as `cstR`, `termF2`, `sumF2`, `wT2`, `wT2_ok` of `SCLeaf1.K40Q.SharpTV2`, same statements;
* `wtjG`, `wtjG_ok`: as `BoxD.wtj`, `BoxD.wtj_ok` of `SCLeaf1.K40Q.TubeRgV1`;
* **`w9`, `w9_ok`**: the register of `w2` for a start `S : K40RN.G8.S8`, the same condition `S.cnd` as `K40RN.G8.w8`; on every box the best of several numbers of steps;
* `cov9`, `cov9_ok`, **`closed9_of`**: as `covG`, `covG_ok`, `K40FE.closedGz_of`; the statement `K40RN.G8.ClosedG` is the same.
-/

namespace K40SE

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8

section Sum

variable {A : Type}

/-- the constant `(re + i im) / 2 ^ q`, cut into parts of 24 digits (`f` cuts at most) -/
def cstG : ℕ → ℕ → ℤ → ℤ → (FR → Option A) → Option A
  | 0, q, re, im, K => cstZ q re im K
  | f + 1, q, re, im, K => cond (Nat.ble (re.natAbs + im.natAbs) 0xffffffff) (cstZ q re im K)
      (onlyIf (Nat.ble 24 q) (cstG f (q - 24) (re / 16777216) (im / 16777216) fun h =>
        cstZ q (re % 16777216) (im % 16777216) fun l => K40G.addG h l K))

theorem cstG_ok : ∀ (f q : ℕ) (re im : ℤ) {K : FR → Option A} {r : A}, cstG f q re im K = some r → ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → HolF μ z (fun _ => ((re : ℂ) + (im : ℂ) * Complex.I) / 2 ^ q)
  | 0, q, re, im, K, r, h => cstZ_ok h
  | f + 1, q, re, im, K, r, h => by
      simp only [cstG] at h
      cases hb : Nat.ble (re.natAbs + im.natAbs) 0xffffffff
      · rw [hb, Bool.cond_false] at h
        obtain ⟨c24, h⟩ := onlyIf_ok h
        have hq : 24 ≤ q := Nat.le_of_ble_eq_true c24
        obtain ⟨zh, h, Hh⟩ := cstG_ok f (q - 24) (re / 16777216) (im / 16777216) h
        obtain ⟨zl, h, Hl⟩ := cstZ_ok h
        obtain ⟨z, h, Hz⟩ := K40G.addG_ok h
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
      · rw [hb, Bool.cond_true] at h
        exact cstZ_ok h

/-- the constant `(re + i im) / 2 ^ q` of a term -/
def tcstG (q : ℕ) (e : Term) (K : FR → Option A) : Option A := cstG 3 q e.2.1 e.2.2 K

theorem tcstG_ok {q : ℕ} {e : Term} {K : FR → Option A} {r : A} (h : tcstG q e K = some r) : ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → HolF μ z (fun _ => cv e / 2 ^ q) := by
  unfold tcstG at h
  obtain ⟨z, hz, H⟩ := cstG_ok 3 q e.2.1 e.2.2 h
  exact ⟨z, hz, fun μ hμ => (H μ hμ).congr fun p => by unfold cv; rfl⟩

/-- one term: constant times `u1 ^ e1 u2 ^ e2 u3 ^ e3` -/
def termG (q : ℕ) (e : Term) (p1 p2 p3 : FR × FR × FR × FR) (K : FR → Option A) : Option A :=
  onlyIf (Nat.ble e.1.1 3 && Nat.ble e.1.2.1 3 && Nat.ble e.1.2.2 3)
    (tcstG q e fun c => mulF (pick e.1.1 p1.1 p1.2.1 p1.2.2.1 p1.2.2.2) (pick e.1.2.1 p2.1 p2.2.1 p2.2.2.1 p2.2.2.2) fun m12 =>
      mulF m12 (pick e.1.2.2 p3.1 p3.2.1 p3.2.2.1 p3.2.2.2) fun m => mulF c m K)

theorem termG_ok {q : ℕ} {e : Term} {p1 p2 p3 : FR × FR × FR × FR} {K : FR → Option A} {r : A} (h : termG q e p1 p2 p3 K = some r) :
    ∃ z : FR, K z = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ (t1 t2 t3 : P → ℝ),
      (HolF μ p1.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p1.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p1.2.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p1.2.2.2 (fun p => ((t1 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p2.2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p2.2.2.2 (fun p => ((t2 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p3.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p3.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p3.2.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p3.2.2.2 (fun p => ((t3 p : ℝ) : ℂ) ^ 3)) →
      HolF μ z (fun p => tv (t1 p) (t2 p) (t3 p) e / 2 ^ q) := by
  unfold termG at h
  obtain ⟨c0, h⟩ := onlyIf_ok h
  simp only [Bool.and_eq_true, Nat.ble_eq] at c0
  obtain ⟨⟨b1, b2⟩, b3⟩ := c0
  obtain ⟨c, h, Hc⟩ := tcstG_ok h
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
def sumG (q : ℕ) (p1 p2 p3 : FR × FR × FR × FR) : List Term → FR → (FR → Option A) → Option A
  | [], acc, K => K acc
  | e :: L, acc, K => termG q e p1 p2 p3 fun t => K40G.addG acc t fun acc' => sumG q p1 p2 p3 L acc' K

theorem sumG_ok {q : ℕ} {p1 p2 p3 : FR × FR × FR × FR} : ∀ (L : List Term) {acc : FR} {K : FR → Option A} {r : A},
    sumG q p1 p2 p3 L acc K = some r → ∃ z : FR, K z = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ (t1 t2 t3 : P → ℝ) (a : P → ℂ),
      (HolF μ p1.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p1.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p1.2.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p1.2.2.2 (fun p => ((t1 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p2.2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p2.2.2.2 (fun p => ((t2 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p3.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p3.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p3.2.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p3.2.2.2 (fun p => ((t3 p : ℝ) : ℂ) ^ 3)) →
      HolF μ acc a → HolF μ z (fun p => a p + lv (t1 p) (t2 p) (t3 p) L / 2 ^ q)
  | [], acc, K, r, h => ⟨acc, h, fun μ hμ t1 t2 t3 a _ _ _ ha => ha.congr fun p => by simp [lv]⟩
  | e :: L, acc, K, r, h => by
      unfold sumG at h
      obtain ⟨t, h, Ht⟩ := termG_ok h
      obtain ⟨acc', h, Ha⟩ := K40G.addG_ok h
      obtain ⟨z, hz, Hz⟩ := sumG_ok L h
      refine ⟨z, hz, fun μ hμ t1 t2 t3 a P1 P2 P3 ha => ?_⟩
      have g := Ha μ hμ _ _ ha (Ht μ hμ t1 t2 t3 P1 P2 P3)
      refine (Hz μ hμ t1 t2 t3 _ P1 P2 P3 g).congr fun p => ?_
      rw [lv_cons]
      ring

/-- the sharpening from the tube (`SCLeaf1.K40Q.Sh.wT2`) with sums for all scales -/
def wTG (B : MBox) (b2 b3 : Bool) (X0 HX QX Y0 HY QY S0 HS QS QA : ℕ) (Al : List Term) (e QE n : ℕ) (K : FR → Option A) : Option A :=
  coefF B b2 b3 fun k4 k3 k2 k1 k0 =>
  coF B.k1 B.i1 tF1 fun rX => coF B.k2 B.i2 tF2 fun rY => coF B.k3 B.i3 tF3 fun rS =>
  mulF rX rX fun rx => mulF rY rY fun ry =>
  uF rx X0 HX QX fun u1 => uF ry Y0 HY QY fun u2 => uF rS S0 HS QS fun u3 =>
  powF u1 fun p1 => powF u2 fun p2 => powF u3 fun p3 =>
  sumG QA p1 p2 p3 Al zeF fun w0 =>
  onlyIf (Nat.ble QE 64)
    (nwP k4 k3 k2 k1 k0 64 n w0 (e * 2 ^ (64 - QE)) fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K)

/-- **the register of `w2` from the tube** (same statement as `SCLeaf1.K40Q.Sh.wT2_ok`) -/
theorem wTG_ok {B : MBox} {b2 b3 : Bool} {X0 HX QX Y0 HY QY S0 HS QS QA : ℕ} {Al : List Term} {e QE n : ℕ} {K : FR → Option A} {z : A}
    (h : wTG B b2 b3 X0 HX QX Y0 HY QY S0 HS QS QA Al e QE n K = some z) :
    ∃ W : FR, K W = some z ∧ ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
      RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 →
      ‖w2 - lv (uX B X0 HX QX p) (uY B Y0 HY QY p) (uS B S0 HS QS p) Al / 2 ^ QA‖ ≤ (e : ℝ) / 2 ^ QE →
      Rg y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0 := by
  unfold wTG at h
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
  obtain ⟨w0, h, Hw0⟩ := sumG_ok Al h
  obtain ⟨cq, h⟩ := onlyIf_ok h
  have hQE : QE ≤ 64 := Nat.le_of_ble_eq_true cq
  obtain ⟨W, en, h, HN⟩ := nwP_ok _ h
  obtain ⟨Wf, hK, HSl⟩ := slkF_ok h
  refine ⟨Wf, hK, fun p w2 w3 hL hC hd => ?_⟩
  let P := {q : Pnt × ℂ × ℂ // RowL (kapP (B.S q.1) ^ 2) (Kc b2 (B.S q.1)) (Kc b3 (B.S q.1)) q.2.1 q.2.2 ∧
    RowC ((B.X q.1 ^ 2 : ℝ) : ℂ) ((B.Y q.1 ^ 2 : ℝ) : ℂ) q.2.1 q.2.2 ∧
    ‖q.2.1 - lv (uX B X0 HX QX q.1) (uY B Y0 HY QY q.1) (uS B S0 HS QS q.1) Al / 2 ^ QA‖ ≤ (e : ℝ) / 2 ^ QE}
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
  have hroot : ∀ q : P, SCLeaf1.K40Q.Sh.qv (C4f B b2 (π q)) (C3f B b2 (π q)) (C2f B b2 b3 (π q)) (C1f B b2 (π q)) (C0f B (π q)) q.1.2.1 = 0 :=
    fun q => rows_qv q.2.1 q.2.2.1
  have hb : ∀ q : P, ‖q.1.2.1 - (0 + lv (uX B X0 HX QX (π q)) (uY B Y0 HY QY (π q)) (uS B S0 HS QS (π q)) Al / 2 ^ QA)‖ * 2 ^ 64 ≤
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

/-- the program of the tube `j` on any box `B` -/
def wtjG (D : BoxD) (j : Fin 4) (B : MBox) (n : ℕ) : (FR → Option A) → Option A :=
  wTG B D.b2 D.b3 D.X0.toNat D.HX.toNat D.QX D.Y0.toNat D.HY.toNat D.QY D.S0.toNat D.HS.toNat D.QS D.QA (D.tA j) (D.tE j) D.QE n

theorem wtjG_ok (D : BoxD) (hX : 0 ≤ D.X0) (hHX : 0 ≤ D.HX) (hY : 0 ≤ D.Y0) (hHY : 0 ≤ D.HY) (hS : 0 ≤ D.S0) (hHS : 0 ≤ D.HS)
    (j : Fin 4) (B : MBox) (n : ℕ) : RgOk D.b2 D.b3 (D.tube j) B (A := A) (fun K => wtjG D j B n K) := by
  intro K r h
  replace h : wtjG D j B n K = some r := h
  unfold wtjG at h
  obtain ⟨W, hK, H⟩ := wTG_ok h
  refine ⟨W, hK, fun p w2 w3 hL hC hP => H p w2 w3 hL hC ?_⟩
  have c1 : ((D.X0.toNat : ℕ) : ℝ) = (D.X0 : ℝ) := by have := Int.toNat_of_nonneg hX; exact_mod_cast this
  have c2 : ((D.HX.toNat : ℕ) : ℝ) = (D.HX : ℝ) := by have := Int.toNat_of_nonneg hHX; exact_mod_cast this
  have c3 : ((D.Y0.toNat : ℕ) : ℝ) = (D.Y0 : ℝ) := by have := Int.toNat_of_nonneg hY; exact_mod_cast this
  have c4 : ((D.HY.toNat : ℕ) : ℝ) = (D.HY : ℝ) := by have := Int.toNat_of_nonneg hHY; exact_mod_cast this
  have c5 : ((D.S0.toNat : ℕ) : ℝ) = (D.S0 : ℝ) := by have := Int.toNat_of_nonneg hS; exact_mod_cast this
  have c6 : ((D.HS.toNat : ℕ) : ℝ) = (D.HS : ℝ) := by have := Int.toNat_of_nonneg hHS; exact_mod_cast this
  have e1 : uX B D.X0.toNat D.HX.toNat D.QX p = (B.X p * B.X p * 2 ^ D.QX - D.X0) / D.HX := by unfold uX; rw [c1, c2]
  have e2 : uY B D.Y0.toNat D.HY.toNat D.QY p = (B.Y p * B.Y p * 2 ^ D.QY - D.Y0) / D.HY := by unfold uY; rw [c3, c4]
  have e3 : uS B D.S0.toNat D.HS.toNat D.QS p = (B.S p * 2 ^ D.QS - D.S0) / D.HS := by unfold uS; rw [c5, c6]
  rw [e1, e2, e3]
  simp only [BoxD.tube, tubeC] at hP
  exact hP

end Sum

/-! ## the start of a solution -/

/-- the tube, only if its box belongs to the pattern (`K40RN.G2.tubOK`) -/
def tubG (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (m : ℕ) (B : MBox) {A : Type} (K : FR → Option A) : Option A := cond (G2.tubOK b2 b3 T) (wtjG T j B m K) none

theorem tubG_ok (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (m : ℕ) (B : MBox) {A : Type} : RgOk b2 b3 (T.tube j) B (A := A) (fun K => tubG b2 b3 T j m B K) := by
  intro K r h
  have h : cond (G2.tubOK b2 b3 T) (wtjG T j B m K) none = some r := h
  cases ht : G2.tubOK b2 b3 T with
  | false => rw [ht] at h; exact absurd h (by simp)
  | true =>
    rw [ht, Bool.cond_true] at h
    simp only [G2.tubOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨e2, e3⟩, ⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := ht
    have := wtjG_ok T a1 a2 a3 a4 a5 a6 j B m K r h
    rw [e2, e3] at this
    exact this

/-- the first register that exists -/
def pkF {A : Type} (o : Option FR) (K : FR → Option A) (e : Unit → Option A) : Option A := match o with
  | some W => K W
  | none => e ()

/-- a property of the registers of a program holds for the register it gives out -/
theorem reg_of {Q : FR → Prop} {f : (FR → Option FR) → Option FR} (hf : ∀ (K : FR → Option FR) (r : FR), f K = some r → ∃ W : FR, K W = some r ∧ Q W) {W : FR} (h : f (fun W => some W) = some W) : Q W := by
  obtain ⟨W', e, q⟩ := hf _ _ h
  rw [← Option.some.inj e]; exact q

theorem pkF_ok {A : Type} {Q : FR → Prop} {o : Option FR} {K : FR → Option A} {e : Unit → Option A} {r : A} (h : pkF o K e = some r) (ho : ∀ W, o = some W → Q W)
    (he : e () = some r → ∃ W : FR, K W = some r ∧ Q W) : ∃ W : FR, K W = some r ∧ Q W := by
  cases o with
  | some W => exact ⟨W, h, ho W rfl⟩
  | none => exact he h

/-- of two registers the one with the smaller rest (the part that knows nothing of the point of the box) -/
def btF (a b : Option FR) : Option FR := match a, b with
  | some x, some y => cond (Nat.ble (Nat.shiftLeft (Nat.shiftRight x.m 320) y.q) (Nat.shiftLeft (Nat.shiftRight y.m 320) x.q)) (some x) (some y)
  | some x, none => some x
  | none, b => b

theorem btF_ok {Q : FR → Prop} {a b : Option FR} (ha : ∀ W, a = some W → Q W) (hb : ∀ W, b = some W → Q W) : ∀ W, btF a b = some W → Q W := by
  intro W h
  cases a with
  | none => exact hb W h
  | some x =>
    cases b with
    | none => exact ha W h
    | some y =>
      have h : cond (Nat.ble (Nat.shiftLeft (Nat.shiftRight x.m 320) y.q) (Nat.shiftLeft (Nat.shiftRight y.m 320) x.q)) (some x) (some y) = some W := h
      cases c : Nat.ble (Nat.shiftLeft (Nat.shiftRight x.m 320) y.q) (Nat.shiftLeft (Nat.shiftRight y.m 320) x.q) with
      | true => rw [c, Bool.cond_true] at h; exact ha W h
      | false => rw [c, Bool.cond_false] at h; exact hb W h

/-- the register from the tube `j` with `m` steps with pure restarts and `n` steps that keep the point of the box -/
def tubR (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (m n : ℕ) (B : MBox) : Option FR := K40W.wfS b2 b3 n B (fun K => tubG b2 b3 T j m B K) fun W => some W

/-- **the register of `w2` on a box** for a start `S`; other than `K40RN.G8.w8` only at tubes: sums for all scales, and of the numbers of steps `(m, n)` of the
start, `(3, 0)`, `(4, 4)`, `(0, 6)` the register with the smallest rest; if none of them exists (the derivative meets 0, or the last correction is below
`2 ^ (-32)`) fewer steps, at last the tube alone. The condition `S.cnd` does not contain the numbers of steps. -/
def w9 (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match S with
  | .tube T j m n => pkF (btF (tubR b2 b3 T j m n B) (btF (tubR b2 b3 T j 4 4 B) (btF (tubR b2 b3 T j 0 6 B) (cond (Nat.beq m 3) none (tubR b2 b3 T j 3 0 B))))) K fun _ =>
      pkF (tubR b2 b3 T j 2 0 B) K fun _ => pkF (tubR b2 b3 T j 1 0 B) K fun _ => tubG b2 b3 T j 0 B K
  | S => w8 b2 b3 S B K

theorem w9_ok (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => w9 b2 b3 S B K) := by
  cases S with
  | disc D n => exact w8_ok b2 b3 (.disc D n) B
  | tube T j m n =>
    intro K r h
    have u (m n : ℕ) := fun W hW => reg_of (wS_rg (P := T.tube j) (wf := fun K => tubG b2 b3 T j m B K) (tubG_ok b2 b3 T j m B) n) (W := W) hW
    replace h : pkF (btF (tubR b2 b3 T j m n B) (btF (tubR b2 b3 T j 4 4 B) (btF (tubR b2 b3 T j 0 6 B) (cond (Nat.beq m 3) none (tubR b2 b3 T j 3 0 B))))) K (fun _ =>
      pkF (tubR b2 b3 T j 2 0 B) K fun _ => pkF (tubR b2 b3 T j 1 0 B) K fun _ => tubG b2 b3 T j 0 B K) = some r := h
    refine pkF_ok h (btF_ok (u m n) (btF_ok (u 4 4) (btF_ok (u 0 6) fun W hW => ?_))) fun h => ?_
    · cases c : Nat.beq m 3 with
      | true => rw [c, Bool.cond_true] at hW; exact absurd hW (by simp)
      | false => rw [c, Bool.cond_false] at hW; exact u 3 0 W hW
    refine pkF_ok h (u 2 0) fun h => ?_
    refine pkF_ok h (u 1 0) fun h => ?_
    exact tubG_ok b2 b3 T j 0 B K r h
  | root q n => exact w8_ok b2 b3 (.root q n) B
  | root2 q n => exact w8_ok b2 b3 (.root2 q n) B

/-! ## the cases -/

/-- the cases hold every cube root of every chart (`K40RN.G8.covG` with `w9`) -/
def cov9 (b2 b3 : Bool) (S : S8) (cs : List Cas) (B : MBox) : Bool :=
  match w9 b2 b3 S B fun w => coF B.k3 B.i3 tF3 fun s => rowF b2 b3 s w fun w3 => chkC w w3 cs 0 (chkC w w3 cs 1 (chkC w w3 cs 2 (chkC w w3 cs 3 (chkC w w3 cs 4 (chkC w w3 cs 5 (some true)))))) with
  | none => false
  | some b => b

variable {b2 b3 : Bool} {S : S8} {ξ η s : ℝ}

theorem cov9_ok {cs : List Cas} {B : MBox} (h : cov9 b2 b3 S cs B = true) (hB : B.Mem ξ η s) : CovG b2 b3 (S.cnd b2 b3) ξ η s cs := by
  intro w2 w3 hξ hη hw hD c L hL
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold cov9 at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i b hb
  obtain ⟨W, hb, HW⟩ := w9_ok b2 b3 S B _ _ hb
  obtain ⟨T, hb, HS⟩ := coF_ok hb
  obtain ⟨w3', hb, H3⟩ := rowF_ok hb
  obtain ⟨hb, C0⟩ := chkC_ok hb
  obtain ⟨hb, C1⟩ := chkC_ok hb
  obtain ⟨hb, C2⟩ := chkC_ok hb
  obtain ⟨hb, C3⟩ := chkC_ok hb
  obtain ⟨hb, C4⟩ := chkC_ok hb
  obtain ⟨-, C5⟩ := chkC_ok (hb.trans (by rw [h]))
  have eX : B.X p0 = ξ := e1.symm
  have eY : B.Y p0 = η := e2.symm
  have eS : co B.k3 B.i3 p0.t3 = s := e3.symm
  obtain ⟨π, hπ⟩ : ∃ π : Unit → Pnt, π = fun _ => p0 := ⟨_, rfl⟩
  have hμ (u : Unit) : Mo L35.y (π u).mu := (π u).mo
  have hold : HolF (fun u => (π u).mu) W (fun _ => w2) := fun u => by
    rw [hπ]; exact HW p0 w2 w3 (by rw [show B.S p0 = s from eS]; exact hw.L) (by rw [eX, eY]; exact hw.C) (by rw [eX, eY, show B.S p0 = s from eS]; exact hD)
  have hs := HS _ hμ (fun u => (π u).t3) (tF3_ok π)
  have h3 : HolF (fun u => (π u).mu) w3' (fun _ => w3) := H3 _ hμ (fun u => co B.k3 B.i3 (π u).t3) (fun _ => w2) (fun _ => w3) hs hold (fun u => by
    rw [hπ]; show RowL (kapP (co B.k3 B.i3 p0.t3) ^ 2) _ _ _ _; rw [eS]; exact hw.L)
  fin_cases c
  · exact C0 _ hμ _ _ hold h3 () L hL
  · exact C1 _ hμ _ _ hold h3 () L hL
  · exact C2 _ hμ _ _ hold h3 () L hL
  · exact C3 _ hμ _ _ hold h3 () L hL
  · exact C4 _ hμ _ _ hold h3 () L hL
  · exact C5 _ hμ _ _ hold h3 () L hL

/-- **one solution on a box is closed** if all its cases are closed for the points with the cubic condition (`K40FE.closedGz_of` with `cov9`) -/
theorem closed9_of (b2 b3 : Bool) (S : S8) (B : MBox) (cs : List Cas) (hC : cov9 b2 b3 S cs B = true) (H : ∀ ξ η s : ℝ, B.Mem ξ η s → η ≤ ξ → FPCz b2 b3 (S.cnd b2 b3) ξ η s (rootsL cs)) : ClosedG b2 b3 S B := by
  intro ξ η s hB hle hη w2 w3 r hj W
  have hξ : 0 < ξ := lt_of_lt_of_le hη hle
  have hw := W.rows
  refine no_wdat_of_noUZ (b2 := b2) (b3 := b3) (x := ξ ^ 2) (y := η ^ 2) (s := s) (by positivity) (by positivity) (fun c => ?_) r W
  have nJ : wJ c w2 w3 ≠ 0 := by
    have := hw.w2_ne; have := hw.w3_ne
    fin_cases c <;> first | assumption | exact one_ne_zero
  obtain ⟨L, hL⟩ := IsAlgClosed.exists_pow_nat_eq (-wP c w2 w3 / wJ c w2 w3) (n := 3) (by norm_num)
  have hL' : L ^ 3 * wJ c w2 w3 = -wP c w2 w3 := by rw [hL]; field_simp
  refine ⟨L, hL', fun m => ?_⟩
  have hm : (om ^ (m : ℕ) * L) ^ 3 * wJ c w2 w3 = -wP c w2 w3 := by
    have e : (om ^ (m : ℕ)) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, om_cube, one_pow]
    rw [mul_pow, e, one_mul]; exact hL'
  rcases cov9_ok hC hB w2 w3 hξ hη hw hj c _ hm with ⟨a, ha, hac, hn⟩ | hno
  · subst hac
    exact noU_disc (H ξ η s hB hle w2 w3 r hξ hη W hj (a, rootL) (List.mem_map.mpr ⟨a, ha, rfl⟩) _ hm hn)
  · exact fun u _ κ r hR _ _ _ _ _ _ => hno u κ r hR

end K40SE

#print axioms K40SE.wTG_ok
#print axioms K40SE.w9_ok
#print axioms K40SE.closed9_of

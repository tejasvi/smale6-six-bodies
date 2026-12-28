import SCLeaf1.K40Q.SharpV3
import SCLeaf1.K40Q.TMV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `SCLeaf1.K40Q.SharpTV1` (scLeaf1, 2026-12-23): cell 40, the SHARPENING STARTED FROM THE TUBE (`wT`), order of cell40lead3

The cell check (`SCLeaf1.K40Q.BoxV1.box_sound` on the box in `(x, y, s)` that covers the cell) says `‖w2 - a_j(u)‖ ≤ e_j` with the coordinates
`u1 = (x 2 ^ QX - X0) / HX`, `u2 = (y 2 ^ QY - Y0) / HY`, `u3 = (s 2 ^ QS - S0) / HS` of the covering box. Here, on any box `B : MBox` inside the cell:
* registers of `u1, u2, u3` from the point of `B` (`x = X ^ 2`, `y = Y ^ 2`; `1 / HX` etc. by `invF`), the register of `a_j(u)` from the term list
  (`sumF`: one constant, two products and one sum per term), as the start of the Newton steps with pure restarts (`nwP`), error `e_j`;
* **`wT_ok`**: if the rows hold at the point and `‖w2 - lv u A / 2 ^ QA‖ ≤ e / 2 ^ QE`, the final register holds `w2` at the point (`PT.Rg`, count 1,
  window clean), the same form as `wP_ok`.
-/

namespace SCLeaf1.K40Q.Sh

open K40W K40W.Flt PT PT.L35 RGC.K40B.Curve

variable {A : Type}

/-! ## 1. the polynomial of the cell as a register -/

/-- the register of `u ^ e` (`e ≤ 3`) -/
def pick (e : ℕ) (r0 r1 r2 r3 : FR) : FR := bsel (Nat.beq e 0) r0 (bsel (Nat.beq e 1) r1 (bsel (Nat.beq e 2) r2 r3))

theorem pick_ok {P : Type} {μ : P → ℕ → ℂ} {r0 r1 r2 r3 : FR} {u : P → ℂ} (h0 : HolF μ r0 (fun p => u p ^ 0)) (h1 : HolF μ r1 (fun p => u p ^ 1))
    (h2 : HolF μ r2 (fun p => u p ^ 2)) (h3 : HolF μ r3 (fun p => u p ^ 3)) {e : ℕ} (he : e ≤ 3) : HolF μ (pick e r0 r1 r2 r3) (fun p => u p ^ e) := by
  interval_cases e
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- the constant `(re + i im) / 2 ^ q` of a term -/
def tcst (q : ℕ) (e : SCLeaf1.K40Q.Term) (K : FR → Option A) : Option A :=
  cstF (e.2.1.toNat) ((-e.2.1).toNat) (e.2.2.toNat) ((-e.2.2).toNat) q K

theorem tcst_ok {q : ℕ} {e : SCLeaf1.K40Q.Term} {K : FR → Option A} {r : A} (h : tcst q e K = some r) : ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → HolF μ z (fun _ => SCLeaf1.K40Q.cv e / 2 ^ q) := by
  unfold tcst at h
  obtain ⟨z, hz, H⟩ := cstF_ok h
  refine ⟨z, hz, fun μ hμ => (H μ hμ).congr fun p => ?_⟩
  unfold cstV SCLeaf1.K40Q.cv
  have e1 : ((e.2.1.toNat : ℤ) - ((-e.2.1).toNat : ℤ)) = e.2.1 := by omega
  have e2 : ((e.2.2.toNat : ℤ) - ((-e.2.2).toNat : ℤ)) = e.2.2 := by omega
  rw [e1, e2]

/-- one term: constant times `u1 ^ e1 u2 ^ e2 u3 ^ e3` -/
def termF (q : ℕ) (e : SCLeaf1.K40Q.Term) (p1 p2 p3 : FR × FR × FR × FR) (K : FR → Option A) : Option A :=
  onlyIf (Nat.ble e.1.1 3 && Nat.ble e.1.2.1 3 && Nat.ble e.1.2.2 3)
    (tcst q e fun c => mulF (pick e.1.1 p1.1 p1.2.1 p1.2.2.1 p1.2.2.2) (pick e.1.2.1 p2.1 p2.2.1 p2.2.2.1 p2.2.2.2) fun m12 =>
      mulF m12 (pick e.1.2.2 p3.1 p3.2.1 p3.2.2.1 p3.2.2.2) fun m => mulF c m K)

/-- registers `(u ^ 0, u ^ 1, u ^ 2, u ^ 3)` -/
def powF (u : FR) (K : FR × FR × FR × FR → Option A) : Option A := mulF u u fun u2 => mulF u2 u fun u3 => K (oneF, u, u2, u3)

theorem powF_ok {u : FR} {K : FR × FR × FR × FR → Option A} {r : A} (h : powF u K = some r) : ∃ t : FR × FR × FR × FR, K t = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, HolF μ u f →
      HolF μ t.1 (fun p => f p ^ 0) ∧ HolF μ t.2.1 (fun p => f p ^ 1) ∧ HolF μ t.2.2.1 (fun p => f p ^ 2) ∧ HolF μ t.2.2.2 (fun p => f p ^ 3) := by
  unfold powF at h
  obtain ⟨u2, h, H1⟩ := mulF_ok h
  obtain ⟨u3, h, H2⟩ := mulF_ok h
  refine ⟨(oneF, u, u2, u3), h, fun μ hμ f hf => ⟨(oneF_ok hμ).congr fun p => by ring, hf.congr fun p => by ring,
    (H1 μ hμ _ _ hf hf).congr fun p => by ring, (H2 μ hμ _ _ (H1 μ hμ _ _ hf hf) hf).congr fun p => by ring⟩⟩

theorem termF_ok {q : ℕ} {e : SCLeaf1.K40Q.Term} {p1 p2 p3 : FR × FR × FR × FR} {K : FR → Option A} {r : A} (h : termF q e p1 p2 p3 K = some r) :
    ∃ z : FR, K z = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ (t1 t2 t3 : P → ℝ),
      (HolF μ p1.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p1.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p1.2.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p1.2.2.2 (fun p => ((t1 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p2.2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p2.2.2.2 (fun p => ((t2 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p3.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p3.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p3.2.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p3.2.2.2 (fun p => ((t3 p : ℝ) : ℂ) ^ 3)) →
      HolF μ z (fun p => SCLeaf1.K40Q.tv (t1 p) (t2 p) (t3 p) e / 2 ^ q) := by
  unfold termF at h
  obtain ⟨c0, h⟩ := onlyIf_ok h
  simp only [Bool.and_eq_true, Nat.ble_eq] at c0
  obtain ⟨⟨b1, b2⟩, b3⟩ := c0
  obtain ⟨c, h, Hc⟩ := tcst_ok h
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
def sumF (q : ℕ) (p1 p2 p3 : FR × FR × FR × FR) : List SCLeaf1.K40Q.Term → FR → (FR → Option A) → Option A
  | [], acc, K => K acc
  | e :: L, acc, K => termF q e p1 p2 p3 fun t => addF acc t fun acc' => sumF q p1 p2 p3 L acc' K

theorem sumF_ok {q : ℕ} {p1 p2 p3 : FR × FR × FR × FR} : ∀ (L : List SCLeaf1.K40Q.Term) {acc : FR} {K : FR → Option A} {r : A},
    sumF q p1 p2 p3 L acc K = some r → ∃ z : FR, K z = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ (t1 t2 t3 : P → ℝ) (a : P → ℂ),
      (HolF μ p1.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p1.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p1.2.2.1 (fun p => ((t1 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p1.2.2.2 (fun p => ((t1 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p2.2.2.1 (fun p => ((t2 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p2.2.2.2 (fun p => ((t2 p : ℝ) : ℂ) ^ 3)) →
      (HolF μ p3.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 0) ∧ HolF μ p3.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 1) ∧ HolF μ p3.2.2.1 (fun p => ((t3 p : ℝ) : ℂ) ^ 2) ∧
        HolF μ p3.2.2.2 (fun p => ((t3 p : ℝ) : ℂ) ^ 3)) →
      HolF μ acc a → HolF μ z (fun p => a p + SCLeaf1.K40Q.lv (t1 p) (t2 p) (t3 p) L / 2 ^ q)
  | [], acc, K, r, h => ⟨acc, h, fun μ hμ t1 t2 t3 a _ _ _ ha => ha.congr fun p => by simp [SCLeaf1.K40Q.lv]⟩
  | e :: L, acc, K, r, h => by
      unfold sumF at h
      obtain ⟨t, h, Ht⟩ := termF_ok h
      obtain ⟨acc', h, Ha⟩ := addF_ok h
      obtain ⟨z, hz, Hz⟩ := sumF_ok L h
      refine ⟨z, hz, fun μ hμ t1 t2 t3 a P1 P2 P3 ha => ?_⟩
      have g := Ha μ hμ _ _ ha (Ht μ hμ t1 t2 t3 P1 P2 P3)
      refine (Hz μ hμ t1 t2 t3 _ P1 P2 P3 g).congr fun p => ?_
      rw [SCLeaf1.K40Q.lv_cons]
      ring

/-! ## 2. the coordinates of the covering box -/

/-- `u = (v * 2 ^ Q - V0) / H` from the register of `v` -/
def uF (v : FR) (V0 H Q : ℕ) (K : FR → Option A) : Option A :=
  cstF (2 ^ Q) 0 0 0 0 fun c => cstF V0 0 0 0 0 fun c0 => cstF H 0 0 0 0 fun ch => invF ch fun ih =>
    mulF v c fun vc => subF vc c0 fun d => mulF d ih K

theorem uF_ok {v : FR} {V0 H Q : ℕ} {K : FR → Option A} {r : A} (h : uF v V0 H Q K = some r) : ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℝ, HolF μ v (fun p => ((f p : ℝ) : ℂ)) →
      HolF μ z (fun p => (((f p * 2 ^ Q - V0) / H : ℝ) : ℂ)) := by
  unfold uF at h
  obtain ⟨c, h, Hc⟩ := cstF_ok h
  obtain ⟨c0, h, H0⟩ := cstF_ok h
  obtain ⟨ch, h, Hh⟩ := cstF_ok h
  obtain ⟨ih, h, Hi⟩ := invF_ok h
  obtain ⟨vc, h, H1⟩ := mulF_ok h
  obtain ⟨d, h, H2⟩ := subF_ok h
  obtain ⟨z, h, H3⟩ := mulF_ok h
  refine ⟨z, h, fun μ hμ f hf => ?_⟩
  obtain ⟨_, gi⟩ := Hi μ hμ _ (Hh μ hμ)
  refine (H3 μ hμ _ _ (H2 μ hμ _ _ (H1 μ hμ _ _ hf (Hc μ hμ)) (H0 μ hμ)) gi).congr fun p => ?_
  unfold cstV
  push_cast
  ring

/-! ## 3. the sharpening from the tube -/

/-- **sharpening from the tube** `‖w2 - lv u A / 2 ^ QA‖ ≤ e / 2 ^ QE` (`QE ≤ 64`) on the box `B`, `n` Newton steps with pure restarts -/
def wT (B : MBox) (b2 b3 : Bool) (X0 HX QX Y0 HY QY S0 HS QS QA : ℕ) (Al : List SCLeaf1.K40Q.Term) (e QE n : ℕ) (K : FR → Option A) : Option A :=
  coefF B b2 b3 fun k4 k3 k2 k1 k0 =>
  coF B.k1 B.i1 tF1 fun rX => coF B.k2 B.i2 tF2 fun rY => coF B.k3 B.i3 tF3 fun rS =>
  mulF rX rX fun rx => mulF rY rY fun ry =>
  uF rx X0 HX QX fun u1 => uF ry Y0 HY QY fun u2 => uF rS S0 HS QS fun u3 =>
  powF u1 fun p1 => powF u2 fun p2 => powF u3 fun p3 =>
  sumF QA p1 p2 p3 Al zeF fun w0 =>
  onlyIf (Nat.ble QE 64)
    (nwP k4 k3 k2 k1 k0 64 n w0 (e * 2 ^ (64 - QE)) fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K)

/-- the coordinates of the covering box at a point of `B` -/
noncomputable def uX (B : MBox) (X0 HX QX : ℕ) (p : Pnt) : ℝ := ((B.X p * B.X p) * 2 ^ QX - X0) / HX
noncomputable def uY (B : MBox) (Y0 HY QY : ℕ) (p : Pnt) : ℝ := ((B.Y p * B.Y p) * 2 ^ QY - Y0) / HY
noncomputable def uS (B : MBox) (S0 HS QS : ℕ) (p : Pnt) : ℝ := (B.S p * 2 ^ QS - S0) / HS

/-- **the register of `w2` from the tube** -/
theorem wT_ok {B : MBox} {b2 b3 : Bool} {X0 HX QX Y0 HY QY S0 HS QS QA : ℕ} {Al : List SCLeaf1.K40Q.Term} {e QE n : ℕ} {K : FR → Option A} {z : A}
    (h : wT B b2 b3 X0 HX QX Y0 HY QY S0 HS QS QA Al e QE n K = some z) :
    ∃ W : FR, K W = some z ∧ ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
      RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 →
      ‖w2 - SCLeaf1.K40Q.lv (uX B X0 HX QX p) (uY B Y0 HY QY p) (uS B S0 HS QS p) Al / 2 ^ QA‖ ≤ (e : ℝ) / 2 ^ QE →
      Rg y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0 := by
  unfold wT at h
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
  obtain ⟨w0, h, Hw0⟩ := sumF_ok Al h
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

#print axioms SCLeaf1.K40Q.Sh.sumF_ok
#print axioms SCLeaf1.K40Q.Sh.uF_ok
#print axioms SCLeaf1.K40Q.Sh.wT_ok

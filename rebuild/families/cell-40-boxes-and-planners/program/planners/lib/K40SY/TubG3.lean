import K40SX.TubG1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40SY.TubG3` (k40Leaf1, 2026-12-24): a sharper register of `w2` from a tube

A tube is a polynomial `a` with a radius `e`: `|w2 - a| <= e`. The polynomial is good to five or six digits, but the radius is often as large as half the distance to the next solution, and the
Newton steps of `K40SX.w9` start from the radius: with `e` of that size the error bound `errB` grows instead of falling, and no halving of the box helps. Here the distance is read from the residue:
if `N = a - P(a) / P'(a)`, then `|w2 - N| <= errB |w2 - a|` and so `|w2 - a| <= |N - a| + errB |w2 - a|`. Starting from `e` this is repeated in integers (`itD`); as soon as `errB e < e` it falls to the size of the residue.
* `supE`, `itD`, `itD_ok`; `nwR`, **`nwR_ok`** (as `SCLeaf1.K40Q.Sh.nwP_ok`, same statement); `wTR`, `wTR_ok`, `wtjR`, `wtjR_ok`, `tubH`, `tubH_ok` (as in `K40SX.TubG1`);
* **`w10`, `w10_ok`**: the register for a start `S : K40RN.G8.S8`, the same condition `S.cnd`; `K40SX.w9` if its rest is below `2 ^ -16`, else the best of it and of 16 steps of `K40W.wfS` after 0 to 3 of the new steps (near a double root the quartic loses three digits, the steps in the small weight do not);
* `cov10`, `cov10_ok`, **`closed10_of`**: as `cov9`, `closed9_of`; the statement `K40RN.G8.ClosedG` is the same.
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

section Sum

variable {A : Type}

/-! ## the distance from the residue -/

/-- upper bound of `‖f‖ 2 ^ QE` from the register of `f` -/
def supE (x : FR) (QE : ℕ) : ℕ := tm x.m * 2 ^ QE / 2 ^ x.q + 1

theorem supE_ge {z : ℝ} {x : FR} (QE : ℕ) (h : z * 2 ^ x.q ≤ (tm x.m : ℝ)) : z * 2 ^ QE ≤ (supE x QE : ℝ) := by
  have d := div_le_succ (tm x.m * 2 ^ QE) (2 ^ x.q) (by positivity)
  have e : z * 2 ^ QE ≤ (tm x.m : ℝ) * 2 ^ QE / 2 ^ x.q := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ QE)
    linarith
  unfold supE
  push_cast at d ⊢
  linarith

/-- `x -> min x (rho + errB x)`, `n` times -/
def itD (ig p2 p3 c4 : FR) (QE ρ : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => frc (ρ + errB ig p2 p3 c4 x QE) fun z => itD ig p2 p3 c4 QE ρ n (bsel (Nat.ble z x) z x)

theorem itD_ok {ig p2 p3 c4 : FR} {QE ρ : ℕ} {δ : ℝ} (hs : ∀ x : ℕ, δ ≤ (x : ℝ) → δ ≤ ((ρ + errB ig p2 p3 c4 x QE : ℕ) : ℝ)) :
    ∀ (n x : ℕ), δ ≤ (x : ℝ) → δ ≤ ((itD ig p2 p3 c4 QE ρ n x : ℕ) : ℝ)
  | 0, x, h => h
  | n + 1, x, h => by
    show δ ≤ ((itD ig p2 p3 c4 QE ρ n (bsel (Nat.ble (ρ + errB ig p2 p3 c4 x QE) x) (ρ + errB ig p2 p3 c4 x QE) x) : ℕ) : ℝ)
    refine itD_ok hs n _ ?_
    cases Nat.ble (ρ + errB ig p2 p3 c4 x QE) x with
    | true => rw [bsel_t]; exact hs x h
    | false => rw [bsel_f]; exact h

/-- `n` Newton steps with pure restarts; the distance to the old polynomial is first read from the residue -/
def nwR (c4 c3 c2 c1 c0 : FR) (QE : ℕ) : ℕ → FR → ℕ → (FR → ℕ → Option A) → Option A
  | 0, w, en, K => K w en
  | n + 1, w, en, K => stepF c4 c3 c2 c1 c0 w fun W ig p2 p3 => subF W w fun D =>
      frc (itD ig p2 p3 c4 QE (supE D QE) 12 en) fun x => frc (errB ig p2 p3 c4 x QE + restE W QE) fun en' => nwR c4 c3 c2 c1 c0 QE n (purF W) en' K

theorem nwR_ok {c4 c3 c2 c1 c0 : FR} {QE : ℕ} : ∀ (n : ℕ) {w : FR} {en : ℕ} {K : FR → ℕ → Option A} {r : A},
    nwR c4 c3 c2 c1 c0 QE n w en K = some r → ∃ (W : FR) (en' : ℕ), K W en' = some r ∧
      ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 a w2 : P → ℂ,
        HolF μ c4 C4 → HolF μ c3 C3 → HolF μ c2 C2 → HolF μ c1 C1 → HolF μ c0 C0 → HolF μ w a →
        (∀ p, SCLeaf1.K40Q.Sh.qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (w2 p) = 0) → (∀ p, ‖w2 p - a p‖ * 2 ^ QE ≤ en) →
        ∃ N : P → ℂ, HolF μ W N ∧ ∀ p, ‖w2 p - N p‖ * 2 ^ QE ≤ en'
  | 0, w, en, K, r, h => ⟨w, en, h, fun _ _ _ _ _ _ _ a _ _ _ _ _ _ Ga _ hb => ⟨a, Ga, hb⟩⟩
  | n + 1, w, en, K, r, h => by
      unfold nwR at h
      obtain ⟨W, ig, p2, p3, h, H⟩ := SCLeaf1.K40Q.Sh.stepF_ok h
      obtain ⟨D, h, HD⟩ := subF_ok h
      have h' : nwR c4 c3 c2 c1 c0 QE n (purF W) (errB ig p2 p3 c4 (itD ig p2 p3 c4 QE (supE D QE) 12 en) QE + restE W QE) K = some r := h
      obtain ⟨W', en', hK, H'⟩ := nwR_ok n h'
      refine ⟨W', en', hK, fun μ hμ C4 C3 C2 C1 C0 a w2 G4 G3 G2 G1 G0 Ga hw hb => ?_⟩
      obtain ⟨n0, gi, gW, g2, g3⟩ := H μ hμ C4 C3 C2 C1 C0 a G4 G3 G2 G1 G0 Ga
      have gD := HD μ hμ _ _ gW Ga
      obtain ⟨g, Gg, hg⟩ := purF_ok gW
      refine H' μ hμ C4 C3 C2 C1 C0 g w2 G4 G3 G2 G1 G0 Gg hw fun p => ?_
      have ne := newton_err (hw p) (n0 p)
      have tg := tot (hμ p) (gi p).1 (by norm_num)
      have t2 := tot (hμ p) (g2 p).1 (by norm_num)
      have t3 := tot (hμ p) (g3 p).1 (by norm_num)
      have t4 := tot (hμ p) (G4 p).1 (by norm_num)
      have tD := tot (hμ p) (gD p).1 (by norm_num)
      have eb (x : ℕ) (hx : ‖w2 p - a p‖ * 2 ^ QE ≤ x) := errB_ge (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) tg t2 t3 t4 hx
      set N1 := a p - SCLeaf1.K40Q.Sh.qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (a p) * (SCLeaf1.K40Q.Sh.qd (C4 p) (C3 p) (C2 p) (C1 p) (a p))⁻¹ with hN1
      have s0 (x : ℕ) (hx : ‖w2 p - a p‖ * 2 ^ QE ≤ x) : ‖w2 p - N1‖ * 2 ^ QE ≤ (errB ig p2 p3 c4 x QE : ℝ) :=
        (mul_le_mul_of_nonneg_right ne (by positivity)).trans (eb x hx)
      have sD : ‖N1 - a p‖ * 2 ^ QE ≤ (supE D QE : ℝ) := supE_ge QE tD
      have hx : ‖w2 p - a p‖ * 2 ^ QE ≤ ((itD ig p2 p3 c4 QE (supE D QE) 12 en : ℕ) : ℝ) := itD_ok (fun x hx => by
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

/-! ## the tube (text of `K40SX.TubG1` with the new steps) -/

/-- the sharpening from the tube (`SCLeaf1.K40Q.Sh.wT2`) with sums for all scales -/
def wTR (B : MBox) (b2 b3 : Bool) (X0 HX QX Y0 HY QY S0 HS QS QA : ℕ) (Al : List Term) (e QE n : ℕ) (K : FR → Option A) : Option A :=
  coefF B b2 b3 fun k4 k3 k2 k1 k0 =>
  coF B.k1 B.i1 tF1 fun rX => coF B.k2 B.i2 tF2 fun rY => coF B.k3 B.i3 tF3 fun rS =>
  mulF rX rX fun rx => mulF rY rY fun ry =>
  uF rx X0 HX QX fun u1 => uF ry Y0 HY QY fun u2 => uF rS S0 HS QS fun u3 =>
  powF u1 fun p1 => powF u2 fun p2 => powF u3 fun p3 =>
  sumG QA p1 p2 p3 Al zeF fun w0 =>
  onlyIf (Nat.ble QE 64)
    (nwR k4 k3 k2 k1 k0 64 n w0 (e * 2 ^ (64 - QE)) fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K)

/-- **the register of `w2` from the tube** (same statement as `SCLeaf1.K40Q.Sh.wT2_ok`) -/
theorem wTR_ok {B : MBox} {b2 b3 : Bool} {X0 HX QX Y0 HY QY S0 HS QS QA : ℕ} {Al : List Term} {e QE n : ℕ} {K : FR → Option A} {z : A}
    (h : wTR B b2 b3 X0 HX QX Y0 HY QY S0 HS QS QA Al e QE n K = some z) :
    ∃ W : FR, K W = some z ∧ ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
      RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 →
      ‖w2 - lv (uX B X0 HX QX p) (uY B Y0 HY QY p) (uS B S0 HS QS p) Al / 2 ^ QA‖ ≤ (e : ℝ) / 2 ^ QE →
      Rg y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0 := by
  unfold wTR at h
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
  obtain ⟨W, en, h, HN⟩ := nwR_ok _ h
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
def wtjR (D : BoxD) (j : Fin 4) (B : MBox) (n : ℕ) : (FR → Option A) → Option A :=
  wTR B D.b2 D.b3 D.X0.toNat D.HX.toNat D.QX D.Y0.toNat D.HY.toNat D.QY D.S0.toNat D.HS.toNat D.QS D.QA (D.tA j) (D.tE j) D.QE n

theorem wtjR_ok (D : BoxD) (hX : 0 ≤ D.X0) (hHX : 0 ≤ D.HX) (hY : 0 ≤ D.Y0) (hHY : 0 ≤ D.HY) (hS : 0 ≤ D.S0) (hHS : 0 ≤ D.HS)
    (j : Fin 4) (B : MBox) (n : ℕ) : RgOk D.b2 D.b3 (D.tube j) B (A := A) (fun K => wtjR D j B n K) := by
  intro K r h
  replace h : wtjR D j B n K = some r := h
  unfold wtjR at h
  obtain ⟨W, hK, H⟩ := wTR_ok h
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
def tubH (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (m : ℕ) (B : MBox) {A : Type} (K : FR → Option A) : Option A := cond (G2.tubOK b2 b3 T) (wtjR T j B m K) none

theorem tubH_ok (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (m : ℕ) (B : MBox) {A : Type} : RgOk b2 b3 (T.tube j) B (A := A) (fun K => tubH b2 b3 T j m B K) := by
  intro K r h
  have h : cond (G2.tubOK b2 b3 T) (wtjR T j B m K) none = some r := h
  cases ht : G2.tubOK b2 b3 T with
  | false => rw [ht] at h; exact absurd h (by simp)
  | true =>
    rw [ht, Bool.cond_true] at h
    simp only [G2.tubOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨e2, e3⟩, ⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := ht
    have := wtjR_ok T a1 a2 a3 a4 a5 a6 j B m K r h
    rw [e2, e3] at this
    exact this

/-- the register from the tube `j` with `m` of the new steps -/
def tubS (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (m : ℕ) (B : MBox) : Option FR := tubH b2 b3 T j m B fun W => some W

/-- `m` of the new steps, then `n` steps of sharpening in the small weight (`K40W.wfS`) -/
def tubT (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (m n : ℕ) (B : MBox) : Option FR := K40W.wfS b2 b3 n B (fun K => tubH b2 b3 T j m B K) fun W => some W

/-- the rest of a register is below `2 ^ -16` -/
def finR (W : FR) : Bool := Nat.ble (Nat.shiftLeft (Nat.shiftRight W.m 320) 16) (Nat.shiftLeft 1 W.q)

/-- the best of the new registers -/
def newR (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (B : MBox) : Option FR :=
  btF (tubT b2 b3 T j 2 16 B) (btF (tubT b2 b3 T j 0 16 B) (btF (tubT b2 b3 T j 1 16 B) (btF (tubT b2 b3 T j 3 16 B) (tubS b2 b3 T j 2 B))))

/-- **the register of `w2` on a box** for a start `S`: `K40SX.w9`; only at tubes and only if its rest is not below `2 ^ -16`: the best of it and of the new registers -/
def w10 (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match S with
  | .tube T j m n => match (w9 b2 b3 (.tube T j m n) B fun W => some W : Option FR) with
    | some V => cond (finR V) (K V) (pkF (btF (some V) (newR b2 b3 T j B)) K fun _ => none)
    | none => pkF (newR b2 b3 T j B) K fun _ => none
  | S => w9 b2 b3 S B K

theorem w10_ok (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => w10 b2 b3 S B K) := by
  cases S with
  | disc D n => exact w9_ok b2 b3 (.disc D n) B
  | tube T j m n =>
    intro K r h
    have u (m n : ℕ) := fun W hW => reg_of (wS_rg (P := T.tube j) (wf := fun K => tubH b2 b3 T j m B K) (tubH_ok b2 b3 T j m B) n) (W := W) hW
    have v := fun W hW => reg_of (tubH_ok b2 b3 T j 2 B) (W := W) hW
    have z := fun W hW => reg_of (w9_ok b2 b3 (.tube T j m n) B) (W := W) hW
    have k := btF_ok (u 2 16) (btF_ok (u 0 16) (btF_ok (u 1 16) (btF_ok (u 3 16) v)))
    replace h : (match (w9 b2 b3 (.tube T j m n) B fun W => some W : Option FR) with
      | some V => cond (finR V) (K V) (pkF (btF (some V) (newR b2 b3 T j B)) K fun _ => none)
      | none => pkF (newR b2 b3 T j B) K fun _ => none) = some r := h
    split at h
    · rename_i V hV
      cases c : finR V with
      | true => rw [c, Bool.cond_true] at h; exact ⟨V, h, z V hV⟩
      | false =>
        rw [c, Bool.cond_false] at h
        exact pkF_ok h (btF_ok (fun X hX => by rw [← Option.some.inj hX]; exact z V hV) k) fun h => absurd h (by simp)
    · exact pkF_ok h k fun h => absurd h (by simp)
  | root q n => exact w9_ok b2 b3 (.root q n) B
  | root2 q n => exact w9_ok b2 b3 (.root2 q n) B

/-! ## the cases -/

/-- the cases hold every cube root of every chart (`K40RN.G8.covG` with `w10`) -/
def cov10 (b2 b3 : Bool) (S : S8) (cs : List Cas) (B : MBox) : Bool :=
  match w10 b2 b3 S B fun w => coF B.k3 B.i3 tF3 fun s => rowF b2 b3 s w fun w3 => chkC w w3 cs 0 (chkC w w3 cs 1 (chkC w w3 cs 2 (chkC w w3 cs 3 (chkC w w3 cs 4 (chkC w w3 cs 5 (some true)))))) with
  | none => false
  | some b => b

variable {b2 b3 : Bool} {S : S8} {ξ η s : ℝ}

theorem cov10_ok {cs : List Cas} {B : MBox} (h : cov10 b2 b3 S cs B = true) (hB : B.Mem ξ η s) : CovG b2 b3 (S.cnd b2 b3) ξ η s cs := by
  intro w2 w3 hξ hη hw hD c L hL
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold cov10 at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i b hb
  obtain ⟨W, hb, HW⟩ := w10_ok b2 b3 S B _ _ hb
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

/-- **one solution on a box is closed** if all its cases are closed for the points with the cubic condition (`K40FE.closedGz_of` with `cov10`) -/
theorem closed10_of (b2 b3 : Bool) (S : S8) (B : MBox) (cs : List Cas) (hC : cov10 b2 b3 S cs B = true) (H : ∀ ξ η s : ℝ, B.Mem ξ η s → η ≤ ξ → FPCz b2 b3 (S.cnd b2 b3) ξ η s (rootsL cs)) : ClosedG b2 b3 S B := by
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
  rcases cov10_ok hC hB w2 w3 hξ hη hw hj c _ hm with ⟨a, ha, hac, hn⟩ | hno
  · subst hac
    exact noU_disc (H ξ η s hB hle w2 w3 r hξ hη W hj (a, rootL) (List.mem_map.mpr ⟨a, ha, rfl⟩) _ hm hn)
  · exact fun u _ κ r hR _ _ _ _ _ _ => hno u κ r hR

end K40SY

#print axioms K40SY.nwR_ok
#print axioms K40SY.w10_ok
#print axioms K40SY.closed10_of

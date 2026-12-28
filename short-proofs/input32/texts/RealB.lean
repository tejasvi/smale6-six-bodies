import RealA

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! # RealB (INPUT 32): T4 and the second order system of the full proof in the letters, real classes -/

namespace P32L
open Complex Smale6AllMasses.Class127Dziobek Smale6AllMasses.Class127Asym

section
variable {K : Type*} [Field K] (p : Pt K) (al be : Fin 4 → K)
theorem qz_self (i : Fin 4) : qz p al be i i = 0 := by unfold qz; ring
theorem qw_self (i : Fin 4) : qw p al be i i = 0 := by unfold qw; ring
theorem qz_anti (i j : Fin 4) : qz p al be i j = -qz p al be j i := by unfold qz uu ww; rw [Pt.xx_symm p j i]; ring
theorem qw_anti (i j : Fin 4) : qw p al be i j = -qw p al be j i := by unfold qw uu ww; rw [Pt.xx_symm p j i]; ring
end

namespace RC
variable {p : Pt ℂ} {y0 y1 y2 y3 s2 s3 k : ℂ} {n0 : ℝ} {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} {W0 Z0 : ℂ} {D0 D5 : Fin 4 → ℂ} {P0 g h c r e : ℂ}

section
variable (H : RC p y0 y1 y2 y3 s2 s3 k n0 m Z W Pc W0 Z0 D0 D5 P0 g h c r e)
variable {ch : ℂ} {dz dw al be dz2 dw2 al2 be2 : Fin 4 → ℂ} (hz : ∀ i, dz i = ch * g * al i) (hw : ∀ i, dw i = ch * h * be i)
  (hz2 : ∀ i, dz2 i = ch ^ 2 * g * al2 i) (hw2 : ∀ i, dw2 i = ch ^ 2 * h * be2 i)

section
include H hz hw hz2 hw2
theorem pair4 {i j : Fin 4} (hij : i ≠ j) : dzPairQuarticT4 (Z i - Z j) (W i - W j) (Pc i j) (dz i - dz j) (dw i - dw j) (dz2 i - dz2 j) (dw2 i - dw2 j)
    = ch ^ 4 * P0 * k4 p al be al2 be2 i j := by
  rw [H.U.hP i j hij, H.U.hZ i j, H.U.hW i j, show dz i - dz j = ch * g * (al i - al j) by rw [hz, hz]; ring,
    show dw i - dw j = ch * h * (be i - be j) by rw [hw, hw]; ring, show dz2 i - dz2 j = ch ^ 2 * g * (al2 i - al2 j) by rw [hz2, hz2]; ring,
    show dw2 i - dw2 j = ch ^ 2 * h * (be2 i - be2 j) by rw [hw2, hw2]; ring, quart_units H.U.g0 H.U.h0 (H.xab hij)]
  rfl

theorem partG : GBC127A1.TH2.cG64 m Z W Pc dz dw dz2 dw2 = ch ^ 4 * P0 * (m 1 : ℂ) ^ 2 * smp p (k4 p al be al2 be2) := by
  unfold GBC127A1.TH2.cG64
  rw [H.pair4 hz hw hz2 hw2 (show (0 : Fin 4) ≠ 1 by decide), H.pair4 hz hw hz2 hw2 (show (0 : Fin 4) ≠ 2 by decide),
    H.pair4 hz hw hz2 hw2 (show (0 : Fin 4) ≠ 3 by decide), H.pair4 hz hw hz2 hw2 (show (1 : Fin 4) ≠ 2 by decide),
    H.pair4 hz hw hz2 hw2 (show (1 : Fin 4) ≠ 3 by decide), H.pair4 hz hw hz2 hw2 (show (2 : Fin 4) ≠ 3 by decide)]
  have h0 := H.U.hm 0; have h2 := H.U.hm 2; have h3 := H.U.hm 3
  rw [Pt.mm0] at h0; rw [Pt.mm2] at h2; rw [Pt.mm3] at h3
  rw [h0, h2, h3]; unfold smp; ring
end

section
include H hz hz2
theorem part1 : GBC127A1.TH2.cA n0 n0 m D0 D5 0 * (dz 0 / Z 0) * (dz2 0 / Z 0) + GBC127A1.TH2.cA n0 n0 m D0 D5 1 * (dz 1 / Z 1) * (dz2 1 / Z 1)
      + GBC127A1.TH2.cA n0 n0 m D0 D5 2 * (dz 2 / Z 2) * (dz2 2 / Z 2) + GBC127A1.TH2.cA n0 n0 m D0 D5 3 * (dz 3 / Z 3) * (dz2 3 / Z 3)
    = (m 1 : ℂ) * n0 * c * (1 + e * I) * ch ^ 3 * p.Mp ^ 2 * sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * al i * al2 i) := by
  have h0 := H.U.hm 0; have h2 := H.U.hm 2; have h3 := H.U.hm 3
  rw [Pt.mm0] at h0; rw [Pt.mm2] at h2; rw [Pt.mm3] at h3
  unfold GBC127A1.TH2.cA; simp only [div_eq_mul_inv]
  rw [h0, h2, h3, H.iZ0, H.iZ1, H.iZ2, H.iZ3, hz 0, hz 1, hz 2, hz 3, hz2 0, hz2 1, hz2 2, hz2 3, H.D00, H.D50, H.D01, H.D51, H.D02, H.D52, H.D03, H.D53, ← H.gr]
  unfold sm; simp only [e5_0, e5_1, e5_2, e5_3]; ring
end

section
include H hz
theorem part2 : GBC127A1.TH2.cA n0 n0 m D0 D5 0 * (dz 0 / Z 0) ^ 3 + GBC127A1.TH2.cA n0 n0 m D0 D5 1 * (dz 1 / Z 1) ^ 3
      + GBC127A1.TH2.cA n0 n0 m D0 D5 2 * (dz 2 / Z 2) ^ 3 + GBC127A1.TH2.cA n0 n0 m D0 D5 3 * (dz 3 / Z 3) ^ 3
    = (m 1 : ℂ) * n0 * c * (1 + e * I) * ch ^ 3 * p.Mp ^ 3 * sm p (fun i => w7 y0 y1 y2 y3 s2 s3 i * al i ^ 3) := by
  have h0 := H.U.hm 0; have h2 := H.U.hm 2; have h3 := H.U.hm 3
  rw [Pt.mm0] at h0; rw [Pt.mm2] at h2; rw [Pt.mm3] at h3
  unfold GBC127A1.TH2.cA; simp only [div_eq_mul_inv]
  rw [h0, h2, h3, H.iZ0, H.iZ1, H.iZ2, H.iZ3, hz 0, hz 1, hz 2, hz 3, H.D00, H.D50, H.D01, H.D51, H.D02, H.D52, H.D03, H.D53, ← H.gr]
  unfold sm; simp only [w7_0, w7_1, w7_2, w7_3]; ring

theorem part3 : GBC127A1.TH2.cBz n0 m D0 D5 0 * (dz 0 / Z 0) * (Z0 / Z 0) + GBC127A1.TH2.cBz n0 m D0 D5 1 * (dz 1 / Z 1) * (Z0 / Z 1)
      + GBC127A1.TH2.cBz n0 m D0 D5 2 * (dz 2 / Z 2) * (Z0 / Z 2) + GBC127A1.TH2.cBz n0 m D0 D5 3 * (dz 3 / Z 3) * (Z0 / Z 3)
    = (m 1 : ℂ) * n0 * c * (1 - e * I) * ch * p.Mp * (Z0 * r) * sm p (fun i => w5 y0 y1 y2 y3 s2 s3 i * al i) := by
  have h0 := H.U.hm 0; have h2 := H.U.hm 2; have h3 := H.U.hm 3
  rw [Pt.mm0] at h0; rw [Pt.mm2] at h2; rw [Pt.mm3] at h3
  unfold GBC127A1.TH2.cBz; simp only [div_eq_mul_inv]
  rw [h0, h2, h3, H.iZ0, H.iZ1, H.iZ2, H.iZ3, hz 0, hz 1, hz 2, hz 3, H.D00, H.D50, H.D01, H.D51, H.D02, H.D52, H.D03, H.D53, ← H.gr]
  unfold sm; simp only [w5_0, w5_1, w5_2, w5_3]; ring

theorem cBwE (i : Fin 4) : GBC127A1.TH2.cBw n0 n0 m D0 D5 i = (m 1 : ℂ) * n0 * c * (1 - e * I) * p.mm i * w1 y0 y1 y2 y3 s2 s3 i := by
  have hn : (n0 : ℂ) ^ 2 / n0 = n0 := by have := H.n0ne; field_simp
  unfold GBC127A1.TH2.cBw
  rw [hn, H.U.hm i]
  fin_cases i
  · show (m 1 : ℂ) * p.mm 0 * (n0 * D0 0 - n0 * D5 0) = _ * p.mm 0 * w1 y0 y1 y2 y3 s2 s3 0
    rw [H.D00, H.D50, w1_0]; ring
  · show (m 1 : ℂ) * p.mm 1 * (n0 * D0 1 - n0 * D5 1) = _ * p.mm 1 * w1 y0 y1 y2 y3 s2 s3 1
    rw [H.D01, H.D51, w1_1]; ring
  · show (m 1 : ℂ) * p.mm 2 * (n0 * D0 2 - n0 * D5 2) = _ * p.mm 2 * w1 y0 y1 y2 y3 s2 s3 2
    rw [H.D02, H.D52, w1_2]; ring
  · show (m 1 : ℂ) * p.mm 3 * (n0 * D0 3 - n0 * D5 3) = _ * p.mm 3 * w1 y0 y1 y2 y3 s2 s3 3
    rw [H.D03, H.D53, w1_3]; ring

theorem part4 : GBC127A1.TH2.cBw n0 n0 m D0 D5 0 * (dz 0 / Z 0) * (W 0 / W0) + GBC127A1.TH2.cBw n0 n0 m D0 D5 1 * (dz 1 / Z 1) * (W 1 / W0)
      + GBC127A1.TH2.cBw n0 n0 m D0 D5 2 * (dz 2 / Z 2) * (W 2 / W0) + GBC127A1.TH2.cBw n0 n0 m D0 D5 3 * (dz 3 / Z 3) * (W 3 / W0)
    = (m 1 : ℂ) * n0 * c * (1 - e * I) * ch * p.Mp * p.Mp⁻¹ * h * W0⁻¹ * sm p (fun i => e3 y0 y1 y2 y3 s2 s3 i * al i * p.nb i) := by
  rw [H.cBwE hz 0, H.cBwE hz 1, H.cBwE hz 2, H.cBwE hz 3]; simp only [div_eq_mul_inv]
  rw [H.Wi 0, H.Wi 1, H.Wi 2, H.Wi 3, H.iZ0, H.iZ1, H.iZ2, H.iZ3, hz 0, hz 1, hz 2, hz 3]
  obtain ⟨iM, hiM⟩ : ∃ x, x = p.Mp⁻¹ := ⟨_, rfl⟩
  rw [← hiM, ← H.gr]
  unfold sm; simp only [w1_0, w1_1, w1_2, w1_3, e3_0, e3_1, e3_2, e3_3, Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3]; ring
end

section
include H hz hw
theorem part5 : GBC127A1.TH2.cBw n0 n0 m D0 D5 0 * (dw 0 / W0) + GBC127A1.TH2.cBw n0 n0 m D0 D5 1 * (dw 1 / W0)
      + GBC127A1.TH2.cBw n0 n0 m D0 D5 2 * (dw 2 / W0) + GBC127A1.TH2.cBw n0 n0 m D0 D5 3 * (dw 3 / W0)
    = (m 1 : ℂ) * n0 * c * (1 - e * I) * ch * h * W0⁻¹ * sm p (fun i => w1 y0 y1 y2 y3 s2 s3 i * be i) := by
  rw [H.cBwE hz 0, H.cBwE hz 1, H.cBwE hz 2, H.cBwE hz 3, hw 0, hw 1, hw 2, hw 3]; simp only [div_eq_mul_inv]
  unfold sm; simp only [w1_0, w1_1, w1_2, w1_3, Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3]; ring
end

section
include H
theorem part6a : ((m 0 : ℂ) * D0 0 + (m 1 : ℂ) * D0 1 + (m 2 : ℂ) * D0 2 + (m 3 : ℂ) * D0 3) / W0 = (m 1 : ℂ) * c * (1 - e * I) * W0⁻¹ * (p.R * y0) := by
  have h0 := H.U.hm 0; have h2 := H.U.hm 2; have h3 := H.U.hm 3
  rw [Pt.mm0] at h0; rw [Pt.mm2] at h2; rw [Pt.mm3] at h3
  rw [h0, h2, h3, H.D00, H.D01, H.D02, H.D03, div_eq_mul_inv]
  linear_combination (-((m 1 : ℂ) * c * W0⁻¹)) * H.T1

theorem part6b : GBC127A1.TH2.cA n0 n0 m D0 D5 0 / Z 0 + GBC127A1.TH2.cA n0 n0 m D0 D5 1 / Z 1 + GBC127A1.TH2.cA n0 n0 m D0 D5 2 / Z 2 + GBC127A1.TH2.cA n0 n0 m D0 D5 3 / Z 3
    = (m 1 : ℂ) * n0 * c * r * (1 + e * I) * sm p (w3 y0 y1 y2 y3 s2 s3) := by
  show C127Asm.bBr n0 n0 m Z D0 D5 0 + C127Asm.bBr n0 n0 m Z D0 D5 1 + C127Asm.bBr n0 n0 m Z D0 D5 2 + C127Asm.bBr n0 n0 m Z D0 D5 3 = _
  rw [H.bB 0, H.bB 1, H.bB 2, H.bB 3]; unfold sm; simp only [Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3]; ring
end

include H hz hw hz2 hw2 in
/-- **T4 in the letters** -/
theorem T4_units (hch : ch * h = p.L * n0 * c * r * (1 + e * I)) :
    8 * p.L ^ 2 * p.Mp * P0 ^ 3 * GBC127A1.TH2.coreT4 n0 n0 m Z W Pc Z0 W0 D0 D5 dz dw dz2 dw2
      = (ch * (1 - e * I) * c * m 1 * h * W0⁻¹) * T4L p y0 y1 y2 y3 s2 s3 k al be al2 be2 := by
  unfold GBC127A1.TH2.coreT4
  rw [H.part1 hz hz2, H.part2 hz, H.part3 hz, H.part4 hz, H.part5 hz hw, H.part6a, H.part6b, H.partG hz hw hz2 hw2]
  have hM : p.Mp * p.Mp⁻¹ = 1 := mul_inv_cancel₀ H.M0
  have hW0 : W0 * W0⁻¹ = 1 := mul_inv_cancel₀ H.W0ne
  have k9 : k ^ 9 = 8 * n0 ^ 3 * P0 ^ 9 := by rw [show k ^ 9 = (k ^ 3) ^ 3 by ring, H.hk3]; ring
  have c2 : Z0 * r = 1/4 * h * W0⁻¹ * p.Mp * k ^ 2 := by rw [H.hk2, H.rE]; linear_combination (-(Z0 * p.Mp * P0 ^ 2 * h)) * hW0
  have hB : ch * (1 - e * I) * c * m 1 * h * W0⁻¹ * k ^ 9 * p.L ^ 4 * p.Mp ^ 4 = 4 * ch ^ 4 * m 1 * P0 * p.L := by
    rw [k9, show ch ^ 4 = ch * ch ^ 3 by ring, H.ch3 hch]; ring
  have hR := H.R3
  have q1 : 8 * p.L ^ 2 * p.Mp * P0 ^ 3 * (3/2 * ((m 1 : ℂ) * n0 * c * (1 + e * I) * ch ^ 3 * p.Mp ^ 2))
      = (ch * (1 - e * I) * c * m 1 * h * W0⁻¹) * (k ^ 9 * p.L ^ 4 * p.Mp ^ 4 * (3 * p.Mp ^ 2)) := by
    linear_combination (-(12 * p.L * p.Mp ^ 2 * P0 * m 1 * ch ^ 3)) * H.ch1 hch - (3 * p.Mp ^ 2) * hB
  have q2 : 8 * p.L ^ 2 * p.Mp * P0 ^ 3 * (5/4 * ((m 1 : ℂ) * n0 * c * (1 + e * I) * ch ^ 3 * p.Mp ^ 3))
      = (ch * (1 - e * I) * c * m 1 * h * W0⁻¹) * (k ^ 9 * p.L ^ 4 * p.Mp ^ 4 * (5/2 * p.Mp ^ 3)) := by
    linear_combination (-(10 * p.L * p.Mp ^ 3 * P0 * m 1 * ch ^ 3)) * H.ch1 hch - (5/2 * p.Mp ^ 3) * hB
  have q3 : 8 * p.L ^ 2 * p.Mp * P0 ^ 3 * (3 * ((m 1 : ℂ) * n0 * c * (1 - e * I) * ch * p.Mp * (Z0 * r)))
      = (ch * (1 - e * I) * c * m 1 * h * W0⁻¹) * (4 * k ^ 3 * p.L ^ 2 * p.Mp * (3/4 * k ^ 2 * p.Mp ^ 2)) := by
    rw [c2, H.hk3]; ring
  have q4 : 8 * p.L ^ 2 * p.Mp * P0 ^ 3 * ((m 1 : ℂ) * n0 * c * (1 - e * I) * ch * p.Mp * p.Mp⁻¹ * h * W0⁻¹)
      = (ch * (1 - e * I) * c * m 1 * h * W0⁻¹) * (4 * k ^ 3 * p.L ^ 2 * p.Mp) := by
    rw [H.hk3]; linear_combination (8 * p.L ^ 2 * p.Mp * P0 ^ 3 * ((m 1 : ℂ) * n0 * c * (1 - e * I) * ch * h * W0⁻¹)) * hM
  have q5 : 8 * p.L ^ 2 * p.Mp * P0 ^ 3 * (2 * ((m 1 : ℂ) * n0 * c * (1 - e * I) * ch * h * W0⁻¹))
      = (ch * (1 - e * I) * c * m 1 * h * W0⁻¹) * (4 * k ^ 3 * p.L ^ 2 * p.Mp * 2) := by
    rw [H.hk3]; ring
  have q6 : 8 * p.L ^ 2 * p.Mp * P0 ^ 3 * (2 * ((m 1 : ℂ) * c * (1 - e * I) * W0⁻¹ * (p.R * y0)) * ((m 1 : ℂ) * n0 * c * r * (1 + e * I)))
      = (ch * (1 - e * I) * c * m 1 * h * W0⁻¹) * (16 * p.R * y0) := by
    linear_combination (16 * p.L * n0 * c ^ 2 * r * (1 + e * I) * (1 - e * I) * m 1 * W0⁻¹ * p.R * y0) * hR
      - (16 * (1 - e * I) * c * m 1 * W0⁻¹ * p.R * y0) * hch
  have q7 : 8 * p.L ^ 2 * p.Mp * P0 ^ 3 * (1/2 * (ch ^ 4 * P0 * (m 1 : ℂ) ^ 2)) = (ch * (1 - e * I) * c * m 1 * h * W0⁻¹) * (k ^ 9 * p.L ^ 4 * p.Mp ^ 4) := by
    linear_combination (4 * p.L * P0 * m 1 * ch ^ 4) * hR - hB
  unfold T4L
  obtain ⟨S1, h1⟩ : ∃ s, s = sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * al i * al2 i) := ⟨_, rfl⟩
  obtain ⟨S2, h2⟩ : ∃ s, s = sm p (fun i => w7 y0 y1 y2 y3 s2 s3 i * al i ^ 3) := ⟨_, rfl⟩
  obtain ⟨S3, h3⟩ : ∃ s, s = sm p (fun i => w5 y0 y1 y2 y3 s2 s3 i * al i) := ⟨_, rfl⟩
  obtain ⟨S4, h4⟩ : ∃ s, s = sm p (fun i => e3 y0 y1 y2 y3 s2 s3 i * al i * p.nb i) := ⟨_, rfl⟩
  obtain ⟨S5, h5⟩ : ∃ s, s = sm p (fun i => w1 y0 y1 y2 y3 s2 s3 i * be i) := ⟨_, rfl⟩
  obtain ⟨S6, h6⟩ : ∃ s, s = sm p (w3 y0 y1 y2 y3 s2 s3) := ⟨_, rfl⟩
  obtain ⟨S7, h7⟩ : ∃ s, s = smp p (k4 p al be al2 be2) := ⟨_, rfl⟩
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
  linear_combination S1 * q1 - S2 * q2 - S3 * q3 - S4 * q4 + S5 * q5 + S6 * q6 - S7 * q7

/-! ### the second order system -/
section
include H hz hw
theorem pairZ {i j : Fin 4} (hij : i ≠ j) : GBC127A1.TH2.cqz m Z W Pc dz dw i j = (m 1 : ℂ) ^ 2 * ch ^ 2 * P0 ^ 3 * g * (p.mm i * (p.mm j * qz p al be i j)) := by
  unfold GBC127A1.TH2.cqz
  rw [H.U.hP i j hij, H.U.hZ i j, H.U.hW i j, show dz i - dz j = ch * g * (al i - al j) by rw [hz, hz]; ring,
    show dw i - dw j = ch * h * (be i - be j) by rw [hw, hw]; ring, quadZ_units H.U.g0 H.U.h0 (H.xab hij), H.U.hm i, H.U.hm j]
  unfold qz uu ww; ring
theorem pairW {i j : Fin 4} (hij : i ≠ j) : GBC127A1.TH2.cqw m Z W Pc dz dw i j = (m 1 : ℂ) ^ 2 * ch ^ 2 * P0 ^ 3 * h * (p.mm i * (p.mm j * qw p al be i j)) := by
  unfold GBC127A1.TH2.cqw
  rw [H.U.hP i j hij, H.U.hZ i j, H.U.hW i j, show dz i - dz j = ch * g * (al i - al j) by rw [hz, hz]; ring,
    show dw i - dw j = ch * h * (be i - be j) by rw [hw, hw]; ring, quadW_units H.U.g0 H.U.h0 (H.xab hij), H.U.hm i, H.U.hm j]
  unfold qw uu ww; ring
end

section
include H hz
theorem srcA (i : Fin 4) : GBC127A1.TH2.cA n0 n0 m D0 D5 i * (dz i / Z i ^ 2) = (m 1 : ℂ) * n0 * c * (1 + e * I) * ch * (g * r) * r * (p.mm i * (e5 y0 y1 y2 y3 s2 s3 i * al i)) := by
  unfold GBC127A1.TH2.cA
  rw [hz i, H.U.hm i, div_eq_mul_inv, ← inv_pow]
  fin_cases i
  · show (m 1 : ℂ) * p.mm 0 * (n0 * D0 0 + n0 * D5 0) * (ch * g * al 0 * (Z 0)⁻¹ ^ 2) = _ * (p.mm 0 * (e5 y0 y1 y2 y3 s2 s3 0 * al 0))
    rw [H.iZ0, H.D00, H.D50, e5_0]; ring
  · show (m 1 : ℂ) * p.mm 1 * (n0 * D0 1 + n0 * D5 1) * (ch * g * al 1 * (Z 1)⁻¹ ^ 2) = _ * (p.mm 1 * (e5 y0 y1 y2 y3 s2 s3 1 * al 1))
    rw [H.iZ1, H.D01, H.D51, e5_1]; ring
  · show (m 1 : ℂ) * p.mm 2 * (n0 * D0 2 + n0 * D5 2) * (ch * g * al 2 * (Z 2)⁻¹ ^ 2) = _ * (p.mm 2 * (e5 y0 y1 y2 y3 s2 s3 2 * al 2))
    rw [H.iZ2, H.D02, H.D52, e5_2]; ring
  · show (m 1 : ℂ) * p.mm 3 * (n0 * D0 3 + n0 * D5 3) * (ch * g * al 3 * (Z 3)⁻¹ ^ 2) = _ * (p.mm 3 * (e5 y0 y1 y2 y3 s2 s3 3 * al 3))
    rw [H.iZ3, H.D03, H.D53, e5_3]; ring
end

include H hz hw hz2 hw2 in
/-- **the second order system in the letters** -/
theorem second_rows (hch : ch * h = p.L * n0 * c * r * (1 + e * I)) (hcore : Complex4BodyCore m Z W Pc)
    (hs : GBC127A1.TH2.ord2Sys n0 n0 m Z W Pc D0 D5 dz dw dz2 dw2) :
    (∀ i, rowA p al2 be2 i = r2A p al be i) ∧ (∀ i, rowB p al2 be2 i = r2B p y0 y1 y2 y3 s2 s3 al be i) ∧ sm p al2 = 0 ∧
      p.L * sm p be2 = -(3/2) * p.Mp * sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * al i) := by
  have L0 := H.U.L0
  have m1 := H.U.m1
  have ch0 := H.ch0 hch
  have hR := H.R3
  obtain ⟨q, hq⟩ : ∃ q : Fin 4 → ℂ, ∀ i, q i = ∑ j, p.mm j * qz p al be i j := ⟨_, fun _ => rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q : Fin 4 → ℂ, ∀ i, q i = ∑ j, p.mm j * qw p al be i j := ⟨_, fun _ => rfl⟩
  have aq := anti_sum p.mm (qz p al be) (qz_anti p al be) (qz_self p al be)
  have aq' := anti_sum p.mm (qw p al be) (qw_anti p al be) (qw_self p al be)
  rw [← hq 0, ← hq 1, ← hq 2, ← hq 3] at aq
  rw [← hq' 0, ← hq' 1, ← hq' 2, ← hq' 3] at aq'
  have kz0 : ch ^ 2 * g * m 1 / p.L ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ch0) H.U.g0) m1) L0
  have kw0 : ch ^ 2 * h * m 1 / p.L ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ch0) H.U.h0) m1) L0
  have ez : (ch ^ 2 * g * m 1 / p.L) * (p.L * P0 ^ 3 * m 1) = (m 1 : ℂ) ^ 2 * ch ^ 2 * P0 ^ 3 * g := by field_simp
  have ew : (ch ^ 2 * h * m 1 / p.L) * (p.L * P0 ^ 3 * m 1) = (m 1 : ℂ) ^ 2 * ch ^ 2 * P0 ^ 3 * h := by field_simp
  have ew2 : (ch ^ 2 * h * m 1 / p.L) * p.Mp = (m 1 : ℂ) * n0 * c * (1 + e * I) * ch * (g * r) * r := by
    rw [H.gr, div_mul_eq_mul_div, div_eq_iff L0]; linear_combination (ch * m 1 * p.Mp) * hch
  unfold GBC127A1.TH2.ord2Sys at hs
  obtain ⟨RZ, RW⟩ := rows_of_univ hcore
    (ra := ![GBC127A1.TH2.cqz m Z W Pc dz dw 0 1 + GBC127A1.TH2.cqz m Z W Pc dz dw 0 2 + GBC127A1.TH2.cqz m Z W Pc dz dw 0 3,
      GBC127A1.TH2.cqz m Z W Pc dz dw 1 0 + GBC127A1.TH2.cqz m Z W Pc dz dw 1 2 + GBC127A1.TH2.cqz m Z W Pc dz dw 1 3,
      GBC127A1.TH2.cqz m Z W Pc dz dw 2 0 + GBC127A1.TH2.cqz m Z W Pc dz dw 2 1 + GBC127A1.TH2.cqz m Z W Pc dz dw 2 3,
      GBC127A1.TH2.cqz m Z W Pc dz dw 3 0 + GBC127A1.TH2.cqz m Z W Pc dz dw 3 1 + GBC127A1.TH2.cqz m Z W Pc dz dw 3 2])
    (rb := ![GBC127A1.TH2.cqw m Z W Pc dz dw 0 1 + GBC127A1.TH2.cqw m Z W Pc dz dw 0 2 + GBC127A1.TH2.cqw m Z W Pc dz dw 0 3
        - 3/2 * GBC127A1.TH2.cA n0 n0 m D0 D5 0 * (dz 0 / Z 0 ^ 2),
      GBC127A1.TH2.cqw m Z W Pc dz dw 1 0 + GBC127A1.TH2.cqw m Z W Pc dz dw 1 2 + GBC127A1.TH2.cqw m Z W Pc dz dw 1 3
        - 3/2 * GBC127A1.TH2.cA n0 n0 m D0 D5 1 * (dz 1 / Z 1 ^ 2),
      GBC127A1.TH2.cqw m Z W Pc dz dw 2 0 + GBC127A1.TH2.cqw m Z W Pc dz dw 2 1 + GBC127A1.TH2.cqw m Z W Pc dz dw 2 3
        - 3/2 * GBC127A1.TH2.cA n0 n0 m D0 D5 2 * (dz 2 / Z 2 ^ 2),
      GBC127A1.TH2.cqw m Z W Pc dz dw 3 0 + GBC127A1.TH2.cqw m Z W Pc dz dw 3 1 + GBC127A1.TH2.cqw m Z W Pc dz dw 3 2
        - 3/2 * GBC127A1.TH2.cA n0 n0 m D0 D5 3 * (dz 3 / Z 3 ^ 2)]) hs
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n02 : (0 : Fin 4) ≠ 2 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n12 : (1 : Fin 4) ≠ 2 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  have hrZ : ∀ i, K4LinRowZ m Z W Pc dz2 dw2 i = (ch ^ 2 * g * m 1 / p.L) * p.mm i * (p.L * P0 ^ 3 * m 1 * q i) := by
    intro i
    rw [RZ i, hq i, Fin.sum_univ_four]
    fin_cases i
    · show GBC127A1.TH2.cqz m Z W Pc dz dw 0 1 + GBC127A1.TH2.cqz m Z W Pc dz dw 0 2 + GBC127A1.TH2.cqz m Z W Pc dz dw 0 3 = _ * p.mm 0 * (_ * (p.mm 0 * qz p al be 0 0
        + p.mm 1 * qz p al be 0 1 + p.mm 2 * qz p al be 0 2 + p.mm 3 * qz p al be 0 3))
      rw [H.pairZ hz hw n01, H.pairZ hz hw n02, H.pairZ hz hw n03, qz_self]
      linear_combination (-(p.mm 0 * (p.mm 1 * qz p al be 0 1 + p.mm 2 * qz p al be 0 2 + p.mm 3 * qz p al be 0 3))) * ez
    · show GBC127A1.TH2.cqz m Z W Pc dz dw 1 0 + GBC127A1.TH2.cqz m Z W Pc dz dw 1 2 + GBC127A1.TH2.cqz m Z W Pc dz dw 1 3 = _ * p.mm 1 * (_ * (p.mm 0 * qz p al be 1 0
        + p.mm 1 * qz p al be 1 1 + p.mm 2 * qz p al be 1 2 + p.mm 3 * qz p al be 1 3))
      rw [H.pairZ hz hw n01.symm, H.pairZ hz hw n12, H.pairZ hz hw n13, qz_self]
      linear_combination (-(p.mm 1 * (p.mm 0 * qz p al be 1 0 + p.mm 2 * qz p al be 1 2 + p.mm 3 * qz p al be 1 3))) * ez
    · show GBC127A1.TH2.cqz m Z W Pc dz dw 2 0 + GBC127A1.TH2.cqz m Z W Pc dz dw 2 1 + GBC127A1.TH2.cqz m Z W Pc dz dw 2 3 = _ * p.mm 2 * (_ * (p.mm 0 * qz p al be 2 0
        + p.mm 1 * qz p al be 2 1 + p.mm 2 * qz p al be 2 2 + p.mm 3 * qz p al be 2 3))
      rw [H.pairZ hz hw n02.symm, H.pairZ hz hw n12.symm, H.pairZ hz hw n23, qz_self]
      linear_combination (-(p.mm 2 * (p.mm 0 * qz p al be 2 0 + p.mm 1 * qz p al be 2 1 + p.mm 3 * qz p al be 2 3))) * ez
    · show GBC127A1.TH2.cqz m Z W Pc dz dw 3 0 + GBC127A1.TH2.cqz m Z W Pc dz dw 3 1 + GBC127A1.TH2.cqz m Z W Pc dz dw 3 2 = _ * p.mm 3 * (_ * (p.mm 0 * qz p al be 3 0
        + p.mm 1 * qz p al be 3 1 + p.mm 2 * qz p al be 3 2 + p.mm 3 * qz p al be 3 3))
      rw [H.pairZ hz hw n03.symm, H.pairZ hz hw n13.symm, H.pairZ hz hw n23.symm, qz_self]
      linear_combination (-(p.mm 3 * (p.mm 0 * qz p al be 3 0 + p.mm 1 * qz p al be 3 1 + p.mm 2 * qz p al be 3 2))) * ez
  have hrW : ∀ i, K4LinRowW m Z W Pc dz2 dw2 i = (ch ^ 2 * h * m 1 / p.L) * p.mm i * (p.L * P0 ^ 3 * m 1 * q' i - 3/2 * p.Mp * (e5 y0 y1 y2 y3 s2 s3 i * al i)) := by
    intro i
    rw [RW i, hq' i, Fin.sum_univ_four]
    fin_cases i
    · show GBC127A1.TH2.cqw m Z W Pc dz dw 0 1 + GBC127A1.TH2.cqw m Z W Pc dz dw 0 2 + GBC127A1.TH2.cqw m Z W Pc dz dw 0 3
          - 3/2 * GBC127A1.TH2.cA n0 n0 m D0 D5 0 * (dz 0 / Z 0 ^ 2) = _ * p.mm 0 * (_ * (p.mm 0 * qw p al be 0 0
        + p.mm 1 * qw p al be 0 1 + p.mm 2 * qw p al be 0 2 + p.mm 3 * qw p al be 0 3) - 3/2 * p.Mp * (e5 y0 y1 y2 y3 s2 s3 0 * al 0))
      rw [H.pairW hz hw n01, H.pairW hz hw n02, H.pairW hz hw n03, qw_self, mul_assoc (3/2 : ℂ), H.srcA hz 0]
      linear_combination (-(p.mm 0 * (p.mm 1 * qw p al be 0 1 + p.mm 2 * qw p al be 0 2 + p.mm 3 * qw p al be 0 3))) * ew
        + (3/2 * p.mm 0 * (e5 y0 y1 y2 y3 s2 s3 0 * al 0)) * ew2
    · show GBC127A1.TH2.cqw m Z W Pc dz dw 1 0 + GBC127A1.TH2.cqw m Z W Pc dz dw 1 2 + GBC127A1.TH2.cqw m Z W Pc dz dw 1 3
          - 3/2 * GBC127A1.TH2.cA n0 n0 m D0 D5 1 * (dz 1 / Z 1 ^ 2) = _ * p.mm 1 * (_ * (p.mm 0 * qw p al be 1 0
        + p.mm 1 * qw p al be 1 1 + p.mm 2 * qw p al be 1 2 + p.mm 3 * qw p al be 1 3) - 3/2 * p.Mp * (e5 y0 y1 y2 y3 s2 s3 1 * al 1))
      rw [H.pairW hz hw n01.symm, H.pairW hz hw n12, H.pairW hz hw n13, qw_self, mul_assoc (3/2 : ℂ), H.srcA hz 1]
      linear_combination (-(p.mm 1 * (p.mm 0 * qw p al be 1 0 + p.mm 2 * qw p al be 1 2 + p.mm 3 * qw p al be 1 3))) * ew
        + (3/2 * p.mm 1 * (e5 y0 y1 y2 y3 s2 s3 1 * al 1)) * ew2
    · show GBC127A1.TH2.cqw m Z W Pc dz dw 2 0 + GBC127A1.TH2.cqw m Z W Pc dz dw 2 1 + GBC127A1.TH2.cqw m Z W Pc dz dw 2 3
          - 3/2 * GBC127A1.TH2.cA n0 n0 m D0 D5 2 * (dz 2 / Z 2 ^ 2) = _ * p.mm 2 * (_ * (p.mm 0 * qw p al be 2 0
        + p.mm 1 * qw p al be 2 1 + p.mm 2 * qw p al be 2 2 + p.mm 3 * qw p al be 2 3) - 3/2 * p.Mp * (e5 y0 y1 y2 y3 s2 s3 2 * al 2))
      rw [H.pairW hz hw n02.symm, H.pairW hz hw n12.symm, H.pairW hz hw n23, qw_self, mul_assoc (3/2 : ℂ), H.srcA hz 2]
      linear_combination (-(p.mm 2 * (p.mm 0 * qw p al be 2 0 + p.mm 1 * qw p al be 2 1 + p.mm 3 * qw p al be 2 3))) * ew
        + (3/2 * p.mm 2 * (e5 y0 y1 y2 y3 s2 s3 2 * al 2)) * ew2
    · show GBC127A1.TH2.cqw m Z W Pc dz dw 3 0 + GBC127A1.TH2.cqw m Z W Pc dz dw 3 1 + GBC127A1.TH2.cqw m Z W Pc dz dw 3 2
          - 3/2 * GBC127A1.TH2.cA n0 n0 m D0 D5 3 * (dz 3 / Z 3 ^ 2) = _ * p.mm 3 * (_ * (p.mm 0 * qw p al be 3 0
        + p.mm 1 * qw p al be 3 1 + p.mm 2 * qw p al be 3 2 + p.mm 3 * qw p al be 3 3) - 3/2 * p.Mp * (e5 y0 y1 y2 y3 s2 s3 3 * al 3))
      rw [H.pairW hz hw n03.symm, H.pairW hz hw n13.symm, H.pairW hz hw n23.symm, qw_self, mul_assoc (3/2 : ℂ), H.srcA hz 3]
      linear_combination (-(p.mm 3 * (p.mm 0 * qw p al be 3 0 + p.mm 1 * qw p al be 3 1 + p.mm 2 * qw p al be 3 2))) * ew
        + (3/2 * p.mm 3 * (e5 y0 y1 y2 y3 s2 s3 3 * al 3)) * ew2
  obtain ⟨A, B, a, b⟩ := H.U.rows (dz := dz2) (dw := dw2) (al := al2) (be := be2) (ga := ch ^ 2) kz0 kw0 hz2 hw2 (by field_simp) (by field_simp) hrZ hrW
  simp only [Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3, one_mul] at aq aq'
  have hR' : P0 ^ 3 * p.L * ((m 1 : ℂ) * (p.R + 1 + p.l2 + p.l3)) = 1 := hR
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [A i]; unfold r2A; rw [← hq i, Fin.sum_univ_four]; simp only [Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3]
    linear_combination (-(q i)) * hR' + (p.L * P0 ^ 3 * m 1) * aq
  · rw [B i]; unfold r2B sm Pt.Mp; rw [← hq' i, Fin.sum_univ_four]; simp only [Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3]
    linear_combination (-(q' i)) * hR' + (p.L * P0 ^ 3 * m 1) * aq'
  · unfold sm
    apply mul_left_cancel₀ L0
    rw [a]; linear_combination (p.L * P0 ^ 3 * m 1) * aq
  · unfold sm
    rw [b]; linear_combination (p.L * P0 ^ 3 * m 1) * aq'
end
end RC
end P32L

#print axioms P32L.RC.T4_units
#print axioms P32L.RC.second_rows

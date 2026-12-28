import HB

set_option autoImplicit false

/-!
# HB2.lean: the cubic number: its real value, change of the gauge, exchange of the bodies 2 and 3
-/

namespace KSB

open KS KSM

variable {K : KT} {m0 c c' s r σ0 σ2 σ3 : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

/-- the forcing terms of the cubic number, gauge `dz_2 = 0` -/
theorem bz_sum (h : Frame K.toKD m0 c c' s Z W P) {dz b : Fin 4 → ℂ} {a q e : ℝ} (hdz : HalfD c (2 + K.m + K.n) a q 0 (a - e) dz) {br bi b2 b3 : ℝ} (hb : SV K.toKD m0 br bi b2 b3 b) :
    b 0 * dz 0 ^ 2 / Z 0 + b 1 * dz 1 ^ 2 / Z 1 + b 2 * dz 2 ^ 2 / Z 2 + b 3 * dz 3 ^ 2 / Z 3 = ((m0 * c * K.toKD.M ^ 2 * L3 K br bi b3 a e q : ℝ) : ℂ) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hn := Z_ne h
  have eM : (K.toKD.M : ℂ) = 2 + K.m + K.n := by unfold KD.M; push_cast; ring
  have hrt := KT_root K
  have hrt' : ((K.p : ℂ) - (K.q : ℂ) * Complex.I) ^ 2 * ((K.toKD.z0 : ℂ) - (K.toKD.M : ℂ) * Complex.I) = 1 := by
    have h1 := congrArg (starRingEnd ℂ) hrt
    simpa only [map_mul, map_pow, map_add, map_one, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← sub_eq_add_neg] using h1
  have hy3C : (K.y3 : ℂ) ^ 2 * K.toKD.z3 = 1 := by exact_mod_cast K.hy3s
  have t0 : b 0 * dz 0 ^ 2 / Z 0 = (m0 : ℂ) * c * (K.toKD.M : ℂ) ^ 2 * (((br : ℂ) + bi * Complex.I) * ((a : ℂ) + q * Complex.I) ^ 2 * ((K.p : ℂ) + K.q * Complex.I) ^ 2) := by
    rw [div_eq_iff (hn 0), hb.h0, hdz.h0, h.hZ0, eM]
    rw [eM] at hrt
    push_cast
    linear_combination -((m0 : ℂ) * (c : ℂ) ^ 2 * (2 + (K.m : ℂ) + K.n) ^ 2 * ((br : ℂ) + bi * Complex.I) * ((a : ℂ) + q * Complex.I) ^ 2) * hrt
  have t1 : b 1 * dz 1 ^ 2 / Z 1 = (m0 : ℂ) * c * (K.toKD.M : ℂ) ^ 2 * (((br : ℂ) - bi * Complex.I) * ((a : ℂ) - q * Complex.I) ^ 2 * ((K.p : ℂ) - K.q * Complex.I) ^ 2) := by
    rw [div_eq_iff (hn 1), hb.h1, hdz.h1, h.hZ1, eM]
    rw [eM] at hrt'
    push_cast
    linear_combination -((m0 : ℂ) * (c : ℂ) ^ 2 * (2 + (K.m : ℂ) + K.n) ^ 2 * ((br : ℂ) - bi * Complex.I) * ((a : ℂ) - q * Complex.I) ^ 2) * hrt'
  have t2 : b 2 * dz 2 ^ 2 / Z 2 = 0 := by rw [hdz.h2]; push_cast; ring
  have t3 : b 3 * dz 3 ^ 2 / Z 3 = (m0 : ℂ) * c * (K.toKD.M : ℂ) ^ 2 * (K.n * b3 * (((a - e : ℝ) : ℂ) ^ 2 * (K.y3 : ℂ) ^ 2)) := by
    rw [div_eq_iff (hn 3), hb.h3, hdz.h3, h.hZ3, eM]
    push_cast
    linear_combination -((m0 : ℂ) * (c : ℂ) ^ 2 * (2 + (K.m : ℂ) + K.n) ^ 2 * (K.n * b3 * ((a : ℂ) - e) ^ 2)) * hy3C
  rw [t0, t1, t2, t3]
  have c1 : ∀ x y : ℂ, (x + y * Complex.I) ^ 2 = x ^ 2 - y ^ 2 + 2 * x * y * Complex.I := fun x y => by linear_combination y ^ 2 * hI2
  have c2 : ∀ x y : ℂ, (x - y * Complex.I) ^ 2 = x ^ 2 - y ^ 2 - 2 * x * y * Complex.I := fun x y => by linear_combination y ^ 2 * hI2
  have c3 : ∀ x y u v : ℂ, (x + y * Complex.I) * (u + v * Complex.I) = x * u - y * v + (x * v + y * u) * Complex.I := fun x y u v => by linear_combination (y * v) * hI2
  have c4 : ∀ x y u v : ℂ, (x - y * Complex.I) * (u - v * Complex.I) = x * u - y * v - (x * v + y * u) * Complex.I := fun x y u v => by linear_combination (y * v) * hI2
  rw [c1, c2, c1, c2, c3, c4, c3, c4]
  unfold L3
  push_cast
  ring

/-- **the real value of the cubic number**, gauge `dz_2 = 0` -/
theorem t3_real (h : Frame K.toKD m0 c c' s Z W P) {dz dw b : Fin 4 → ℂ} {a q e d0' q' d2' d3' : ℝ} (hdz : HalfD c (2 + K.m + K.n) a q 0 (a - e) dz)
    (hdw : HalfD c' (2 + K.m + K.n) d0' q' d2' d3' dw) {x : KD.Vec} (hx : K.toKD.IsX x a e q (d0' - d2') (d0' - d3') q') {br bi b2 b3 : ℝ} (hb : SV K.toKD m0 br bi b2 b3 b) :
    s * K.toKD.K * (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P).re =
      -(m0 ^ 2 * (5 / 18 * K.toKD.K * A3 K.toKD x.e01 x.r02 x.j02 x.r03 x.j03 x.e23 + 3 / 2 * B3 K.toKD x.e01 x.r02 x.j02 x.r03 x.j03 x.e23 a e q (d0' - d2') (d0' - d3') q')) -
      9 / 8 * (s * K.toKD.K) * (m0 * c * K.toKD.M ^ 2 * L3 K br bi b3 a e q) := by
  have hx' : K.toKD.IsX x (a - 0) (a - (a - e)) q (d0' - d2') (d0' - d3') q' := by rw [sub_zero, sub_sub_cancel]; exact hx
  have h1 := t3_frame h hdz hdw hx' b
  rw [sub_zero, sub_sub_cancel, bz_sum h hdz hb] at h1
  have h2 : ((s * K.toKD.K : ℝ) : ℂ) * k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P =
      ((-(m0 ^ 2 * (5 / 18 * K.toKD.K * A3 K.toKD x.e01 x.r02 x.j02 x.r03 x.j03 x.e23 + 3 / 2 * B3 K.toKD x.e01 x.r02 x.j02 x.r03 x.j03 x.e23 a e q (d0' - d2') (d0' - d3') q')) -
        9 / 8 * (s * K.toKD.K) * (m0 * c * K.toKD.M ^ 2 * L3 K br bi b3 a e q) : ℝ) : ℂ) := by
    push_cast at h1 ⊢; linear_combination h1
  have h3 := congrArg Complex.re h2
  rwa [Complex.re_ofReal_mul, Complex.ofReal_re] at h3

/-! ### change of the gauge -/

theorem d3u_g (Z W P a c t : ℂ) : k4D3UPair Z W P (a + t * Z) (c - t * W) =
    k4D3UPair Z W P a c + 9 / 2 * (P ^ 5 * (a * W + c * Z) * (t * (c * Z - a * W) - t ^ 2 * (Z * W))) := by unfold k4D3UPair; ring

/-- the rows of the scaling: `(Z, -W)` solves the homogeneous rows of a core -/
theorem cc_rows {m : Fin 4 → ℝ} (hc : Complex4BodyCore m Z W P) :
    (∀ i, K4LinRowZ m Z W P Z (fun k => -W k) i = 0) ∧ (∀ i, K4LinRowW m Z W P Z (fun k => -W k) i = 0) := by
  have key : ∀ {Z W : Fin 4 → ℂ}, (∀ i : Fin 4, ((m i : ℂ) * Z i - Finset.univ.sum (fun j : Fin 4 => if j = i then (0 : ℂ) else (m i : ℂ) * (m j : ℂ) * P i j ^ 3 * (Z i - Z j))) = 0) →
      ∀ i, K4LinRowZ m Z W P Z (fun k => -W k) i = 0 := by
    intro Z W h i
    rw [← h i]; unfold K4LinRowZ
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · rfl
    · ring
  refine ⟨key hc.hfz, fun i => ?_⟩
  have h1 := key (Z := W) (W := Z) hc.hfw i
  have h2 := rowZ_lin m W Z P (-1) 0 W (fun k => -Z k) (fun _ => 0) (fun _ => 0) i
  rw [h1] at h2
  have e1 : (fun k => (-1 : ℂ) * W k + 0 * 0) = fun k => -W k := by funext k; ring
  have e2 : (fun k => (-1 : ℂ) * -Z k + 0 * 0) = Z := by funext k; ring
  change K4LinRowZ m W Z P (fun k => (-1 : ℂ) * W k + 0 * 0) (fun k => (-1 : ℂ) * -Z k + 0 * 0) i = _ at h2
  rw [e1, e2] at h2
  rw [linW_eq, h2]
  have h3 : K4LinRowZ m W Z P (fun _ => 0) (fun _ => 0) i = 0 := by
    unfold K4LinRowZ
    rw [mul_zero, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs
    · rfl
    · ring
  rw [h3]; ring

/-- **the cubic number does not depend on the gauge when `H = 0`** -/
theorem t3k_gauge {m2 m3 : ℝ} {dz dw b : Fin 4 → ℂ} (hs : ∀ i j, P i j = P j i) (hZ0 : ∀ i, Z i ≠ 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m2, m3] Z W P dz dw i = 0)
    (hW : ∀ i, K4LinRowW ![m0, m0, m2, m3] Z W P dz dw i = b i) (cZ : ∀ i, K4LinRowZ ![m0, m0, m2, m3] Z W P Z (fun k => -W k) i = 0)
    (cW : ∀ i, K4LinRowW ![m0, m0, m2, m3] Z W P Z (fun k => -W k) i = 0) (tor : b 0 * Z 0 + b 1 * Z 1 + b 2 * Z 2 + b 3 * Z 3 = 0)
    (H : b 0 * dz 0 + b 1 * dz 1 + b 2 * dz 2 + b 3 * dz 3 = 0) (t : ℂ) :
    k4CoreT3K ![m0, m0, m2, m3] Z W (fun i => dz i + t * Z i) (fun i => dw i - t * W i) b P = k4CoreT3K ![m0, m0, m2, m3] Z W dz dw b P := by
  obtain ⟨R0, R1, R2, R3⟩ := rowZ_pT (m0 := m0) (m2 := m2) (m3 := m3) (Z := Z) (W := W) (dz := dz) (dw := dw) hs
  obtain ⟨S0, S1, S2, S3⟩ := rowZ_pT (m0 := m0) (m2 := m2) (m3 := m3) (Z := W) (W := Z) (dz := dw) (dw := dz) hs
  obtain ⟨C0, C1, C2, C3⟩ := rowZ_pT (m0 := m0) (m2 := m2) (m3 := m3) (Z := Z) (W := W) (dz := Z) (dw := fun k => -W k) hs
  obtain ⟨D0, D1, D2, D3⟩ := rowZ_pT (m0 := m0) (m2 := m2) (m3 := m3) (Z := W) (W := Z) (dz := fun k => -W k) (dw := Z) hs
  rw [hZ] at R0 R1 R2 R3
  rw [← linW_eq, hW] at S0 S1 S2 S3
  rw [cZ] at C0 C1 C2 C3
  rw [← linW_eq, cW] at D0 D1 D2 D3
  unfold pT at R0 R1 R2 R3 S0 S1 S2 S3 C0 C1 C2 C3 D0 D1 D2 D3
  -- `U = mu mu P^5 u`, `u = dz W + dw Z`
  obtain ⟨U01, h01⟩ : ∃ u, u = P 0 1 ^ 5 * ((dz 0 - dz 1) * (W 0 - W 1) + (dw 0 - dw 1) * (Z 0 - Z 1)) := ⟨_, rfl⟩
  obtain ⟨U02, h02⟩ : ∃ u, u = P 0 2 ^ 5 * ((dz 0 - dz 2) * (W 0 - W 2) + (dw 0 - dw 2) * (Z 0 - Z 2)) := ⟨_, rfl⟩
  obtain ⟨U03, h03⟩ : ∃ u, u = P 0 3 ^ 5 * ((dz 0 - dz 3) * (W 0 - W 3) + (dw 0 - dw 3) * (Z 0 - Z 3)) := ⟨_, rfl⟩
  obtain ⟨U12, h12⟩ : ∃ u, u = P 1 2 ^ 5 * ((dz 1 - dz 2) * (W 1 - W 2) + (dw 1 - dw 2) * (Z 1 - Z 2)) := ⟨_, rfl⟩
  obtain ⟨U13, h13⟩ : ∃ u, u = P 1 3 ^ 5 * ((dz 1 - dz 3) * (W 1 - W 3) + (dw 1 - dw 3) * (Z 1 - Z 3)) := ⟨_, rfl⟩
  obtain ⟨U23, h23⟩ : ∃ u, u = P 2 3 ^ 5 * ((dz 2 - dz 3) * (W 2 - W 3) + (dw 2 - dw 3) * (Z 2 - Z 3)) := ⟨_, rfl⟩
  have T1 : (m0 : ℂ) * m0 * (U01 * ((dw 0 - dw 1) * (Z 0 - Z 1) - (dz 0 - dz 1) * (W 0 - W 1))) + (m0 : ℂ) * m2 * (U02 * ((dw 0 - dw 2) * (Z 0 - Z 2) - (dz 0 - dz 2) * (W 0 - W 2))) +
      (m0 : ℂ) * m3 * (U03 * ((dw 0 - dw 3) * (Z 0 - Z 3) - (dz 0 - dz 3) * (W 0 - W 3))) + (m0 : ℂ) * m2 * (U12 * ((dw 1 - dw 2) * (Z 1 - Z 2) - (dz 1 - dz 2) * (W 1 - W 2))) +
      (m0 : ℂ) * m3 * (U13 * ((dw 1 - dw 3) * (Z 1 - Z 3) - (dz 1 - dz 3) * (W 1 - W 3))) + (m2 : ℂ) * m3 * (U23 * ((dw 2 - dw 3) * (Z 2 - Z 3) - (dz 2 - dz 3) * (W 2 - W 3))) = 0 := by
    rw [h01, h02, h03, h12, h13, h23]
    linear_combination (-2 / 3) * (dw 0 * R0 + dw 1 * R1 + dw 2 * R2 + dw 3 * R3) + (2 / 3) * (dz 0 * S0 + dz 1 * S1 + dz 2 * S2 + dz 3 * S3) - (2 / 3) * H
  have T2 : (m0 : ℂ) * m0 * (U01 * ((Z 0 - Z 1) * (W 0 - W 1))) + (m0 : ℂ) * m2 * (U02 * ((Z 0 - Z 2) * (W 0 - W 2))) + (m0 : ℂ) * m3 * (U03 * ((Z 0 - Z 3) * (W 0 - W 3))) +
      (m0 : ℂ) * m2 * (U12 * ((Z 1 - Z 2) * (W 1 - W 2))) + (m0 : ℂ) * m3 * (U13 * ((Z 1 - Z 3) * (W 1 - W 3))) + (m2 : ℂ) * m3 * (U23 * ((Z 2 - Z 3) * (W 2 - W 3))) = 0 := by
    rw [h01, h02, h03, h12, h13, h23]
    linear_combination (-1 / 3) * (W 0 * R0 + W 1 * R1 + W 2 * R2 + W 3 * R3) - (1 / 3) * (Z 0 * S0 + Z 1 * S1 + Z 2 * S2 + Z 3 * S3) + (1 / 3) * tor +
      (1 / 3) * (dw 0 * C0 + dw 1 * C1 + dw 2 * C2 + dw 3 * C3) - (1 / 3) * (dz 0 * D0 + dz 1 * D1 + dz 2 * D2 + dz 3 * D3)
  have q : ∀ i, b i * (dz i + t * Z i) ^ 2 / Z i = b i * dz i ^ 2 / Z i + 2 * t * (b i * dz i) + t ^ 2 * (b i * Z i) := fun i => by
    have := hZ0 i
    field_simp; ring
  have e : ∀ i j, (dz i + t * Z i) - (dz j + t * Z j) = (dz i - dz j) + t * (Z i - Z j) := fun i j => by ring
  have e' : ∀ i j, (dw i - t * W i) - (dw j - t * W j) = (dw i - dw j) - t * (W i - W j) := fun i j => by ring
  have m0' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 0 = m0 := rfl
  have m1' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 1 = m0 := rfl
  have m2' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 2 = m2 := rfl
  have m3' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 3 = m3 := rfl
  unfold k4CoreT3K
  simp only [e, e', d3u_g, q, m0', m1', m2', m3']
  rw [← h01, ← h02, ← h03, ← h12, ← h13, ← h23]
  push_cast
  linear_combination (-9 / 4 * t) * T1 + (9 / 4 * t ^ 2) * T2 - (9 / 4 * t) * H - (9 / 8 * t ^ 2) * tor

/-! ### exchange of the bodies 2 and 3 -/

/-- the exchange of the bodies 2 and 3 -/
abbrev sw23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3

theorem s23_0 : sw23 0 = 0 := by decide
theorem s23_1 : sw23 1 = 1 := by decide
theorem s23_2 : sw23 2 = 3 := by decide
theorem s23_3 : sw23 3 = 2 := by decide

theorem linZ_sw {m m' : Fin 4 → ℝ} (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz dw : Fin 4 → ℂ) (s : Equiv.Perm (Fin 4)) (hm : ∀ i, m (s i) = m' i) (i : Fin 4) :
    K4LinRowZ m' (fun i => Z (s i)) (fun i => W (s i)) (fun i j => P (s i) (s j)) (fun i => dz (s i)) (fun i => dw (s i)) i = K4LinRowZ m Z W P dz dw (s i) := by
  unfold K4LinRowZ
  rw [← Equiv.sum_comp s (fun j => if j = s i then (0 : ℂ) else _)]
  simp only [hm, s.injective.eq_iff]

theorem linW_sw {m m' : Fin 4 → ℝ} (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz dw : Fin 4 → ℂ) (s : Equiv.Perm (Fin 4)) (hm : ∀ i, m (s i) = m' i) (i : Fin 4) :
    K4LinRowW m' (fun i => Z (s i)) (fun i => W (s i)) (fun i j => P (s i) (s j)) (fun i => dz (s i)) (fun i => dw (s i)) i = K4LinRowW m Z W P dz dw (s i) := by
  unfold K4LinRowW
  rw [← Equiv.sum_comp s (fun j => if j = s i then (0 : ℂ) else _)]
  simp only [hm, s.injective.eq_iff]

theorem mv_sw (m0 m2 m3 : ℝ) (i : Fin 4) : (![m0, m0, m2, m3] : Fin 4 → ℝ) (sw23 i) = (![m0, m0, m3, m2] : Fin 4 → ℝ) i := by
  revert i; apply four
  · rw [s23_0]; rfl
  · rw [s23_1]; rfl
  · rw [s23_2]; rfl
  · rw [s23_3]; rfl

theorem d3u_neg (Z W P a c : ℂ) : k4D3UPair (-Z) (-W) P (-a) (-c) = k4D3UPair Z W P a c := by unfold k4D3UPair; ring

theorem t3k_swap (hs : ∀ i j, P i j = P j i) (m0 m2 m3 : ℝ) (dz dw b : Fin 4 → ℂ) :
    k4CoreT3K ![m0, m0, m3, m2] (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i => dz (sw23 i)) (fun i => dw (sw23 i)) (fun i => b (sw23 i)) (fun i j => P (sw23 i) (sw23 j)) =
      k4CoreT3K ![m0, m0, m2, m3] Z W dz dw b P := by
  have h := d3u_neg (Z 2 - Z 3) (W 2 - W 3) (P 2 3) (dz 2 - dz 3) (dw 2 - dw 3)
  rw [neg_sub, neg_sub, neg_sub, neg_sub] at h
  have m0' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 0 = m0 := rfl
  have m1' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 1 = m0 := rfl
  have m2' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 2 = m2 := rfl
  have m3' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 3 = m3 := rfl
  have n0' : (![m0, m0, m3, m2] : Fin 4 → ℝ) 0 = m0 := rfl
  have n1' : (![m0, m0, m3, m2] : Fin 4 → ℝ) 1 = m0 := rfl
  have n2' : (![m0, m0, m3, m2] : Fin 4 → ℝ) 2 = m3 := rfl
  have n3' : (![m0, m0, m3, m2] : Fin 4 → ℝ) 3 = m2 := rfl
  unfold k4CoreT3K
  simp only [s23_0, s23_1, s23_2, s23_3, m0', m1', m2', m3', n0', n1', n2', n3']
  rw [hs 3 2, h]
  push_cast
  ring

theorem Frame.sw (h : Frame K.toKD m0 c c' s Z W P) :
    Frame K.swap.toKD m0 c c' s (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i j => P (sw23 i) (sw23 j)) := by
  have eM : K.swap.toKD.M = K.toKD.M := K.swap_M
  have e0 : K.swap.toKD.z0 = K.toKD.z0 := by show -(K.n * K.x3 + K.m * K.x2) = -(K.m * K.x2 + K.n * K.x3); ring
  have e2 : K.swap.toKD.z2 = K.toKD.z3 := by show 2 * K.x3 + K.m * (K.x3 - K.x2) = 2 * K.x3 - K.m * (K.x2 - K.x3); ring
  have e3 : K.swap.toKD.z3 = K.toKD.z2 := by show 2 * K.x2 - K.n * (K.x3 - K.x2) = 2 * K.x2 + K.n * (K.x2 - K.x3); ring
  have f0 : K.swap.toKD.w0 = K.toKD.w0 := by show -(K.n * K.W3 + K.m * K.W2) = -(K.m * K.W2 + K.n * K.W3); ring
  have f2 : K.swap.toKD.w2 = K.toKD.w3 := by show 2 * K.W3 + K.m * (K.W3 - K.W2) = 2 * K.W3 - K.m * (K.W2 - K.W3); ring
  have f3 : K.swap.toKD.w3 = K.toKD.w2 := by show 2 * K.W2 - K.n * (K.W3 - K.W2) = 2 * K.W2 + K.n * (K.W2 - K.W3); ring
  constructor
  · exact h.hm0
  · exact h.hq
  · rw [eM]; exact h.hq3
  · exact h.hc
  · exact h.hc'
  · rw [eM]; exact h.hcc
  · simp only [s23_0]; rw [e0, eM]; exact h.hZ0
  · simp only [s23_1]; rw [e0, eM]; exact h.hZ1
  · simp only [s23_2]; rw [e2]; exact h.hZ3
  · simp only [s23_3]; rw [e3]; exact h.hZ2
  · simp only [s23_0]; rw [f0, eM]; exact h.hW0
  · simp only [s23_1]; rw [f0, eM]; exact h.hW1
  · simp only [s23_2]; rw [f2]; exact h.hW3
  · simp only [s23_3]; rw [f3]; exact h.hW2
  · simp only [s23_0, s23_1]; exact h.hP01
  · simp only [s23_2, s23_3]; rw [h.hsym 3 2]; exact h.hP23
  · simp only [s23_0, s23_2]; exact h.hP03
  · simp only [s23_1, s23_2]; exact h.hP13
  · simp only [s23_0, s23_3]; exact h.hP02
  · simp only [s23_1, s23_3]; exact h.hP12
  · intro i j; exact h.hsym _ _

theorem Roots.sw (h : Roots K r σ0 σ2 σ3 y) : Roots K.swap r σ0 σ3 σ2 (fun i => y (sw23 i)) := by
  constructor
  · exact h.h0s
  · exact h.h3s
  · exact h.h2s
  · simp only [s23_0]; exact h.h0
  · simp only [s23_1]; exact h.h1
  · simp only [s23_2]; exact h.h3
  · simp only [s23_3]; exact h.h2

end KSB

#print axioms KSB.t3_real
#print axioms KSB.t3k_gauge
#print axioms KSB.t3k_swap
#print axioms KSB.Frame.sw
#print axioms KSB.Roots.sw

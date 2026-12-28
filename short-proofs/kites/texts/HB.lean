import HA

set_option autoImplicit false

/-!
# HB.lean: the full proof's cubic number `k4CoreT3K`

* `t3_real`: its value in the frame, `s K T3 = - m0^2 (5/18 K A3 + 3/2 B3) - 9/8 s K m0 c M^2 L3` (`A3 = sum mu mu e^3 / Ph^8`, `B3 = sum mu mu e dz dw`, `L3 = sum mu beta y^2 dz^2`).
* `t3k_gauge`: it does not change under `dz + t Z`, `dw - t W` when `H = 0`.
* `t3k_swap`, `Frame.sw`, `Roots.sw`, `linZ_sw`, `linW_sw`: the exchange of the bodies 2 and 3.
-/

namespace KSB

open KS KSM

/-! ### one pair -/

theorem d3u_pair {c c' s K M : ℝ} (hK : K ≠ 0) (hs : s ≠ 0) (hcc : c * c' * (K * M ^ 2) = -s ^ 2) {P Ph Z W dz dw ζ ω δ ε e G : ℂ}
    (hP : (s : ℂ) * P = Ph) (hZ : Z = (c : ℂ) * M * ζ) (hW : W = (c' : ℂ) * M * ω) (hdz : dz = (c : ℂ) * M * δ) (hdw : dw = (c' : ℂ) * M * ε)
    (hG : 2 * (K : ℂ) * G = 3 * (δ * ω + ε * ζ)) (he : e = Ph ^ 5 * G) :
    (s : ℂ) * K * k4D3UPair Z W P dz dw = 5 / 9 * K * (G ^ 2 * e * Ph ^ 2) + 3 * (e * (δ * ε)) := by
  have hKC : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hccC : (c : ℂ) * c' * ((K : ℂ) * (M : ℂ) ^ 2) = -(s : ℂ) ^ 2 := by exact_mod_cast hcc
  have e1 : (K : ℂ) * (dz * W + dw * Z) = -(s : ℂ) ^ 2 * (δ * ω + ε * ζ) := by
    rw [hZ, hW, hdz, hdw]; linear_combination (δ * ω + ε * ζ) * hccC
  have e2 : (K : ℂ) * (dz * dw) = -(s : ℂ) ^ 2 * (δ * ε) := by
    rw [hdz, hdw]; linear_combination (δ * ε) * hccC
  have e3 : (s : ℂ) ^ 7 * P ^ 7 = Ph ^ 7 := by rw [← mul_pow, hP]
  have e4 : (s : ℂ) ^ 5 * P ^ 5 = Ph ^ 5 := by rw [← mul_pow, hP]
  have h6 : (K : ℂ) ^ 2 * (s : ℂ) ^ 6 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hKC) (pow_ne_zero 6 hsC)
  apply mul_left_cancel₀ h6
  have l1 : (K : ℂ) ^ 2 * (s : ℂ) ^ 6 * ((s : ℂ) * K * k4D3UPair Z W P dz dw) =
      -(15 / 8) * ((s : ℂ) ^ 7 * P ^ 7) * ((K : ℂ) * (dz * W + dw * Z)) ^ 3 +
        9 / 2 * (s : ℂ) ^ 2 * ((s : ℂ) ^ 5 * P ^ 5) * K * ((K : ℂ) * (dz * dw)) * ((K : ℂ) * (dz * W + dw * Z)) := by
    unfold k4D3UPair; ring
  have l2 : (K : ℂ) ^ 2 * (s : ℂ) ^ 6 * (5 / 9 * K * (G ^ 2 * e * Ph ^ 2) + 3 * (e * (δ * ε))) =
      (s : ℂ) ^ 6 * (5 / 72 * Ph ^ 7 * (2 * (K : ℂ) * G) ^ 3 + 3 / 2 * K * Ph ^ 5 * (δ * ε) * (2 * (K : ℂ) * G)) := by
    rw [he]; ring
  rw [l1, l2, e1, e2, e3, e4, hG]; ring

/-! ### the real numbers of the cubic number -/

/-- `Re (G^2 e Ph^2)`, `e = r + i j`, `G = e (R + i L)`, `Ph^2 = pr + i pi` -/
def hre (r j R L pr pi : ℝ) : ℝ :=
  ((r * R - j * L) * (r * R - j * L) - (r * L + j * R) * (r * L + j * R)) * (r * pr - j * pi) -
    ((r * R - j * L) * (r * L + j * R) + (r * L + j * R) * (r * R - j * L)) * (r * pi + j * pr)

/-- `sum mu mu e^3 / Ph^8` -/
noncomputable def A3 (k : KD) (e1 r2 j2 r3 j3 e4 : ℝ) : ℝ :=
  e1 * e1 * (e1 * k.pi⁻¹ ^ 8) + 2 * (k.m * hre r2 j2 (KD.k5r k.a2 k.b2) (KD.k5i k.a2 k.b2) (k.a2 ^ 2 - k.b2 ^ 2) (2 * k.a2 * k.b2)) +
    2 * (k.n * hre r3 j3 (KD.k5r k.a3 k.b3) (KD.k5i k.a3 k.b3) (k.a3 ^ 2 - k.b3 ^ 2) (2 * k.a3 * k.b3)) + k.m * k.n * (e4 * e4 * (e4 * k.g⁻¹ ^ 8))

/-- `sum mu mu e dz dw` -/
def B3 (k : KD) (e1 r2 j2 r3 j3 e4 a b q a' b' q' : ℝ) : ℝ :=
  -4 * (e1 * (q * q')) + 2 * (k.m * (r2 * (a * a' - q * q') - j2 * (a * q' + q * a'))) + 2 * (k.n * (r3 * (b * b' - q * q') - j3 * (b * q' + q * b'))) +
    k.m * k.n * (e4 * ((b - a) * (b' - a')))

/-- `sum mu beta y^2 dz^2` for `dz_2 = 0`, `dz_3 = a - b` -/
def L3 (K : KT) (br bi b3 a b q : ℝ) : ℝ :=
  2 * (br * ((K.p ^ 2 - K.q ^ 2) * (a * a - q * q) - 2 * K.p * K.q * (a * q + q * a)) - bi * ((K.p ^ 2 - K.q ^ 2) * (a * q + q * a) + 2 * K.p * K.q * (a * a - q * q))) +
    K.n * b3 * ((a - b) * (a - b) * K.y3 ^ 2)

/-- a pair with a body on the axis and its conjugate -/
theorem two_pairs (g h r j a b δ ρ δ' ρ' K : ℝ) :
    (5 / 9 * (K : ℂ) * (((g : ℂ) + h * Complex.I) ^ 2 * ((r : ℂ) + j * Complex.I) * ((a : ℂ) + b * Complex.I) ^ 2) +
        3 * (((r : ℂ) + j * Complex.I) * (((δ : ℂ) + ρ * Complex.I) * ((δ' : ℂ) + ρ' * Complex.I)))) +
      (5 / 9 * (K : ℂ) * (((g : ℂ) - h * Complex.I) ^ 2 * ((r : ℂ) - j * Complex.I) * ((a : ℂ) - b * Complex.I) ^ 2) +
        3 * (((r : ℂ) - j * Complex.I) * (((δ : ℂ) - ρ * Complex.I) * ((δ' : ℂ) - ρ' * Complex.I)))) =
      ((2 * (5 / 9 * K * ((g * g - h * h) * (r * (a ^ 2 - b ^ 2) - j * (2 * a * b)) - (g * h + h * g) * (r * (2 * a * b) + j * (a ^ 2 - b ^ 2))) +
        3 * (r * (δ * δ' - ρ * ρ') - j * (δ * ρ' + ρ * δ'))) : ℝ) : ℂ) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, hI2]; ring
  have c1 : ∀ x y : ℂ, (x + y * Complex.I) ^ 2 = x ^ 2 - y ^ 2 + 2 * x * y * Complex.I := fun x y => by linear_combination y ^ 2 * hI2
  have c2 : ∀ x y : ℂ, (x - y * Complex.I) ^ 2 = x ^ 2 - y ^ 2 - 2 * x * y * Complex.I := fun x y => by linear_combination y ^ 2 * hI2
  have c3 : ∀ x y u v : ℂ, (x + y * Complex.I) * (u + v * Complex.I) = x * u - y * v + (x * v + y * u) * Complex.I := fun x y u v => by linear_combination (y * v) * hI2
  have c4 : ∀ x y u v : ℂ, (x - y * Complex.I) * (u - v * Complex.I) = x * u - y * v - (x * v + y * u) * Complex.I := fun x y u v => by linear_combination (y * v) * hI2
  rw [c1, c2, c1, c2, c3, c4, c3, c4, c3, c4, c3, c4]
  push_cast
  ring

/-- `G = e Ph^-5` for a pair with a body on the axis -/
theorem pair_G {a b K r j S U : ℝ} (hK : K ≠ 0) (hN : a ^ 2 + b ^ 2 ≠ 0) (hr : 2 * K * r = 3 * (KD.p5r a b * S - KD.p5i a b * U)) (hj : 2 * K * j = 3 * (KD.p5r a b * U + KD.p5i a b * S)) :
    2 * K * (r * KD.k5r a b - j * KD.k5i a b) = 3 * S ∧ 2 * K * (r * KD.k5i a b + j * KD.k5r a b) = 3 * U ∧
      r = KD.p5r a b * (r * KD.k5r a b - j * KD.k5i a b) - KD.p5i a b * (r * KD.k5i a b + j * KD.k5r a b) ∧
      j = KD.p5r a b * (r * KD.k5i a b + j * KD.k5r a b) + KD.p5i a b * (r * KD.k5r a b - j * KD.k5i a b) := by
  obtain ⟨h1, h2⟩ := KD.k5_inv hN hr hj
  have h2K : 2 * K ≠ 0 := mul_ne_zero two_ne_zero hK
  refine ⟨by linear_combination 2 * h1, by linear_combination 2 * h2, ?_, ?_⟩
  · apply mul_left_cancel₀ h2K; linear_combination hr - 2 * KD.p5r a b * h1 + 2 * KD.p5i a b * h2
  · apply mul_left_cancel₀ h2K; linear_combination hj - 2 * KD.p5r a b * h2 - 2 * KD.p5i a b * h1

variable {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

/-- **the pair terms of the cubic number in the frame** -/
theorem t3_frame (h : Frame k m0 c c' s Z W P) {dz dw : Fin 4 → ℂ} {d0 q d2 d3 d0' q' d2' d3' : ℝ} (hdz : HalfD c (2 + k.m + k.n) d0 q d2 d3 dz)
    (hdw : HalfD c' (2 + k.m + k.n) d0' q' d2' d3' dw) {x : KD.Vec} (hx : k.IsX x (d0 - d2) (d0 - d3) q (d0' - d2') (d0' - d3') q') (b : Fin 4 → ℂ) :
    (s : ℂ) * k.K * k4CoreT3K ![m0, m0, m0 * k.m, m0 * k.n] Z W dz dw b P =
      ((-(m0 ^ 2 * (5 / 18 * k.K * A3 k x.e01 x.r02 x.j02 x.r03 x.j03 x.e23 +
        3 / 2 * B3 k x.e01 x.r02 x.j02 x.r03 x.j03 x.e23 (d0 - d2) (d0 - d3) q (d0' - d2') (d0' - d3') q')) : ℝ) : ℂ) -
      9 / 8 * ((s : ℂ) * k.K) * (b 0 * dz 0 ^ 2 / Z 0 + b 1 * dz 1 ^ 2 / Z 1 + b 2 * dz 2 ^ 2 / Z 2 + b 3 * dz 3 ^ 2 / Z 3) := by
  have hK := k.K_pos.ne'
  have hs := h.hq.ne'
  have hcc : c * c' * (k.K * (2 + k.m + k.n) ^ 2) = -s ^ 2 := h.hcc
  have hZ := half_Z h
  have hW := half_W h
  have hP := pairs_of h
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have ip : k.pi * k.pi⁻¹ = 1 := mul_inv_cancel₀ k.pi_ne
  have ig : k.g * k.g⁻¹ = 1 := mul_inv_cancel₀ k.g_ne
  have ip5 : k.pi ^ 5 * k.pi⁻¹ ^ 5 = 1 := by rw [← mul_pow, ip, one_pow]
  have ig5 : k.g ^ 5 * k.g⁻¹ ^ 5 = 1 := by rw [← mul_pow, ig, one_pow]
  have ipC : (k.pi : ℂ) * (k.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr k.pi_ne)
  have igC : (k.g : ℂ) * (k.g : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr k.g_ne)
  have ip5C : (k.pi : ℂ) ^ 5 * (k.pi : ℂ)⁻¹ ^ 5 = 1 := by rw [← mul_pow, ipC, one_pow]
  have ig5C : (k.g : ℂ) ^ 5 * (k.g : ℂ)⁻¹ ^ 5 = 1 := by rw [← mul_pow, igC, one_pow]
  obtain ⟨g2, u2, r2, j2⟩ := pair_G hK k.N2_ne hx.r02 hx.j02
  obtain ⟨g3, u3, r3, j3⟩ := pair_G hK k.N3_ne hx.r03 hx.j03
  obtain ⟨G2, hG2⟩ : ∃ t, t = x.r02 * KD.k5r k.a2 k.b2 - x.j02 * KD.k5i k.a2 k.b2 := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ t, t = x.r02 * KD.k5i k.a2 k.b2 + x.j02 * KD.k5r k.a2 k.b2 := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ t, t = x.r03 * KD.k5r k.a3 k.b3 - x.j03 * KD.k5i k.a3 k.b3 := ⟨_, rfl⟩
  obtain ⟨U3, hU3⟩ : ∃ t, t = x.r03 * KD.k5i k.a3 k.b3 + x.j03 * KD.k5r k.a3 k.b3 := ⟨_, rfl⟩
  rw [← hG2] at g2
  rw [← hU2] at u2
  rw [← hG2, ← hU2] at r2 j2
  rw [← hG3] at g3
  rw [← hU3] at u3
  rw [← hG3, ← hU3] at r3 j3
  have g2C : 2 * (k.K : ℂ) * G2 = 3 * -(k.W2 * ((d0 : ℂ) - d2) + q + k.x2 * ((d0' : ℂ) - d2') + q') := by exact_mod_cast g2
  have u2C : 2 * (k.K : ℂ) * U2 = 3 * ((d0 : ℂ) - d2 - k.W2 * q + ((d0' : ℂ) - d2') - k.x2 * q') := by exact_mod_cast u2
  have g3C : 2 * (k.K : ℂ) * G3 = 3 * -(k.W3 * ((d0 : ℂ) - d3) + q + k.x3 * ((d0' : ℂ) - d3') + q') := by exact_mod_cast g3
  have u3C : 2 * (k.K : ℂ) * U3 = 3 * ((d0 : ℂ) - d3 - k.W3 * q + ((d0' : ℂ) - d3') - k.x3 * q') := by exact_mod_cast u3
  have r2C : (x.r02 : ℂ) = KD.p5r k.a2 k.b2 * G2 - KD.p5i k.a2 k.b2 * U2 := by exact_mod_cast r2
  have j2C : (x.j02 : ℂ) = KD.p5r k.a2 k.b2 * U2 + KD.p5i k.a2 k.b2 * G2 := by exact_mod_cast j2
  have r3C : (x.r03 : ℂ) = KD.p5r k.a3 k.b3 * G3 - KD.p5i k.a3 k.b3 * U3 := by exact_mod_cast r3
  have j3C : (x.j03 : ℂ) = KD.p5r k.a3 k.b3 * U3 + KD.p5i k.a3 k.b3 * G3 := by exact_mod_cast j3
  have e1C : 2 * (k.K : ℂ) * ((x.e01 * k.pi⁻¹ ^ 5 : ℝ) : ℂ) = 3 * (2 * q * Complex.I * (2 * Complex.I) + 2 * q' * Complex.I * (2 * Complex.I)) := by
    have h1 : 2 * k.K * (x.e01 * k.pi⁻¹ ^ 5) = -12 * (q + q') := by linear_combination (2 * k.pi⁻¹ ^ 5) * hx.e01 - 12 * (q + q') * ip5
    have h2 : 2 * (k.K : ℂ) * ((x.e01 * k.pi⁻¹ ^ 5 : ℝ) : ℂ) = -12 * ((q : ℂ) + q') := by exact_mod_cast h1
    rw [h2]; linear_combination -(12 * ((q : ℂ) + q')) * hI2
  have e4C : 2 * (k.K : ℂ) * ((x.e23 * k.g⁻¹ ^ 5 : ℝ) : ℂ) = 3 * (((d2 : ℂ) - d3) * (k.W2 - k.W3) + ((d2' : ℂ) - d3') * (k.x2 - k.x3)) := by
    have h1 : 2 * k.K * (x.e23 * k.g⁻¹ ^ 5) = 3 * ((d2 - d3) * (k.W2 - k.W3) + (d2' - d3') * (k.x2 - k.x3)) := by
      linear_combination (k.g⁻¹ ^ 5) * hx.e23 + 3 * ((d2 - d3) * (k.W2 - k.W3) + (d2' - d3') * (k.x2 - k.x3)) * ig5
    exact_mod_cast h1
  have p01 := d3u_pair hK hs hcc hP.h01 hZ.h01 hW.h01 (dz := dz 0 - dz 1) (dw := dw 0 - dw 1) (δ := 2 * q * Complex.I) (ε := 2 * q' * Complex.I) (e := (x.e01 : ℂ))
    (by rw [hdz.h0, hdz.h1]; ring) (by rw [hdw.h0, hdw.h1]; ring) e1C (by push_cast; linear_combination -(x.e01 : ℂ) * ip5C)
  have p23 := d3u_pair hK hs hcc hP.h23 hZ.h23 hW.h23 (dz := dz 2 - dz 3) (dw := dw 2 - dw 3) (δ := (d2 : ℂ) - d3) (ε := (d2' : ℂ) - d3') (e := (x.e23 : ℂ))
    (by rw [hdz.h2, hdz.h3]; ring) (by rw [hdw.h2, hdw.h3]; ring) e4C (by push_cast; linear_combination -(x.e23 : ℂ) * ig5C)
  have p02 := d3u_pair hK hs hcc hP.h02 hZ.h02 hW.h02 (dz := dz 0 - dz 2) (dw := dw 0 - dw 2) (δ := ((d0 - d2 : ℝ) : ℂ) + q * Complex.I) (ε := ((d0' - d2' : ℝ) : ℂ) + q' * Complex.I)
    (e := (x.r02 : ℂ) + x.j02 * Complex.I) (G := (G2 : ℂ) + U2 * Complex.I) (by rw [hdz.h0, hdz.h2]; push_cast; ring) (by rw [hdw.h0, hdw.h2]; push_cast; ring)
    (by push_cast; linear_combination g2C + Complex.I * u2C - 3 * ((q : ℂ) + q') * hI2)
    (by rw [p5_complex]; linear_combination r2C + Complex.I * j2C - ((KD.p5i k.a2 k.b2 : ℂ) * U2) * hI2)
  have p12 := d3u_pair hK hs hcc hP.h12 hZ.h12 hW.h12 (dz := dz 1 - dz 2) (dw := dw 1 - dw 2) (δ := ((d0 - d2 : ℝ) : ℂ) - q * Complex.I) (ε := ((d0' - d2' : ℝ) : ℂ) - q' * Complex.I)
    (e := (x.r02 : ℂ) - x.j02 * Complex.I) (G := (G2 : ℂ) - U2 * Complex.I) (by rw [hdz.h1, hdz.h2]; push_cast; ring) (by rw [hdw.h1, hdw.h2]; push_cast; ring)
    (by push_cast; linear_combination g2C - Complex.I * u2C - 3 * ((q : ℂ) + q') * hI2)
    (by rw [p5_complex']; linear_combination r2C - Complex.I * j2C - ((KD.p5i k.a2 k.b2 : ℂ) * U2) * hI2)
  have p03 := d3u_pair hK hs hcc hP.h03 hZ.h03 hW.h03 (dz := dz 0 - dz 3) (dw := dw 0 - dw 3) (δ := ((d0 - d3 : ℝ) : ℂ) + q * Complex.I) (ε := ((d0' - d3' : ℝ) : ℂ) + q' * Complex.I)
    (e := (x.r03 : ℂ) + x.j03 * Complex.I) (G := (G3 : ℂ) + U3 * Complex.I) (by rw [hdz.h0, hdz.h3]; push_cast; ring) (by rw [hdw.h0, hdw.h3]; push_cast; ring)
    (by push_cast; linear_combination g3C + Complex.I * u3C - 3 * ((q : ℂ) + q') * hI2)
    (by rw [p5_complex]; linear_combination r3C + Complex.I * j3C - ((KD.p5i k.a3 k.b3 : ℂ) * U3) * hI2)
  have p13 := d3u_pair hK hs hcc hP.h13 hZ.h13 hW.h13 (dz := dz 1 - dz 3) (dw := dw 1 - dw 3) (δ := ((d0 - d3 : ℝ) : ℂ) - q * Complex.I) (ε := ((d0' - d3' : ℝ) : ℂ) - q' * Complex.I)
    (e := (x.r03 : ℂ) - x.j03 * Complex.I) (G := (G3 : ℂ) - U3 * Complex.I) (by rw [hdz.h1, hdz.h3]; push_cast; ring) (by rw [hdw.h1, hdw.h3]; push_cast; ring)
    (by push_cast; linear_combination g3C - Complex.I * u3C - 3 * ((q : ℂ) + q') * hI2)
    (by rw [p5_complex']; linear_combination r3C - Complex.I * j3C - ((KD.p5i k.a3 k.b3 : ℂ) * U3) * hI2)
  have s2 := two_pairs G2 U2 x.r02 x.j02 k.a2 k.b2 (d0 - d2) q (d0' - d2') q' k.K
  have s3 := two_pairs G3 U3 x.r03 x.j03 k.a3 k.b3 (d0 - d3) q (d0' - d3') q' k.K
  rw [← p02, ← p12] at s2
  rw [← p03, ← p13] at s3
  have i8 : ((x.e01 * k.pi⁻¹ ^ 5 : ℝ) : ℂ) ^ 2 * (x.e01 : ℂ) * (k.pi : ℂ) ^ 2 = ((x.e01 * x.e01 * (x.e01 * k.pi⁻¹ ^ 8) : ℝ) : ℂ) := by
    push_cast; linear_combination ((x.e01 : ℂ) ^ 3 * (k.pi : ℂ)⁻¹ ^ 8 * ((k.pi : ℂ) * (k.pi : ℂ)⁻¹ + 1)) * ipC
  have g8 : ((x.e23 * k.g⁻¹ ^ 5 : ℝ) : ℂ) ^ 2 * (x.e23 : ℂ) * (k.g : ℂ) ^ 2 = ((x.e23 * x.e23 * (x.e23 * k.g⁻¹ ^ 8) : ℝ) : ℂ) := by
    push_cast; linear_combination ((x.e23 : ℂ) ^ 3 * (k.g : ℂ)⁻¹ ^ 8 * ((k.g : ℂ) * (k.g : ℂ)⁻¹ + 1)) * igC
  rw [i8] at p01
  rw [g8] at p23
  have hA : A3 k x.e01 x.r02 x.j02 x.r03 x.j03 x.e23 = x.e01 * x.e01 * (x.e01 * k.pi⁻¹ ^ 8) +
      2 * (k.m * ((G2 * G2 - U2 * U2) * (x.r02 * (k.a2 ^ 2 - k.b2 ^ 2) - x.j02 * (2 * k.a2 * k.b2)) - (G2 * U2 + U2 * G2) * (x.r02 * (2 * k.a2 * k.b2) + x.j02 * (k.a2 ^ 2 - k.b2 ^ 2)))) +
      2 * (k.n * ((G3 * G3 - U3 * U3) * (x.r03 * (k.a3 ^ 2 - k.b3 ^ 2) - x.j03 * (2 * k.a3 * k.b3)) - (G3 * U3 + U3 * G3) * (x.r03 * (2 * k.a3 * k.b3) + x.j03 * (k.a3 ^ 2 - k.b3 ^ 2)))) +
      k.m * k.n * (x.e23 * x.e23 * (x.e23 * k.g⁻¹ ^ 8)) := by unfold A3 hre; rw [hG2, hU2, hG3, hU3]
  rw [hA]
  obtain ⟨E1, hE1⟩ : ∃ t, t = x.e01 * x.e01 * (x.e01 * k.pi⁻¹ ^ 8) := ⟨_, rfl⟩
  obtain ⟨E4, hE4⟩ : ∃ t, t = x.e23 * x.e23 * (x.e23 * k.g⁻¹ ^ 8) := ⟨_, rfl⟩
  rw [← hE1] at p01 ⊢
  rw [← hE4] at p23 ⊢
  unfold k4CoreT3K B3
  have m0' : (![m0, m0, m0 * k.m, m0 * k.n] : Fin 4 → ℝ) 0 = m0 := rfl
  have m1' : (![m0, m0, m0 * k.m, m0 * k.n] : Fin 4 → ℝ) 1 = m0 := rfl
  have m2' : (![m0, m0, m0 * k.m, m0 * k.n] : Fin 4 → ℝ) 2 = m0 * k.m := rfl
  have m3' : (![m0, m0, m0 * k.m, m0 * k.n] : Fin 4 → ℝ) 3 = m0 * k.n := rfl
  rw [m0', m1', m2', m3']
  push_cast at s2 s3 p01 p23 ⊢
  linear_combination -(1 / 2) * (m0 : ℂ) ^ 2 * (p01 + (k.m : ℂ) * s2 + (k.n : ℂ) * s3 + (k.m : ℂ) * k.n * p23) - 6 * (m0 : ℂ) ^ 2 * (x.e01 * (q * q')) * hI2

end KSB

#print axioms KSB.d3u_pair
#print axioms KSB.t3_frame

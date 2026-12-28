import B1c
import L1

set_option autoImplicit false

/-!
# L2.lean: the full proof's linear rows in the frame

`rowZ_real`: for conjugate symmetric `dz`, `dw` the rows `K4LinRowZ` of a framed core are the real rows of L1.lean. The rows W are the rows Z with `Z, W` and `dz, dw` exchanged (`linW_eq`).
-/

namespace KSB

open KS KSM

/-! ### one pair -/

/-- one pair term of the linear rows -/
noncomputable def pT (P Z W dz dw : ℂ) : ℂ := P ^ 3 * dz - (3 / 2 : ℂ) * P ^ 5 * (dz * W + Z * dw) * Z

theorem linW_eq (m : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz dw : Fin 4 → ℂ) (i : Fin 4) :
    K4LinRowW m Z W P dz dw i = K4LinRowZ m W Z P dw dz i := by
  unfold K4LinRowW K4LinRowZ
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · rfl
  · ring

theorem rowZ_pT {m0 m2 m3 : ℝ} {Z W dz dw : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hs : ∀ i j, P i j = P j i) :
    K4LinRowZ ![m0, m0, m2, m3] Z W P dz dw 0 = (m0 : ℂ) * dz 0 - ((m0 : ℂ) * m0 * pT (P 0 1) (Z 0 - Z 1) (W 0 - W 1) (dz 0 - dz 1) (dw 0 - dw 1) +
      (m0 : ℂ) * m2 * pT (P 0 2) (Z 0 - Z 2) (W 0 - W 2) (dz 0 - dz 2) (dw 0 - dw 2) + (m0 : ℂ) * m3 * pT (P 0 3) (Z 0 - Z 3) (W 0 - W 3) (dz 0 - dz 3) (dw 0 - dw 3)) ∧
    K4LinRowZ ![m0, m0, m2, m3] Z W P dz dw 1 = (m0 : ℂ) * dz 1 - (-((m0 : ℂ) * m0 * pT (P 0 1) (Z 0 - Z 1) (W 0 - W 1) (dz 0 - dz 1) (dw 0 - dw 1)) +
      (m0 : ℂ) * m2 * pT (P 1 2) (Z 1 - Z 2) (W 1 - W 2) (dz 1 - dz 2) (dw 1 - dw 2) + (m0 : ℂ) * m3 * pT (P 1 3) (Z 1 - Z 3) (W 1 - W 3) (dz 1 - dz 3) (dw 1 - dw 3)) ∧
    K4LinRowZ ![m0, m0, m2, m3] Z W P dz dw 2 = (m2 : ℂ) * dz 2 - (-((m2 : ℂ) * m0 * pT (P 0 2) (Z 0 - Z 2) (W 0 - W 2) (dz 0 - dz 2) (dw 0 - dw 2)) -
      (m2 : ℂ) * m0 * pT (P 1 2) (Z 1 - Z 2) (W 1 - W 2) (dz 1 - dz 2) (dw 1 - dw 2) + (m2 : ℂ) * m3 * pT (P 2 3) (Z 2 - Z 3) (W 2 - W 3) (dz 2 - dz 3) (dw 2 - dw 3)) ∧
    K4LinRowZ ![m0, m0, m2, m3] Z W P dz dw 3 = (m3 : ℂ) * dz 3 - (-((m3 : ℂ) * m0 * pT (P 0 3) (Z 0 - Z 3) (W 0 - W 3) (dz 0 - dz 3) (dw 0 - dw 3)) -
      (m3 : ℂ) * m0 * pT (P 1 3) (Z 1 - Z 3) (W 1 - W 3) (dz 1 - dz 3) (dw 1 - dw 3) - (m3 : ℂ) * m2 * pT (P 2 3) (Z 2 - Z 3) (W 2 - W 3) (dz 2 - dz 3) (dw 2 - dw 3)) := by
  have e0 : (![m0, m0, m2, m3] : Fin 4 → ℝ) 0 = m0 := rfl
  have e1 : (![m0, m0, m2, m3] : Fin 4 → ℝ) 1 = m0 := rfl
  have e2 : (![m0, m0, m2, m3] : Fin 4 → ℝ) 2 = m2 := rfl
  have e3 : (![m0, m0, m2, m3] : Fin 4 → ℝ) 3 = m3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold K4LinRowZ pT <;>
    simp only [Fin.sum_univ_four, e0, e1, e2, e3, ite_true, ite_false,
      show ¬ ((1 : Fin 4) = 0) by decide, show ¬ ((2 : Fin 4) = 0) by decide, show ¬ ((3 : Fin 4) = 0) by decide,
      show ¬ ((0 : Fin 4) = 1) by decide, show ¬ ((2 : Fin 4) = 1) by decide, show ¬ ((3 : Fin 4) = 1) by decide,
      show ¬ ((0 : Fin 4) = 2) by decide, show ¬ ((1 : Fin 4) = 2) by decide, show ¬ ((3 : Fin 4) = 2) by decide,
      show ¬ ((0 : Fin 4) = 3) by decide, show ¬ ((1 : Fin 4) = 3) by decide, show ¬ ((2 : Fin 4) = 3) by decide]
  · ring
  · rw [hs 1 0]; ring
  · rw [hs 2 0, hs 2 1]; ring
  · rw [hs 3 0, hs 3 1, hs 3 2]; ring

/-- the pair term in the frame: `Ph^3 delta + e zeta`, `2 K e = 3 Ph^5 (omega delta + zeta epsilon)` -/
theorem pT_frame {c c' q K M : ℝ} (hK : K ≠ 0) (hcc : c * c' * (K * M ^ 2) = -q ^ 2) {P Ph Z W dz dw ζ ω δ ε e : ℂ}
    (hP : (q : ℂ) * P = Ph) (hZ : Z = (c : ℂ) * M * ζ) (hW : W = (c' : ℂ) * M * ω) (hdz : dz = (c : ℂ) * M * δ) (hdw : dw = (c' : ℂ) * M * ε)
    (he : 2 * (K : ℂ) * e = 3 * Ph ^ 5 * (ω * δ + ζ * ε)) :
    (q : ℂ) ^ 3 * pT P Z W dz dw = (c : ℂ) * M * (Ph ^ 3 * δ + e * ζ) := by
  have hKc : (2 * (K : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hK)
  have hccC : (c : ℂ) * c' * ((K : ℂ) * (M : ℂ) ^ 2) = -(q : ℂ) ^ 2 := by exact_mod_cast hcc
  subst hP hZ hW hdz hdw
  apply mul_left_cancel₀ hKc
  unfold pT
  linear_combination (-3 * P ^ 5 * (δ * ω + ζ * ε) * c * M * ζ * (q : ℂ) ^ 3) * hccC - ((c : ℂ) * M * ζ) * he

/-! ### the data of one of the two vectors `Z`, `W` in the frame -/

/-- differences of the positions: `Z i - Z j = c M (zeta i - zeta j)`, `zeta = (i, -i, x2, x3)` -/
structure Half (c M x2 x3 : ℝ) (Z : Fin 4 → ℂ) : Prop where
  h01 : Z 0 - Z 1 = (c : ℂ) * M * (2 * Complex.I)
  h02 : Z 0 - Z 2 = (c : ℂ) * M * (Complex.I - x2)
  h03 : Z 0 - Z 3 = (c : ℂ) * M * (Complex.I - x3)
  h12 : Z 1 - Z 2 = (c : ℂ) * M * (-Complex.I - x2)
  h13 : Z 1 - Z 3 = (c : ℂ) * M * (-Complex.I - x3)
  h23 : Z 2 - Z 3 = (c : ℂ) * M * (x2 - x3)

/-- a conjugate symmetric displacement in the scale of the frame -/
structure HalfD (c M d0 q d2 d3 : ℝ) (dz : Fin 4 → ℂ) : Prop where
  h0 : dz 0 = (c : ℂ) * M * (d0 + q * Complex.I)
  h1 : dz 1 = (c : ℂ) * M * (d0 - q * Complex.I)
  h2 : dz 2 = (c : ℂ) * M * d2
  h3 : dz 3 = (c : ℂ) * M * d3

/-- the pair numbers -/
structure Pairs (s pi g a2 b2 a3 b3 : ℝ) (P : Fin 4 → Fin 4 → ℂ) : Prop where
  h01 : (s : ℂ) * P 0 1 = (pi : ℂ)
  h23 : (s : ℂ) * P 2 3 = (g : ℂ)
  h02 : (s : ℂ) * P 0 2 = (a2 : ℂ) + (b2 : ℂ) * Complex.I
  h12 : (s : ℂ) * P 1 2 = (a2 : ℂ) - (b2 : ℂ) * Complex.I
  h03 : (s : ℂ) * P 0 3 = (a3 : ℂ) + (b3 : ℂ) * Complex.I
  h13 : (s : ℂ) * P 1 3 = (a3 : ℂ) - (b3 : ℂ) * Complex.I
  hsym : ∀ i j, P i j = P j i

/-- the five numbers `e_ij` of a displacement, the same for `(Z, W)` and `(W, Z)` -/
structure EV (K pi g a2 b2 a3 b3 x2 x3 W2 W3 e01 r02 j02 r03 j03 e23 a b q a' b' q' : ℝ) : Prop where
  e01 : K * e01 = -6 * pi ^ 5 * (q + q')
  r02 : 2 * K * r02 = 3 * (KD.p5r a2 b2 * -(W2 * a + q + x2 * a' + q') - KD.p5i a2 b2 * (a - W2 * q + a' - x2 * q'))
  j02 : 2 * K * j02 = 3 * (KD.p5r a2 b2 * (a - W2 * q + a' - x2 * q') + KD.p5i a2 b2 * -(W2 * a + q + x2 * a' + q'))
  r03 : 2 * K * r03 = 3 * (KD.p5r a3 b3 * -(W3 * b + q + x3 * b' + q') - KD.p5i a3 b3 * (b - W3 * q + b' - x3 * q'))
  j03 : 2 * K * j03 = 3 * (KD.p5r a3 b3 * (b - W3 * q + b' - x3 * q') + KD.p5i a3 b3 * -(W3 * b + q + x3 * b' + q'))
  e23 : 2 * K * e23 = 3 * g ^ 5 * ((W2 - W3) * (b - a) + (x2 - x3) * (b' - a'))

theorem EV.symm {K pi g a2 b2 a3 b3 x2 x3 W2 W3 e01 r02 j02 r03 j03 e23 a b q a' b' q' : ℝ}
    (h : EV K pi g a2 b2 a3 b3 x2 x3 W2 W3 e01 r02 j02 r03 j03 e23 a b q a' b' q') :
    EV K pi g a2 b2 a3 b3 W2 W3 x2 x3 e01 r02 j02 r03 j03 e23 a' b' q' a b q where
  e01 := by linear_combination h.e01
  r02 := by linear_combination h.r02
  j02 := by linear_combination h.j02
  r03 := by linear_combination h.r03
  j03 := by linear_combination h.j03
  e23 := by linear_combination h.e23

theorem p5_complex (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I) ^ 5 = (KD.p5r a b : ℂ) + (KD.p5i a b : ℂ) * Complex.I := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, hI2]; ring
  have hI5 : Complex.I ^ 5 = Complex.I := by rw [show Complex.I ^ 5 = Complex.I ^ 4 * Complex.I by ring, hI4]; ring
  unfold KD.p5r KD.p5i
  push_cast
  linear_combination (10 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2) * hI2 + (10 * (a : ℂ) ^ 2 * (b : ℂ) ^ 3) * hI3 + (5 * (a : ℂ) * (b : ℂ) ^ 4) * hI4 + ((b : ℂ) ^ 5) * hI5

theorem p5_complex' (a b : ℝ) : ((a : ℂ) - (b : ℂ) * Complex.I) ^ 5 = (KD.p5r a b : ℂ) - (KD.p5i a b : ℂ) * Complex.I := by
  have h := p5_complex a (-b)
  have h1 : KD.p5r a (-b) = KD.p5r a b := by unfold KD.p5r; ring
  have h2 : KD.p5i a (-b) = -KD.p5i a b := by unfold KD.p5i; ring
  rw [h1, h2] at h
  push_cast at h
  linear_combination h

theorem p3_complex {a b u t : ℝ} (hr : a ^ 3 - 3 * a * b ^ 2 = 1 + u) (hi : 3 * a ^ 2 * b - b ^ 3 = t) :
    ((a : ℂ) + (b : ℂ) * Complex.I) ^ 3 = (1 + u : ℂ) + (t : ℂ) * Complex.I ∧ ((a : ℂ) - (b : ℂ) * Complex.I) ^ 3 = (1 + u : ℂ) - (t : ℂ) * Complex.I := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hrC : (a : ℂ) ^ 3 - 3 * a * (b : ℂ) ^ 2 = 1 + u := by exact_mod_cast hr
  have hiC : 3 * (a : ℂ) ^ 2 * b - (b : ℂ) ^ 3 = t := by exact_mod_cast hi
  constructor
  · linear_combination hrC + Complex.I * hiC + (3 * (a : ℂ) * (b : ℂ) ^ 2) * hI2 + ((b : ℂ) ^ 3) * hI3
  · linear_combination hrC - Complex.I * hiC + (3 * (a : ℂ) * (b : ℂ) ^ 2) * hI2 - ((b : ℂ) ^ 3) * hI3

/-- the two pair terms of a body on the axis with the bodies 0 and 1 -/
theorem pT_02 {c c' s K M a2 b2 u t x2 W2 r02 j02 a q a' q' : ℝ} (hK : K ≠ 0) (hcc : c * c' * (K * M ^ 2) = -s ^ 2)
    (hr : a2 ^ 3 - 3 * a2 * b2 ^ 2 = 1 + u) (hi : 3 * a2 ^ 2 * b2 - b2 ^ 3 = t)
    (er : 2 * K * r02 = 3 * (KD.p5r a2 b2 * -(W2 * a + q + x2 * a' + q') - KD.p5i a2 b2 * (a - W2 * q + a' - x2 * q')))
    (ej : 2 * K * j02 = 3 * (KD.p5r a2 b2 * (a - W2 * q + a' - x2 * q') + KD.p5i a2 b2 * -(W2 * a + q + x2 * a' + q')))
    {P P' Z W Z' W' dz dw dz' dw' : ℂ} (hP : (s : ℂ) * P = (a2 : ℂ) + (b2 : ℂ) * Complex.I) (hP' : (s : ℂ) * P' = (a2 : ℂ) - (b2 : ℂ) * Complex.I)
    (hZ : Z = (c : ℂ) * M * (Complex.I - x2)) (hW : W = (c' : ℂ) * M * (Complex.I - W2))
    (hZ' : Z' = (c : ℂ) * M * (-Complex.I - x2)) (hW' : W' = (c' : ℂ) * M * (-Complex.I - W2))
    (hdz : dz = (c : ℂ) * M * (a + q * Complex.I)) (hdw : dw = (c' : ℂ) * M * (a' + q' * Complex.I))
    (hdz' : dz' = (c : ℂ) * M * (a - q * Complex.I)) (hdw' : dw' = (c' : ℂ) * M * (a' - q' * Complex.I)) :
    (s : ℂ) ^ 3 * pT P Z W dz dw = (c : ℂ) * M * (((((1 + u) * a - t * q - (r02 * x2 + j02) : ℝ)) : ℂ) + (((1 + u) * q + t * a + (r02 - j02 * x2) : ℝ) : ℂ) * Complex.I) ∧
    (s : ℂ) ^ 3 * pT P' Z' W' dz' dw' = (c : ℂ) * M * (((((1 + u) * a - t * q - (r02 * x2 + j02) : ℝ)) : ℂ) - (((1 + u) * q + t * a + (r02 - j02 * x2) : ℝ) : ℂ) * Complex.I) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  obtain ⟨c3, c3'⟩ := p3_complex hr hi
  have erC : 2 * (K : ℂ) * r02 = 3 * ((KD.p5r a2 b2 : ℂ) * -(W2 * a + q + x2 * a' + q') - (KD.p5i a2 b2 : ℂ) * (a - W2 * q + a' - x2 * q')) := by exact_mod_cast er
  have ejC : 2 * (K : ℂ) * j02 = 3 * ((KD.p5r a2 b2 : ℂ) * (a - W2 * q + a' - x2 * q') + (KD.p5i a2 b2 : ℂ) * -(W2 * a + q + x2 * a' + q')) := by exact_mod_cast ej
  constructor
  · rw [pT_frame hK hcc hP hZ hW hdz hdw (e := (r02 : ℂ) + j02 * Complex.I) ?_, c3]
    · push_cast
      linear_combination ((c : ℂ) * M * (t * q + j02)) * hI2
    · rw [p5_complex]
      linear_combination erC + Complex.I * ejC - (3 * ((KD.p5r a2 b2 : ℂ) + KD.p5i a2 b2 * Complex.I) * (q + q') + 3 * (KD.p5i a2 b2 : ℂ) * (a - W2 * q + a' - x2 * q')) * hI2
  · rw [pT_frame hK hcc hP' hZ' hW' hdz' hdw' (e := (r02 : ℂ) - j02 * Complex.I) ?_, c3']
    · push_cast
      linear_combination ((c : ℂ) * M * (t * q + j02)) * hI2
    · rw [p5_complex']
      linear_combination erC - Complex.I * ejC - (3 * ((KD.p5r a2 b2 : ℂ) - KD.p5i a2 b2 * Complex.I) * (q + q') + 3 * (KD.p5i a2 b2 : ℂ) * (a - W2 * q + a' - x2 * q')) * hI2

/-- **the rows Z in real numbers** (`x2, x3` for `Z`, `W2, W3` for `W`; also used with the roles exchanged) -/
theorem rowZ_real {m0 m n c c' s K pi g a2 b2 a3 b3 u v t w x2 x3 W2 W3 e01 r02 j02 r03 j03 e23 d0 q d2 d3 d0' q' d2' d3' : ℝ}
    {Z W dz dw : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hm0 : m0 ≠ 0) (hM : 2 + m + n ≠ 0) (hs : s ≠ 0) (hK : K ≠ 0) (hs3 : s ^ 3 = m0 * (2 + m + n))
    (hcc : c * c' * (K * (2 + m + n) ^ 2) = -s ^ 2)
    (h2r : a2 ^ 3 - 3 * a2 * b2 ^ 2 = 1 + u) (h2i : 3 * a2 ^ 2 * b2 - b2 ^ 3 = t) (h3r : a3 ^ 3 - 3 * a3 * b3 ^ 2 = 1 + v) (h3i : 3 * a3 ^ 2 * b3 - b3 ^ 3 = w)
    (hP : Pairs s pi g a2 b2 a3 b3 P) (hZ : Half c (2 + m + n) x2 x3 Z) (hW : Half c' (2 + m + n) W2 W3 W)
    (hdz : HalfD c (2 + m + n) d0 q d2 d3 dz) (hdw : HalfD c' (2 + m + n) d0' q' d2' d3' dw)
    (hE : EV K pi g a2 b2 a3 b3 x2 x3 W2 W3 e01 r02 j02 r03 j03 e23 (d0 - d2) (d0 - d3) q (d0' - d2') (d0' - d3') q') :
    K4LinRowZ ![m0, m0, m0 * m, m0 * n] Z W P dz dw 0 = ((m0 * c : ℝ) : ℂ) *
        ((((2 + m + n) * d0 - m * ((1 + u) * (d0 - d2) - t * q - (r02 * x2 + j02)) - n * ((1 + v) * (d0 - d3) - w * q - (r03 * x3 + j03)) : ℝ) : ℂ) +
          (((2 + m + n) * q - 2 * (pi ^ 3 * q + e01) - m * ((1 + u) * q + t * (d0 - d2) + (r02 - j02 * x2)) - n * ((1 + v) * q + w * (d0 - d3) + (r03 - j03 * x3)) : ℝ) : ℂ) * Complex.I) ∧
    K4LinRowZ ![m0, m0, m0 * m, m0 * n] Z W P dz dw 1 = ((m0 * c : ℝ) : ℂ) *
        ((((2 + m + n) * d0 - m * ((1 + u) * (d0 - d2) - t * q - (r02 * x2 + j02)) - n * ((1 + v) * (d0 - d3) - w * q - (r03 * x3 + j03)) : ℝ) : ℂ) -
          (((2 + m + n) * q - 2 * (pi ^ 3 * q + e01) - m * ((1 + u) * q + t * (d0 - d2) + (r02 - j02 * x2)) - n * ((1 + v) * q + w * (d0 - d3) + (r03 - j03 * x3)) : ℝ) : ℂ) * Complex.I) ∧
    K4LinRowZ ![m0, m0, m0 * m, m0 * n] Z W P dz dw 2 = ((m0 * m * c : ℝ) : ℂ) *
        (((2 + m + n) * d2 + 2 * ((1 + u) * (d0 - d2) - t * q - (r02 * x2 + j02)) - n * (g ^ 3 * (d2 - d3) + e23 * (x2 - x3)) : ℝ) : ℂ) ∧
    K4LinRowZ ![m0, m0, m0 * m, m0 * n] Z W P dz dw 3 = ((m0 * n * c : ℝ) : ℂ) *
        (((2 + m + n) * d3 + 2 * ((1 + v) * (d0 - d3) - w * q - (r03 * x3 + j03)) + m * (g ^ 3 * (d2 - d3) + e23 * (x2 - x3)) : ℝ) : ℂ) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hs3C : (s : ℂ) ^ 3 = (m0 : ℂ) * (2 + m + n) := by exact_mod_cast hs3
  have hs3n : (s : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hs)
  have hMC : (2 + m + n : ℂ) ≠ 0 := by exact_mod_cast hM
  have mc : (((2 + m + n : ℝ)) : ℂ) = 2 + m + n := by push_cast; ring
  -- the pair terms
  obtain ⟨T02, T12⟩ := pT_02 (a := d0 - d2) (q := q) (a' := d0' - d2') (q' := q') hK hcc h2r h2i hE.r02 hE.j02 hP.h02 hP.h12 hZ.h02 hW.h02 hZ.h12 hW.h12
    (dz := dz 0 - dz 2) (dw := dw 0 - dw 2) (dz' := dz 1 - dz 2) (dw' := dw 1 - dw 2)
    (by rw [hdz.h0, hdz.h2]; push_cast; ring) (by rw [hdw.h0, hdw.h2]; push_cast; ring) (by rw [hdz.h1, hdz.h2]; push_cast; ring) (by rw [hdw.h1, hdw.h2]; push_cast; ring)
  obtain ⟨T03, T13⟩ := pT_02 (a := d0 - d3) (q := q) (a' := d0' - d3') (q' := q') hK hcc h3r h3i hE.r03 hE.j03 hP.h03 hP.h13 hZ.h03 hW.h03 hZ.h13 hW.h13
    (dz := dz 0 - dz 3) (dw := dw 0 - dw 3) (dz' := dz 1 - dz 3) (dw' := dw 1 - dw 3)
    (by rw [hdz.h0, hdz.h3]; push_cast; ring) (by rw [hdw.h0, hdw.h3]; push_cast; ring) (by rw [hdz.h1, hdz.h3]; push_cast; ring) (by rw [hdw.h1, hdw.h3]; push_cast; ring)
  have e01C : (K : ℂ) * e01 = -6 * (pi : ℂ) ^ 5 * (q + q') := by exact_mod_cast hE.e01
  have e23C : 2 * (K : ℂ) * e23 = 3 * (g : ℂ) ^ 5 * ((W2 - W3) * ((d0 - d3) - (d0 - d2)) + (x2 - x3) * ((d0' - d3') - (d0' - d2'))) := by exact_mod_cast hE.e23
  have T01 := pT_frame hK hcc hP.h01 hZ.h01 hW.h01 (dz := dz 0 - dz 1) (dw := dw 0 - dw 1) (δ := 2 * q * Complex.I) (ε := 2 * q' * Complex.I) (e := (e01 : ℂ))
    (by rw [hdz.h0, hdz.h1]; ring) (by rw [hdw.h0, hdw.h1]; ring) (by linear_combination 2 * e01C - 12 * (pi : ℂ) ^ 5 * (q + q') * hI2)
  have T23 := pT_frame hK hcc hP.h23 hZ.h23 hW.h23 (dz := dz 2 - dz 3) (dw := dw 2 - dw 3) (δ := (d2 : ℂ) - d3) (ε := (d2' : ℂ) - d3') (e := (e23 : ℂ))
    (by rw [hdz.h2, hdz.h3]; ring) (by rw [hdw.h2, hdw.h3]; ring) (by linear_combination e23C)
  obtain ⟨R0, R1, R2, R3⟩ := rowZ_pT (m0 := m0) (m2 := m0 * m) (m3 := m0 * n) (Z := Z) (W := W) (dz := dz) (dw := dw) hP.hsym
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [R0]
    apply mul_left_cancel₀ hs3n
    have hd := hdz.h0
    push_cast at T01 T02 T03 T12 T13 T23 hd ⊢
    linear_combination (s : ℂ) ^ 3 * (m0 : ℂ) * hd - (m0 : ℂ) * m0 * T01 - (m0 : ℂ) * (m0 * m) * T02 - (m0 : ℂ) * (m0 * n) * T03 +
      (m0 : ℂ) * c * ((pi : ℂ) ^ 3 * (2 * q * Complex.I) + e01 * (2 * Complex.I) +
        m * ((1 + u) * (d0 - d2) - t * q - (r02 * x2 + j02) + ((1 + u) * q + t * (d0 - d2) + (r02 - j02 * x2)) * Complex.I) +
        n * ((1 + v) * (d0 - d3) - w * q - (r03 * x3 + j03) + ((1 + v) * q + w * (d0 - d3) + (r03 - j03 * x3)) * Complex.I)) * hs3C
  · rw [R1]
    apply mul_left_cancel₀ hs3n
    have hd := hdz.h1
    push_cast at T01 T02 T03 T12 T13 T23 hd ⊢
    linear_combination (s : ℂ) ^ 3 * (m0 : ℂ) * hd + (m0 : ℂ) * m0 * T01 - (m0 : ℂ) * (m0 * m) * T12 - (m0 : ℂ) * (m0 * n) * T13 +
      (m0 : ℂ) * c * (-((pi : ℂ) ^ 3 * (2 * q * Complex.I) + e01 * (2 * Complex.I)) +
        m * ((1 + u) * (d0 - d2) - t * q - (r02 * x2 + j02) - ((1 + u) * q + t * (d0 - d2) + (r02 - j02 * x2)) * Complex.I) +
        n * ((1 + v) * (d0 - d3) - w * q - (r03 * x3 + j03) - ((1 + v) * q + w * (d0 - d3) + (r03 - j03 * x3)) * Complex.I)) * hs3C
  · rw [R2]
    apply mul_left_cancel₀ hs3n
    have hd := hdz.h2
    push_cast at T01 T02 T03 T12 T13 T23 hd ⊢
    linear_combination (s : ℂ) ^ 3 * (m0 : ℂ) * m * hd + (m0 : ℂ) * (m0 * m) * T02 + (m0 : ℂ) * (m0 * m) * T12 - ((m0 : ℂ) * m) * (m0 * n) * T23 -
      (m0 : ℂ) * m * c * (2 * ((1 + u) * (d0 - d2) - t * q - (r02 * x2 + j02)) - n * ((g : ℂ) ^ 3 * (d2 - d3) + e23 * (x2 - x3))) * hs3C
  · rw [R3]
    apply mul_left_cancel₀ hs3n
    have hd := hdz.h3
    push_cast at T01 T02 T03 T12 T13 T23 hd ⊢
    linear_combination (s : ℂ) ^ 3 * (m0 : ℂ) * n * hd + (m0 : ℂ) * (m0 * n) * T03 + (m0 : ℂ) * (m0 * n) * T13 + ((m0 : ℂ) * m) * (m0 * n) * T23 -
      (m0 : ℂ) * n * c * (2 * ((1 + v) * (d0 - d3) - w * q - (r03 * x3 + j03)) + m * ((g : ℂ) ^ 3 * (d2 - d3) + e23 * (x2 - x3))) * hs3C

end KSB

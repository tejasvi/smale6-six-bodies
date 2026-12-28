import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Exact Virial, `e`-Free Force Balance, `sigma`-Invariance, and Global Exterior Bounds for `hpure`
(`HpureVirialExterior_v1.lean`)

Pure 7-bit ASCII, Lean 4.35.0, default 200,000 heartbeats, zero option overrides, complete proofs,
standard axioms `{propext, Classical.choice, Quot.sound}` only.

Formalizes the exact algebraic and global analytic foundations for BOTH:
  - Option B (Soundness of the square-root-free Virial CAP cluster killer,
    including `sigma`-invariance across colliding `not_self_disj` / pitchfork pairs), and
  - Option A (Global exterior exclusion theorems for `x3 -> inf`, arbitrary `norm W3 -> inf`, and `x2 -> inf`
    complementing the interior `[0.05, 10]^2` 2D fibre cover).
-/

noncomputable section

namespace HpureVirialExterior

open Complex

/-- Kite-chart solution of the `hpure` Dziobek equations (real masses `M2, M3`, complex `W2, W3, v_ij, y`). -/
structure KiteSol where
  x2 : Real
  x3 : Real
  M2 : Real
  M3 : Real
  W2 : Complex
  W3 : Complex
  v02 : Complex
  v12 : Complex
  v03 : Complex
  v13 : Complex
  v23 : Complex
  y : Complex
  hdist02 : v02 ^ 2 * ((I - (x2 : Complex)) * (I - W2)) = -4
  hdist12 : v12 ^ 2 * ((-I - (x2 : Complex)) * (-I - W2)) = -4
  hdist03 : v03 ^ 2 * ((I - (x3 : Complex)) * (I - W3)) = -4
  hdist13 : v13 ^ 2 * ((-I - (x3 : Complex)) * (-I - W3)) = -4
  hdist23 : v23 ^ 2 * (((x2 : Complex) - (x3 : Complex)) * (W2 - W3)) = -4
  hR1 : (v02 ^ 3 - y) * (((W2 - W3 - (x2 : Complex) + (x3 : Complex)) + I * ((x3 : Complex) * W2 - (x2 : Complex) * W3)) / 2) =
        (v12 ^ 3 - y) * (((W2 - W3 - (x2 : Complex) + (x3 : Complex)) - I * ((x3 : Complex) * W2 - (x2 : Complex) * W3)) / 2)
  hR2 : (v03 ^ 3 - y) * (((W2 - W3 - (x2 : Complex) + (x3 : Complex)) + I * ((x3 : Complex) * W2 - (x2 : Complex) * W3)) / 2) =
        (v13 ^ 3 - y) * (((W2 - W3 - (x2 : Complex) + (x3 : Complex)) - I * ((x3 : Complex) * W2 - (x2 : Complex) * W3)) / 2)
  hR3 : (v02 ^ 3 - y) * (v13 ^ 3 - y) = (v23 ^ 3 - y) * (1 - y)
  hM2 : (M2 : Complex) * (((W2 - W3 - (x2 : Complex) + (x3 : Complex)) + I * ((x3 : Complex) * W2 - (x2 : Complex) * W3)) / 2) * (v02 ^ 3 - y) =
        (W3 - (x3 : Complex)) * (1 - y)
  hM3 : (M3 : Complex) * (((W2 - W3 - (x2 : Complex) + (x3 : Complex)) + I * ((x3 : Complex) * W2 - (x2 : Complex) * W3)) / 2) * (v03 ^ 3 - y) =
        ((x2 : Complex) - W2) * (1 - y)
  hd0_ne : Not ((((W2 - W3 - (x2 : Complex) + (x3 : Complex)) - I * ((x3 : Complex) * W2 - (x2 : Complex) * W3)) / 2) = 0)
  hd1_ne : Not ((((W2 - W3 - (x2 : Complex) + (x3 : Complex)) + I * ((x3 : Complex) * W2 - (x2 : Complex) * W3)) / 2) = 0)
  hM4_ne : Not (((2 + M2 + M3 : Real) : Complex) = 0)
  hay_ne : Not (v02 ^ 3 - y = 0)
  hcy_ne : Not (v03 ^ 3 - y = 0)

namespace KiteSol

def A (s : KiteSol) : Complex := s.W2 - s.W3 - (s.x2 : Complex) + (s.x3 : Complex)
def B (s : KiteSol) : Complex := (s.x3 : Complex) * s.W2 - (s.x2 : Complex) * s.W3
def d0 (s : KiteSol) : Complex := (s.A - I * s.B) / 2
def d1 (s : KiteSol) : Complex := (s.A + I * s.B) / 2
def d2 (s : KiteSol) : Complex := s.W3 - (s.x3 : Complex)
def d3 (s : KiteSol) : Complex := (s.x2 : Complex) - s.W2

def a (s : KiteSol) : Complex := s.v02 ^ 3
def b (s : KiteSol) : Complex := s.v12 ^ 3
def c (s : KiteSol) : Complex := s.v03 ^ 3
def d (s : KiteSol) : Complex := s.v13 ^ 3
def e (s : KiteSol) : Complex := s.v23 ^ 3

def L02 (s : KiteSol) : Complex := (I - (s.x2 : Complex)) * (I - s.W2)
def L12 (s : KiteSol) : Complex := (-I - (s.x2 : Complex)) * (-I - s.W2)
def L03 (s : KiteSol) : Complex := (I - (s.x3 : Complex)) * (I - s.W3)
def L13 (s : KiteSol) : Complex := (-I - (s.x3 : Complex)) * (-I - s.W3)
def L23 (s : KiteSol) : Complex := ((s.x2 : Complex) - (s.x3 : Complex)) * (s.W2 - s.W3)

def M4 (s : KiteSol) : Real := 2 + s.M2 + s.M3
def m0 (s : KiteSol) : Real := 1 / s.M4
def m2 (s : KiteSol) : Real := s.M2 / s.M4
def m3 (s : KiteSol) : Real := s.M3 / s.M4
def s4 (s : KiteSol) : Real := s.m0 ^ 2 + 2 * s.m0 * (s.m2 + s.m3) + s.m2 * s.m3
def zc (s : KiteSol) : Real := (s.M2 * s.x2 + s.M3 * s.x3) / s.M4
def Z2 (s : KiteSol) : Real := s.x2 - s.zc
def Z3 (s : KiteSol) : Real := s.x3 - s.zc
def wc (s : KiteSol) : Complex := ((s.m2 : Complex) * s.W2 + (s.m3 : Complex) * s.W3)

def Q (s : KiteSol) : Complex :=
  ((2 / s.M4 : Real) : Complex) - ((s.m2 * s.Z2 : Real) : Complex) * s.W2 - ((s.m3 * s.Z3 : Real) : Complex) * s.W3

def U (s : KiteSol) : Complex :=
  ((s.m0 ^ 2 : Real) : Complex) +
    ((s.m0 * s.m2 : Real) : Complex) * (s.v02 + s.v12) +
    ((s.m0 * s.m3 : Real) : Complex) * (s.v03 + s.v13) +
    ((s.m2 * s.m3 : Real) : Complex) * s.v23

def I_ZW (s : KiteSol) : Complex :=
  ((s.m0 ^ 2 : Real) : Complex) * (-4) +
    ((s.m0 * s.m2 : Real) : Complex) * (s.L02 + s.L12) +
    ((s.m0 * s.m3 : Real) : Complex) * (s.L03 + s.L13) +
    ((s.m2 * s.m3 : Real) : Complex) * s.L23

def E4 (s : KiteSol) (p01 : Complex) : Complex := p01 * s.U

def e_eff (z : Complex) : Real := z.re - abs z.im / Real.sqrt 3

def InScope (s : KiteSol) : Prop :=
  And (0 < s.x2) (And (s.x2 < s.x3) (And (0 < s.M2) (And (0 < s.M3) (s.M3 * (s.x3 - s.x2) < 2 * s.x2))))

def CapHolds (s : KiteSol) (p01 : Complex) : Prop :=
  And (p01 ^ 3 * s.y = 1) (s.s4 < e_eff (s.E4 p01))

private theorem c_cancel_left {p x y : Complex} (hp : Not (p = 0)) (h : p * x = p * y) : x = y := by
  have hsub : p * (x - y) = 0 := by linear_combination h
  have hxy : x - y = 0 := (mul_eq_zero.mp hsub).resolve_left hp
  linear_combination hxy

private theorem c_conj_half (a : Complex) :
    starRingEnd Complex (a / 2) = starRingEnd Complex a / 2 := by
  apply c_cancel_left (by norm_num : Not ((2 : Complex) = 0))
  have h1 : (2 : Complex) * starRingEnd Complex (a / 2) = starRingEnd Complex (2 * (a / 2)) := by
    rw [map_mul, map_ofNat]
  rw [h1, show (2 : Complex) * (a / 2) = a by ring]
  ring

private theorem r_sq_le {a b : Real} (ha : 0 <= a) (hab : a <= b) : a ^ 2 <= b ^ 2 := by
  nlinarith

private theorem r_sq_lt {a b : Real} (ha : 0 <= a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  nlinarith

private theorem r_cube_le {a b : Real} (ha : 0 <= a) (hab : a <= b) : a ^ 3 <= b ^ 3 := by
  have hb : 0 <= b := le_trans ha hab
  have h2 : a ^ 2 <= b ^ 2 := by nlinarith
  have hm := mul_le_mul h2 hab ha (sq_nonneg b)
  nlinarith

private theorem r_cube_lt {a b : Real} (ha : 0 < a) (hab : a < b) : a ^ 3 < b ^ 3 := by
  have hb : 0 < b := lt_trans ha hab
  have h2 : a ^ 2 < b ^ 2 := by nlinarith
  have hm := mul_lt_mul_of_pos_right h2 hb
  have hm2 := mul_lt_mul_of_pos_left hab (sq_pos_of_pos ha)
  nlinarith

private theorem r_div_lt {a b c : Real} (hc : 0 < c) (h : a < b * c) : a / c < b := by
  have hc_ne : Not (c = 0) := ne_of_gt hc
  have h1 : (a / c) * c < b * c := by
    have hl : (a / c) * c = a := by field_simp [hc_ne]
    rw [hl]; exact h
  nlinarith

private theorem r_div_le {a b c : Real} (hc : 0 < c) (h : a <= b * c) : a / c <= b := by
  have hc_ne : Not (c = 0) := ne_of_gt hc
  have h1 : (a / c) * c <= b * c := by
    have hl : (a / c) * c = a := by field_simp [hc_ne]
    rw [hl]; exact h
  nlinarith

private theorem r_lt_div {a b c : Real} (hc : 0 < c) (h : a * c < b) : a < b / c := by
  have hc_ne : Not (c = 0) := ne_of_gt hc
  have h1 : a * c < (b / c) * c := by
    have hr : (b / c) * c = b := by field_simp [hc_ne]
    rw [hr]; exact h
  nlinarith

private theorem r_le_div {a b c : Real} (hc : 0 < c) (h : a * c <= b) : a <= b / c := by
  have hc_ne : Not (c = 0) := ne_of_gt hc
  have h1 : a * c <= (b / c) * c := by
    have hr : (b / c) * c = b := by field_simp [hc_ne]
    rw [hr]; exact h
  nlinarith

private theorem r_div_lt_div {a b c d : Real} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hb_ne : Not (b = 0) := ne_of_gt hb
  have hd_ne : Not (d = 0) := ne_of_gt hd
  have h1 : (a / b) * (b * d) < (c / d) * (b * d) := by
    have hl : (a / b) * (b * d) = a * d := by field_simp [hb_ne]
    have hr : (c / d) * (b * d) = c * b := by field_simp [hd_ne]
    rw [hl, hr]; exact h
  nlinarith [mul_pos hb hd]

private theorem r_div_le_div {a b c d : Real} (hb : 0 < b) (hd : 0 < d) (h : a * d <= c * b) :
    a / b <= c / d := by
  have hb_ne : Not (b = 0) := ne_of_gt hb
  have hd_ne : Not (d = 0) := ne_of_gt hd
  have h1 : (a / b) * (b * d) <= (c / d) * (b * d) := by
    have hl : (a / b) * (b * d) = a * d := by field_simp [hb_ne]
    have hr : (c / d) * (b * d) = c * b := by field_simp [hd_ne]
    rw [hl, hr]; exact h
  nlinarith [mul_pos hb hd]

/-! ## Section 1: Exact Algebraic Identities over `Complex` -/

/-- Exact Dziobek cofactor identities `sum d_i = 0`, `sum d_i Z_i = 0`, `sum d_i W_i = 0`. -/
theorem dziobek_cofactor_identities (s : KiteSol) :
    And (s.d0 + s.d1 + s.d2 + s.d3 = 0)
      (And (I * s.d0 - I * s.d1 + (s.x2 : Complex) * s.d2 + (s.x3 : Complex) * s.d3 = 0)
           (I * s.d0 - I * s.d1 + s.W2 * s.d2 + s.W3 * s.d3 = 0)) := by
  unfold d0 d1 d2 d3 A B
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  refine And.intro ?_ (And.intro ?_ ?_)
  . ring
  . linear_combination (-(s.x3 : Complex) * s.W2 + (s.x2 : Complex) * s.W3) * hI2
  . linear_combination (-(s.x3 : Complex) * s.W2 + (s.x2 : Complex) * s.W3) * hI2

/-- All 5 Dziobek pair formulas `M_i * M_j * d0 * d1 * (v_ij^3 - y) = (1 - y) * d_i * d_j`. -/
theorem dziobek_pair_formulas (s : KiteSol) :
    And ((s.M2 : Complex) * s.d1 * (s.a - s.y) = (1 - s.y) * s.d2)
      (And ((s.M2 : Complex) * s.d0 * (s.b - s.y) = (1 - s.y) * s.d2)
        (And ((s.M3 : Complex) * s.d1 * (s.c - s.y) = (1 - s.y) * s.d3)
          (And ((s.M3 : Complex) * s.d0 * (s.d - s.y) = (1 - s.y) * s.d3)
               ((s.M2 : Complex) * (s.M3 : Complex) * s.d0 * s.d1 * (s.e - s.y) =
                (1 - s.y) * s.d2 * s.d3)))) := by
  have h1 : (s.M2 : Complex) * s.d1 * (s.a - s.y) = (1 - s.y) * s.d2 := by
    have hm := s.hM2; unfold d1 d2 a A B; linear_combination hm
  have h2 : (s.M2 : Complex) * s.d0 * (s.b - s.y) = (1 - s.y) * s.d2 := by
    have hr := s.hR1; unfold d0 b A B
    have h1' : (s.M2 : Complex) * ((s.W2 - s.W3 - (s.x2 : Complex) + (s.x3 : Complex) +
        I * ((s.x3 : Complex) * s.W2 - (s.x2 : Complex) * s.W3)) / 2) * (s.v02 ^ 3 - s.y) =
        (1 - s.y) * s.d2 := h1
    linear_combination h1' - (s.M2 : Complex) * hr
  have h3 : (s.M3 : Complex) * s.d1 * (s.c - s.y) = (1 - s.y) * s.d3 := by
    have hm := s.hM3; unfold d1 d3 c A B; linear_combination hm
  have h4 : (s.M3 : Complex) * s.d0 * (s.d - s.y) = (1 - s.y) * s.d3 := by
    have hr := s.hR2; unfold d0 d A B
    have h3' : (s.M3 : Complex) * ((s.W2 - s.W3 - (s.x2 : Complex) + (s.x3 : Complex) +
        I * ((s.x3 : Complex) * s.W2 - (s.x2 : Complex) * s.W3)) / 2) * (s.v03 ^ 3 - s.y) =
        (1 - s.y) * s.d3 := h3
    linear_combination h3' - (s.M3 : Complex) * hr
  have h5 : (s.M2 : Complex) * (s.M3 : Complex) * s.d0 * s.d1 * (s.e - s.y) = (1 - s.y) * s.d2 * s.d3 := by
    by_cases hy1 : 1 - s.y = 0
    case pos =>
      have hM2z : (s.M2 : Complex) * (s.d1 * (s.a - s.y)) = 0 := by
        calc (s.M2 : Complex) * (s.d1 * (s.a - s.y))
            = (s.M2 : Complex) * s.d1 * (s.a - s.y) := by ring
          _ = (1 - s.y) * s.d2 := h1
          _ = 0 := by rw [hy1, zero_mul]
      have hM2_0 : (s.M2 : Complex) = 0 := (mul_eq_zero.mp hM2z).resolve_right (mul_ne_zero s.hd1_ne s.hay_ne)
      rw [hM2_0, hy1]; ring
    case neg =>
      have hr3 : (s.a - s.y) * (s.d - s.y) = (s.e - s.y) * (1 - s.y) := s.hR3
      have hprod : (1 - s.y) * ((s.M2 : Complex) * (s.M3 : Complex) * s.d0 * s.d1 * (s.e - s.y) -
          (1 - s.y) * s.d2 * s.d3) = 0 := by
        calc (1 - s.y) * ((s.M2 : Complex) * (s.M3 : Complex) * s.d0 * s.d1 * (s.e - s.y) - (1 - s.y) * s.d2 * s.d3)
            = (s.M2 : Complex) * (s.M3 : Complex) * s.d0 * s.d1 * ((s.e - s.y) * (1 - s.y)) -
                ((1 - s.y) * s.d2) * ((1 - s.y) * s.d3) := by ring
          _ = (s.M2 : Complex) * (s.M3 : Complex) * s.d0 * s.d1 * ((s.a - s.y) * (s.d - s.y)) -
                ((s.M2 : Complex) * s.d1 * (s.a - s.y)) * ((s.M3 : Complex) * s.d0 * (s.d - s.y)) := by
              rw [<- hr3, <- h1, <- h4]
          _ = 0 := by ring
      have h0 := (mul_eq_zero.mp hprod).resolve_left hy1
      linear_combination h0
  exact And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5)))

/-- Exact `Z`-force-balance equations for all 4 bodies `i = 0, 1, 2, 3`, derived from Dziobek `(R1, R2, R3, M2, M3)`. -/
theorem hpure_Z_force_balance (s : KiteSol) (hM2_ne : Not ((s.M2 : Complex) = 0))
    (hM3_ne : Not ((s.M3 : Complex) = 0)) :
    let m0c : Complex := (s.m0 : Complex)
    let m2c : Complex := (s.m2 : Complex)
    let m3c : Complex := (s.m3 : Complex)
    let zcc : Complex := (s.zc : Complex)
    And (m0c * (2 * I) + m2c * (I - (s.x2 : Complex)) * s.a + m3c * (I - (s.x3 : Complex)) * s.c =
          s.y * (I - zcc))
      (And (m0c * (-2 * I) + m2c * (-I - (s.x2 : Complex)) * s.b + m3c * (-I - (s.x3 : Complex)) * s.d =
            s.y * (-I - zcc))
        (And (m0c * ((s.x2 : Complex) - I) * s.a + m0c * ((s.x2 : Complex) + I) * s.b +
              m3c * ((s.x2 : Complex) - (s.x3 : Complex)) * s.e = s.y * ((s.x2 : Complex) - zcc))
             (m0c * ((s.x3 : Complex) - I) * s.c + m0c * ((s.x3 : Complex) + I) * s.d +
              m2c * ((s.x3 : Complex) - (s.x2 : Complex)) * s.e = s.y * ((s.x3 : Complex) - zcc)))) := by
  have hd_id := s.dziobek_cofactor_identities
  have hp := s.dziobek_pair_formulas
  have hd01 : Not (s.d0 * s.d1 = 0) := mul_ne_zero s.hd0_ne s.hd1_ne
  have hM4c : Not (((s.M4 : Real) : Complex) = 0) := s.hM4_ne
  have hM4_eq : ((s.M4 : Real) : Complex) = 2 + (s.M2 : Complex) + (s.M3 : Complex) := by
    unfold M4; push_cast; ring
  have hzc_eq : ((s.M4 : Real) : Complex) * (s.zc : Complex) = (s.M2 : Complex) * (s.x2 : Complex) + (s.M3 : Complex) * (s.x3 : Complex) := by
    unfold zc; push_cast; field_simp [hM4c]
  have hm0_eq : ((s.M4 : Real) : Complex) * (s.m0 : Complex) = 1 := by unfold m0; push_cast; field_simp [hM4c]
  have hm2_eq : ((s.M4 : Real) : Complex) * (s.m2 : Complex) = (s.M2 : Complex) := by unfold m2; push_cast; field_simp [hM4c]
  have hm3_eq : ((s.M4 : Real) : Complex) * (s.m3 : Complex) = (s.M3 : Complex) := by unfold m3; push_cast; field_simp [hM4c]
  have hfac : Not (((s.M4 : Real) : Complex) * (s.d0 * s.d1) = 0) := mul_ne_zero hM4c hd01
  have h1 := hp.1; have h2 := hp.2.1; have h3 := hp.2.2.1; have h4 := hp.2.2.2.1; have h5 := hp.2.2.2.2
  have hd_s := hd_id.1; have hd_z := hd_id.2.1
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . apply c_cancel_left hfac
    linear_combination
      (s.d0 * s.d1) * ((2 * I) * hm0_eq + (I - (s.x2 : Complex)) * s.a * hm2_eq + (I - (s.x3 : Complex)) * s.c * hm3_eq +
        s.y * hzc_eq - s.y * I * hM4_eq) +
      s.d0 * (I - (s.x2 : Complex)) * h1 + s.d0 * (I - (s.x3 : Complex)) * h3 +
      (1 - s.y) * s.d0 * (I * hd_s - hd_z)
  . apply c_cancel_left hfac
    linear_combination
      (s.d0 * s.d1) * ((-2 * I) * hm0_eq + (-I - (s.x2 : Complex)) * s.b * hm2_eq + (-I - (s.x3 : Complex)) * s.d * hm3_eq +
        s.y * hzc_eq + s.y * I * hM4_eq) +
      s.d1 * (-I - (s.x2 : Complex)) * h2 + s.d1 * (-I - (s.x3 : Complex)) * h4 +
      (1 - s.y) * s.d1 * (-I * hd_s - hd_z)
  . apply c_cancel_left (mul_ne_zero hM2_ne hfac)
    linear_combination
      (s.M2 : Complex) * (s.d0 * s.d1) * (((s.x2 : Complex) - I) * s.a * hm0_eq + ((s.x2 : Complex) + I) * s.b * hm0_eq +
        ((s.x2 : Complex) - (s.x3 : Complex)) * s.e * hm3_eq + s.y * hzc_eq - s.y * (s.x2 : Complex) * hM4_eq) +
      s.d0 * ((s.x2 : Complex) - I) * h1 + s.d1 * ((s.x2 : Complex) + I) * h2 +
      ((s.x2 : Complex) - (s.x3 : Complex)) * h5 +
      (1 - s.y) * s.d2 * ((s.x2 : Complex) * hd_s - hd_z)
  . apply c_cancel_left (mul_ne_zero hM3_ne hfac)
    linear_combination
      (s.M3 : Complex) * (s.d0 * s.d1) * (((s.x3 : Complex) - I) * s.c * hm0_eq + ((s.x3 : Complex) + I) * s.d * hm0_eq +
        ((s.x3 : Complex) - (s.x2 : Complex)) * s.e * hm2_eq + s.y * hzc_eq - s.y * (s.x3 : Complex) * hM4_eq) +
      s.d0 * ((s.x3 : Complex) - I) * h3 + s.d1 * ((s.x3 : Complex) + I) * h4 +
      ((s.x3 : Complex) - (s.x2 : Complex)) * h5 +
      (1 - s.y) * s.d3 * ((s.x3 : Complex) * hd_s - hd_z)

/-- Exact `W`-force-balance equations for all 4 bodies `i = 0, 1, 2, 3`, derived from Dziobek `(R1, R2, R3, M2, M3)`. -/
theorem hpure_W_force_balance (s : KiteSol) (hM2_ne : Not ((s.M2 : Complex) = 0))
    (hM3_ne : Not ((s.M3 : Complex) = 0)) :
    let m0c : Complex := (s.m0 : Complex)
    let m2c : Complex := (s.m2 : Complex)
    let m3c : Complex := (s.m3 : Complex)
    And (m0c * (2 * I) + m2c * (I - s.W2) * s.a + m3c * (I - s.W3) * s.c = s.y * (I - s.wc))
      (And (m0c * (-2 * I) + m2c * (-I - s.W2) * s.b + m3c * (-I - s.W3) * s.d = s.y * (-I - s.wc))
        (And (m0c * (s.W2 - I) * s.a + m0c * (s.W2 + I) * s.b + m3c * (s.W2 - s.W3) * s.e = s.y * (s.W2 - s.wc))
             (m0c * (s.W3 - I) * s.c + m0c * (s.W3 + I) * s.d + m2c * (s.W3 - s.W2) * s.e = s.y * (s.W3 - s.wc)))) := by
  have hd_id := s.dziobek_cofactor_identities
  have hp := s.dziobek_pair_formulas
  have hd01 : Not (s.d0 * s.d1 = 0) := mul_ne_zero s.hd0_ne s.hd1_ne
  have hM4c : Not (((s.M4 : Real) : Complex) = 0) := s.hM4_ne
  have hM4_eq : ((s.M4 : Real) : Complex) = 2 + (s.M2 : Complex) + (s.M3 : Complex) := by
    unfold M4; push_cast; ring
  have hm0_eq : ((s.M4 : Real) : Complex) * (s.m0 : Complex) = 1 := by unfold m0; push_cast; field_simp [hM4c]
  have hm2_eq : ((s.M4 : Real) : Complex) * (s.m2 : Complex) = (s.M2 : Complex) := by unfold m2; push_cast; field_simp [hM4c]
  have hm3_eq : ((s.M4 : Real) : Complex) * (s.m3 : Complex) = (s.M3 : Complex) := by unfold m3; push_cast; field_simp [hM4c]
  have hwc_eq : ((s.M4 : Real) : Complex) * s.wc = (s.M2 : Complex) * s.W2 + (s.M3 : Complex) * s.W3 := by
    unfold wc; linear_combination s.W2 * hm2_eq + s.W3 * hm3_eq
  have hfac : Not (((s.M4 : Real) : Complex) * (s.d0 * s.d1) = 0) := mul_ne_zero hM4c hd01
  have h1 := hp.1; have h2 := hp.2.1; have h3 := hp.2.2.1; have h4 := hp.2.2.2.1; have h5 := hp.2.2.2.2
  have hd_s := hd_id.1; have hd_w := hd_id.2.2
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . apply c_cancel_left hfac
    linear_combination
      (s.d0 * s.d1) * ((2 * I) * hm0_eq + (I - s.W2) * s.a * hm2_eq + (I - s.W3) * s.c * hm3_eq +
        s.y * hwc_eq - s.y * I * hM4_eq) +
      s.d0 * (I - s.W2) * h1 + s.d0 * (I - s.W3) * h3 +
      (1 - s.y) * s.d0 * (I * hd_s - hd_w)
  . apply c_cancel_left hfac
    linear_combination
      (s.d0 * s.d1) * ((-2 * I) * hm0_eq + (-I - s.W2) * s.b * hm2_eq + (-I - s.W3) * s.d * hm3_eq +
        s.y * hwc_eq + s.y * I * hM4_eq) +
      s.d1 * (-I - s.W2) * h2 + s.d1 * (-I - s.W3) * h4 +
      (1 - s.y) * s.d1 * (-I * hd_s - hd_w)
  . apply c_cancel_left (mul_ne_zero hM2_ne hfac)
    linear_combination
      (s.M2 : Complex) * (s.d0 * s.d1) * ((s.W2 - I) * s.a * hm0_eq + (s.W2 + I) * s.b * hm0_eq +
        (s.W2 - s.W3) * s.e * hm3_eq + s.y * hwc_eq - s.y * s.W2 * hM4_eq) +
      s.d0 * (s.W2 - I) * h1 + s.d1 * (s.W2 + I) * h2 +
      (s.W2 - s.W3) * h5 +
      (1 - s.y) * s.d2 * (s.W2 * hd_s - hd_w)
  . apply c_cancel_left (mul_ne_zero hM3_ne hfac)
    linear_combination
      (s.M3 : Complex) * (s.d0 * s.d1) * ((s.W3 - I) * s.c * hm0_eq + (s.W3 + I) * s.d * hm0_eq +
        (s.W3 - s.W2) * s.e * hm2_eq + s.y * hwc_eq - s.y * s.W3 * hM4_eq) +
      s.d0 * (s.W3 - I) * h3 + s.d1 * (s.W3 + I) * h4 +
      (s.W3 - s.W2) * h5 +
      (1 - s.y) * s.d3 * (s.W3 * hd_s - hd_w)

/-- Exact moment-of-inertia identity `I_ZW = -Q` (`Q = 2/M4 - m2*Z2*W2 - m3*Z3*W3`). -/
theorem hpure_I_ZW_eq_neg_Q (s : KiteSol) : s.I_ZW = -s.Q := by
  have hM4c : Not (((s.M4 : Real) : Complex) = 0) := s.hM4_ne
  have hM4_eq : ((s.M4 : Real) : Complex) = 2 + (s.M2 : Complex) + (s.M3 : Complex) := by
    unfold M4; push_cast; ring
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  unfold I_ZW Q L02 L12 L03 L13 L23 m0 m2 m3 Z2 Z3 zc
  push_cast
  field_simp [hM4c]
  rw [hM4_eq]
  linear_combination (2 * (s.M2 : Complex) + 2 * (s.M3 : Complex)) * hI2

/-- Exact Virial identity `4 * U = y * Q` (free of cube roots `p01`). -/
theorem hpure_virial_4U_eq_yQ (s : KiteSol) (hM2_ne : Not ((s.M2 : Complex) = 0))
    (hM3_ne : Not ((s.M3 : Complex) = 0)) :
    4 * s.U = s.y * s.Q := by
  have hfb := s.hpure_Z_force_balance hM2_ne hM3_ne
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hL02 : s.L02 * s.a = -4 * s.v02 := by unfold L02 a; linear_combination s.v02 * s.hdist02
  have hL12 : s.L12 * s.b = -4 * s.v12 := by unfold L12 b; linear_combination s.v12 * s.hdist12
  have hL03 : s.L03 * s.c = -4 * s.v03 := by unfold L03 c; linear_combination s.v03 * s.hdist03
  have hL13 : s.L13 * s.d = -4 * s.v13 := by unfold L13 d; linear_combination s.v13 * s.hdist13
  have hL23 : s.L23 * s.e = -4 * s.v23 := by unfold L23 e; linear_combination s.v23 * s.hdist23
  have hdot :
      (s.m0 : Complex) * I * (s.y * (I - (s.zc : Complex))) +
      (s.m0 : Complex) * (-I) * (s.y * (-I - (s.zc : Complex))) +
      (s.m2 : Complex) * s.W2 * (s.y * ((s.x2 : Complex) - (s.zc : Complex))) +
      (s.m3 : Complex) * s.W3 * (s.y * ((s.x3 : Complex) - (s.zc : Complex))) =
      -4 * s.U := by
    rw [<- hfb.1, <- hfb.2.1, <- hfb.2.2.1, <- hfb.2.2.2]
    have hrew :
        (s.m0 : Complex) * I * ((s.m0 : Complex) * (2 * I) + (s.m2 : Complex) * (I - (s.x2 : Complex)) * s.a +
          (s.m3 : Complex) * (I - (s.x3 : Complex)) * s.c) +
        (s.m0 : Complex) * (-I) * ((s.m0 : Complex) * (-2 * I) + (s.m2 : Complex) * (-I - (s.x2 : Complex)) * s.b +
          (s.m3 : Complex) * (-I - (s.x3 : Complex)) * s.d) +
        (s.m2 : Complex) * s.W2 * ((s.m0 : Complex) * ((s.x2 : Complex) - I) * s.a +
          (s.m0 : Complex) * ((s.x2 : Complex) + I) * s.b +
          (s.m3 : Complex) * ((s.x2 : Complex) - (s.x3 : Complex)) * s.e) +
        (s.m3 : Complex) * s.W3 * ((s.m0 : Complex) * ((s.x3 : Complex) - I) * s.c +
          (s.m0 : Complex) * ((s.x3 : Complex) + I) * s.d +
          (s.m2 : Complex) * ((s.x3 : Complex) - (s.x2 : Complex)) * s.e) =
        ((s.m0 : Complex) ^ 2) * (-4) +
        ((s.m0 : Complex) * (s.m2 : Complex)) * (s.L02 * s.a + s.L12 * s.b) +
        ((s.m0 : Complex) * (s.m3 : Complex)) * (s.L03 * s.c + s.L13 * s.d) +
        ((s.m2 : Complex) * (s.m3 : Complex)) * (s.L23 * s.e) := by
      unfold L02 L12 L03 L13 L23
      linear_combination 4 * (s.m0 : Complex) ^ 2 * hI2
    rw [hrew, hL02, hL12, hL03, hL13, hL23]
    unfold U; push_cast; ring
  have hrhs :
      (s.m0 : Complex) * I * (s.y * (I - (s.zc : Complex))) +
      (s.m0 : Complex) * (-I) * (s.y * (-I - (s.zc : Complex))) +
      (s.m2 : Complex) * s.W2 * (s.y * ((s.x2 : Complex) - (s.zc : Complex))) +
      (s.m3 : Complex) * s.W3 * (s.y * ((s.x3 : Complex) - (s.zc : Complex))) =
      -s.y * s.Q := by
    unfold Q Z2 Z3 m0
    push_cast
    linear_combination 2 * s.y / ((s.M4 : Real) : Complex) * hI2
  rw [hrhs] at hdot
  linear_combination hdot

/-- Exact square-root-free Virial formulas `E4 = Q / (4 * p01^2)` and `E4^3 = Q * U^2 / 4`. -/
theorem hpure_virial_E4_identities (s : KiteSol) (hM2_ne : Not ((s.M2 : Complex) = 0))
    (hM3_ne : Not ((s.M3 : Complex) = 0)) (p01 : Complex) (hp01 : p01 ^ 3 * s.y = 1) :
    And (s.E4 p01 = s.Q / (4 * p01 ^ 2))
      (And ((s.E4 p01) ^ 3 = s.Q * s.U ^ 2 / 4)
        (And (64 * (norm (s.E4 p01)) ^ 3 = (norm s.y) ^ 2 * (norm s.Q) ^ 3)
          (And (4 * (norm (s.E4 p01)) ^ 3 = norm s.Q * (norm s.U) ^ 2)
               (norm s.y * (norm (s.E4 p01)) ^ 3 = (norm s.U) ^ 3)))) := by
  have h4 := s.hpure_virial_4U_eq_yQ hM2_ne hM3_ne
  have hp_ne : Not (p01 = 0) := by intro h; rw [h] at hp01; norm_num at hp01
  have h4p_ne : Not (4 * p01 ^ 2 = 0) := mul_ne_zero (by norm_num) (pow_ne_zero 2 hp_ne)
  have hE_vir : s.E4 p01 = s.Q / (4 * p01 ^ 2) := by
    unfold E4
    apply (eq_div_iff h4p_ne).mpr
    calc p01 * s.U * (4 * p01 ^ 2)
        = p01 ^ 3 * (4 * s.U) := by ring
      _ = p01 ^ 3 * (s.y * s.Q) := by rw [h4]
      _ = (p01 ^ 3 * s.y) * s.Q := by ring
      _ = s.Q := by rw [hp01, one_mul]
  have hE_cube : (s.E4 p01) ^ 3 = s.Q * s.U ^ 2 / 4 := by
    calc (s.E4 p01) ^ 3
        = (s.E4 p01) * (p01 * s.U) ^ 2 := by unfold E4; ring
      _ = (s.Q / (4 * p01 ^ 2)) * (p01 * s.U) ^ 2 := by rw [hE_vir]
      _ = s.Q * s.U ^ 2 / 4 := by field_simp [hp_ne]
  have hnp3y : (norm p01) ^ 3 * norm s.y = 1 := by
    have h := congrArg norm hp01
    rw [norm_mul, norm_pow, norm_one] at h
    exact h
  have hn1 : 64 * (norm (s.E4 p01)) ^ 3 = (norm s.y) ^ 2 * (norm s.Q) ^ 3 := by
    have h_eq : (4 * p01 ^ 2 * s.E4 p01) ^ 3 = s.Q ^ 3 := by
      rw [hE_vir]; field_simp [hp_ne]
    have hn := congrArg norm h_eq
    simp only [norm_mul, norm_pow, Complex.norm_ofNat] at hn
    have h1 : (norm p01) ^ 6 * (norm s.y) ^ 2 = 1 := by
      calc (norm p01) ^ 6 * (norm s.y) ^ 2 = ((norm p01) ^ 3 * norm s.y) ^ 2 := by ring
        _ = 1 := by rw [hnp3y, one_pow]
    calc 64 * (norm (s.E4 p01)) ^ 3
        = (64 * (norm p01) ^ 6 * (norm (s.E4 p01)) ^ 3) * (norm s.y) ^ 2 := by
            linear_combination -64 * (norm (s.E4 p01)) ^ 3 * h1
      _ = (norm s.Q) ^ 3 * (norm s.y) ^ 2 := by
            have h64 : (4 : Real) ^ 3 * ((norm p01) ^ 2) ^ 3 * (norm (s.E4 p01)) ^ 3 = (norm s.Q) ^ 3 := by
              linear_combination hn
            have h64' : 64 * (norm p01) ^ 6 * (norm (s.E4 p01)) ^ 3 = (norm s.Q) ^ 3 := by
              linear_combination h64
            rw [h64']
      _ = (norm s.y) ^ 2 * (norm s.Q) ^ 3 := by ring
  have hn2 : 4 * (norm (s.E4 p01)) ^ 3 = norm s.Q * (norm s.U) ^ 2 := by
    have h_eq : 4 * (s.E4 p01) ^ 3 = s.Q * s.U ^ 2 := by rw [hE_cube]; ring
    have hn := congrArg norm h_eq
    simp only [norm_mul, norm_pow, Complex.norm_ofNat] at hn
    exact hn
  have hn3 : norm s.y * (norm (s.E4 p01)) ^ 3 = (norm s.U) ^ 3 := by
    have h_eq : s.y * (s.E4 p01) ^ 3 = s.U ^ 3 := by
      unfold E4
      calc s.y * (p01 * s.U) ^ 3 = (p01 ^ 3 * s.y) * s.U ^ 3 := by ring
        _ = s.U ^ 3 := by rw [hp01, one_mul]
    have hn := congrArg norm h_eq
    simp only [norm_mul, norm_pow] at hn
    exact hn
  exact And.intro hE_vir (And.intro hE_cube (And.intro hn1 (And.intro hn2 hn3)))

/-- Exact `e`-free (`L23`-independent) force-balance identities valid for all `x2, x3, W2, W3`. -/
theorem hpure_efree_identities (s : KiteSol) (hM2_ne : Not ((s.M2 : Complex) = 0))
    (hM3_ne : Not ((s.M3 : Complex) = 0)) :
    And (2 * s.y * (s.zc : Complex) =
          (s.m2 : Complex) * (((s.x2 : Complex) - I) * s.a + ((s.x2 : Complex) + I) * s.b) +
          (s.m3 : Complex) * (((s.x3 : Complex) - I) * s.c + ((s.x3 : Complex) + I) * s.d))
      (And (2 * s.y * s.wc =
            (s.m2 : Complex) * ((s.W2 - I) * s.a + (s.W2 + I) * s.b) +
            (s.m3 : Complex) * ((s.W3 - I) * s.c + (s.W3 + I) * s.d))
           (s.y - ((2 / s.M4 : Real) : Complex) =
            ((s.m2 : Complex) / 2) * ((s.a + s.b) + I * (s.x2 : Complex) * (s.a - s.b)) +
            ((s.m3 : Complex) / 2) * ((s.c + s.d) + I * (s.x3 : Complex) * (s.c - s.d)))) := by
  have hz := s.hpure_Z_force_balance hM2_ne hM3_ne
  have hw := s.hpure_W_force_balance hM2_ne hM3_ne
  have hM4c : Not (((s.M4 : Real) : Complex) = 0) := s.hM4_ne
  have hM4_eq : ((s.M4 : Real) : Complex) = 2 + (s.M2 : Complex) + (s.M3 : Complex) := by
    unfold M4; push_cast; ring
  have hm_sum : (2 : Complex) * (s.m0 : Complex) + (s.m2 : Complex) + (s.m3 : Complex) = 1 := by
    unfold m0 m2 m3; push_cast; field_simp [hM4c]; linear_combination -hM4_eq
  have hzc_eq : (s.m2 : Complex) * (s.x2 : Complex) + (s.m3 : Complex) * (s.x3 : Complex) = (s.zc : Complex) := by
    unfold m2 m3 zc; push_cast; field_simp [hM4c]
  have hm0_ne : Not ((s.m0 : Complex) = 0) := by unfold m0; push_cast; exact one_div_ne_zero hM4c
  refine And.intro ?_ (And.intro ?_ ?_)
  . apply c_cancel_left hm0_ne
    linear_combination
      -(s.m2 : Complex) * hz.2.2.1 - (s.m3 : Complex) * hz.2.2.2 +
      s.y * (s.zc : Complex) * hm_sum - s.y * hzc_eq
  . apply c_cancel_left hm0_ne
    have hwc_def : (s.m2 : Complex) * s.W2 + (s.m3 : Complex) * s.W3 = s.wc := rfl
    linear_combination
      -(s.m2 : Complex) * hw.2.2.1 - (s.m3 : Complex) * hw.2.2.2 +
      s.y * s.wc * hm_sum - s.y * hwc_def
  . have h2I : Not ((2 * I : Complex) = 0) := mul_ne_zero (by norm_num) Complex.I_ne_zero
    apply c_cancel_left h2I
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    have h2m0 : ((2 / s.M4 : Real) : Complex) = 2 * (s.m0 : Complex) := by unfold m0; push_cast; ring
    rw [h2m0]
    linear_combination
      -(hz.1 - hz.2.1) -
      ((s.m2 : Complex) * (s.x2 : Complex) * (s.a - s.b) + (s.m3 : Complex) * (s.x3 : Complex) * (s.c - s.d)) * hI2

/-- Exact Cayley-Dziobek parameter `t_rho = -B / A`: linear recovery of `W3` from `(W2, t_rho)` and
    exact negative-real mass-ratio phase lock `((a - y)/(c - y)) * ((x2 + t_rho)/(x3 + t_rho)) = -M3 / M2`. -/
theorem hpure_cayley_t_rho_identities (s : KiteSol) (hA_ne : Not (s.A = 0))
    (hx2t : Not ((s.x2 : Complex) + (-s.B / s.A) = 0))
    (hM2_ne : Not ((s.M2 : Complex) = 0)) :
    let t_rho := -s.B / s.A
    And (s.W3 = (s.x3 : Complex) - (((s.x3 : Complex) + t_rho) / ((s.x2 : Complex) + t_rho)) * ((s.x2 : Complex) - s.W2))
      (((s.a - s.y) / (s.c - s.y)) * (((s.x2 : Complex) + t_rho) / ((s.x3 : Complex) + t_rho)) =
        -(s.M3 : Complex) / (s.M2 : Complex)) := by
  intro t_rho
  have hd_id := s.dziobek_cofactor_identities
  have hp := s.dziobek_pair_formulas
  have hd23 : ((s.x2 : Complex) + t_rho) * s.d2 + ((s.x3 : Complex) + t_rho) * s.d3 = 0 := by
    dsimp only [t_rho]
    have h1 : s.d0 + s.d1 = s.A := by unfold d0 d1; ring
    have h2 : I * s.d0 - I * s.d1 = s.B := by
      unfold d0 d1; have hI2 : I ^ 2 = -1 := Complex.I_sq; linear_combination -s.B * hI2
    have hsum1 : s.A + s.d2 + s.d3 = 0 := by linear_combination hd_id.1 - h1
    have hsum2 : s.B + (s.x2 : Complex) * s.d2 + (s.x3 : Complex) * s.d3 = 0 := by
      linear_combination hd_id.2.1 - h2
    field_simp [hA_ne]
    linear_combination -s.B * hsum1 + s.A * hsum2
  refine And.intro ?_ ?_
  . have hlin : s.d2 = -(((s.x3 : Complex) + t_rho) / ((s.x2 : Complex) + t_rho)) * s.d3 := by
      have hx2t' : Not ((s.x2 : Complex) + t_rho = 0) := hx2t
      rw [neg_mul, <- mul_div_right_comm, <- neg_div, eq_div_iff hx2t']
      linear_combination hd23
    unfold d2 d3 at hlin
    linear_combination hlin
  . have h1 := hp.1; have h3 := hp.2.2.1
    by_cases hx3t : (s.x3 : Complex) + t_rho = 0
    case pos =>
      exfalso
      have hd2_0 : s.d2 = 0 := by
        have h0 : ((s.x2 : Complex) + t_rho) * s.d2 = 0 := by rw [hx3t, zero_mul, add_zero] at hd23; exact hd23
        exact (mul_eq_zero.mp h0).resolve_left hx2t
      have hM2z : (s.M2 : Complex) * (s.d1 * (s.a - s.y)) = 0 := by
        calc (s.M2 : Complex) * (s.d1 * (s.a - s.y)) = (s.M2 : Complex) * s.d1 * (s.a - s.y) := by ring
          _ = (1 - s.y) * s.d2 := h1
          _ = 0 := by rw [hd2_0, mul_zero]
      exact hM2_ne ((mul_eq_zero.mp hM2z).resolve_right (mul_ne_zero s.hd1_ne s.hay_ne))
    case neg =>
      have hy1_ne : Not (1 - s.y = 0) := by
        intro hy1
        have hM2z : (s.M2 : Complex) * (s.d1 * (s.a - s.y)) = 0 := by
          calc (s.M2 : Complex) * (s.d1 * (s.a - s.y)) = (s.M2 : Complex) * s.d1 * (s.a - s.y) := by ring
            _ = (1 - s.y) * s.d2 := h1
            _ = 0 := by rw [hy1, zero_mul]
        exact hM2_ne ((mul_eq_zero.mp hM2z).resolve_right (mul_ne_zero s.hd1_ne s.hay_ne))
      have hcross : s.d1 * (1 - s.y) * ((s.a - s.y) * ((s.x2 : Complex) + t_rho) * (s.M2 : Complex) +
          (s.M3 : Complex) * ((s.c - s.y) * ((s.x3 : Complex) + t_rho))) = 0 := by
        calc s.d1 * (1 - s.y) * ((s.a - s.y) * ((s.x2 : Complex) + t_rho) * (s.M2 : Complex) +
              (s.M3 : Complex) * ((s.c - s.y) * ((s.x3 : Complex) + t_rho)))
            = (1 - s.y) * (((s.x2 : Complex) + t_rho) * ((s.M2 : Complex) * s.d1 * (s.a - s.y)) +
                ((s.x3 : Complex) + t_rho) * ((s.M3 : Complex) * s.d1 * (s.c - s.y))) := by ring
          _ = (1 - s.y) * (((s.x2 : Complex) + t_rho) * ((1 - s.y) * s.d2) +
                ((s.x3 : Complex) + t_rho) * ((1 - s.y) * s.d3)) := by rw [h1, h3]
          _ = (1 - s.y) ^ 2 * (((s.x2 : Complex) + t_rho) * s.d2 + ((s.x3 : Complex) + t_rho) * s.d3) := by ring
          _ = 0 := by rw [hd23, mul_zero]
      have h0 := (mul_eq_zero.mp hcross).resolve_left (mul_ne_zero s.hd1_ne hy1_ne)
      have hden_ne : Not ((s.c - s.y) * ((s.x3 : Complex) + t_rho) = 0) := mul_ne_zero s.hcy_ne hx3t
      rw [div_mul_div_comm]
      exact (div_eq_div_iff hden_ne hM2_ne).mpr (by linear_combination h0)

/-! ## Section 2: Exact `sigma`-Invariance & Option B Virial CAP Killer Soundness -/

/-- Twisted symmetry `sigma` acts on `KiteSol`: swaps `(0 <-> 1)` and conjugates `(W2, W3, v_ij, y)`. -/
def sigmaSol (s : KiteSol) : KiteSol where
  x2 := s.x2
  x3 := s.x3
  M2 := s.M2
  M3 := s.M3
  W2 := starRingEnd Complex s.W2
  W3 := starRingEnd Complex s.W3
  v02 := starRingEnd Complex s.v12
  v12 := starRingEnd Complex s.v02
  v03 := starRingEnd Complex s.v13
  v13 := starRingEnd Complex s.v03
  v23 := starRingEnd Complex s.v23
  y := starRingEnd Complex s.y
  hdist02 := by
    have h := congrArg (starRingEnd Complex) s.hdist12
    simpa [map_mul, map_pow, map_sub, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal] using h
  hdist12 := by
    have h := congrArg (starRingEnd Complex) s.hdist02
    simpa [map_mul, map_pow, map_sub, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal] using h
  hdist03 := by
    have h := congrArg (starRingEnd Complex) s.hdist13
    simpa [map_mul, map_pow, map_sub, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal] using h
  hdist13 := by
    have h := congrArg (starRingEnd Complex) s.hdist03
    simpa [map_mul, map_pow, map_sub, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal] using h
  hdist23 := by
    have h := congrArg (starRingEnd Complex) s.hdist23
    simpa [map_mul, map_pow, map_sub, map_neg, map_ofNat, Complex.conj_ofReal] using h
  hR1 := by
    have h := congrArg (starRingEnd Complex) s.hR1
    simp only [map_mul, c_conj_half, map_sub, map_add, map_pow, Complex.conj_I, Complex.conj_ofReal] at h
    linear_combination -h
  hR2 := by
    have h := congrArg (starRingEnd Complex) s.hR2
    simp only [map_mul, c_conj_half, map_sub, map_add, map_pow, Complex.conj_I, Complex.conj_ofReal] at h
    linear_combination -h
  hR3 := by
    have h := congrArg (starRingEnd Complex) s.hR3
    simp only [map_mul, map_sub, map_pow, map_one] at h
    have hsym : (s.v12 ^ 3 - s.y) * (s.v03 ^ 3 - s.y) = (s.v02 ^ 3 - s.y) * (s.v13 ^ 3 - s.y) := by
      have hd01 : Not (s.d0 * s.d1 = 0) := mul_ne_zero s.hd0_ne s.hd1_ne
      apply c_cancel_left hd01
      have r1 : (s.v02 ^ 3 - s.y) * s.d1 = (s.v12 ^ 3 - s.y) * s.d0 := s.hR1
      have r2 : (s.v03 ^ 3 - s.y) * s.d1 = (s.v13 ^ 3 - s.y) * s.d0 := s.hR2
      calc s.d0 * s.d1 * ((s.v12 ^ 3 - s.y) * (s.v03 ^ 3 - s.y))
          = ((s.v12 ^ 3 - s.y) * s.d0) * ((s.v03 ^ 3 - s.y) * s.d1) := by ring
        _ = ((s.v02 ^ 3 - s.y) * s.d1) * ((s.v13 ^ 3 - s.y) * s.d0) := by rw [<- r1, r2]
        _ = s.d0 * s.d1 * ((s.v02 ^ 3 - s.y) * (s.v13 ^ 3 - s.y)) := by ring
    have hs := congrArg (starRingEnd Complex) (hsym.trans s.hR3)
    simpa only [map_mul, map_sub, map_pow, map_one] using hs
  hM2 := by
    have h2 := congrArg (starRingEnd Complex) s.dziobek_pair_formulas.2.1
    unfold d0 d2 b A B at h2
    simp only [map_mul, c_conj_half, map_sub, map_add, map_pow, map_one, Complex.conj_I, Complex.conj_ofReal] at h2
    linear_combination h2
  hM3 := by
    have h4 := congrArg (starRingEnd Complex) s.dziobek_pair_formulas.2.2.2.1
    unfold d0 d3 d A B at h4
    simp only [map_mul, c_conj_half, map_sub, map_add, map_pow, map_one, Complex.conj_I, Complex.conj_ofReal] at h4
    linear_combination h4
  hd0_ne := by
    intro h0
    apply s.hd1_ne
    have hc := congrArg (starRingEnd Complex) h0
    simp only [c_conj_half, map_sub, map_add, map_mul, map_zero, Complex.conj_I, Complex.conj_ofReal,
      starRingEnd_self_apply] at hc
    linear_combination hc
  hd1_ne := by
    intro h1
    apply s.hd0_ne
    have hc := congrArg (starRingEnd Complex) h1
    simp only [c_conj_half, map_sub, map_add, map_mul, map_zero, Complex.conj_I, Complex.conj_ofReal,
      starRingEnd_self_apply] at hc
    linear_combination hc
  hM4_ne := s.hM4_ne
  hay_ne := by
    intro h0
    have hc := congrArg (starRingEnd Complex) h0
    simp only [map_sub, map_pow, map_zero, starRingEnd_self_apply] at hc
    have hr := s.hR1
    rw [hc, zero_mul] at hr
    exact s.hay_ne ((mul_eq_zero.mp hr).resolve_right s.hd1_ne)
  hcy_ne := by
    intro h0
    have hc := congrArg (starRingEnd Complex) h0
    simp only [map_sub, map_pow, map_zero, starRingEnd_self_apply] at hc
    have hr := s.hR2
    rw [hc, zero_mul] at hr
    exact s.hcy_ne ((mul_eq_zero.mp hr).resolve_right s.hd1_ne)

/-- Twisted symmetry `sigma` preserves `InScope`, conjugates `E4`, and preserves `e_eff` and `CapHolds`.
    Formalizes why killing `b7` by Virial CAP kills BOTH `b7` and `sigma(b7)` even when they overlap (`not_self_disj`). -/
theorem hpure_sigma_invariance (s : KiteSol) (p01 : Complex) :
    And (s.sigmaSol.InScope <-> s.InScope)
      (And (s.sigmaSol.E4 (starRingEnd Complex p01) = starRingEnd Complex (s.E4 p01))
        (And (e_eff (s.sigmaSol.E4 (starRingEnd Complex p01)) = e_eff (s.E4 p01))
             (s.sigmaSol.CapHolds (starRingEnd Complex p01) <-> s.CapHolds p01))) := by
  have hU : s.sigmaSol.U = starRingEnd Complex s.U := by
    unfold U sigmaSol m0 m2 m3 M4
    simp only [map_add, map_mul, Complex.conj_ofReal]
    ring
  have hE : s.sigmaSol.E4 (starRingEnd Complex p01) = starRingEnd Complex (s.E4 p01) := by
    unfold E4; rw [hU, map_mul]
  have heff : e_eff (s.sigmaSol.E4 (starRingEnd Complex p01)) = e_eff (s.E4 p01) := by
    rw [hE]; unfold e_eff
    simp only [Complex.conj_re, Complex.conj_im, abs_neg]
  have hp_iff : (starRingEnd Complex p01) ^ 3 * s.sigmaSol.y = 1 <-> p01 ^ 3 * s.y = 1 := by
    constructor
    . intro h
      have hc := congrArg (starRingEnd Complex) h
      simpa only [sigmaSol, map_mul, map_pow, map_one, starRingEnd_self_apply] using hc
    . intro h
      have hc := congrArg (starRingEnd Complex) h
      simpa only [sigmaSol, map_mul, map_pow, map_one] using hc
  refine And.intro Iff.rfl (And.intro hE (And.intro heff ?_))
  unfold CapHolds s4 m0 m2 m3 M4
  rw [heff]
  exact and_congr hp_iff Iff.rfl

/-- Exact Real Scope Center-of-Mass bounds and `1 <= 2 * M4 * s4`. -/
theorem hpure_scope_CoM_bounds (s : KiteSol) (hsc : s.InScope) :
    And (0 < s.M4)
      (And (0 < s.zc)
        (And (s.zc < s.x2)
          (And (0 < s.Z2)
            (And (s.x3 - s.x2 < s.Z3)
              (And (s.m2 * s.Z2 + s.m3 * s.Z3 = (2 / s.M4) * s.zc)
                (And (s.M3 < 2 * s.x2 / (s.x3 - s.x2))
                  (And (s.m3 < s.x2 / s.x3)
                    (And (0 < s.s4) (1 <= 2 * s.M4 * s.s4))))))))) := by
  have hx2 : 0 < s.x2 := hsc.1
  have hx23 : s.x2 < s.x3 := hsc.2.1
  have hM2 : 0 < s.M2 := hsc.2.2.1
  have hM3 : 0 < s.M3 := hsc.2.2.2.1
  have hsc_z : s.M3 * (s.x3 - s.x2) < 2 * s.x2 := hsc.2.2.2.2
  have hx3 : 0 < s.x3 := lt_trans hx2 hx23
  have hdx : 0 < s.x3 - s.x2 := sub_pos.mpr hx23
  have hM4 : 0 < s.M4 := by unfold M4; linarith
  have hzc_pos : 0 < s.zc := by unfold zc; exact div_pos (by nlinarith) hM4
  have hzc_lt : s.zc < s.x2 := by
    unfold zc
    exact r_div_lt hM4 (by unfold M4; linarith)
  have hZ2_pos : 0 < s.Z2 := by unfold Z2; linarith
  have hZ3_gt : s.x3 - s.x2 < s.Z3 := by unfold Z3; linarith
  have hcom : s.m2 * s.Z2 + s.m3 * s.Z3 = (2 / s.M4) * s.zc := by
    unfold m2 m3 Z2 Z3 zc M4
    have hM4_ne : Not (2 + s.M2 + s.M3 = 0) := ne_of_gt hM4
    field_simp [hM4_ne]; ring
  have hM3_ub : s.M3 < 2 * s.x2 / (s.x3 - s.x2) := r_lt_div hdx hsc_z
  have hm3_ub : s.m3 < s.x2 / s.x3 := by
    unfold m3
    apply r_div_lt_div hM4 hx3
    have h1 : s.M3 * s.x3 < s.M2 * s.x2 + s.M3 * s.x3 := by nlinarith
    have h2 : s.M2 * s.x2 + s.M3 * s.x3 < s.x2 * s.M4 := by unfold M4; linarith
    exact lt_trans h1 h2
  have hs4_pos : 0 < s.s4 := by
    unfold s4 m0 m2 m3
    have hm0p : 0 < 1 / s.M4 := div_pos zero_lt_one hM4
    have hm2p : 0 < s.M2 / s.M4 := div_pos hM2 hM4
    have hm3p : 0 < s.M3 / s.M4 := div_pos hM3 hM4
    nlinarith
  have h2Ms4 : 1 <= 2 * s.M4 * s.s4 := by
    have hM4_ne : Not (s.M4 = 0) := ne_of_gt hM4
    have heq : 2 * s.M4 * s.s4 = (2 + 4 * (s.M2 + s.M3) + 2 * s.M2 * s.M3) / s.M4 := by
      unfold s4 m0 m2 m3; field_simp [hM4_ne]; ring
    rw [heq, one_le_div hM4]
    unfold M4; nlinarith
  exact And.intro hM4 (And.intro hzc_pos (And.intro hzc_lt (And.intro hZ2_pos
    (And.intro hZ3_gt (And.intro hcom (And.intro hM3_ub (And.intro hm3_ub (And.intro hs4_pos h2Ms4))))))))

/-- Exact Soundness Theorem for Option B's Virial CAP Killer (`EXCL_VIRIAL_MOD`, `EXCL_VIRIAL_QU2`,
    `EXCL_SUM_MOD`, and the Global CAP Lower Bound on `norm y ^ 2 * (1 + zc * max (norm W2) (norm W3)) ^ 3`). -/
theorem hpure_cap_virial_soundness (s : KiteSol) (p01 : Complex)
    (hsc : s.InScope) (hcap : s.CapHolds p01) :
    And (s.s4 < norm (s.E4 p01))
      (And (64 * s.s4 ^ 3 < (norm s.y) ^ 2 * (norm s.Q) ^ 3)
        (And (4 * s.s4 ^ 3 < norm s.Q * (norm s.U) ^ 2)
          (And (norm s.y * s.s4 ^ 3 < (norm s.U) ^ 3)
            (And (1 < (norm s.y) ^ 2 * (1 + s.zc * max (norm s.W2) (norm s.W3)) ^ 3)
                 (1 < (norm s.y) ^ 2 * (1 + s.x2 * max (norm s.W2) (norm s.W3)) ^ 3))))) := by
  have hb := s.hpure_scope_CoM_bounds hsc
  have hM2_ne : Not ((s.M2 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.1)
  have hM3_ne : Not ((s.M3 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.2.1)
  have hvir := s.hpure_virial_E4_identities hM2_ne hM3_ne p01 hcap.1
  have hs4_pos : 0 < s.s4 := hb.2.2.2.2.2.2.2.2.1
  have hE_gt : s.s4 < norm (s.E4 p01) := by
    have h1 : s.s4 < (s.E4 p01).re - abs (s.E4 p01).im / Real.sqrt 3 := hcap.2
    have hsq3 : 0 <= abs (s.E4 p01).im / Real.sqrt 3 := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg 3)
    have hre_le : (s.E4 p01).re <= norm (s.E4 p01) := Complex.re_le_norm (s.E4 p01)
    linarith
  have hE3_gt : s.s4 ^ 3 < (norm (s.E4 p01)) ^ 3 := r_cube_lt hs4_pos hE_gt
  have hmod1 : 64 * s.s4 ^ 3 < (norm s.y) ^ 2 * (norm s.Q) ^ 3 := by
    rw [<- hvir.2.2.1]; linarith
  have hmod2 : 4 * s.s4 ^ 3 < norm s.Q * (norm s.U) ^ 2 := by
    rw [<- hvir.2.2.2.1]; linarith
  have hy_ne : Not (s.y = 0) := by
    intro h; have hc1 := hcap.1; rw [h, mul_zero] at hc1; exact zero_ne_one hc1
  have hy_pos : 0 < norm s.y := norm_pos_iff.mpr hy_ne
  have hmod3 : norm s.y * s.s4 ^ 3 < (norm s.U) ^ 3 := by
    rw [<- hvir.2.2.2.2]; exact mul_lt_mul_of_pos_left hE3_gt hy_pos
  have hM4 : 0 < s.M4 := hb.1
  have hZ2 : 0 < s.Z2 := hb.2.2.2.1
  have hZ3 : 0 < s.Z3 := lt_trans (sub_pos.mpr hsc.2.1) hb.2.2.2.2.1
  have hm2 : 0 < s.m2 := div_pos hsc.2.2.1 hM4
  have hm3 : 0 < s.m3 := div_pos hsc.2.2.2.1 hM4
  set Wm := max (norm s.W2) (norm s.W3)
  have hWm_nn : 0 <= Wm := le_trans (norm_nonneg s.W2) (le_max_left _ _)
  have hQ_ub : norm s.Q <= (2 / s.M4) * (1 + s.zc * Wm) := by
    have ht1 := norm_sub_le (((2 / s.M4 : Real) : Complex) - ((s.m2 * s.Z2 : Real) : Complex) * s.W2)
      (((s.m3 * s.Z3 : Real) : Complex) * s.W3)
    have ht2 := norm_sub_le (((2 / s.M4 : Real) : Complex)) (((s.m2 * s.Z2 : Real) : Complex) * s.W2)
    have hn0 : norm (((2 / s.M4 : Real) : Complex)) = 2 / s.M4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn2 : norm (((s.m2 * s.Z2 : Real) : Complex) * s.W2) = s.m2 * s.Z2 * norm s.W2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn3 : norm (((s.m3 * s.Z3 : Real) : Complex) * s.W3) = s.m3 * s.Z3 * norm s.W3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hw2 : norm s.W2 <= Wm := le_max_left _ _
    have hw3 : norm s.W3 <= Wm := le_max_right _ _
    have hcom := hb.2.2.2.2.2.1
    have hq_tri : norm s.Q <= 2 / s.M4 + s.m2 * s.Z2 * norm s.W2 + s.m3 * s.Z3 * norm s.W3 := by
      unfold Q
      rw [hn0, hn2] at ht2
      rw [hn3] at ht1
      linarith
    calc norm s.Q
        <= 2 / s.M4 + s.m2 * s.Z2 * norm s.W2 + s.m3 * s.Z3 * norm s.W3 := hq_tri
      _ <= 2 / s.M4 + s.m2 * s.Z2 * Wm + s.m3 * s.Z3 * Wm := by
            nlinarith [mul_pos hm2 hZ2, mul_pos hm3 hZ3]
      _ = 2 / s.M4 + (s.m2 * s.Z2 + s.m3 * s.Z3) * Wm := by ring
      _ = (2 / s.M4) * (1 + s.zc * Wm) := by rw [hcom]; ring
  have hQ3_ub : (norm s.Q) ^ 3 <= (8 / s.M4 ^ 3) * (1 + s.zc * Wm) ^ 3 := by
    have hcube := r_cube_le (norm_nonneg s.Q) hQ_ub
    have hrw : ((2 / s.M4) * (1 + s.zc * Wm)) ^ 3 = (8 / s.M4 ^ 3) * (1 + s.zc * Wm) ^ 3 := by ring
    rwa [hrw] at hcube
  have h2Ms4 : 1 <= 2 * s.M4 * s.s4 := hb.2.2.2.2.2.2.2.2.2
  have hcap_zc : 1 < (norm s.y) ^ 2 * (1 + s.zc * Wm) ^ 3 := by
    have h8 : 8 * s.M4 ^ 3 * s.s4 ^ 3 >= 1 := by
      have h1 : 1 ^ 3 <= (2 * s.M4 * s.s4) ^ 3 := r_cube_le (by norm_num) h2Ms4
      have h2 : (2 * s.M4 * s.s4) ^ 3 = 8 * s.M4 ^ 3 * s.s4 ^ 3 := by ring
      linarith
    have hstep1 : 64 * s.s4 ^ 3 < (norm s.y) ^ 2 * ((8 / s.M4 ^ 3) * (1 + s.zc * Wm) ^ 3) :=
      lt_of_lt_of_le hmod1 (mul_le_mul_of_nonneg_left hQ3_ub (sq_nonneg _))
    have hM4_3_pos : 0 < s.M4 ^ 3 := pow_pos hM4 3
    have hstep2 : 8 * s.M4 ^ 3 * s.s4 ^ 3 < (norm s.y) ^ 2 * (1 + s.zc * Wm) ^ 3 := by
      have hm := mul_lt_mul_of_pos_left hstep1 hM4_3_pos
      have hM4_ne : Not (s.M4 = 0) := ne_of_gt hM4
      have hr : s.M4 ^ 3 * ((norm s.y) ^ 2 * ((8 / s.M4 ^ 3) * (1 + s.zc * Wm) ^ 3)) =
          8 * ((norm s.y) ^ 2 * (1 + s.zc * Wm) ^ 3) := by field_simp [hM4_ne]
      rw [hr] at hm
      linarith
    linarith
  have hcap_x2 : 1 < (norm s.y) ^ 2 * (1 + s.x2 * Wm) ^ 3 := by
    have hle : 1 + s.zc * Wm <= 1 + s.x2 * Wm := by
      have hzc_lt := hb.2.2.1
      nlinarith
    have hle3 : (1 + s.zc * Wm) ^ 3 <= (1 + s.x2 * Wm) ^ 3 :=
      r_cube_le (by nlinarith [hb.2.1]) hle
    exact lt_of_lt_of_le hcap_zc (mul_le_mul_of_nonneg_left hle3 (sq_nonneg _))
  exact And.intro hE_gt (And.intro hmod1 (And.intro hmod2 (And.intro hmod3 (And.intro hcap_zc hcap_x2))))

/-! ## Section 3: Exact Global Exterior Bounds (`x2 -> inf`, `x3 -> inf`, Arbitrary `norm W3 -> inf`) -/

/-- Exact norm identity `norm (I - (x : Complex)) ^ 2 = x ^ 2 + 1`. -/
private theorem norm_I_sub_real_sq (x : Real) : norm (I - (x : Complex)) ^ 2 = x ^ 2 + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, I_re, ofReal_re, sub_im, I_im, ofReal_im]
  ring

private theorem norm_negI_sub_real_sq (x : Real) : norm (-I - (x : Complex)) ^ 2 = x ^ 2 + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, neg_re, I_re, ofReal_re, sub_im, neg_im, I_im, ofReal_im]
  ring

/-- Helper: from `v^2 * (z1 * z2) = -4`, proves `norm (z1 * v^3) * Real.sqrt (norm z1 * norm z2 ^ 3) = 8`. -/
private theorem norm_z1_vcube_bound {v z1 z2 : Complex} (h : v ^ 2 * (z1 * z2) = -4) :
    (norm (z1 * v ^ 3)) ^ 2 * (norm z1 * (norm z2) ^ 3) = 64 := by
  have hn := congrArg norm h
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_ofNat] at hn
  calc (norm (z1 * v ^ 3)) ^ 2 * (norm z1 * (norm z2) ^ 3)
      = ((norm v) ^ 2 * (norm z1 * norm z2)) ^ 3 := by rw [norm_mul, norm_pow]; ring
    _ = 4 ^ 3 := by rw [hn]
    _ = 64 := by norm_num

/-- Universal `e`-free upper bound on `norm y` at large `x2`:
    For ALL `0 < x2 < x3`, ANY `M2, M3 > 0`, ANY `x3 - x2 > 0`, ANY `W2 - W3`, if
    `delta <= min (norm (W2 - I), norm (W2 + I), norm (W3 - I), norm (W3 + I))`, then
    `norm y ^ 2 * x2 ^ 3 * delta ^ 3 <= 64` (sharp on the light-pair limit `y = 1, delta = 4 / x2`!). -/
theorem hpure_global_y_upper_bound_x2 (s : KiteSol) (hsc : s.InScope) (delta : Real) (hdel : 0 < delta)
    (hW2p : delta <= norm (s.W2 - I)) (hW2m : delta <= norm (s.W2 + I))
    (hW3p : delta <= norm (s.W3 - I)) (hW3m : delta <= norm (s.W3 + I)) :
    (norm s.y) ^ 2 * s.x2 ^ 3 * delta ^ 3 <= 64 := by
  have hb := s.hpure_scope_CoM_bounds hsc
  have hM2_ne : Not ((s.M2 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.1)
  have hM3_ne : Not ((s.M3 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.2.1)
  have hef := (s.hpure_efree_identities hM2_ne hM3_ne).1
  have hx2 : 0 < s.x2 := hsc.1
  have hx3 : 0 < s.x3 := lt_trans hx2 hsc.2.1
  have hM4 : 0 < s.M4 := hb.1
  have hm2 : 0 < s.m2 := div_pos hsc.2.2.1 hM4
  have hm3 : 0 < s.m3 := div_pos hsc.2.2.2.1 hM4
  set R := 8 / Real.sqrt (s.x2 * delta ^ 3)
  have hsq_pos : 0 < Real.sqrt (s.x2 * delta ^ 3) := Real.sqrt_pos.mpr (mul_pos hx2 (pow_pos hdel 3))
  have hR_sq : R ^ 2 * (s.x2 * delta ^ 3) = 64 := by
    dsimp only [R]; rw [div_pow, Real.sq_sqrt (le_of_lt (mul_pos hx2 (pow_pos hdel 3)))]
    have hne : Not (s.x2 * delta ^ 3 = 0) := ne_of_gt (mul_pos hx2 (pow_pos hdel 3))
    field_simp [hne]; norm_num
  have hbound_pair : forall (xk : Real) (Wk vk : Complex) (sgn : Complex),
      s.x2 <= xk ->
      (norm (sgn - (xk : Complex))) ^ 2 = xk ^ 2 + 1 ->
      delta <= norm (sgn - Wk) ->
      vk ^ 2 * ((sgn - (xk : Complex)) * (sgn - Wk)) = -4 ->
      norm (((xk : Complex) - sgn) * vk ^ 3) <= R := by
    intro xk Wk vk sgn hxk hns hdw hdist
    have h64 := norm_z1_vcube_bound hdist
    have hxk_le : s.x2 <= norm (sgn - (xk : Complex)) := by
      have hsq : s.x2 ^ 2 <= (norm (sgn - (xk : Complex))) ^ 2 := by rw [hns]; nlinarith
      nlinarith [norm_nonneg (sgn - (xk : Complex))]
    have hprod_le : s.x2 * delta ^ 3 <= norm (sgn - (xk : Complex)) * (norm (sgn - Wk)) ^ 3 :=
      mul_le_mul hxk_le (r_cube_le (le_of_lt hdel) hdw) (pow_nonneg (le_of_lt hdel) 3) (norm_nonneg _)
    have hsq_le : (norm ((sgn - (xk : Complex)) * vk ^ 3)) ^ 2 <= R ^ 2 := by
      have h1 : (norm ((sgn - (xk : Complex)) * vk ^ 3)) ^ 2 * (s.x2 * delta ^ 3) <= 64 := by
        calc (norm ((sgn - (xk : Complex)) * vk ^ 3)) ^ 2 * (s.x2 * delta ^ 3)
            <= (norm ((sgn - (xk : Complex)) * vk ^ 3)) ^ 2 * (norm (sgn - (xk : Complex)) * (norm (sgn - Wk)) ^ 3) :=
                mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
          _ = 64 := h64
      have h2 : (norm ((sgn - (xk : Complex)) * vk ^ 3)) ^ 2 * (s.x2 * delta ^ 3) <= R ^ 2 * (s.x2 * delta ^ 3) := by
        rw [hR_sq]; exact h1
      exact le_of_mul_le_mul_right h2 (mul_pos hx2 (pow_pos hdel 3))
    have hneg : norm (((xk : Complex) - sgn) * vk ^ 3) = norm ((sgn - (xk : Complex)) * vk ^ 3) := by
      have : ((xk : Complex) - sgn) * vk ^ 3 = -((sgn - (xk : Complex)) * vk ^ 3) := by ring
      rw [this, norm_neg]
    rw [hneg]
    have hR_nn : 0 <= R := by dsimp only [R]; positivity
    nlinarith [norm_nonneg ((sgn - (xk : Complex)) * vk ^ 3)]
  have ha_le : norm (((s.x2 : Complex) - I) * s.a) <= R := by
    apply hbound_pair s.x2 s.W2 s.v02 I (le_refl _) (norm_I_sub_real_sq s.x2)
    . have : norm (I - s.W2) = norm (s.W2 - I) := norm_sub_rev I s.W2
      rw [this]; exact hW2p
    . exact s.hdist02
  have hb_le : norm (((s.x2 : Complex) + I) * s.b) <= R := by
    have h := hbound_pair s.x2 s.W2 s.v12 (-I) (le_refl _) (norm_negI_sub_real_sq s.x2)
      (by rw [show -I - s.W2 = -(s.W2 + I) by ring, norm_neg]; exact hW2m)
      s.hdist12
    have heq : ((s.x2 : Complex) + I) * s.b = ((s.x2 : Complex) - (-I)) * s.v12 ^ 3 := by unfold b; ring
    rw [heq]; exact h
  have hc_le : norm (((s.x3 : Complex) - I) * s.c) <= R := by
    apply hbound_pair s.x3 s.W3 s.v03 I (le_of_lt hsc.2.1) (norm_I_sub_real_sq s.x3)
    . have : norm (I - s.W3) = norm (s.W3 - I) := norm_sub_rev I s.W3
      rw [this]; exact hW3p
    . exact s.hdist03
  have hd_le : norm (((s.x3 : Complex) + I) * s.d) <= R := by
    have h := hbound_pair s.x3 s.W3 s.v13 (-I) (le_of_lt hsc.2.1) (norm_negI_sub_real_sq s.x3)
      (by rw [show -I - s.W3 = -(s.W3 + I) by ring, norm_neg]; exact hW3m)
      s.hdist13
    have heq : ((s.x3 : Complex) + I) * s.d = ((s.x3 : Complex) - (-I)) * s.v13 ^ 3 := by unfold d; ring
    rw [heq]; exact h
  have hnorm_ef := congrArg norm hef
  have hlhs_n : norm (2 * s.y * (s.zc : Complex)) = 2 * norm s.y * s.zc := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hb.2.1)]
  have hrhs_le :
      norm ((s.m2 : Complex) * (((s.x2 : Complex) - I) * s.a + ((s.x2 : Complex) + I) * s.b) +
            (s.m3 : Complex) * (((s.x3 : Complex) - I) * s.c + ((s.x3 : Complex) + I) * s.d)) <=
      (s.m2 + s.m3) * (2 * R) := by
    have h1 := norm_add_le
      ((s.m2 : Complex) * (((s.x2 : Complex) - I) * s.a + ((s.x2 : Complex) + I) * s.b))
      ((s.m3 : Complex) * (((s.x3 : Complex) - I) * s.c + ((s.x3 : Complex) + I) * s.d))
    have h2 : norm ((s.m2 : Complex) * (((s.x2 : Complex) - I) * s.a + ((s.x2 : Complex) + I) * s.b)) <= s.m2 * (2 * R) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm2)]
      have ht := norm_add_le (((s.x2 : Complex) - I) * s.a) (((s.x2 : Complex) + I) * s.b)
      nlinarith
    have h3 : norm ((s.m3 : Complex) * (((s.x3 : Complex) - I) * s.c + ((s.x3 : Complex) + I) * s.d)) <= s.m3 * (2 * R) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm3)]
      have ht := norm_add_le (((s.x3 : Complex) - I) * s.c) (((s.x3 : Complex) + I) * s.d)
      nlinarith
    linarith
  have hzc_ge : (s.m2 + s.m3) * s.x2 <= s.zc := by
    unfold m2 m3 zc
    have hM4_ne : Not (s.M4 = 0) := ne_of_gt hM4
    have heq : (s.M2 / s.M4 + s.M3 / s.M4) * s.x2 = (s.M2 * s.x2 + s.M3 * s.x2) / s.M4 := by
      field_simp [hM4_ne]
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith [hsc.2.1, hsc.2.2.2.1]) (le_of_lt hM4)
  have hy_x2_le : norm s.y * s.x2 <= R := by
    have h1 : 2 * norm s.y * ((s.m2 + s.m3) * s.x2) <= 2 * norm s.y * s.zc :=
      mul_le_mul_of_nonneg_left hzc_ge (by positivity)
    have h2 : 2 * norm s.y * s.zc <= (s.m2 + s.m3) * (2 * R) := by
      rw [<- hlhs_n, hnorm_ef]; exact hrhs_le
    have h3 : (2 * (s.m2 + s.m3)) * (norm s.y * s.x2) <= (2 * (s.m2 + s.m3)) * R := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hsq : (norm s.y * s.x2) ^ 2 <= R ^ 2 :=
    r_sq_le (by positivity) hy_x2_le
  calc (norm s.y) ^ 2 * s.x2 ^ 3 * delta ^ 3
      = (norm s.y * s.x2) ^ 2 * (s.x2 * delta ^ 3) := by ring
    _ <= R ^ 2 * (s.x2 * delta ^ 3) := mul_le_mul_of_nonneg_right hsq (le_of_lt (mul_pos hx2 (pow_pos hdel 3)))
    _ = 64 := hR_sq

/-- Exact body-3 `Z`-force-balance upper bound on `norm y`:
    `norm y ^ 2 * (x3 - x2) ^ 3 * delta ^ 3 < 64` whenever `delta <= min (norm (W3-I), norm (W3+I), norm (W3-W2))`. -/
theorem hpure_global_y_upper_bound_x3 (s : KiteSol) (hsc : s.InScope) (delta : Real) (hdel : 0 < delta)
    (hW3p : delta <= norm (s.W3 - I)) (hW3m : delta <= norm (s.W3 + I))
    (hW32 : delta <= norm (s.W3 - s.W2)) :
    (norm s.y) ^ 2 * (s.x3 - s.x2) ^ 3 * delta ^ 3 < 64 := by
  have hb := s.hpure_scope_CoM_bounds hsc
  have hM2_ne : Not ((s.M2 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.1)
  have hM3_ne : Not ((s.M3 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.2.1)
  have hz3 := (s.hpure_Z_force_balance hM2_ne hM3_ne).2.2.2
  have hdx : 0 < s.x3 - s.x2 := sub_pos.mpr hsc.2.1
  have hM4 : 0 < s.M4 := hb.1
  have hm0 : 0 < s.m0 := div_pos zero_lt_one hM4
  have hm2 : 0 < s.m2 := div_pos hsc.2.2.1 hM4
  have hm3 : 0 < s.m3 := div_pos hsc.2.2.2.1 hM4
  have hwt_lt : 2 * s.m0 + s.m2 < 1 := by
    unfold m0 m2
    rw [show 2 * (1 / s.M4) + s.M2 / s.M4 = (2 + s.M2) / s.M4 by ring]
    exact r_div_lt hM4 (by unfold M4; linarith [hsc.2.2.2.1])
  set R := 8 / Real.sqrt ((s.x3 - s.x2) * delta ^ 3)
  have hR_pos : 0 < R := div_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hdx (pow_pos hdel 3)))
  have hR_sq : R ^ 2 * ((s.x3 - s.x2) * delta ^ 3) = 64 := by
    dsimp only [R]; rw [div_pow, Real.sq_sqrt (le_of_lt (mul_pos hdx (pow_pos hdel 3)))]
    have hne : Not ((s.x3 - s.x2) * delta ^ 3 = 0) := ne_of_gt (mul_pos hdx (pow_pos hdel 3))
    field_simp [hne]; norm_num
  have hterm : forall (z1 z2 vk : Complex),
      s.x3 - s.x2 <= norm z1 -> delta <= norm z2 -> vk ^ 2 * (z1 * z2) = -4 ->
      norm (z1 * vk ^ 3) <= R := by
    intro z1 z2 vk hz1 hz2 hdist
    have h64 := norm_z1_vcube_bound hdist
    have hpr : (s.x3 - s.x2) * delta ^ 3 <= norm z1 * (norm z2) ^ 3 :=
      mul_le_mul hz1 (r_cube_le (le_of_lt hdel) hz2) (pow_nonneg (le_of_lt hdel) 3) (norm_nonneg _)
    have hsq_le : (norm (z1 * vk ^ 3)) ^ 2 <= R ^ 2 := by
      have h1 : (norm (z1 * vk ^ 3)) ^ 2 * ((s.x3 - s.x2) * delta ^ 3) <= R ^ 2 * ((s.x3 - s.x2) * delta ^ 3) := by
        rw [hR_sq]
        exact le_trans (mul_le_mul_of_nonneg_left hpr (sq_nonneg _)) (le_of_eq h64)
      exact le_of_mul_le_mul_right h1 (mul_pos hdx (pow_pos hdel 3))
    nlinarith [norm_nonneg (z1 * vk ^ 3)]
  have hx3_ge_dx : s.x3 - s.x2 <= s.x3 := by linarith [hsc.1]
  have hc_le : norm (((s.x3 : Complex) - I) * s.c) <= R := by
    have h := hterm (I - (s.x3 : Complex)) (I - s.W3) s.v03
      (by have hns := norm_I_sub_real_sq s.x3; nlinarith [norm_nonneg (I - (s.x3 : Complex)), hsc.1])
      (by rw [norm_sub_rev]; exact hW3p) s.hdist03
    have hneg : ((s.x3 : Complex) - I) * s.c = -((I - (s.x3 : Complex)) * s.v03 ^ 3) := by unfold c; ring
    rw [hneg, norm_neg]; exact h
  have hd_le : norm (((s.x3 : Complex) + I) * s.d) <= R := by
    have h := hterm (-I - (s.x3 : Complex)) (-I - s.W3) s.v13
      (by have hns := norm_negI_sub_real_sq s.x3; nlinarith [norm_nonneg (-I - (s.x3 : Complex)), hsc.1])
      (by rw [show -I - s.W3 = -(s.W3 + I) by ring, norm_neg]; exact hW3m) s.hdist13
    have hneg : ((s.x3 : Complex) + I) * s.d = -((-I - (s.x3 : Complex)) * s.v13 ^ 3) := by unfold d; ring
    rw [hneg, norm_neg]; exact h
  have he_le : norm (((s.x3 : Complex) - (s.x2 : Complex)) * s.e) <= R := by
    have h := hterm ((s.x2 : Complex) - (s.x3 : Complex)) (s.W2 - s.W3) s.v23
      (by rw [show (s.x2 : Complex) - (s.x3 : Complex) = -(((s.x3 - s.x2 : Real) : Complex)) by push_cast; ring,
              norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hdx)])
      (by rw [norm_sub_rev]; exact hW32) s.hdist23
    have hneg : ((s.x3 : Complex) - (s.x2 : Complex)) * s.e = -(((s.x2 : Complex) - (s.x3 : Complex)) * s.v23 ^ 3) := by
      unfold e; ring
    rw [hneg, norm_neg]; exact h
  have hrhs_n : norm (s.y * ((s.x3 : Complex) - (s.zc : Complex))) = norm s.y * s.Z3 := by
    rw [norm_mul, show (s.x3 : Complex) - (s.zc : Complex) = ((s.Z3 : Real) : Complex) by unfold Z3; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_trans hdx hb.2.2.2.2.1))]
  have hnorm_z3 := congrArg norm hz3
  have hyZ3_lt : norm s.y * (s.x3 - s.x2) < R := by
    have h1 : norm s.y * (s.x3 - s.x2) <= norm s.y * s.Z3 :=
      mul_le_mul_of_nonneg_left (le_of_lt hb.2.2.2.2.1) (norm_nonneg _)
    have h2 : norm s.y * s.Z3 <= (2 * s.m0 + s.m2) * R := by
      rw [<- hrhs_n, <- hnorm_z3]
      have ht1 := norm_add_le ((s.m0 : Complex) * ((s.x3 : Complex) - I) * s.c + (s.m0 : Complex) * ((s.x3 : Complex) + I) * s.d)
        ((s.m2 : Complex) * ((s.x3 : Complex) - (s.x2 : Complex)) * s.e)
      have ht2 := norm_add_le ((s.m0 : Complex) * ((s.x3 : Complex) - I) * s.c) ((s.m0 : Complex) * ((s.x3 : Complex) + I) * s.d)
      have hnc : norm ((s.m0 : Complex) * ((s.x3 : Complex) - I) * s.c) <= s.m0 * R := by
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm0)]; nlinarith
      have hnd : norm ((s.m0 : Complex) * ((s.x3 : Complex) + I) * s.d) <= s.m0 * R := by
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm0)]; nlinarith
      have hne : norm ((s.m2 : Complex) * ((s.x3 : Complex) - (s.x2 : Complex)) * s.e) <= s.m2 * R := by
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm2)]; nlinarith
      linarith
    have h3 : (2 * s.m0 + s.m2) * R < 1 * R := mul_lt_mul_of_pos_right hwt_lt hR_pos
    linarith
  have hsq : (norm s.y * (s.x3 - s.x2)) ^ 2 < R ^ 2 :=
    r_sq_lt (by positivity) hyZ3_lt
  calc (norm s.y) ^ 2 * (s.x3 - s.x2) ^ 3 * delta ^ 3
      = (norm s.y * (s.x3 - s.x2)) ^ 2 * ((s.x3 - s.x2) * delta ^ 3) := by ring
    _ < R ^ 2 * ((s.x3 - s.x2) * delta ^ 3) := mul_lt_mul_of_pos_right hsq (mul_pos hdx (pow_pos hdel 3))
    _ = 64 := hR_sq

/-- Exact body-3 `W`-force-balance upper bound on `norm y * norm (W3 - wc)`:
    `norm y ^ 2 * norm (W3 - wc) ^ 2 * (x3 - x2) ^ 3 * delta < 64`. -/
theorem hpure_global_W3_upper_bound_x3 (s : KiteSol) (hsc : s.InScope) (delta : Real) (hdel : 0 < delta)
    (hW3p : delta <= norm (s.W3 - I)) (hW3m : delta <= norm (s.W3 + I))
    (hW32 : delta <= norm (s.W3 - s.W2)) :
    (norm s.y) ^ 2 * (norm (s.W3 - s.wc)) ^ 2 * (s.x3 - s.x2) ^ 3 * delta < 64 := by
  have hb := s.hpure_scope_CoM_bounds hsc
  have hM2_ne : Not ((s.M2 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.1)
  have hM3_ne : Not ((s.M3 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.2.1)
  have hw3 := (s.hpure_W_force_balance hM2_ne hM3_ne).2.2.2
  have hdx : 0 < s.x3 - s.x2 := sub_pos.mpr hsc.2.1
  have hM4 : 0 < s.M4 := hb.1
  have hm0 : 0 < s.m0 := div_pos zero_lt_one hM4
  have hm2 : 0 < s.m2 := div_pos hsc.2.2.1 hM4
  have hwt_lt : 2 * s.m0 + s.m2 < 1 := by
    unfold m0 m2
    rw [show 2 * (1 / s.M4) + s.M2 / s.M4 = (2 + s.M2) / s.M4 by ring]
    exact r_div_lt hM4 (by unfold M4; linarith [hsc.2.2.2.1])
  set R := 8 / Real.sqrt ((s.x3 - s.x2) ^ 3 * delta)
  have hR_pos : 0 < R := div_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (pow_pos hdx 3) hdel))
  have hR_sq : R ^ 2 * ((s.x3 - s.x2) ^ 3 * delta) = 64 := by
    dsimp only [R]; rw [div_pow, Real.sq_sqrt (le_of_lt (mul_pos (pow_pos hdx 3) hdel))]
    have hne : Not ((s.x3 - s.x2) ^ 3 * delta = 0) := ne_of_gt (mul_pos (pow_pos hdx 3) hdel)
    field_simp [hne]; norm_num
  have hterm_w : forall (z1 z2 vk : Complex),
      s.x3 - s.x2 <= norm z1 -> delta <= norm z2 -> vk ^ 2 * (z1 * z2) = -4 ->
      norm (z2 * vk ^ 3) <= R := by
    intro z1 z2 vk hz1 hz2 hdist
    have hdist' : vk ^ 2 * (z2 * z1) = -4 := by linear_combination hdist
    have h64 := norm_z1_vcube_bound hdist'
    have hpr : (s.x3 - s.x2) ^ 3 * delta <= norm z2 * (norm z1) ^ 3 := by
      rw [mul_comm ((s.x3 - s.x2) ^ 3) delta]
      exact mul_le_mul hz2 (r_cube_le (le_of_lt hdx) hz1) (pow_nonneg (le_of_lt hdx) 3) (norm_nonneg _)
    have hsq_le : (norm (z2 * vk ^ 3)) ^ 2 <= R ^ 2 := by
      have h1 : (norm (z2 * vk ^ 3)) ^ 2 * ((s.x3 - s.x2) ^ 3 * delta) <= R ^ 2 * ((s.x3 - s.x2) ^ 3 * delta) := by
        rw [hR_sq]
        exact le_trans (mul_le_mul_of_nonneg_left hpr (sq_nonneg _)) (le_of_eq h64)
      exact le_of_mul_le_mul_right h1 (mul_pos (pow_pos hdx 3) hdel)
    nlinarith [norm_nonneg (z2 * vk ^ 3)]
  have hc_le : norm ((s.W3 - I) * s.c) <= R := by
    have h := hterm_w (I - (s.x3 : Complex)) (I - s.W3) s.v03
      (by have hns := norm_I_sub_real_sq s.x3; nlinarith [norm_nonneg (I - (s.x3 : Complex)), hsc.1])
      (by rw [norm_sub_rev]; exact hW3p) s.hdist03
    have hneg : (s.W3 - I) * s.c = -((I - s.W3) * s.v03 ^ 3) := by unfold c; ring
    rw [hneg, norm_neg]; exact h
  have hd_le : norm ((s.W3 + I) * s.d) <= R := by
    have h := hterm_w (-I - (s.x3 : Complex)) (-I - s.W3) s.v13
      (by have hns := norm_negI_sub_real_sq s.x3; nlinarith [norm_nonneg (-I - (s.x3 : Complex)), hsc.1])
      (by rw [show -I - s.W3 = -(s.W3 + I) by ring, norm_neg]; exact hW3m) s.hdist13
    have hneg : (s.W3 + I) * s.d = -((-I - s.W3) * s.v13 ^ 3) := by unfold d; ring
    rw [hneg, norm_neg]; exact h
  have he_le : norm ((s.W3 - s.W2) * s.e) <= R := by
    have h := hterm_w ((s.x2 : Complex) - (s.x3 : Complex)) (s.W2 - s.W3) s.v23
      (by rw [show (s.x2 : Complex) - (s.x3 : Complex) = -(((s.x3 - s.x2 : Real) : Complex)) by push_cast; ring,
              norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hdx)])
      (by rw [norm_sub_rev]; exact hW32) s.hdist23
    have hneg : (s.W3 - s.W2) * s.e = -((s.W2 - s.W3) * s.v23 ^ 3) := by unfold e; ring
    rw [hneg, norm_neg]; exact h
  have hnorm_w3 := congrArg norm hw3
  have hyW_lt : norm s.y * norm (s.W3 - s.wc) < R := by
    have h2 : norm s.y * norm (s.W3 - s.wc) <= (2 * s.m0 + s.m2) * R := by
      rw [<- norm_mul, <- hnorm_w3]
      have ht1 := norm_add_le ((s.m0 : Complex) * (s.W3 - I) * s.c + (s.m0 : Complex) * (s.W3 + I) * s.d)
        ((s.m2 : Complex) * (s.W3 - s.W2) * s.e)
      have ht2 := norm_add_le ((s.m0 : Complex) * (s.W3 - I) * s.c) ((s.m0 : Complex) * (s.W3 + I) * s.d)
      have hnc : norm ((s.m0 : Complex) * (s.W3 - I) * s.c) <= s.m0 * R := by
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm0)]; nlinarith
      have hnd : norm ((s.m0 : Complex) * (s.W3 + I) * s.d) <= s.m0 * R := by
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm0)]; nlinarith
      have hne : norm ((s.m2 : Complex) * (s.W3 - s.W2) * s.e) <= s.m2 * R := by
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm2)]; nlinarith
      linarith
    have h3 : (2 * s.m0 + s.m2) * R < 1 * R := mul_lt_mul_of_pos_right hwt_lt hR_pos
    linarith
  have hsq : (norm s.y * norm (s.W3 - s.wc)) ^ 2 < R ^ 2 :=
    r_sq_lt (by positivity) hyW_lt
  calc (norm s.y) ^ 2 * (norm (s.W3 - s.wc)) ^ 2 * (s.x3 - s.x2) ^ 3 * delta
      = (norm s.y * norm (s.W3 - s.wc)) ^ 2 * ((s.x3 - s.x2) ^ 3 * delta) := by ring
    _ < R ^ 2 * ((s.x3 - s.x2) ^ 3 * delta) := mul_lt_mul_of_pos_right hsq (mul_pos (pow_pos hdx 3) hdel)
    _ = 64 := hR_sq

/-- Global Exterior Exclusion Theorem 1 (Bounded `W`, Large `x3`):
    Whenever `max (norm W2) (norm W3) <= Wmax`, `delta <= min (norm (W3-I), norm (W3+I), norm (W3-W2))`,
    and `(x3 - x2) * delta >= 4 * (1 + x2 * Wmax)`, NO in-scope CAP-holding solution exists! -/
theorem hpure_exterior_x3_bounded_W_exclusion (s : KiteSol) (p01 : Complex)
    (hsc : s.InScope) (hcap : s.CapHolds p01)
    (delta Wmax : Real) (hdel : 0 < delta)
    (hWmax : max (norm s.W2) (norm s.W3) <= Wmax)
    (hW3p : delta <= norm (s.W3 - I)) (hW3m : delta <= norm (s.W3 + I))
    (hW32 : delta <= norm (s.W3 - s.W2))
    (hcut : 4 * (1 + s.x2 * Wmax) <= (s.x3 - s.x2) * delta) :
    False := by
  have hlb := (s.hpure_cap_virial_soundness p01 hsc hcap).2.2.2.2.2
  have hub := s.hpure_global_y_upper_bound_x3 hsc delta hdel hW3p hW3m hW32
  have hWm_nn : 0 <= max (norm s.W2) (norm s.W3) := le_trans (norm_nonneg s.W2) (le_max_left _ _)
  have h1 : 1 + s.x2 * max (norm s.W2) (norm s.W3) <= 1 + s.x2 * Wmax := by nlinarith [hsc.1]
  have h13 : (1 + s.x2 * max (norm s.W2) (norm s.W3)) ^ 3 <= (1 + s.x2 * Wmax) ^ 3 :=
    r_cube_le (by nlinarith [hsc.1]) h1
  have hcut3 : 64 * (1 + s.x2 * Wmax) ^ 3 <= (s.x3 - s.x2) ^ 3 * delta ^ 3 := by
    have hc := r_cube_le (by nlinarith [hsc.1]) hcut
    linarith [show (4 * (1 + s.x2 * Wmax)) ^ 3 = 64 * (1 + s.x2 * Wmax) ^ 3 by ring,
              show ((s.x3 - s.x2) * delta) ^ 3 = (s.x3 - s.x2) ^ 3 * delta ^ 3 by ring]
  have hA : 64 < (norm s.y) ^ 2 * ((s.x3 - s.x2) ^ 3 * delta ^ 3) := by
    calc 64 = 64 * 1 := by ring
      _ < 64 * ((norm s.y) ^ 2 * (1 + s.x2 * max (norm s.W2) (norm s.W3)) ^ 3) := by linarith
      _ <= (norm s.y) ^ 2 * (64 * (1 + s.x2 * Wmax) ^ 3) := by nlinarith [sq_nonneg (norm s.y)]
      _ <= (norm s.y) ^ 2 * ((s.x3 - s.x2) ^ 3 * delta ^ 3) := mul_le_mul_of_nonneg_left hcut3 (sq_nonneg _)
  linarith

/-- Global Exterior Exclusion Theorem 2 (Unbounded `norm W3 -> inf`, Large `x3`, ZERO `delta` assumption!):
    Whenever `norm W3 >= max 2 (2 * norm W2)` and `x3 - x2 >= 13 * (1 / 2 + x2)`,
    NO in-scope CAP-holding solution exists for arbitrarily large `norm W3 -> inf` (`norm W3` cancels!). -/
theorem hpure_exterior_x3_large_W3_exclusion (s : KiteSol) (p01 : Complex)
    (hsc : s.InScope) (hcap : s.CapHolds p01)
    (hW3_2 : 2 <= norm s.W3) (hW3_W2 : 2 * norm s.W2 <= norm s.W3)
    (hcut : 13 * (1 / 2 + s.x2) <= s.x3 - s.x2) :
    False := by
  have hb := s.hpure_scope_CoM_bounds hsc
  have hlb := (s.hpure_cap_virial_soundness p01 hsc hcap).2.2.2.2.2
  have hM4 : 0 < s.M4 := hb.1
  have hm2 : 0 < s.m2 := div_pos hsc.2.2.1 hM4
  have hm3 : 0 < s.m3 := div_pos hsc.2.2.2.1 hM4
  have hm2_le : s.m2 <= 1 := by unfold m2; exact r_div_le hM4 (by unfold M4; linarith [hsc.2.2.2.1])
  have hm3_lt : s.m3 < 1 / 4 := by
    have hx3_pos : 0 < s.x3 := lt_trans hsc.1 hsc.2.1
    have h1 : s.x2 / s.x3 <= 1 / 4 := r_div_le_div hx3_pos (by norm_num) (by linarith)
    exact lt_of_lt_of_le hb.2.2.2.2.2.2.2.1 h1
  -- Lower bound on norm (W3 - wc) >= (1/4) * norm W3:
  have hwc_le : norm s.wc <= (3 / 4) * norm s.W3 := by
    unfold wc
    have ht := norm_add_le ((s.m2 : Complex) * s.W2) ((s.m3 : Complex) * s.W3)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hm2), Real.norm_of_nonneg (le_of_lt hm3)] at ht
    nlinarith [norm_nonneg s.W2, norm_nonneg s.W3]
  have hW3_wc : (1 / 4) * norm s.W3 <= norm (s.W3 - s.wc) := by
    have htri := norm_sub_norm_le s.W3 s.wc
    linarith
  -- delta := norm W3 / 2 satisfies all 3 lower bounds automatically!
  set delta := norm s.W3 / 2
  have hdel_pos : 0 < delta := by dsimp only [delta]; linarith
  have hW3p : delta <= norm (s.W3 - I) := by
    have htri := norm_sub_norm_le s.W3 I; rw [Complex.norm_I] at htri; dsimp only [delta]; linarith
  have hW3m : delta <= norm (s.W3 + I) := by
    have htri := norm_sub_norm_le s.W3 (-I); rw [sub_neg_eq_add, norm_neg, Complex.norm_I] at htri; dsimp only [delta]; linarith
  have hW32 : delta <= norm (s.W3 - s.W2) := by
    have htri := norm_sub_norm_le s.W3 s.W2; dsimp only [delta]; linarith
  have hub := s.hpure_global_W3_upper_bound_x3 hsc delta hdel_pos hW3p hW3m hW32
  -- Plug hW3_wc and delta = norm W3 / 2 into hub -> norm y ^ 2 * norm W3 ^ 3 * (x3 - x2) ^ 3 < 2048!
  have hub2 : (norm s.y) ^ 2 * (norm s.W3) ^ 3 * (s.x3 - s.x2) ^ 3 < 2048 := by
    have hdx_pos : 0 < s.x3 - s.x2 := sub_pos.mpr hsc.2.1
    have hsq : ((1 / 4) * norm s.W3) ^ 2 <= (norm (s.W3 - s.wc)) ^ 2 :=
      r_sq_le (by linarith) hW3_wc
    have hstep : (norm s.y) ^ 2 * ((1 / 4) * norm s.W3) ^ 2 * (s.x3 - s.x2) ^ 3 * (norm s.W3 / 2) < 64 := by
      have hdx3 : 0 <= (s.x3 - s.x2) ^ 3 * (norm s.W3 / 2) := by positivity
      have hle : (norm s.y) ^ 2 * ((1 / 4) * norm s.W3) ^ 2 * ((s.x3 - s.x2) ^ 3 * (norm s.W3 / 2)) <=
          (norm s.y) ^ 2 * (norm (s.W3 - s.wc)) ^ 2 * ((s.x3 - s.x2) ^ 3 * (norm s.W3 / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) hdx3
      dsimp only [delta] at hub
      linarith
    linarith
  -- Compare with Virial CAP lower bound: max(norm W2, norm W3) = norm W3, 1 + x2*norm W3 <= (1/2 + x2)*norm W3!
  have hmax_eq : max (norm s.W2) (norm s.W3) = norm s.W3 := max_eq_right (by linarith [norm_nonneg s.W2])
  rw [hmax_eq] at hlb
  have hlin : 1 + s.x2 * norm s.W3 <= (1 / 2 + s.x2) * norm s.W3 := by nlinarith
  have hlin3 : (1 + s.x2 * norm s.W3) ^ 3 <= (1 / 2 + s.x2) ^ 3 * (norm s.W3) ^ 3 := by
    have hc := r_cube_le (by nlinarith [hsc.1]) hlin
    linarith [show ((1 / 2 + s.x2) * norm s.W3) ^ 3 = (1 / 2 + s.x2) ^ 3 * (norm s.W3) ^ 3 by ring]
  have hcut3 : 2197 * (1 / 2 + s.x2) ^ 3 <= (s.x3 - s.x2) ^ 3 := by
    have hc := r_cube_le (by linarith [hsc.1]) hcut
    linarith [show (13 * (1 / 2 + s.x2)) ^ 3 = 2197 * (1 / 2 + s.x2) ^ 3 by ring]
  have hA : 2197 < (norm s.y) ^ 2 * (norm s.W3) ^ 3 * (s.x3 - s.x2) ^ 3 := by
    have h1 : 1 < (norm s.y) ^ 2 * ((1 / 2 + s.x2) ^ 3 * (norm s.W3) ^ 3) :=
      lt_of_lt_of_le hlb (mul_le_mul_of_nonneg_left hlin3 (sq_nonneg _))
    calc 2197 = 2197 * 1 := by ring
      _ < 2197 * ((norm s.y) ^ 2 * ((1 / 2 + s.x2) ^ 3 * (norm s.W3) ^ 3)) := by linarith
      _ = (norm s.y) ^ 2 * (norm s.W3) ^ 3 * (2197 * (1 / 2 + s.x2) ^ 3) := by ring
      _ <= (norm s.y) ^ 2 * (norm s.W3) ^ 3 * (s.x3 - s.x2) ^ 3 :=
          mul_le_mul_of_nonneg_left hcut3 (by positivity)
  linarith

/-- Global Large-`x2` Heavy-Body Forcing Theorem (uses ONLY `e`-free identities, independent of `x3 - x2` and `W2 - W3`!):
    For ALL in-scope solutions with `delta <= min (norm (W2-I), norm (W2+I), norm (W3-I), norm (W3+I))`:
    `2 / M4 <= (8 / Real.sqrt (x2 * delta ^ 3)) * (1 / x2 + 1)`.
    In particular, whenever `x2 >= 1` and `x2 * delta ^ 3 > 256`, `2 / M4 < 1`, forcing `M2 + M3 > 0` large
    (excluding both the light-pair regime `y -> 1` and intermediate masses globally at large `x2`!). -/
theorem hpure_exterior_x2_heavy_forcing (s : KiteSol) (hsc : s.InScope) (delta : Real) (hdel : 0 < delta)
    (hW2p : delta <= norm (s.W2 - I)) (hW2m : delta <= norm (s.W2 + I))
    (hW3p : delta <= norm (s.W3 - I)) (hW3m : delta <= norm (s.W3 + I)) :
    2 / s.M4 <= (8 / Real.sqrt (s.x2 * delta ^ 3)) * (1 / s.x2 + 1) := by
  have hb := s.hpure_scope_CoM_bounds hsc
  have hM2_ne : Not ((s.M2 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.1)
  have hM3_ne : Not ((s.M3 : Complex) = 0) := by exact_mod_cast (ne_of_gt hsc.2.2.2.1)
  have hef3 := (s.hpure_efree_identities hM2_ne hM3_ne).2.2
  have hy_ub := s.hpure_global_y_upper_bound_x2 hsc delta hdel hW2p hW2m hW3p hW3m
  have hx2 : 0 < s.x2 := hsc.1
  have hM4 : 0 < s.M4 := hb.1
  have hm2 : 0 < s.m2 := div_pos hsc.2.2.1 hM4
  have hm3 : 0 < s.m3 := div_pos hsc.2.2.2.1 hM4
  have hm23_le : s.m2 + s.m3 <= 1 := by
    unfold m2 m3
    rw [show s.M2 / s.M4 + s.M3 / s.M4 = (s.M2 + s.M3) / s.M4 by ring]
    exact r_div_le hM4 (by unfold M4; linarith)
  set R := 8 / Real.sqrt (s.x2 * delta ^ 3)
  have hsq_pos : 0 < Real.sqrt (s.x2 * delta ^ 3) := Real.sqrt_pos.mpr (mul_pos hx2 (pow_pos hdel 3))
  have hR_pos : 0 < R := div_pos (by norm_num) hsq_pos
  have hR_sq : R ^ 2 * (s.x2 * delta ^ 3) = 64 := by
    dsimp only [R]; rw [div_pow, Real.sq_sqrt (le_of_lt (mul_pos hx2 (pow_pos hdel 3)))]
    have hne : Not (s.x2 * delta ^ 3 = 0) := ne_of_gt (mul_pos hx2 (pow_pos hdel 3))
    field_simp [hne]; norm_num
  have hy_le : norm s.y <= R / s.x2 := by
    have h1 : (norm s.y * s.x2) ^ 2 <= R ^ 2 := by
      have hm : (norm s.y * s.x2) ^ 2 * (s.x2 * delta ^ 3) <= R ^ 2 * (s.x2 * delta ^ 3) := by
        rw [hR_sq]; linarith [show (norm s.y * s.x2) ^ 2 * (s.x2 * delta ^ 3) = (norm s.y) ^ 2 * s.x2 ^ 3 * delta ^ 3 by ring]
      exact le_of_mul_le_mul_right hm (mul_pos hx2 (pow_pos hdel 3))
    have h2 : norm s.y * s.x2 <= R := by nlinarith [norm_nonneg s.y]
    exact r_le_div hx2 h2
  -- Notice (a + b) + I*xk*(a - b) = (1 + I*xk)*a + (1 - I*xk)*b = I*((xk - I)*a - (xk + I)*b)!
  have hbound_pair : forall (xk : Real) (Wk vk : Complex) (sgn : Complex),
      s.x2 <= xk ->
      (norm (sgn - (xk : Complex))) ^ 2 = xk ^ 2 + 1 ->
      delta <= norm (sgn - Wk) ->
      vk ^ 2 * ((sgn - (xk : Complex)) * (sgn - Wk)) = -4 ->
      norm ((sgn - (xk : Complex)) * vk ^ 3) <= R := by
    intro xk Wk vk sgn hxk hns hdw hdist
    have h64 := norm_z1_vcube_bound hdist
    have hxk_le : s.x2 <= norm (sgn - (xk : Complex)) := by
      have hsq : s.x2 ^ 2 <= (norm (sgn - (xk : Complex))) ^ 2 := by rw [hns]; nlinarith
      nlinarith [norm_nonneg (sgn - (xk : Complex))]
    have hpr : s.x2 * delta ^ 3 <= norm (sgn - (xk : Complex)) * (norm (sgn - Wk)) ^ 3 :=
      mul_le_mul hxk_le (r_cube_le (le_of_lt hdel) hdw) (pow_nonneg (le_of_lt hdel) 3) (norm_nonneg _)
    have hsq_le : (norm ((sgn - (xk : Complex)) * vk ^ 3)) ^ 2 <= R ^ 2 := by
      have h1 : (norm ((sgn - (xk : Complex)) * vk ^ 3)) ^ 2 * (s.x2 * delta ^ 3) <= R ^ 2 * (s.x2 * delta ^ 3) := by
        rw [hR_sq]
        exact le_trans (mul_le_mul_of_nonneg_left hpr (sq_nonneg _)) (le_of_eq h64)
      exact le_of_mul_le_mul_right h1 (mul_pos hx2 (pow_pos hdel 3))
    nlinarith [norm_nonneg ((sgn - (xk : Complex)) * vk ^ 3)]
  have ha_le : norm ((I - (s.x2 : Complex)) * s.a) <= R :=
    hbound_pair s.x2 s.W2 s.v02 I (le_refl _) (norm_I_sub_real_sq s.x2)
      (by rw [norm_sub_rev]; exact hW2p) s.hdist02
  have hb_le : norm ((-I - (s.x2 : Complex)) * s.b) <= R :=
    hbound_pair s.x2 s.W2 s.v12 (-I) (le_refl _) (norm_negI_sub_real_sq s.x2)
      (by rw [show -I - s.W2 = -(s.W2 + I) by ring, norm_neg]; exact hW2m) s.hdist12
  have hc_le : norm ((I - (s.x3 : Complex)) * s.c) <= R :=
    hbound_pair s.x3 s.W3 s.v03 I (le_of_lt hsc.2.1) (norm_I_sub_real_sq s.x3)
      (by rw [norm_sub_rev]; exact hW3p) s.hdist03
  have hd_le : norm ((-I - (s.x3 : Complex)) * s.d) <= R :=
    hbound_pair s.x3 s.W3 s.v13 (-I) (le_of_lt hsc.2.1) (norm_negI_sub_real_sq s.x3)
      (by rw [show -I - s.W3 = -(s.W3 + I) by ring, norm_neg]; exact hW3m) s.hdist13
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hni : norm (-I) = 1 := by rw [norm_neg, Complex.norm_I]
  have hpair2 : norm ((s.a + s.b) + I * (s.x2 : Complex) * (s.a - s.b)) <= 2 * R := by
    have heq : (s.a + s.b) + I * (s.x2 : Complex) * (s.a - s.b) =
        (-I) * ((I - (s.x2 : Complex)) * s.a) + I * ((-I - (s.x2 : Complex)) * s.b) := by
      linear_combination (s.a + s.b) * hI2
    rw [heq]
    have ht := norm_add_le ((-I) * ((I - (s.x2 : Complex)) * s.a)) (I * ((-I - (s.x2 : Complex)) * s.b))
    have hleft : norm ((-I) * ((I - (s.x2 : Complex)) * s.a)) = norm ((I - (s.x2 : Complex)) * s.a) := by
      rw [norm_mul, hni, one_mul]
    have hright : norm (I * ((-I - (s.x2 : Complex)) * s.b)) = norm ((-I - (s.x2 : Complex)) * s.b) := by
      rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  have hpair3 : norm ((s.c + s.d) + I * (s.x3 : Complex) * (s.c - s.d)) <= 2 * R := by
    have heq : (s.c + s.d) + I * (s.x3 : Complex) * (s.c - s.d) =
        (-I) * ((I - (s.x3 : Complex)) * s.c) + I * ((-I - (s.x3 : Complex)) * s.d) := by
      linear_combination (s.c + s.d) * hI2
    rw [heq]
    have ht := norm_add_le ((-I) * ((I - (s.x3 : Complex)) * s.c)) (I * ((-I - (s.x3 : Complex)) * s.d))
    have hleft : norm ((-I) * ((I - (s.x3 : Complex)) * s.c)) = norm ((I - (s.x3 : Complex)) * s.c) := by
      rw [norm_mul, hni, one_mul]
    have hright : norm (I * ((-I - (s.x3 : Complex)) * s.d)) = norm ((-I - (s.x3 : Complex)) * s.d) := by
      rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  have hdiff_le : norm (s.y - ((2 / s.M4 : Real) : Complex)) <= (s.m2 + s.m3) * R := by
    rw [hef3]
    have ht := norm_add_le
      (((s.m2 : Complex) / 2) * ((s.a + s.b) + I * (s.x2 : Complex) * (s.a - s.b)))
      (((s.m3 : Complex) / 2) * ((s.c + s.d) + I * (s.x3 : Complex) * (s.c - s.d)))
    have h2 : norm (((s.m2 : Complex) / 2) * ((s.a + s.b) + I * (s.x2 : Complex) * (s.a - s.b))) <= s.m2 * R := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm2), Complex.norm_ofNat]
      have hmul := mul_le_mul_of_nonneg_left hpair2 (div_nonneg (le_of_lt hm2) (by norm_num : (0 : Real) <= 2))
      linarith
    have h3 : norm (((s.m3 : Complex) / 2) * ((s.c + s.d) + I * (s.x3 : Complex) * (s.c - s.d))) <= s.m3 * R := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm3), Complex.norm_ofNat]
      have hmul := mul_le_mul_of_nonneg_left hpair3 (div_nonneg (le_of_lt hm3) (by norm_num : (0 : Real) <= 2))
      linarith
    linarith
  have h2M4_le : 2 / s.M4 <= norm s.y + norm (s.y - ((2 / s.M4 : Real) : Complex)) := by
    have ht := norm_sub_le s.y (s.y - ((2 / s.M4 : Real) : Complex))
    have hsub : s.y - (s.y - ((2 / s.M4 : Real) : Complex)) = ((2 / s.M4 : Real) : Complex) := by ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at ht
    exact ht
  calc 2 / s.M4
      <= norm s.y + norm (s.y - ((2 / s.M4 : Real) : Complex)) := h2M4_le
    _ <= R / s.x2 + (s.m2 + s.m3) * R := add_le_add hy_le hdiff_le
    _ <= R / s.x2 + 1 * R := by nlinarith
    _ = R * (1 / s.x2 + 1) := by ring

end KiteSol

end HpureVirialExterior

end

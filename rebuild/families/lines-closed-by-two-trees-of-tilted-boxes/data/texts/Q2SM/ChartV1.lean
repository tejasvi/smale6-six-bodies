import Q2AF.RootKV1
import RTHD1.CloseV1
import Q2SM.SetD

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.ChartV1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **CHART SML WITH THE BODIES 1 AND 2 EXCHANGED, AS A CHART OF THE TILTED TREES**

`rho2' = sigma^3`, `rho3' = 1 - mu sigma^3`, `tau = 1 - lam sigma^3`; unknowns `A = 1 / a2`, `Z = d25 / sigma`, `f = d35 / d25`, `p = d12 / d25`, `q = d23 / d25`, `z = d13 / d25`; the equation of the outer bodies is divided by `sigma^3`, so that nothing degenerates at `sigma = 0`.
* `smlP` (parameters), `fF` (six equations), `rows_alg` (they give the rows of the exchanged block), **`smlC`** (`WT1L.MixChartGP smlP`), `smlG`, **`smlL : F2NG.ChLG`**;
* `orig_alg` (the rows of the block give the six equations).
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge

noncomputable section

/-! ## the parameters -/

def smlP : ParamFam where
  rho2p x := x 0 ^ 3
  rho3p x := 1 - x 1 * x 0 ^ 3
  tauOf x := 1 - x 2 * x 0 ^ 3
  sigx x := (x 0) ^ ((1 : ℝ) / 4)
  rx x := Real.sqrt (1 - x 1 * x 0 ^ 3)
  dom x := 0 < x 0 ∧ 0 < 1 - x 1 * x 0 ^ 3
  sigx_pos x h := Real.rpow_pos_of_pos h.1 _
  rx_pos x h := Real.sqrt_pos.mpr h.2
  sigx_pow x h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.1.le, ← Real.rpow_natCast]; norm_num
  rx_sq x h := Real.sq_sqrt h.2.le
  xOf _ _ _ _ := 0
  reg _ _ _ := False
  imgOK _ _ := false
  img_sound := by intro T CB h; exact absurd h (by decide)
  missOK _ := false
  miss_sound := by intro T h; exact absurd h (by decide)

theorem sig4 (x : ℕ → ℝ) (h : smlP.dom x) : smlP.sigx x ^ 4 = x 0 := by
  show ((x 0) ^ ((1 : ℝ) / 4)) ^ 4 = x 0
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.1.le]; norm_num

/-! ## the expressions (same order of the operations as the search engine) -/

namespace X
def s : CE := .var 0
def mu : CE := .var 1
def lam : CE := .var 2
def A : CE := .var 3
def Z : CE := .var 4
def f : CE := .var 5
def p : CE := .var 6
def q : CE := .var 7
def z : CE := .var 8
def o : CE := .cst 1208925819614629174706176 0
def ks : CE := .mul (.mul s s) s
def le : CE := .mul lam ks
def c : CE := .sub o (.mul mu ks)
def tau : CE := .sub o le
def Np : CE := .sub (.cst 1208925819614629174706176 1208925819614629174706176) (.mul (.cst 0 1208925819614629174706176) le)
def Dm : CE := .add (.cst 1208925819614629174706176 (-1208925819614629174706176)) (.mul (.cst 0 1208925819614629174706176) le)
def G : CE := .sub (.add (.mul (.cst (-3626777458843887524118528) 0) mu) (.mul (.cst 3626777458843887524118528 0) (.mul (.mul mu mu) ks))) (.mul (.mul (.mul mu mu) mu) (.mul ks ks))
def A2 : CE := .mul A A
def e : CE := .add o (.mul ks A)
/-- class 2 (`true`): `U = N e`, `D = Dm`;  class 1 (`false`): `U = Dm + sigma^3 A N`, `D = N` -/
def D (cl : Bool) : CE := cond cl Dm Np
def N (cl : Bool) : CE := cond cl Np Dm
def U (cl : Bool) : CE := cond cl (.mul Np e) (.add Dm (.mul (.mul ks A) Np))
def V (cl : Bool) : CE := .mul (D cl) c
def L1 (cl : Bool) : CE := .add (.mul (.cst 2417851639229258349412352 0) (.mul lam (.sub (.cst 2417851639229258349412352 0) le))) (.mul (.mul (D cl) (D cl)) G)
def F1 (cl : Bool) : CE := cond cl
  (.add (.mul A2 (L1 true)) (.mul (.mul Np Np) (.add (.mul A2 (.add (.mul (.cst 2417851639229258349412352 0) A) (.mul ks A2))) (.mul e e))))
  (.add (.add (.mul A2 (L1 false)) (.mul A2 (.add (.mul (.cst 2417851639229258349412352 0) (.mul A (.mul Dm Np))) (.mul ks (.mul A2 (.mul Np Np)))))) (.mul (U false) (U false)))
def U2 (cl : Bool) : CE := .mul (U cl) (U cl)
def V2 (cl : Bool) : CE := .mul (V cl) (V cl)
def f2 : CE := .mul f f
def Z2 : CE := .mul Z Z
def W : CE := .mul (.mul s s) Z2
def aZ : CE := .mul A2 (.mul Z2 Z)
def F2 (cl : Bool) : CE := .add (.add (.mul aZ (U2 cl)) (U2 cl)) (.mul (.mul c (V2 cl)) (.mul (.mul f2 f) aZ))
def F3 : CE := .sub (.mul (.mul p p) (.mul (.sub A2 o) (.sub o (.mul A2 W)))) A2
def F4 (cl : Bool) : CE := .sub (.mul (.mul q q) (.mul (.sub (U2 cl) (V2 cl)) (.sub (.mul (V2 cl) f2) (U2 cl)))) (.mul (.mul (U2 cl) (V2 cl)) f2)
def F5 (cl : Bool) : CE := .sub (.mul (.mul z z) (.mul (.sub (U2 cl) (.mul A2 (V2 cl))) (.sub (.mul (.mul A2 W) (.mul (V2 cl) f2)) (U2 cl)))) (.mul (.mul A2 (U2 cl)) (.mul (V2 cl) f2))
def V4 (cl : Bool) : CE := .mul (V2 cl) (V2 cl)
def U4 (cl : Bool) : CE := .mul (U2 cl) (U2 cl)
def A4 : CE := .mul A2 A2
def F6 (cl : Bool) : CE := .sub (.sub (.mul (.mul (.mul p p) p) (.mul (.sub o (.mul A4 W)) (.mul (V4 cl) f2))) (.mul (.mul (.mul q q) q) (.sub (.mul (V4 cl) f2) (U4 cl))))
  (.mul (.mul (.mul z z) z) (.sub (U4 cl) (.mul (.mul A4 W) (.mul (V4 cl) f2))))
end X

/-- **the six equations** -/
def fF (cl : Bool) : ℕ → CE
  | 0 => X.F1 cl
  | 1 => X.F2 cl
  | 2 => X.F3
  | 3 => X.F4 cl
  | 4 => X.F5 cl
  | _ => X.F6 cl

/-! ## the algebra -/

theorem cv (a b : ℤ) : cval a b = ((a : ℝ) / (SC : ℝ) : ℝ) + ((b : ℝ) / (SC : ℝ) : ℝ) * Complex.I := by
  unfold cval; apply Complex.ext <;> simp
theorem eSC : ((SC : Int) : ℝ) = 1208925819614629174706176 := by norm_num [L8B.F1.Iv.SC]
theorem c1 : cval 1208925819614629174706176 0 = 1 := by rw [cv, eSC]; push_cast; norm_num
theorem c2 : cval 2417851639229258349412352 0 = 2 := by rw [cv, eSC]; push_cast; norm_num
theorem c3 : cval 3626777458843887524118528 0 = 3 := by rw [cv, eSC]; push_cast; norm_num
theorem cm3 : cval (-3626777458843887524118528) 0 = -3 := by rw [cv, eSC]; push_cast; norm_num
theorem cI : cval 0 1208925819614629174706176 = Complex.I := by rw [cv, eSC]; push_cast; norm_num
theorem c11 : cval 1208925819614629174706176 1208925819614629174706176 = 1 + Complex.I := by rw [cv, eSC]; push_cast; norm_num
theorem c1m : cval 1208925819614629174706176 (-1208925819614629174706176) = 1 - Complex.I := by rw [cv, eSC]; push_cast; norm_num [sub_eq_add_neg]

/-- the six equations as polynomials in `U`, `D`, `c` -/
theorem rows_alg {K c A Z f p q z U D s : ℂ} (hs : s ≠ 0) (hK : K = s ^ 3) (hA : A ≠ 0) (hZ : Z ≠ 0) (hc : c ≠ 0) (hD : D ≠ 0)
    (k1 : (A ^ 2 + K) * U ^ 2 + c ^ 3 * A ^ 2 * D ^ 2 = 0)
    (h2 : A ^ 2 * Z ^ 3 * U ^ 2 + U ^ 2 + c * (D * c) ^ 2 * (f ^ 3 * (A ^ 2 * Z ^ 3)) = 0)
    (h3 : p ^ 2 * ((A ^ 2 - 1) * (1 - A ^ 2 * (s ^ 2 * Z ^ 2))) - A ^ 2 = 0)
    (h4 : q ^ 2 * ((U ^ 2 - (D * c) ^ 2) * ((D * c) ^ 2 * f ^ 2 - U ^ 2)) - U ^ 2 * (D * c) ^ 2 * f ^ 2 = 0)
    (h5 : z ^ 2 * ((U ^ 2 - A ^ 2 * (D * c) ^ 2) * (A ^ 2 * (s ^ 2 * Z ^ 2) * ((D * c) ^ 2 * f ^ 2) - U ^ 2)) - A ^ 2 * U ^ 2 * ((D * c) ^ 2 * f ^ 2) = 0)
    (h6 : p ^ 3 * ((1 - A ^ 4 * (s ^ 2 * Z ^ 2)) * ((D * c) ^ 4 * f ^ 2)) - q ^ 3 * ((D * c) ^ 4 * f ^ 2 - U ^ 4) - z ^ 3 * (U ^ 4 - A ^ 4 * (s ^ 2 * Z ^ 2) * ((D * c) ^ 4 * f ^ 2)) = 0) :
    A ^ 2 * (U * D⁻¹) ^ 2 + K * (U * D⁻¹) ^ 2 + c ^ 3 * A ^ 2 = 0 ∧
    f ^ 3 * (A ^ 2 + K) - A ^ 2 - K * ((s * Z)⁻¹) ^ 3 = 0 ∧
    p ^ 2 * (A ^ 2 - 1) * (((s * Z)⁻¹) ^ 2 - A ^ 2) - A ^ 2 * ((s * Z)⁻¹) ^ 2 = 0 ∧
    q ^ 2 * ((U * D⁻¹) ^ 2 - c ^ 2) * (c ^ 2 * f ^ 2 - (U * D⁻¹) ^ 2) - (U * D⁻¹) ^ 2 * c ^ 2 * f ^ 2 = 0 ∧
    z ^ 2 * ((U * D⁻¹) ^ 2 - c ^ 2 * A ^ 2) * (c ^ 2 * A ^ 2 * f ^ 2 - (U * D⁻¹) ^ 2 * ((s * Z)⁻¹) ^ 2) - A ^ 2 * (U * D⁻¹) ^ 2 * ((s * Z)⁻¹) ^ 2 * c ^ 2 * f ^ 2 = 0 ∧
    c ^ 4 * p ^ 3 * (((s * Z)⁻¹) ^ 2 - A ^ 4) * f ^ 2 - q ^ 3 * (c ^ 4 * f ^ 2 - (U * D⁻¹) ^ 4) * ((s * Z)⁻¹) ^ 2 - z ^ 3 * ((U * D⁻¹) ^ 4 * ((s * Z)⁻¹) ^ 2 - c ^ 4 * A ^ 4 * f ^ 2) = 0 := by
  have hU : U ≠ 0 := by
    rintro rfl
    have : c ^ 3 * A ^ 2 * D ^ 2 = 0 := by linear_combination k1
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc) (pow_ne_zero 2 hA)) (pow_ne_zero 2 hD) this
  subst hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : A ^ 2 * (U * D⁻¹) ^ 2 + s ^ 3 * (U * D⁻¹) ^ 2 + c ^ 3 * A ^ 2 = ((A ^ 2 + s ^ 3) * U ^ 2 + c ^ 3 * A ^ 2 * D ^ 2) / D ^ 2 := by field_simp
    rw [this, k1, zero_div]
  · have : f ^ 3 * (A ^ 2 + s ^ 3) - A ^ 2 - s ^ 3 * ((s * Z)⁻¹) ^ 3 = (f ^ 3 * Z ^ 3 * ((A ^ 2 + s ^ 3) * U ^ 2 + c ^ 3 * A ^ 2 * D ^ 2) - (A ^ 2 * Z ^ 3 * U ^ 2 + U ^ 2 + c * (D * c) ^ 2 * (f ^ 3 * (A ^ 2 * Z ^ 3)))) / (Z ^ 3 * U ^ 2) := by
      field_simp <;> ring
    rw [this, k1, h2, mul_zero, sub_zero, zero_div]
  · have : p ^ 2 * (A ^ 2 - 1) * (((s * Z)⁻¹) ^ 2 - A ^ 2) - A ^ 2 * ((s * Z)⁻¹) ^ 2 = (p ^ 2 * ((A ^ 2 - 1) * (1 - A ^ 2 * (s ^ 2 * Z ^ 2))) - A ^ 2) / (s ^ 2 * Z ^ 2) := by field_simp
    rw [this, h3, zero_div]
  · have : q ^ 2 * ((U * D⁻¹) ^ 2 - c ^ 2) * (c ^ 2 * f ^ 2 - (U * D⁻¹) ^ 2) - (U * D⁻¹) ^ 2 * c ^ 2 * f ^ 2 =
        (q ^ 2 * ((U ^ 2 - (D * c) ^ 2) * ((D * c) ^ 2 * f ^ 2 - U ^ 2)) - U ^ 2 * (D * c) ^ 2 * f ^ 2) / D ^ 4 := by field_simp
    rw [this, h4, zero_div]
  · have : z ^ 2 * ((U * D⁻¹) ^ 2 - c ^ 2 * A ^ 2) * (c ^ 2 * A ^ 2 * f ^ 2 - (U * D⁻¹) ^ 2 * ((s * Z)⁻¹) ^ 2) - A ^ 2 * (U * D⁻¹) ^ 2 * ((s * Z)⁻¹) ^ 2 * c ^ 2 * f ^ 2 =
        (z ^ 2 * ((U ^ 2 - A ^ 2 * (D * c) ^ 2) * (A ^ 2 * (s ^ 2 * Z ^ 2) * ((D * c) ^ 2 * f ^ 2) - U ^ 2)) - A ^ 2 * U ^ 2 * ((D * c) ^ 2 * f ^ 2)) / (D ^ 4 * (s ^ 2 * Z ^ 2)) := by field_simp
    rw [this, h5, zero_div]
  · have : c ^ 4 * p ^ 3 * (((s * Z)⁻¹) ^ 2 - A ^ 4) * f ^ 2 - q ^ 3 * (c ^ 4 * f ^ 2 - (U * D⁻¹) ^ 4) * ((s * Z)⁻¹) ^ 2 - z ^ 3 * ((U * D⁻¹) ^ 4 * ((s * Z)⁻¹) ^ 2 - c ^ 4 * A ^ 4 * f ^ 2) =
        (p ^ 3 * ((1 - A ^ 4 * (s ^ 2 * Z ^ 2)) * ((D * c) ^ 4 * f ^ 2)) - q ^ 3 * ((D * c) ^ 4 * f ^ 2 - U ^ 4) - z ^ 3 * (U ^ 4 - A ^ 4 * (s ^ 2 * Z ^ 2) * ((D * c) ^ 4 * f ^ 2))) / (D ^ 4 * (s ^ 2 * Z ^ 2)) := by
      field_simp
    rw [this, h6, zero_div]

/-- the rows of a block give the six equations; `U = D Pv K A` -/
theorem orig_alg {K c A Z f p q z U D s R2 R3 a2 Pv e s' d12 d13 d23 : ℂ} (hs : s ≠ 0) (hK : K = s ^ 3) (hA : A ≠ 0) (hZ : Z ≠ 0) (hU : U = D * (Pv * K * A))
    (eR : K * R2 = 1) (eR3 : R3 = c * R2) (ea : a2 = A⁻¹) (ee : e = s * Z) (es : s' = f * (s * Z)) (e12 : d12 = p * (s * Z)) (e23 : d23 = q * (s * Z)) (e13 : d13 = z * (s * Z))
    (m1 : a2 ^ 2 * Pv ^ 2 + R2 * Pv ^ 2 + R3 ^ 3 * a2 ^ 2 = 0) (m2 : s' ^ 3 * (a2 ^ 2 + R2) - a2 ^ 2 - R2 * e ^ 3 = 0) (m3 : d12 ^ 2 * (a2 ^ 2 - 1) * (e ^ 2 - a2 ^ 2) - a2 ^ 2 * e ^ 2 = 0)
    (m4 : d13 ^ 2 * (Pv ^ 2 - R3 ^ 2) * (R3 ^ 2 * s' ^ 2 - Pv ^ 2) - Pv ^ 2 * R3 ^ 2 * s' ^ 2 = 0)
    (m5 : d23 ^ 2 * (Pv ^ 2 - R3 ^ 2 * a2 ^ 2) * (R3 ^ 2 * a2 ^ 2 * s' ^ 2 - Pv ^ 2 * e ^ 2) - a2 ^ 2 * Pv ^ 2 * e ^ 2 * R3 ^ 2 * s' ^ 2 = 0)
    (m6 : R3 ^ 4 * d12 ^ 3 * (e ^ 2 - a2 ^ 4) * s' ^ 2 - d13 ^ 3 * (R3 ^ 4 * s' ^ 2 - Pv ^ 4) * e ^ 2 - d23 ^ 3 * (Pv ^ 4 * e ^ 2 - R3 ^ 4 * a2 ^ 4 * s' ^ 2) = 0) :
    (A ^ 2 + K) * U ^ 2 + c ^ 3 * A ^ 2 * D ^ 2 = 0 ∧
    A ^ 2 * Z ^ 3 * U ^ 2 + U ^ 2 + c * (D * c) ^ 2 * (f ^ 3 * (A ^ 2 * Z ^ 3)) = 0 ∧
    p ^ 2 * ((A ^ 2 - 1) * (1 - A ^ 2 * (s ^ 2 * Z ^ 2))) - A ^ 2 = 0 ∧
    q ^ 2 * ((U ^ 2 - (D * c) ^ 2) * ((D * c) ^ 2 * f ^ 2 - U ^ 2)) - U ^ 2 * (D * c) ^ 2 * f ^ 2 = 0 ∧
    z ^ 2 * ((U ^ 2 - A ^ 2 * (D * c) ^ 2) * (A ^ 2 * (s ^ 2 * Z ^ 2) * ((D * c) ^ 2 * f ^ 2) - U ^ 2)) - A ^ 2 * U ^ 2 * ((D * c) ^ 2 * f ^ 2) = 0 ∧
    p ^ 3 * ((1 - A ^ 4 * (s ^ 2 * Z ^ 2)) * ((D * c) ^ 4 * f ^ 2)) - q ^ 3 * ((D * c) ^ 4 * f ^ 2 - U ^ 4) - z ^ 3 * (U ^ 4 - A ^ 4 * (s ^ 2 * Z ^ 2) * ((D * c) ^ 4 * f ^ 2)) = 0 := by
  have hK0 : K ≠ 0 := by rw [hK]; exact pow_ne_zero 3 hs
  have hR2 : R2 = K⁻¹ := by field_simp; linear_combination eR
  have hE : s * Z ≠ 0 := mul_ne_zero hs hZ
  subst eR3 ea ee es e12 e23 e13 hU
  rw [hR2] at m1 m2 m4 m5 m6
  subst hK
  have k1 : (A ^ 2 + s ^ 3) * (D * (Pv * s ^ 3 * A)) ^ 2 + c ^ 3 * A ^ 2 * D ^ 2 = 0 := by
    have : (A ^ 2 + s ^ 3) * (D * (Pv * s ^ 3 * A)) ^ 2 + c ^ 3 * A ^ 2 * D ^ 2 = D ^ 2 * (s ^ 3) ^ 3 * A ^ 4 * ((A⁻¹) ^ 2 * Pv ^ 2 + (s ^ 3)⁻¹ * Pv ^ 2 + (c * (s ^ 3)⁻¹) ^ 3 * (A⁻¹) ^ 2) := by field_simp <;> ring
    rw [this, m1, mul_zero]
  refine ⟨k1, ?_, ?_, ?_, ?_, ?_⟩
  · have : A ^ 2 * Z ^ 3 * (D * (Pv * s ^ 3 * A)) ^ 2 + (D * (Pv * s ^ 3 * A)) ^ 2 + c * (D * c) ^ 2 * (f ^ 3 * (A ^ 2 * Z ^ 3)) =
        f ^ 3 * Z ^ 3 * ((A ^ 2 + s ^ 3) * (D * (Pv * s ^ 3 * A)) ^ 2 + c ^ 3 * A ^ 2 * D ^ 2) - (D * (Pv * s ^ 3 * A)) ^ 2 * A ^ 2 * ((f * (s * Z)) ^ 3 * ((A⁻¹) ^ 2 + (s ^ 3)⁻¹) - (A⁻¹) ^ 2 - (s ^ 3)⁻¹ * (s * Z) ^ 3) := by field_simp <;> ring
    rw [this, k1, m2, mul_zero, mul_zero, sub_zero]
  · have : p ^ 2 * ((A ^ 2 - 1) * (1 - A ^ 2 * (s ^ 2 * Z ^ 2))) - A ^ 2 = A ^ 4 / (s * Z) ^ 2 * ((p * (s * Z)) ^ 2 * ((A⁻¹) ^ 2 - 1) * ((s * Z) ^ 2 - (A⁻¹) ^ 2) - (A⁻¹) ^ 2 * (s * Z) ^ 2) := by field_simp <;> ring
    rw [this, m3, mul_zero]
  · have : q ^ 2 * (((D * (Pv * s ^ 3 * A)) ^ 2 - (D * c) ^ 2) * ((D * c) ^ 2 * f ^ 2 - (D * (Pv * s ^ 3 * A)) ^ 2)) - (D * (Pv * s ^ 3 * A)) ^ 2 * (D * c) ^ 2 * f ^ 2 =
        D ^ 4 * (s ^ 3) ^ 4 * A ^ 4 / (s * Z) ^ 4 * ((q * (s * Z)) ^ 2 * (Pv ^ 2 - (c * (s ^ 3)⁻¹) ^ 2 * (A⁻¹) ^ 2) * ((c * (s ^ 3)⁻¹) ^ 2 * (A⁻¹) ^ 2 * (f * (s * Z)) ^ 2 - Pv ^ 2 * (s * Z) ^ 2) - (A⁻¹) ^ 2 * Pv ^ 2 * (s * Z) ^ 2 * (c * (s ^ 3)⁻¹) ^ 2 * (f * (s * Z)) ^ 2) := by
      field_simp <;> ring
    rw [this, m5, mul_zero]
  · have : z ^ 2 * (((D * (Pv * s ^ 3 * A)) ^ 2 - A ^ 2 * (D * c) ^ 2) * (A ^ 2 * (s ^ 2 * Z ^ 2) * ((D * c) ^ 2 * f ^ 2) - (D * (Pv * s ^ 3 * A)) ^ 2)) - A ^ 2 * (D * (Pv * s ^ 3 * A)) ^ 2 * ((D * c) ^ 2 * f ^ 2) =
        D ^ 4 * A ^ 4 * (s ^ 3) ^ 4 / (s * Z) ^ 2 * ((z * (s * Z)) ^ 2 * (Pv ^ 2 - (c * (s ^ 3)⁻¹) ^ 2) * ((c * (s ^ 3)⁻¹) ^ 2 * (f * (s * Z)) ^ 2 - Pv ^ 2) - Pv ^ 2 * (c * (s ^ 3)⁻¹) ^ 2 * (f * (s * Z)) ^ 2) := by
      field_simp <;> ring
    rw [this, m4, mul_zero]
  · have : p ^ 3 * ((1 - A ^ 4 * (s ^ 2 * Z ^ 2)) * ((D * c) ^ 4 * f ^ 2)) - q ^ 3 * ((D * c) ^ 4 * f ^ 2 - (D * (Pv * s ^ 3 * A)) ^ 4) - z ^ 3 * ((D * (Pv * s ^ 3 * A)) ^ 4 - A ^ 4 * (s ^ 2 * Z ^ 2) * ((D * c) ^ 4 * f ^ 2)) =
        -(D ^ 4 * (s ^ 3) ^ 4 * A ^ 4 / (s * Z) ^ 5) * ((c * (s ^ 3)⁻¹) ^ 4 * (p * (s * Z)) ^ 3 * ((s * Z) ^ 2 - (A⁻¹) ^ 4) * (f * (s * Z)) ^ 2 - (z * (s * Z)) ^ 3 * ((c * (s ^ 3)⁻¹) ^ 4 * (f * (s * Z)) ^ 2 - Pv ^ 4) * (s * Z) ^ 2 -
          (q * (s * Z)) ^ 3 * (Pv ^ 4 * (s * Z) ^ 2 - (c * (s ^ 3)⁻¹) ^ 4 * (A⁻¹) ^ 4 * (f * (s * Z)) ^ 2)) := by
      field_simp <;> ring
    rw [this, m6, mul_zero]

end

end Q2SM

#print axioms Q2SM.rows_alg
#print axioms Q2SM.orig_alg

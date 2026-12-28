import IRL.RealV1

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000

/-! # IRL.NBoolV1 (maker, 2026-12-25; input 3, lifts whose zero is real on the face `s = 1`): **THE DETERMINANT TEST FOR THE RATIO `n = m5 / m1` FROM 0**
Rows 2 and 3 of `IRL.det3` hold `l = m1 / m5` at most linearly; times `n` they are good at `n = 0`: `det3n = n^2 det3` (`det3n_eq`; the field `l` of `Nm` holds `n` there).
* `irB0` : the test on rectangles with `0 < n <= n1`;  `irB0_s_one` : it gives `s = 1`;  `irB0_real` : it makes the whole block real.  Standard axioms only. -/

namespace IRL

section coeff
variable {K : Type} (o : Ops K) (s : Nm K)
def E21 : K := o.ml (o.sb (cu o s.e') (cu o s.f')) (o.sb (o.ml s.B s.Z') (o.ml s.A s.X))
def L21 : K := o.sb (o.sb (o.sb (o.ad (o.ad (o.ad
  (o.ml (o.ad (o.ml s.A s.X) (o.ml s.B (o.sb o.on s.Z'))) (cu o s.Q')) (o.ml (o.ml s.X (o.sb o.on s.Z)) (qw o s))) (o.ml (o.ad (o.ml s.B s.Z) (o.ml s.A (o.sb o.on s.X'))) (cu o s.P')))
  (o.ng (o.ml (o.ml s.Z (o.sb o.on s.X)) (pw o s)))) (o.ml (o.ad s.A s.B) (cu o s.R'))) (o.ml (o.sb s.X s.Z) (rw' o s))) (o.sb o.on o.on)
def L22 : K := o.ad (o.ml (o.ml s.Z (o.sb o.on s.X)) (pa o s)) (o.ml (o.sb s.X s.Z) (ra o s))
def L23 : K := o.sb (o.ml (o.ml s.X (o.sb o.on s.Z)) (qb o s)) (o.ml (o.sb s.X s.Z) (rb o s))
/-- the second row times `n` (the field `l` holds `n`) -/
def m21n : K := o.ad (o.ml s.l (E21 o s)) (L21 o s)
def m22n : K := o.sb (o.ml s.l (o.ml (o.ml s.X s.Z) (q3 o s.e s.e'))) (L22 o s)
def m23n : K := o.sb (L23 o s) (o.ml s.l (o.ml (o.ml s.X s.Z) (q3 o s.f s.f')))
def LY : K := o.sb (Sg o s) (o.ad (o.ml (o.ad o.on s.A) (cu o s.P')) (o.ml s.B (cu o s.R')))
def kY2n : K := o.ad (LY o s) (o.ml s.l (o.sb o.on (cu o s.e')))
def kY3n : K := o.ml s.B (o.sb (cu o s.R') (cu o s.Q'))
def kPn : K := o.ml (o.sb o.on s.Y2) (o.ad o.on (o.ml s.A s.X))
def kQn : K := o.ml s.B (o.sb (o.sb o.on s.Y3) (o.ml (o.sb o.on s.Z) (o.sb o.on s.Y2)))
def kRn : K := o.ml s.B (o.sb s.Y2 s.Y3)
/-- the third row times `n` -/
def m31n : K := o.ad (o.ad (o.ad (o.ml (kPn o s) (pw o s)) (o.ml (kQn o s) (qw o s))) (o.sb (o.ml (kY2n o s) (y2w o s)) (o.ml (kRn o s) (rw' o s))))
  (o.ad (o.ml (kY3n o s) (y3w o s)) (o.ml (o.ml (o.ml s.A s.B) (o.sb o.on s.Y2)) (o.sb (cu o s.P') (cu o s.Q'))))
def m32n : K := o.sb (o.sb (o.ad (o.ml (kPn o s) (pa o s)) (o.ml (kY2n o s) (y2a o s))) (o.ml (kRn o s) (ra o s))) (o.ml s.l (o.ml s.Y2 (q3 o s.e s.e')))
def m33n : K := o.sb (o.ad (o.ml (kQn o s) (qb o s)) (o.ml (kY3n o s) (y3b o s))) (o.ml (kRn o s) (rb o s))
/-- `n^2` times the determinant -/
def det3n : K := o.ad (o.sb (o.ml (m11 o s) (o.sb (o.ml (m22n o s) (m33n o s)) (o.ml (m23n o s) (m32n o s)))) (o.ml (m12 o s) (o.sb (o.ml (m21n o s) (m33n o s)) (o.ml (m23n o s) (m31n o s)))))
  (o.ml (m13 o s) (o.sb (o.ml (m21n o s) (m32n o s)) (o.ml (m22n o s) (m31n o s))))
end coeff

noncomputable section
open ComplexConjugate

theorem det3n_eq {A B l n : ℝ} {X Z e f P Q R Y2 Y3 : ℂ} (h : (n : ℂ) * (l : ℂ) = 1) :
    det3n oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) ^ 2 * det3 oC (nm A B l X Z e f P Q R Y2 Y3) := by
  have e21 : m21n oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * m21 oC (nm A B l X Z e f P Q R Y2 Y3) := by
    show (n : ℂ) * E21 oC (nm A B l X Z e f P Q R Y2 Y3) + L21 oC (nm A B l X Z e f P Q R Y2 Y3) = (n : ℂ) * (E21 oC (nm A B l X Z e f P Q R Y2 Y3) + (l : ℂ) * L21 oC (nm A B l X Z e f P Q R Y2 Y3))
    linear_combination (-(L21 oC (nm A B l X Z e f P Q R Y2 Y3))) * h
  have e22 : m22n oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * m22 oC (nm A B l X Z e f P Q R Y2 Y3) := by
    show (n : ℂ) * (X * Z * q3 oC e (conj e)) - L22 oC (nm A B l X Z e f P Q R Y2 Y3) = (n : ℂ) * (X * Z * q3 oC e (conj e) - (l : ℂ) * L22 oC (nm A B l X Z e f P Q R Y2 Y3))
    linear_combination (L22 oC (nm A B l X Z e f P Q R Y2 Y3)) * h
  have e23 : m23n oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * m23 oC (nm A B l X Z e f P Q R Y2 Y3) := by
    show L23 oC (nm A B l X Z e f P Q R Y2 Y3) - (n : ℂ) * (X * Z * q3 oC f (conj f)) = (n : ℂ) * ((l : ℂ) * L23 oC (nm A B l X Z e f P Q R Y2 Y3) - X * Z * q3 oC f (conj f))
    linear_combination (-(L23 oC (nm A B l X Z e f P Q R Y2 Y3))) * h
  have kP' : kPn oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * kP oC (nm A B l X Z e f P Q R Y2 Y3) := by
    show (1 - Y2) * (1 + (A : ℂ) * X) = (n : ℂ) * ((l : ℂ) * (1 - Y2) * (1 + (A : ℂ) * X))
    linear_combination (-((1 - Y2) * (1 + (A : ℂ) * X))) * h
  have kQ' : kQn oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * kQ oC (nm A B l X Z e f P Q R Y2 Y3) := by
    show (B : ℂ) * (1 - Y3 - (1 - Z) * (1 - Y2)) = (n : ℂ) * ((l : ℂ) * (B : ℂ) * (1 - Y3 - (1 - Z) * (1 - Y2)))
    linear_combination (-((B : ℂ) * (1 - Y3 - (1 - Z) * (1 - Y2)))) * h
  have kR' : kRn oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * kR oC (nm A B l X Z e f P Q R Y2 Y3) := by
    show (B : ℂ) * (Y2 - Y3) = (n : ℂ) * ((l : ℂ) * (B : ℂ) * (Y2 - Y3))
    linear_combination (-((B : ℂ) * (Y2 - Y3))) * h
  have kY2' : kY2n oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * kY2 oC (nm A B l X Z e f P Q R Y2 Y3) := by
    show LY oC (nm A B l X Z e f P Q R Y2 Y3) + (n : ℂ) * (1 - cu oC (conj e)) = (n : ℂ) * ((l : ℂ) * LY oC (nm A B l X Z e f P Q R Y2 Y3) + (1 - cu oC (conj e)))
    linear_combination (-(LY oC (nm A B l X Z e f P Q R Y2 Y3))) * h
  have kY3' : kY3n oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * kY3 oC (nm A B l X Z e f P Q R Y2 Y3) := by
    show (B : ℂ) * (cu oC (conj R) - cu oC (conj Q)) = (n : ℂ) * ((l : ℂ) * (B : ℂ) * (cu oC (conj R) - cu oC (conj Q)))
    linear_combination (-((B : ℂ) * (cu oC (conj R) - cu oC (conj Q)))) * h
  have e31 : m31n oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * m31 oC (nm A B l X Z e f P Q R Y2 Y3) := by
    unfold m31n m31
    rw [kP', kQ', kR', kY2', kY3']
    show (n : ℂ) * kP oC (nm A B l X Z e f P Q R Y2 Y3) * pw oC (nm A B l X Z e f P Q R Y2 Y3) + (n : ℂ) * kQ oC (nm A B l X Z e f P Q R Y2 Y3) * qw oC (nm A B l X Z e f P Q R Y2 Y3) +
        ((n : ℂ) * kY2 oC (nm A B l X Z e f P Q R Y2 Y3) * y2w oC (nm A B l X Z e f P Q R Y2 Y3) - (n : ℂ) * kR oC (nm A B l X Z e f P Q R Y2 Y3) * rw' oC (nm A B l X Z e f P Q R Y2 Y3)) +
        ((n : ℂ) * kY3 oC (nm A B l X Z e f P Q R Y2 Y3) * y3w oC (nm A B l X Z e f P Q R Y2 Y3) + (A : ℂ) * (B : ℂ) * (1 - Y2) * (cu oC (conj P) - cu oC (conj Q))) =
      (n : ℂ) * (kP oC (nm A B l X Z e f P Q R Y2 Y3) * pw oC (nm A B l X Z e f P Q R Y2 Y3) + kQ oC (nm A B l X Z e f P Q R Y2 Y3) * qw oC (nm A B l X Z e f P Q R Y2 Y3) +
        (kY2 oC (nm A B l X Z e f P Q R Y2 Y3) * y2w oC (nm A B l X Z e f P Q R Y2 Y3) - kR oC (nm A B l X Z e f P Q R Y2 Y3) * rw' oC (nm A B l X Z e f P Q R Y2 Y3)) +
        (kY3 oC (nm A B l X Z e f P Q R Y2 Y3) * y3w oC (nm A B l X Z e f P Q R Y2 Y3) + (l : ℂ) * ((A : ℂ) * (B : ℂ)) * (1 - Y2) * (cu oC (conj P) - cu oC (conj Q))))
    linear_combination (-((A : ℂ) * (B : ℂ) * (1 - Y2) * (cu oC (conj P) - cu oC (conj Q)))) * h
  have e32 : m32n oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * m32 oC (nm A B l X Z e f P Q R Y2 Y3) := by
    unfold m32n m32
    rw [kP', kR', kY2']
    show (n : ℂ) * kP oC (nm A B l X Z e f P Q R Y2 Y3) * pa oC (nm A B l X Z e f P Q R Y2 Y3) + (n : ℂ) * kY2 oC (nm A B l X Z e f P Q R Y2 Y3) * y2a oC (nm A B l X Z e f P Q R Y2 Y3) -
        (n : ℂ) * kR oC (nm A B l X Z e f P Q R Y2 Y3) * ra oC (nm A B l X Z e f P Q R Y2 Y3) - (n : ℂ) * (Y2 * q3 oC e (conj e)) =
      (n : ℂ) * (kP oC (nm A B l X Z e f P Q R Y2 Y3) * pa oC (nm A B l X Z e f P Q R Y2 Y3) + kY2 oC (nm A B l X Z e f P Q R Y2 Y3) * y2a oC (nm A B l X Z e f P Q R Y2 Y3) -
        kR oC (nm A B l X Z e f P Q R Y2 Y3) * ra oC (nm A B l X Z e f P Q R Y2 Y3) - Y2 * q3 oC e (conj e))
    ring
  have e33 : m33n oC (nm A B n X Z e f P Q R Y2 Y3) = (n : ℂ) * m33 oC (nm A B l X Z e f P Q R Y2 Y3) := by
    unfold m33n m33
    rw [kQ', kR', kY3']
    show (n : ℂ) * kQ oC (nm A B l X Z e f P Q R Y2 Y3) * qb oC (nm A B l X Z e f P Q R Y2 Y3) + (n : ℂ) * kY3 oC (nm A B l X Z e f P Q R Y2 Y3) * y3b oC (nm A B l X Z e f P Q R Y2 Y3) -
        (n : ℂ) * kR oC (nm A B l X Z e f P Q R Y2 Y3) * rb oC (nm A B l X Z e f P Q R Y2 Y3) =
      (n : ℂ) * (kQ oC (nm A B l X Z e f P Q R Y2 Y3) * qb oC (nm A B l X Z e f P Q R Y2 Y3) + kY3 oC (nm A B l X Z e f P Q R Y2 Y3) * y3b oC (nm A B l X Z e f P Q R Y2 Y3) -
        kR oC (nm A B l X Z e f P Q R Y2 Y3) * rb oC (nm A B l X Z e f P Q R Y2 Y3))
    ring
  unfold det3n det3
  rw [e21, e22, e23, e31, e32, e33]
  have f11 : m11 oC (nm A B n X Z e f P Q R Y2 Y3) = m11 oC (nm A B l X Z e f P Q R Y2 Y3) := rfl
  have f12 : m12 oC (nm A B n X Z e f P Q R Y2 Y3) = m12 oC (nm A B l X Z e f P Q R Y2 Y3) := rfl
  have f13 : m13 oC (nm A B n X Z e f P Q R Y2 Y3) = m13 oC (nm A B l X Z e f P Q R Y2 Y3) := rfl
  rw [f11, f12, f13]
  generalize m11 oC (nm A B l X Z e f P Q R Y2 Y3) = a1; generalize m12 oC (nm A B l X Z e f P Q R Y2 Y3) = a2; generalize m13 oC (nm A B l X Z e f P Q R Y2 Y3) = a3
  generalize m21 oC (nm A B l X Z e f P Q R Y2 Y3) = b1; generalize m22 oC (nm A B l X Z e f P Q R Y2 Y3) = b2; generalize m23 oC (nm A B l X Z e f P Q R Y2 Y3) = b3
  generalize m31 oC (nm A B l X Z e f P Q R Y2 Y3) = c1; generalize m32 oC (nm A B l X Z e f P Q R Y2 Y3) = c2; generalize m33 oC (nm A B l X Z e f P Q R Y2 Y3) = c3
  simp only [oC]; ring

open SZB.EP SZB SZB.EF SZB.ET SZB.EW
open P2HB.EAC (CB)

section holds
variable {S : Nm IB} {s : Nm ℂ} (h : HoN S s)
include h
theorem m21n_ho : Ho PP (m21n oI S) (m21n oC s) := by
  have k1 := pw_ho h; have k2 := qw_ho h; have k3 := rw_ho h; have k4 := cu_ho h h.P'; have k5 := cu_ho h h.Q'; have k6 := cu_ho h h.R'; have k7 := cu_ho h h.e'; have k8 := cu_ho h h.f'
  have a1 := h.A; have a2 := h.B; have a3 := h.l; have a4 := h.X; have a5 := h.Z; have a6 := h.X'; have a7 := h.Z'
  unfold m21n E21 L21; ho
theorem m22n_ho : Ho PP (m22n oI S) (m22n oC s) := by
  have k1 := pa_ho h; have k2 := ra_ho h; have k3 := q3_ho h h.e h.e'; have a3 := h.l; have a4 := h.X; have a5 := h.Z
  unfold m22n L22; ho
theorem m23n_ho : Ho PP (m23n oI S) (m23n oC s) := by
  have k1 := qb_ho h; have k2 := rb_ho h; have k3 := q3_ho h h.f h.f'; have a3 := h.l; have a4 := h.X; have a5 := h.Z
  unfold m23n L23; ho
theorem kY2n_ho : Ho PP (kY2n oI S) (kY2n oC s) := by
  have k1 := Sg_ho h; have k4 := cu_ho h h.P'; have k6 := cu_ho h h.R'; have k7 := cu_ho h h.e'; have a1 := h.A; have a2 := h.B; have a3 := h.l
  unfold kY2n LY; ho
theorem kY3n_ho : Ho PP (kY3n oI S) (kY3n oC s) := by
  have k5 := cu_ho h h.Q'; have k6 := cu_ho h h.R'; have a2 := h.B
  unfold kY3n; ho
theorem kPn_ho : Ho PP (kPn oI S) (kPn oC s) := by
  have a1 := h.A; have a4 := h.X; have a5 := h.Y2
  unfold kPn; ho
theorem kQn_ho : Ho PP (kQn oI S) (kQn oC s) := by
  have a1 := h.B; have a4 := h.Z; have a5 := h.Y2; have a6 := h.Y3
  unfold kQn; ho
theorem kRn_ho : Ho PP (kRn oI S) (kRn oC s) := by
  have a1 := h.B; have a5 := h.Y2; have a6 := h.Y3
  unfold kRn; ho
theorem m31n_ho : Ho PP (m31n oI S) (m31n oC s) := by
  have k1 := kPn_ho h; have k2 := kQn_ho h; have k3 := kRn_ho h; have k4 := kY2n_ho h; have k5 := kY3n_ho h; have k6 := pw_ho h; have k7 := qw_ho h; have k8 := rw_ho h; have k9 := y2w_ho h; have k10 := y3w_ho h
  have k11 := cu_ho h h.P'; have k12 := cu_ho h h.Q'; have a1 := h.A; have a2 := h.B; have a4 := h.Y2
  unfold m31n; ho
theorem m32n_ho : Ho PP (m32n oI S) (m32n oC s) := by
  have k1 := kPn_ho h; have k3 := kRn_ho h; have k4 := kY2n_ho h; have k6 := pa_ho h; have k8 := ra_ho h; have k9 := y2a_ho h; have k10 := q3_ho h h.e h.e'; have a4 := h.Y2; have a3 := h.l
  unfold m32n; ho
theorem m33n_ho : Ho PP (m33n oI S) (m33n oC s) := by
  have k1 := kQn_ho h; have k3 := kRn_ho h; have k4 := kY3n_ho h; have k6 := qb_ho h; have k8 := rb_ho h; have k9 := y3b_ho h
  unfold m33n; ho
theorem det3n_ho : Ho PP (det3n oI S) (det3n oC s) := by
  have k1 := m11_ho h; have k2 := m12_ho h; have k3 := m13_ho h; have k4 := m21n_ho h; have k5 := m22n_ho h; have k6 := m23n_ho h; have k7 := m31n_ho h; have k8 := m32n_ho h; have k9 := m33n_ho h
  unfold det3n; ho
end holds

/-- **the test for `0 < m5 / m1 <= n1`** -/
def irB0 (X Z e f P Q R Y2 Y3 : CB) (A0 A1 B0 B1 n1 : ℚ) : Bool :=
  decide (X.rh < 0) && (decide (Z.rh < 0) && (sg P && (sg Q && (sg R &&
    no0 (det3n oI (nI' (toP PP X) (toP PP Z) (toP PP e) (toP PP f) (toP PP P) (toP PP Q) (toP PP R) (toP PP Y2) (toP PP Y3) (toP PP (reB A0 A1)) (toP PP (reB B0 B1)) (toP PP (reB 0 n1)) (toP PP (iv P)) (toP PP (iv Q)) (toP PP (iv R))))))))

theorem irB0_det {X Z e f P Q R Y2 Y3 : CB} {A0 A1 B0 B1 n1 : ℚ} (h : irB0 X Z e f P Q R Y2 Y3 A0 A1 B0 B1 n1 = true) {ρ2 ρ3 n : ℝ} {b : RG.BK} (n0 : 0 < n) (g1 : n ≤ (n1 : ℝ))
    (rX : X.Holds b.x2) (rZ : Z.Holds b.x3) (re : e.Holds b.d25) (rf : f.Holds b.d35) (rP : P.Holds b.d12) (rQ : Q.Holds b.d13) (rR : R.Holds b.d23) (rY2 : Y2.Holds b.y2) (rY3 : Y3.Holds b.y3)
    (a0 : (A0 : ℝ) ≤ ρ2) (a1 : ρ2 ≤ (A1 : ℝ)) (b0 : (B0 : ℝ) ≤ ρ3) (b1 : ρ3 ≤ (B1 : ℝ)) :
    b.x2.re < 0 ∧ b.x3.re < 0 ∧ b.d12.re ≠ 0 ∧ b.d13.re ≠ 0 ∧ b.d23.re ≠ 0 ∧ det3 oC (nm ρ2 ρ3 (1 / n) b.x2 b.x3 b.d25 b.d35 b.d12 b.d13 b.d23 b.y2 b.y3) ≠ 0 := by
  simp only [irB0, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x1, z1, p1, q1, r1, hd⟩ := h
  have nX : b.x2.re < 0 := lt_of_le_of_lt rX.2.1 (by exact_mod_cast x1)
  have nZ : b.x3.re < 0 := lt_of_le_of_lt rZ.2.1 (by exact_mod_cast z1)
  have g0 : ((0 : ℚ) : ℝ) ≤ n := by rw [Rat.cast_zero]; exact n0.le
  have hN : HoN (nI' (toP PP X) (toP PP Z) (toP PP e) (toP PP f) (toP PP P) (toP PP Q) (toP PP R) (toP PP Y2) (toP PP Y3) (toP PP (reB A0 A1)) (toP PP (reB B0 B1)) (toP PP (reB 0 n1)) (toP PP (iv P)) (toP PP (iv Q)) (toP PP (iv R)))
      (nm ρ2 ρ3 n b.x2 b.x3 b.d25 b.d35 b.d12 b.d13 b.d23 b.y2 b.y3) :=
    ⟨toP_ho PP (reB_holds a0 a1), toP_ho PP (reB_holds b0 b1), toP_ho PP (reB_holds g0 g1), toP_ho PP rX, toP_ho PP rZ, toP_ho PP re, toP_ho PP rf, toP_ho PP rP, toP_ho PP rQ, toP_ho PP rR, toP_ho PP rY2, toP_ho PP rY3,
      cI_ho (toP_ho PP rX), cI_ho (toP_ho PP rZ), cI_ho (toP_ho PP re), cI_ho (toP_ho PP rf), cI_ho (toP_ho PP rP), cI_ho (toP_ho PP rQ), cI_ho (toP_ho PP rR), cI_ho (toP_ho PP rY2), cI_ho (toP_ho PP rY3),
      toP_ho PP (iv_holds p1 rP), toP_ho PP (iv_holds q1 rQ), toP_ho PP (iv_holds r1 rR)⟩
  have hne := no0_ne hd (det3n_ho hN)
  have hnl : (n : ℂ) * ((1 / n : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, mul_one_div_cancel n0.ne', Complex.ofReal_one]
  rw [det3n_eq hnl] at hne
  exact ⟨nX, nZ, sg_ne p1 rP, sg_ne q1 rQ, sg_ne r1 rR, right_ne_zero_of_mul hne⟩

theorem inv_ratio {b : RG.BK} {n : ℝ} (n0 : 0 < n) (hn : b.bm5 = (n : ℂ) * b.bm1) : b.bm1 = ((1 / n : ℝ) : ℂ) * b.bm5 := by
  have : ((1 / n : ℝ) : ℂ) * (n : ℂ) = 1 := by rw [← Complex.ofReal_mul, one_div_mul_cancel n0.ne', Complex.ofReal_one]
  rw [hn, ← mul_assoc, this, one_mul]

/-- **the test gives `s = 1`** -/
theorem irB0_s_one {X Z e f P Q R Y2 Y3 : CB} {A0 A1 B0 B1 n1 : ℚ} (h : irB0 X Z e f P Q R Y2 Y3 A0 A1 B0 B1 n1 = true)
    {ρ2 ρ3 s n : ℝ} {w' : ℕ → ℂ} {b : RG.BK} (hb : b = C1PL.bkOfMix C1PL.Cls.mix1 ρ2 ρ3 (s ^ 3) w') (hs : 0 < s) (hρ3 : 0 < ρ3)
    (hR : b.Rel) (h3 : b.bm3 = (ρ3 : ℂ) * b.bm1) (hn : b.bm5 = (n : ℂ) * b.bm1) (h5 : b.bm5 ≠ 0) (n0 : 0 < n) (g1 : n ≤ (n1 : ℝ))
    (rX : X.Holds b.x2) (rZ : Z.Holds b.x3) (re : e.Holds b.d25) (rf : f.Holds b.d35) (rP : P.Holds b.d12) (rQ : Q.Holds b.d13) (rR : R.Holds b.d23) (rY2 : Y2.Holds b.y2) (rY3 : Y3.Holds b.y3)
    (a0 : (A0 : ℝ) ≤ ρ2) (a1 : ρ2 ≤ (A1 : ℝ)) (b0 : (B0 : ℝ) ≤ ρ3) (b1 : ρ3 ≤ (B1 : ℝ)) : s = 1 := by
  obtain ⟨nX, nZ, p1, q1, r1, hd⟩ := irB0_det h n0 g1 rX rZ re rf rP rQ rR rY2 rY3 a0 a1 b0 b1
  exact s_eq_one hb hs hρ3 hR h3 (inv_ratio n0 hn) h5 nX nZ p1 q1 r1 hd

/-- **the test makes the block real** -/
theorem irB0_real {X Z e f P Q R Y2 Y3 : CB} {A0 A1 B0 B1 n1 : ℚ} (h : irB0 X Z e f P Q R Y2 Y3 A0 A1 B0 B1 n1 = true)
    {ρ2 ρ3 n : ℝ} {b : RG.BK} (hr : b.rho2 = ρ2) (hρ3 : 0 < ρ3)
    (hR : b.Rel) (h3 : b.bm3 = (ρ3 : ℂ) * b.bm1) (hn : b.bm5 = (n : ℂ) * b.bm1) (h5 : b.bm5 ≠ 0) (n0 : 0 < n) (g1 : n ≤ (n1 : ℝ))
    (rX : X.Holds b.x2) (rZ : Z.Holds b.x3) (re : e.Holds b.d25) (rf : f.Holds b.d35) (rP : P.Holds b.d12) (rQ : Q.Holds b.d13) (rR : R.Holds b.d23) (rY2 : Y2.Holds b.y2) (rY3 : Y3.Holds b.y3)
    (a0 : (A0 : ℝ) ≤ ρ2) (a1 : ρ2 ≤ (A1 : ℝ)) (b0 : (B0 : ℝ) ≤ ρ3) (b1 : ρ3 ≤ (B1 : ℝ)) :
    b.x2.re < 0 ∧ b.x3.re < 0 ∧ conj b.x2 = b.x2 ∧ conj b.x3 = b.x3 ∧ conj b.d25 = b.d25 ∧ conj b.d35 = b.d35 ∧ conj b.d12 = b.d12 ∧ conj b.d13 = b.d13 ∧ conj b.d23 = b.d23 ∧ conj b.y2 = b.y2 ∧ conj b.y3 = b.y3 := by
  obtain ⟨nX, nZ, p1, q1, r1, hd⟩ := irB0_det h n0 g1 rX rZ re rf rP rQ rR rY2 rY3 a0 a1 b0 b1
  have hE := eq7_of_block hR h3 (inv_ratio n0 hn) h5 (Complex.ofReal_ne_zero.mpr hρ3.ne')
  rw [hr] at hE
  exact ⟨nX, nZ, real_all hE hρ3.ne' p1 q1 r1 hd⟩
end
end IRL

#print axioms IRL.irB0_s_one
#print axioms IRL.irB0_real

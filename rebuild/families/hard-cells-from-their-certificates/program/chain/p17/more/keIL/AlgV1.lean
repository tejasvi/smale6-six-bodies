import FTG.TEndV1
import SZB.LeafQ

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000

/-! # IRL.AlgV1 (maker, 2026-12-25; input 3, lifts whose zero is real on the face `s = 1`): **REAL MASSES AND ONE DETERMINANT: THE BLOCK IS REAL**
A block with real mass ratios `A = m2 / m1`, `B = m3 / m1`, `l = m1 / m5` satisfies seven equations with REAL coefficients in `X = x2`, `Z = x3`, `e = d25`, `f = d35`, `P = d12`, `Q = d13`, `R = d23` (`Eq7`);
its mirror image satisfies them too.  The difference of two solutions (`X - X' = B w`, `Z - Z' = - A w`, `e - e' = a`, `f - f' = b`) solves three linear equations with the coefficients `m11 .. m33`
(divided differences); where their determinant `det3` is not 0, `w = 0`, that is `X = X'`, `Z = Z'` (`w_zero`).  The coefficients are written once for any operations `Ops`, for numbers and for rectangles.  Standard axioms only. -/

namespace IRL

/-- operations -/
structure Ops (K : Type) where
  ad : K → K → K
  sb : K → K → K
  ml : K → K → K
  ng : K → K
  on : K

/-- the numbers of a block and of a second one (with a prime), the reciprocals of `P + P'`, `Q + Q'`, `R + R'`, the mass ratios -/
structure Nm (K : Type) where
  (A B l X Z e f P Q R Y2 Y3 X' Z' e' f' P' Q' R' Y2' Y3' iP iQ iR : K)

section coeff
variable {K : Type} (o : Ops K) (s : Nm K)
def cu (x : K) : K := o.ml (o.ml x x) x
/-- `x^2 + x y + y^2` -/
def q3 (x y : K) : K := o.ad (o.ad (o.ml x x) (o.ml x y)) (o.ml y y)
def y2w : K := o.ng (o.ml (o.ml s.Y2 s.Y2') (o.ml s.B (o.ml s.e' s.e')))
def y2a : K := o.ng (o.ml (o.ml s.Y2 s.Y2') (o.ml s.X (o.ad s.e s.e')))
def y3w : K := o.ml (o.ml s.Y3 s.Y3') (o.ml s.A (o.ml s.f' s.f'))
def y3b : K := o.ng (o.ml (o.ml s.Y3 s.Y3') (o.ml s.Z (o.ad s.f s.f')))
/-- slope of the cube of a distance -/
def tt (p p' i : K) : K := o.ml (o.ml (o.ml p p) (o.ml p' p')) (o.ml (q3 o p p') i)
def pw : K := o.ml (tt o s.P s.P' s.iP) (o.ad (o.ml (o.sb o.on s.X) (y2w o s)) (o.ml (o.sb o.on s.Y2') s.B))
def pa : K := o.ml (tt o s.P s.P' s.iP) (o.ml (o.sb o.on s.X) (y2a o s))
def qw : K := o.ml (tt o s.Q s.Q' s.iQ) (o.sb (o.ml (o.sb o.on s.Z) (y3w o s)) (o.ml (o.sb o.on s.Y3') s.A))
def qb : K := o.ml (tt o s.Q s.Q' s.iQ) (o.ml (o.sb o.on s.Z) (y3b o s))
def rw' : K := o.ng (o.ml (tt o s.R s.R' s.iR) (o.ad (o.ml (o.sb s.X s.Z) (o.sb (y2w o s) (y3w o s))) (o.ml (o.ad s.A s.B) (o.sb s.Y2' s.Y3'))))
def ra : K := o.ng (o.ml (tt o s.R s.R' s.iR) (o.ml (o.sb s.X s.Z) (y2a o s)))
def rb : K := o.ml (tt o s.R s.R' s.iR) (o.ml (o.sb s.X s.Z) (y3b o s))
/-- force on body 5 -/
def m11 : K := o.ml (o.ml s.A s.B) (o.sb (cu o s.e') (cu o s.f'))
def m12 : K := o.ml (o.ml s.A s.X) (q3 o s.e s.e')
def m13 : K := o.ml (o.ml s.B s.Z) (q3 o s.f s.f')
/-- the ratio `m1 / m5` -/
def m21 : K := o.ad (o.ml (o.sb (cu o s.e') (cu o s.f')) (o.sb (o.ml s.B s.Z') (o.ml s.A s.X))) (o.ml s.l (o.sb (o.sb (o.sb (o.ad (o.ad (o.ad
  (o.ml (o.ad (o.ml s.A s.X) (o.ml s.B (o.sb o.on s.Z'))) (cu o s.Q')) (o.ml (o.ml s.X (o.sb o.on s.Z)) (qw o s))) (o.ml (o.ad (o.ml s.B s.Z) (o.ml s.A (o.sb o.on s.X'))) (cu o s.P')))
  (o.ng (o.ml (o.ml s.Z (o.sb o.on s.X)) (pw o s)))) (o.ml (o.ad s.A s.B) (cu o s.R'))) (o.ml (o.sb s.X s.Z) (rw' o s))) (o.sb o.on o.on)))
def m22 : K := o.sb (o.ml (o.ml s.X s.Z) (q3 o s.e s.e')) (o.ml s.l (o.ad (o.ml (o.ml s.Z (o.sb o.on s.X)) (pa o s)) (o.ml (o.sb s.X s.Z) (ra o s))))
def m23 : K := o.sb (o.ml s.l (o.sb (o.ml (o.ml s.X (o.sb o.on s.Z)) (qb o s)) (o.ml (o.sb s.X s.Z) (rb o s)))) (o.ml (o.ml s.X s.Z) (q3 o s.f s.f'))
/-- the second force equation -/
def Sg : K := o.ad (o.ml (o.ml s.A (cu o s.P')) (o.sb o.on s.X')) (o.ml (o.ml s.B (cu o s.Q')) (o.sb o.on s.Z'))
/-- factor of the difference of `Y2` -/
def kY2 : K := o.ad (o.ml s.l (o.sb (Sg o s) (o.ad (o.ml (o.ad o.on s.A) (cu o s.P')) (o.ml s.B (cu o s.R'))))) (o.sb o.on (cu o s.e'))
/-- factor of the difference of `Y3` -/
def kY3 : K := o.ml (o.ml s.l s.B) (o.sb (cu o s.R') (cu o s.Q'))
/-- factors of the differences of the cubes of `P`, `Q`, `R` -/
def kP : K := o.ml (o.ml s.l (o.sb o.on s.Y2)) (o.ad o.on (o.ml s.A s.X))
def kQ : K := o.ml (o.ml s.l s.B) (o.sb (o.sb o.on s.Y3) (o.ml (o.sb o.on s.Z) (o.sb o.on s.Y2)))
def kR : K := o.ml (o.ml s.l s.B) (o.sb s.Y2 s.Y3)
def m31 : K := o.ad (o.ad (o.ad (o.ml (kP o s) (pw o s)) (o.ml (kQ o s) (qw o s))) (o.sb (o.ml (kY2 o s) (y2w o s)) (o.ml (kR o s) (rw' o s))))
  (o.ad (o.ml (kY3 o s) (y3w o s)) (o.ml (o.ml (o.ml s.l (o.ml s.A s.B)) (o.sb o.on s.Y2)) (o.sb (cu o s.P') (cu o s.Q'))))
def m32 : K := o.sb (o.sb (o.ad (o.ml (kP o s) (pa o s)) (o.ml (kY2 o s) (y2a o s))) (o.ml (kR o s) (ra o s))) (o.ml s.Y2 (q3 o s.e s.e'))
def m33 : K := o.sb (o.ad (o.ml (kQ o s) (qb o s)) (o.ml (kY3 o s) (y3b o s))) (o.ml (kR o s) (rb o s))
/-- the determinant -/
def det3 : K := o.ad (o.sb (o.ml (m11 o s) (o.sb (o.ml (m22 o s) (m33 o s)) (o.ml (m23 o s) (m32 o s)))) (o.ml (m12 o s) (o.sb (o.ml (m21 o s) (m33 o s)) (o.ml (m23 o s) (m31 o s)))))
  (o.ml (m13 o s) (o.sb (o.ml (m21 o s) (m32 o s)) (o.ml (m22 o s) (m31 o s))))
end coeff

/-- the operations of the complex numbers -/
noncomputable def oC : Ops ℂ := ⟨fun x y => x + y, fun x y => x - y, fun x y => x * y, fun x => -x, 1⟩

/-- the equations of a block with real masses -/
structure Eq7 (A B l X Z e f P Q R Y2 Y3 : ℂ) : Prop where
  hY2 : Y2 * (X * e ^ 2) = 1
  hY3 : Y3 * (Z * f ^ 2) = 1
  h0 : 1 + A * X + B * Z = 0
  h1 : 1 + A * X * e ^ 3 + B * Z * f ^ 3 = 0
  h12 : P ^ 2 * ((1 - X) * (1 - Y2)) = 1
  h13 : Q ^ 2 * ((1 - Z) * (1 - Y3)) = 1
  h23 : R ^ 2 * ((X - Z) * (Y2 - Y3)) = 1
  hM : X * Z * (e ^ 3 - f ^ 3) + l * (X * (1 - Z) * Q ^ 3 - Z * (1 - X) * P ^ 3 - (X - Z) * R ^ 3) = 0
  hY : l * ((1 + A) * P ^ 3 * (1 - Y2) + B * Q ^ 3 * (1 - Y3) - B * R ^ 3 * (Y2 - Y3) - (A * P ^ 3 * (1 - X) + B * Q ^ 3 * (1 - Z)) * (1 - Y2)) + Y2 * (1 - e ^ 3) = 0

/-- the cubes of two distances -/
theorem cube_diff {P P' D D' i : ℂ} (h : P ^ 2 * D = 1) (h' : P' ^ 2 * D' = 1) (hi : i * (P + P') = 1) : P ^ 3 - P' ^ 3 = -(P ^ 2 * P' ^ 2 * ((P ^ 2 + P * P' + P' ^ 2) * i)) * (D - D') := by
  have k : P ^ 2 - P' ^ 2 = -(P ^ 2 * P' ^ 2) * (D - D') := by linear_combination P' ^ 2 * h - P ^ 2 * h'
  linear_combination (P ^ 2 + P * P' + P' ^ 2) * i * k - (P - P') * (P ^ 2 + P * P' + P' ^ 2) * hi

section two
variable {s : Nm ℂ} {w a b : ℂ} (h : Eq7 s.A s.B s.l s.X s.Z s.e s.f s.P s.Q s.R s.Y2 s.Y3) (h' : Eq7 s.A s.B s.l s.X' s.Z' s.e' s.f' s.P' s.Q' s.R' s.Y2' s.Y3')
  (iP : s.iP * (s.P + s.P') = 1) (iQ : s.iQ * (s.Q + s.Q') = 1) (iR : s.iR * (s.R + s.R') = 1)
  (hx : s.X - s.X' = s.B * w) (hz : s.Z - s.Z' = -(s.A * w)) (ha : s.e - s.e' = a) (hb : s.f - s.f' = b)
include h h' hx hz ha hb
theorem dY2 : s.Y2 - s.Y2' = y2w oC s * w + y2a oC s * a := by
  simp only [y2w, y2a, oC]
  linear_combination s.Y2' * h.hY2 - s.Y2 * h'.hY2 - s.Y2 * s.Y2' * s.e' ^ 2 * hx - s.Y2 * s.Y2' * s.X * (s.e + s.e') * ha
theorem dY3 : s.Y3 - s.Y3' = y3w oC s * w + y3b oC s * b := by
  simp only [y3w, y3b, oC]
  linear_combination s.Y3' * h.hY3 - s.Y3 * h'.hY3 - s.Y3 * s.Y3' * s.f' ^ 2 * hz - s.Y3 * s.Y3' * s.Z * (s.f + s.f') * hb
include iP in
theorem dP : s.P ^ 3 - s.P' ^ 3 = pw oC s * w + pa oC s * a := by
  have k := cube_diff h.h12 h'.h12 iP
  have k2 := dY2 h h' hx hz ha hb
  rw [k]; simp only [pw, pa, tt, q3]
  generalize y2w oC s = u1 at *; generalize y2a oC s = u2 at *
  simp only [oC]
  linear_combination (s.P ^ 2 * s.P' ^ 2 * ((s.P ^ 2 + s.P * s.P' + s.P' ^ 2) * s.iP)) * ((1 - s.X) * k2 + (1 - s.Y2') * hx)
include iQ in
theorem dQ : s.Q ^ 3 - s.Q' ^ 3 = qw oC s * w + qb oC s * b := by
  have k := cube_diff h.h13 h'.h13 iQ
  have k2 := dY3 h h' hx hz ha hb
  rw [k]; simp only [qw, qb, tt, q3]
  generalize y3w oC s = u1 at *; generalize y3b oC s = u2 at *
  simp only [oC]
  linear_combination (s.Q ^ 2 * s.Q' ^ 2 * ((s.Q ^ 2 + s.Q * s.Q' + s.Q' ^ 2) * s.iQ)) * ((1 - s.Z) * k2 + (1 - s.Y3') * hz)
include iR in
theorem dR : s.R ^ 3 - s.R' ^ 3 = rw' oC s * w + ra oC s * a + rb oC s * b := by
  have k := cube_diff h.h23 h'.h23 iR
  have k2 := dY2 h h' hx hz ha hb
  have k3 := dY3 h h' hx hz ha hb
  rw [k]; simp only [rw', ra, rb, tt, q3]
  generalize y2w oC s = u1 at *; generalize y2a oC s = u2 at *; generalize y3w oC s = u3 at *; generalize y3b oC s = u4 at *
  simp only [oC]
  linear_combination (-(s.R ^ 2 * s.R' ^ 2 * ((s.R ^ 2 + s.R * s.R' + s.R' ^ 2) * s.iR))) * ((s.X - s.Z) * (k2 - k3) + (s.Y2' - s.Y3') * (hx - hz))
theorem row1 : m11 oC s * w + m12 oC s * a + m13 oC s * b = 0 := by
  simp only [m11, m12, m13, cu, q3, oC]
  linear_combination h.h1 - h'.h1 - s.A * s.e' ^ 3 * hx - s.B * s.f' ^ 3 * hz - s.A * s.X * (s.e ^ 2 + s.e * s.e' + s.e' ^ 2) * ha - s.B * s.Z * (s.f ^ 2 + s.f * s.f' + s.f' ^ 2) * hb
include iP iQ iR in
theorem row2 : m21 oC s * w + m22 oC s * a + m23 oC s * b = 0 := by
  have kp := dP h h' iP hx hz ha hb
  have kq := dQ h h' iQ hx hz ha hb
  have kr := dR h h' iR hx hz ha hb
  simp only [m21, m22, m23, cu, q3]
  generalize pw oC s = pw at *; generalize pa oC s = pa at *; generalize qw oC s = qw at *; generalize qb oC s = qb at *; generalize rw' oC s = rw at *; generalize ra oC s = ra at *; generalize rb oC s = rb at *
  simp only [oC]
  linear_combination h.hM - h'.hM - (s.Z' * (s.e' ^ 3 - s.f' ^ 3) + s.l * ((1 - s.Z') * s.Q' ^ 3 + s.Z * s.P' ^ 3 - s.R' ^ 3)) * hx - (s.X * (s.e' ^ 3 - s.f' ^ 3) + s.l * (-(s.X * s.Q' ^ 3) - (1 - s.X') * s.P' ^ 3 + s.R' ^ 3)) * hz
    - s.l * s.X * (1 - s.Z) * kq + s.l * s.Z * (1 - s.X) * kp + s.l * (s.X - s.Z) * kr - s.X * s.Z * (s.e ^ 2 + s.e * s.e' + s.e' ^ 2) * ha + s.X * s.Z * (s.f ^ 2 + s.f * s.f' + s.f' ^ 2) * hb
include iP iQ iR in
theorem row3 : m31 oC s * w + m32 oC s * a + m33 oC s * b = 0 := by
  have kp := dP h h' iP hx hz ha hb
  have kq := dQ h h' iQ hx hz ha hb
  have kr := dR h h' iR hx hz ha hb
  have k2 := dY2 h h' hx hz ha hb
  have k3 := dY3 h h' hx hz ha hb
  simp only [m31, m32, m33, kP, kQ, kR, kY2, kY3, Sg, cu, q3]
  generalize pw oC s = pw at *; generalize pa oC s = pa at *; generalize qw oC s = qw at *; generalize qb oC s = qb at *; generalize rw' oC s = rw at *; generalize ra oC s = ra at *; generalize rb oC s = rb at *
  generalize y2w oC s = y2w at *; generalize y2a oC s = y2a at *; generalize y3w oC s = y3w at *; generalize y3b oC s = y3b at *
  simp only [oC]
  linear_combination h.hY - h'.hY - s.l * ((1 - s.Y2) * (1 + s.A * s.X)) * kp - s.l * s.B * ((1 - s.Y3) - (1 - s.Z) * (1 - s.Y2)) * kq + s.l * s.B * (s.Y2 - s.Y3) * kr
    - (s.l * ((s.A * s.P' ^ 3 * (1 - s.X') + s.B * s.Q' ^ 3 * (1 - s.Z')) - (1 + s.A) * s.P' ^ 3 - s.B * s.R' ^ 3) + (1 - s.e' ^ 3)) * k2 - s.l * s.B * (s.R' ^ 3 - s.Q' ^ 3) * k3
    - s.l * s.A * s.P' ^ 3 * (1 - s.Y2) * hx - s.l * s.B * s.Q' ^ 3 * (1 - s.Y2) * hz + s.Y2 * (s.e ^ 2 + s.e * s.e' + s.e' ^ 2) * ha
include iP iQ iR in
/-- **the determinant is not 0: the first two numbers of both blocks are equal** -/
theorem w_zero (hd : det3 oC s ≠ 0) : w = 0 := by
  have r1 := row1 h h' hx hz ha hb
  have r2 := row2 h h' iP iQ iR hx hz ha hb
  have r3 := row3 h h' iP iQ iR hx hz ha hb
  have k : det3 oC s * w = 0 := by
    unfold det3
    generalize m11 oC s = m11 at *; generalize m12 oC s = m12 at *; generalize m13 oC s = m13 at *; generalize m21 oC s = m21 at *; generalize m22 oC s = m22 at *; generalize m23 oC s = m23 at *
    generalize m31 oC s = m31 at *; generalize m32 oC s = m32 at *; generalize m33 oC s = m33 at *
    simp only [oC]
    linear_combination (m22 * m33 - m23 * m32) * r1 - (m12 * m33 - m13 * m32) * r2 + (m12 * m23 - m13 * m22) * r3
  exact (mul_eq_zero.mp k).resolve_left hd
end two
end IRL

#print axioms IRL.w_zero

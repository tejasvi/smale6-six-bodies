import LinDefs

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # LinRows (INPUT 32): the rows of the linearised equations in units, and the change to the five letters (STRIP.md, section 8)

Everything over any field of characteristic 0.  `rowA`, `rowB`: the two rows of a displacement `(al, be)`.  `letters`: the five letters.
`Kin`: the displacement written with the letters.  `lin_of_kin`: rows give `Lin`.  `HH_of_kin`: the sum `sum m' q al = 0` in the letters.
`zero_of_kin`: letters 0 give displacement 0.  The certificates are found by hand. -/

namespace P32L

variable {K : Type*} [Field K]

namespace Pt
variable (p : Pt K)
/-- null coordinates of the bodies 2 and 3 relative to body 1, gap 0-1 = 1 -/
def a2 : K := p.t - p.u * (1 + p.S)
def b2 : K := p.t - p.u * (1 - p.S)
def a3 : K := p.t + p.v * (1 + p.S)
def b3 : K := p.t + p.v * (1 - p.S)
/-- `1 / d23` -/
def y23 : K := (p.rho * p.c)⁻¹
def aa : Fin 4 → K := ![-1, 0, p.a2, p.a3]
def bb : Fin 4 → K := ![-1, 0, p.b2, p.b3]
/-- the masses in units `m 1 = 1` -/
def mm : Fin 4 → K := ![p.R, 1, p.l2, p.l3]
/-- `P i j` in units `P 0 1 = 1` -/
def xx : Fin 4 → Fin 4 → K := ![![0, 1, -p.x02, p.x03], ![1, 0, p.x12, p.x13], ![-p.x02, p.x12, 0, -p.y23], ![p.x03, p.x13, -p.y23, 0]]
theorem aa0 : p.aa 0 = -1 := rfl
theorem aa1 : p.aa 1 = 0 := rfl
theorem aa2 : p.aa 2 = p.a2 := rfl
theorem aa3 : p.aa 3 = p.a3 := rfl
theorem bb0 : p.bb 0 = -1 := rfl
theorem bb1 : p.bb 1 = 0 := rfl
theorem bb2 : p.bb 2 = p.b2 := rfl
theorem bb3 : p.bb 3 = p.b3 := rfl
theorem mm0 : p.mm 0 = p.R := rfl
theorem mm1 : p.mm 1 = 1 := rfl
theorem mm2 : p.mm 2 = p.l2 := rfl
theorem mm3 : p.mm 3 = p.l3 := rfl
theorem xx01 : p.xx 0 1 = 1 := rfl
theorem xx02 : p.xx 0 2 = -p.x02 := rfl
theorem xx03 : p.xx 0 3 = p.x03 := rfl
theorem xx10 : p.xx 1 0 = 1 := rfl
theorem xx12 : p.xx 1 2 = p.x12 := rfl
theorem xx13 : p.xx 1 3 = p.x13 := rfl
theorem xx20 : p.xx 2 0 = -p.x02 := rfl
theorem xx21 : p.xx 2 1 = p.x12 := rfl
theorem xx23 : p.xx 2 3 = -p.y23 := rfl
theorem xx30 : p.xx 3 0 = p.x03 := rfl
theorem xx31 : p.xx 3 1 = p.x13 := rfl
theorem xx32 : p.xx 3 2 = -p.y23 := rfl
end Pt

/-- what the algebra needs of the position letters -/
structure Good (p : Pt K) : Prop where
  E1 : p.t * p.a12 = (1 + p.t) * p.R * p.a02
  E2 : p.t * p.a13 = (1 + p.t) * p.R * p.a03
  hJ : p.J * (1 + p.t) * (1 + p.L * (p.rho ^ 3 * p.c ^ 3)) = 1
  S0 : p.S ≠ 0
  c0 : p.c ≠ 0
  r0 : p.rho ≠ 0
  t0 : p.t ≠ 0

/-- the pair term of a row, first coordinate; `(a, b)` = difference of the positions, `(X, Y)` = difference of the displacements, `x = P i j` -/
def pr (L x a b X Y : K) : K := (x ^ 3 - L) * X - 3 / 2 * x ^ 5 * (b * X + a * Y) * a

def rowA (p : Pt K) (al be : Fin 4 → K) (i : Fin 4) : K :=
  ∑ j, p.mm j * pr p.L (p.xx i j) (p.aa i - p.aa j) (p.bb i - p.bb j) (al i - al j) (be i - be j)
def rowB (p : Pt K) (al be : Fin 4 → K) (i : Fin 4) : K :=
  ∑ j, p.mm j * pr p.L (p.xx i j) (p.bb i - p.bb j) (p.aa i - p.aa j) (be i - be j) (al i - al j)

theorem pr_self (L x a b X Y : K) : pr L x a b (X - X) (Y - Y) = 0 := by unfold pr; ring

theorem pr_add [CharZero K] {L x a b X Y : K} (m n th si nu : K) (ha : a = m + n) (hb : b = m - n)
    (hX : X = th * a + si + nu) (hY : Y = -(th * b) + si - nu) :
    pr L x a b X Y + pr L x b a Y X = 2 * ((x ^ 3 - L) * (th * n + si) - 3 * x ^ 5 * (m * si - n * nu) * m) := by
  subst hX hY ha hb; unfold pr; ring

theorem pr_sub [CharZero K] {L x a b X Y : K} (m n th si nu : K) (ha : a = m + n) (hb : b = m - n)
    (hX : X = th * a + si + nu) (hY : Y = -(th * b) + si - nu) :
    pr L x a b X Y - pr L x b a Y X = 2 * ((x ^ 3 - L) * (th * m + nu) - 3 * x ^ 5 * (m * si - n * nu) * n) := by
  subst hX hY ha hb; unfold pr; ring

/-! ## the rows 0, 2, 3 written out -/
section
variable (p : Pt K) (al be : Fin 4 → K)

theorem rowA0 : rowA p al be 0 = pr p.L 1 (-1 - 0) (-1 - 0) (al 0 - al 1) (be 0 - be 1)
    + p.l2 * pr p.L (-p.x02) (-1 - p.a2) (-1 - p.b2) (al 0 - al 2) (be 0 - be 2)
    + p.l3 * pr p.L p.x03 (-1 - p.a3) (-1 - p.b3) (al 0 - al 3) (be 0 - be 3) := by
  unfold rowA; rw [Fin.sum_univ_four, pr_self]
  simp only [Pt.aa0, Pt.aa1, Pt.aa2, Pt.aa3, Pt.bb0, Pt.bb1, Pt.bb2, Pt.bb3, Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3, Pt.xx01, Pt.xx02, Pt.xx03]; ring

theorem rowB0 : rowB p al be 0 = pr p.L 1 (-1 - 0) (-1 - 0) (be 0 - be 1) (al 0 - al 1)
    + p.l2 * pr p.L (-p.x02) (-1 - p.b2) (-1 - p.a2) (be 0 - be 2) (al 0 - al 2)
    + p.l3 * pr p.L p.x03 (-1 - p.b3) (-1 - p.a3) (be 0 - be 3) (al 0 - al 3) := by
  unfold rowB; rw [Fin.sum_univ_four, pr_self]
  simp only [Pt.aa0, Pt.aa1, Pt.aa2, Pt.aa3, Pt.bb0, Pt.bb1, Pt.bb2, Pt.bb3, Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3, Pt.xx01, Pt.xx02, Pt.xx03]; ring

theorem rowA2 : rowA p al be 2 = p.R * pr p.L (-p.x02) (p.a2 - -1) (p.b2 - -1) (al 2 - al 0) (be 2 - be 0)
    + pr p.L p.x12 (p.a2 - 0) (p.b2 - 0) (al 2 - al 1) (be 2 - be 1)
    + p.l3 * pr p.L (-p.y23) (p.a2 - p.a3) (p.b2 - p.b3) (al 2 - al 3) (be 2 - be 3) := by
  unfold rowA; rw [Fin.sum_univ_four, pr_self _ _ _ _ (al 2)]
  simp only [Pt.aa0, Pt.aa1, Pt.aa2, Pt.aa3, Pt.bb0, Pt.bb1, Pt.bb2, Pt.bb3, Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3, Pt.xx20, Pt.xx21, Pt.xx23]; ring

theorem rowB2 : rowB p al be 2 = p.R * pr p.L (-p.x02) (p.b2 - -1) (p.a2 - -1) (be 2 - be 0) (al 2 - al 0)
    + pr p.L p.x12 (p.b2 - 0) (p.a2 - 0) (be 2 - be 1) (al 2 - al 1)
    + p.l3 * pr p.L (-p.y23) (p.b2 - p.b3) (p.a2 - p.a3) (be 2 - be 3) (al 2 - al 3) := by
  unfold rowB; rw [Fin.sum_univ_four, pr_self _ _ _ _ (be 2)]
  simp only [Pt.aa0, Pt.aa1, Pt.aa2, Pt.aa3, Pt.bb0, Pt.bb1, Pt.bb2, Pt.bb3, Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3, Pt.xx20, Pt.xx21, Pt.xx23]; ring

theorem rowA3 : rowA p al be 3 = p.R * pr p.L p.x03 (p.a3 - -1) (p.b3 - -1) (al 3 - al 0) (be 3 - be 0)
    + pr p.L p.x13 (p.a3 - 0) (p.b3 - 0) (al 3 - al 1) (be 3 - be 1)
    + p.l2 * pr p.L (-p.y23) (p.a3 - p.a2) (p.b3 - p.b2) (al 3 - al 2) (be 3 - be 2) := by
  unfold rowA; rw [Fin.sum_univ_four, pr_self _ _ _ _ (al 3)]
  simp only [Pt.aa0, Pt.aa1, Pt.aa2, Pt.aa3, Pt.bb0, Pt.bb1, Pt.bb2, Pt.bb3, Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3, Pt.xx30, Pt.xx31, Pt.xx32]; ring

theorem rowB3 : rowB p al be 3 = p.R * pr p.L p.x03 (p.b3 - -1) (p.a3 - -1) (be 3 - be 0) (al 3 - al 0)
    + pr p.L p.x13 (p.b3 - 0) (p.a3 - 0) (be 3 - be 1) (al 3 - al 1)
    + p.l2 * pr p.L (-p.y23) (p.b3 - p.b2) (p.a3 - p.a2) (be 3 - be 2) (al 3 - al 2) := by
  unfold rowB; rw [Fin.sum_univ_four, pr_self _ _ _ _ (be 3)]
  simp only [Pt.aa0, Pt.aa1, Pt.aa2, Pt.aa3, Pt.bb0, Pt.bb1, Pt.bb2, Pt.bb3, Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3, Pt.xx30, Pt.xx31, Pt.xx32]; ring
end

/-! ## the letters -/
section
variable (p : Pt K) (al be : Fin 4 → K)
/-- the rotation and the change of the gap 0-1 -/
def thL : K := ((al 1 - al 0) - (be 1 - be 0)) / 2
def laL : K := ((al 1 - al 0) + (be 1 - be 0)) / 2
def sg2L : K := ((al 2 - al 1 - thL al be * p.a2) + (be 2 - be 1 + thL al be * p.b2)) / 2
def nu2L : K := ((al 2 - al 1 - thL al be * p.a2) - (be 2 - be 1 + thL al be * p.b2)) / 2
def sg3L : K := ((al 3 - al 1 - thL al be * p.a3) + (be 3 - be 1 + thL al be * p.b3)) / 2
def nu3L : K := ((al 3 - al 1 - thL al be * p.a3) - (be 3 - be 1 + thL al be * p.b3)) / 2
def U1L : K := (p.v * sg2L p al be + p.u * sg3L p al be) / p.rho
def W1L : K := (sg2L p al be - sg3L p al be) / p.rho
def G1L : K := (p.v * nu2L p al be + p.u * nu3L p al be) / p.rho
def V1L : K := (nu2L p al be - nu3L p al be) / p.rho
/-- the five letters of a displacement -/
def letters : Un K :=
  ⟨p.S * U1L p al be, p.S * laL al be / p.om, p.S * W1L p al be, G1L p al be, (p.S ^ 2 * V1L p al be - p.S * W1L p al be) / p.c ^ 2⟩
end

/-- the displacement written with the letters -/
structure Kin (p : Pt K) (al be : Fin 4 → K) (z : Un K) (th la U1 W1 V1 : K) : Prop where
  d0 : al 0 - al 1 = -th - la
  e0 : be 0 - be 1 = th - la
  d2 : al 2 - al 1 = th * p.a2 + (U1 + p.u * W1) + (z.G + p.u * V1)
  e2 : be 2 - be 1 = -(th * p.b2) + (U1 + p.u * W1) - (z.G + p.u * V1)
  d3 : al 3 - al 1 = th * p.a3 + (U1 - p.v * W1) + (z.G - p.v * V1)
  e3 : be 3 - be 1 = -(th * p.b3) + (U1 - p.v * W1) - (z.G - p.v * V1)
  hU : z.U = p.S * U1
  hW : z.W = p.S * W1
  hL : oL p z = p.S * la
  hV : Vv p z = p.S ^ 2 * V1

theorem om_ne {p : Pt K} (hp : Good p) : p.om ≠ 0 := by
  unfold Pt.om; exact mul_ne_zero (pow_ne_zero _ hp.r0) (pow_ne_zero _ hp.c0)

theorem kin_letters [CharZero K] {p : Pt K} (hp : Good p) (al be : Fin 4 → K) :
    Kin p al be (letters p al be) (thL al be) (laL al be) (U1L p al be) (W1L p al be) (V1L p al be) := by
  have hr := hp.r0
  have hc := hp.c0
  have ho := om_ne hp
  have s2 : U1L p al be + p.u * W1L p al be = sg2L p al be := by
    unfold U1L W1L; field_simp; unfold Pt.rho; ring
  have s3 : U1L p al be - p.v * W1L p al be = sg3L p al be := by
    unfold U1L W1L; field_simp; unfold Pt.rho; ring
  have n2 : G1L p al be + p.u * V1L p al be = nu2L p al be := by
    unfold G1L V1L; field_simp; unfold Pt.rho; ring
  have n3 : G1L p al be - p.v * V1L p al be = nu3L p al be := by
    unfold G1L V1L; field_simp; unfold Pt.rho; ring
  constructor
  · unfold thL laL; ring
  · unfold thL laL; ring
  · show _ = _ + _ + (G1L p al be + _); rw [s2, n2]; unfold sg2L nu2L; ring
  · show _ = _ + _ - (G1L p al be + _); rw [s2, n2]; unfold sg2L nu2L; ring
  · show _ = _ + _ + (G1L p al be - _); rw [s3, n3]; unfold sg3L nu3L; ring
  · show _ = _ + _ - (G1L p al be - _); rw [s3, n3]; unfold sg3L nu3L; ring
  · rfl
  · rfl
  · show p.om * (p.S * laL al be / p.om) = _; field_simp
  · show p.S * W1L p al be + p.c ^ 2 * ((p.S ^ 2 * V1L p al be - p.S * W1L p al be) / p.c ^ 2) = _; field_simp; ring

/-! ## facts about the positions -/
section
variable {p : Pt K} (hp : Good p)
include hp

theorem y3 : p.y23 ^ 3 * (p.rho ^ 3 * p.c ^ 3) = 1 := by
  have hr := hp.r0; have hc := hp.c0; unfold Pt.y23; field_simp
theorem y5 : p.y23 ^ 5 * (p.rho ^ 5 * p.c ^ 5) = 1 := by
  have hr := hp.r0; have hc := hp.c0; unfold Pt.y23; field_simp

theorem fM3 : p.l3 * ((p.y23 ^ 3 + p.L) * p.rho) * (1 + p.t) = p.u * p.a12 := by
  have h3 := y3 hp; have hJ := hp.hJ; unfold Pt.l3 Pt.ue3 Pt.om
  linear_combination (p.u * p.a12) * hJ + (p.J * (1 + p.t) * p.u * p.a12) * h3
theorem fM2 : p.l2 * ((p.y23 ^ 3 + p.L) * p.rho) * (1 + p.t) = p.v * p.a13 := by
  have h3 := y3 hp; have hJ := hp.hJ; unfold Pt.l2 Pt.ve2 Pt.om
  linear_combination (p.v * p.a13) * hJ + (p.J * (1 + p.t) * p.v * p.a13) * h3
theorem fE23 : p.l3 * (p.y23 ^ 5 * p.rho ^ 3 * p.c ^ 2) = p.ue3 := by
  have h5 := y5 hp; unfold Pt.l3 Pt.om; linear_combination p.ue3 * h5
theorem fE32 : p.l2 * (p.y23 ^ 5 * p.rho ^ 3 * p.c ^ 2) = p.ve2 := by
  have h5 := y5 hp; unfold Pt.l2 Pt.om; linear_combination p.ve2 * h5
theorem fx : p.ve2 * p.a02 * p.u = p.ue3 * p.a03 * p.v := by
  apply mul_left_cancel₀ hp.t0
  unfold Pt.ve2 Pt.ue3; linear_combination (p.u * p.v * p.J * p.a02) * hp.E2 - (p.u * p.v * p.J * p.a03) * hp.E1
end

/-! ## the five certificates, in plain letters -/

theorem alg_S2 {S c L R t u rho x12 x02 a12 a02 l3 ue3 y th la U1 W1 V1 Q k20 k21 s2 : K}
    (h12 : a12 = x12 ^ 3 - L) (h02 : a02 = L + x02 ^ 3) (E1 : t * a12 = (1 + t) * R * a02)
    (M3 : l3 * ((y ^ 3 + L) * rho) * (1 + t) = u * a12) (E23 : l3 * (y ^ 5 * rho ^ 3 * c ^ 2) = ue3) (hQ : c ^ 2 * Q = S ^ 2 * V1 - S * W1) :
    a12 * (S * U1) + (1 + t) * (R * (3 * x02 ^ 5 * (1 + s2) * (S * k20) - a02 * (S * la)) - 3 * x12 ^ 5 * s2 * (S * k21) - 3 * ue3 * Q)
      = (1 + t) * (S * (R * ((-x02 ^ 3 - L) * (th * (-(u * S)) + (U1 + u * W1 + la)) + 3 * x02 ^ 5 * k20 * (1 + s2))
        + ((x12 ^ 3 - L) * (th * (-(u * S)) + (U1 + u * W1)) - 3 * x12 ^ 5 * k21 * s2)
        + l3 * ((-y ^ 3 - L) * (th * (-(rho * S)) + rho * W1) + 3 * y ^ 5 * (rho ^ 2 * (S * V1 - W1)) * (-rho)))) := by
  subst h12 h02
  linear_combination (-S * (U1 + u * W1 - u * S * th)) * E1 + (S * (W1 - S * th)) * M3 + (3 * (1 + t) * Q) * E23 - (3 * (1 + t) * l3 * y ^ 5 * rho ^ 3) * hQ

theorem alg_N2 {S c L R t u rho x12 x02 a12 a02 l3 ue3 y th W1 V1 G Q k20 k21 s2 : K}
    (h12 : a12 = x12 ^ 3 - L) (h02 : a02 = L + x02 ^ 3) (hs : s2 = t - u) (E1 : t * a12 = (1 + t) * R * a02)
    (M3 : l3 * ((y ^ 3 + L) * rho) * (1 + t) = u * a12) (E23 : l3 * (y ^ 5 * rho ^ 3 * c ^ 2) = ue3) (hQ : c ^ 2 * Q = S ^ 2 * V1 - S * W1) :
    a12 * G - (1 + t) * (u * (3 * R * x02 ^ 5 * (S * k20) - 3 * x12 ^ 5 * (S * k21)) + 3 * ue3 * Q)
      = (1 + t) * (R * ((-x02 ^ 3 - L) * (th * (1 + s2) + (G + u * V1)) + 3 * x02 ^ 5 * k20 * (-(u * S)))
        + ((x12 ^ 3 - L) * (th * s2 + (G + u * V1)) - 3 * x12 ^ 5 * k21 * (-(u * S)))
        + l3 * ((-y ^ 3 - L) * (th * (-rho) + rho * V1) + 3 * y ^ 5 * (rho ^ 2 * (S * V1 - W1)) * (-(rho * S)))) := by
  subst h12 h02 hs
  linear_combination (-(th * (1 + (t - u)) + G + u * V1)) * E1 + (V1 - th) * M3 + (3 * (1 + t) * Q) * E23 - (3 * (1 + t) * l3 * y ^ 5 * rho ^ 3) * hQ

theorem alg_S3 {S c L R t v rho x13 x03 a13 a03 l2 ve2 y th la U1 W1 V1 Q k30 k31 s3 : K}
    (h13 : a13 = x13 ^ 3 - L) (h03 : a03 = L - x03 ^ 3) (E2 : t * a13 = (1 + t) * R * a03)
    (M2 : l2 * ((y ^ 3 + L) * rho) * (1 + t) = v * a13) (E32 : l2 * (y ^ 5 * rho ^ 3 * c ^ 2) = ve2) (hQ : c ^ 2 * Q = S ^ 2 * V1 - S * W1) :
    a13 * (S * U1) + (1 + t) * (-(R * (3 * x03 ^ 5 * (1 + s3) * (S * k30) + a03 * (S * la)) + 3 * x13 ^ 5 * s3 * (S * k31)) + 3 * ve2 * Q)
      = (1 + t) * (S * (R * ((x03 ^ 3 - L) * (th * (v * S) + (U1 - v * W1 + la)) - 3 * x03 ^ 5 * k30 * (1 + s3))
        + ((x13 ^ 3 - L) * (th * (v * S) + (U1 - v * W1)) - 3 * x13 ^ 5 * k31 * s3)
        + l2 * ((-y ^ 3 - L) * (th * (rho * S) - rho * W1) + 3 * y ^ 5 * (rho ^ 2 * (S * V1 - W1)) * rho))) := by
  subst h13 h03
  linear_combination (-S * (U1 - v * W1 + v * S * th)) * E2 - (S * (W1 - S * th)) * M2 - (3 * (1 + t) * Q) * E32 + (3 * (1 + t) * l2 * y ^ 5 * rho ^ 3) * hQ

theorem alg_N3 {S c L R t v rho x13 x03 a13 a03 l2 ve2 y th W1 V1 G Q k30 k31 s3 : K}
    (h13 : a13 = x13 ^ 3 - L) (h03 : a03 = L - x03 ^ 3) (hs : s3 = t + v) (E2 : t * a13 = (1 + t) * R * a03)
    (M2 : l2 * ((y ^ 3 + L) * rho) * (1 + t) = v * a13) (E32 : l2 * (y ^ 5 * rho ^ 3 * c ^ 2) = ve2) (hQ : c ^ 2 * Q = S ^ 2 * V1 - S * W1) :
    a13 * G - (1 + t) * (v * (3 * R * x03 ^ 5 * (S * k30) + 3 * x13 ^ 5 * (S * k31)) - 3 * ve2 * Q)
      = (1 + t) * (R * ((x03 ^ 3 - L) * (th * (1 + s3) + (G - v * V1)) - 3 * x03 ^ 5 * k30 * (v * S))
        + ((x13 ^ 3 - L) * (th * s3 + (G - v * V1)) - 3 * x13 ^ 5 * k31 * (v * S))
        + l2 * ((-y ^ 3 - L) * (th * rho - rho * V1) + 3 * y ^ 5 * (rho ^ 2 * (S * V1 - W1)) * (rho * S))) := by
  subst h13 h03 hs
  linear_combination (-(th * (1 + (t + v)) + G - v * V1)) * E2 - (V1 - th) * M2 - (3 * (1 + t) * Q) * E32 + (3 * (1 + t) * l2 * y ^ 5 * rho ^ 3) * hQ

theorem alg_Z0 {S L u v x02 x03 a02 a03 om l2 l3 ve2 ue3 th la La U1 W1 k20 k30 s2 s3 : K}
    (h02 : a02 = L + x02 ^ 3) (h03 : a03 = L - x03 ^ 3) (hl2 : l2 = om * ve2) (hl3 : l3 = om * ue3) (hoL : om * La = S * la)
    (hx : ve2 * a02 * u = ue3 * a03 * v) :
    om * ((2 + L) * La + ve2 * (a02 * (S * U1 + u * (S * W1) + S * la) - 3 * x02 ^ 5 * (1 + s2) * (S * k20))
        + ue3 * (a03 * (S * U1 - v * (S * W1) + S * la) + 3 * x03 ^ 5 * (1 + s3) * (S * k30)))
      = S * (((1 - L) * (-la) + 3 * la) + l2 * ((-x02 ^ 3 - L) * (th * (u * S) - (U1 + u * W1 + la)) - 3 * x02 ^ 5 * k20 * (1 + s2))
        + l3 * ((x03 ^ 3 - L) * (th * (-(v * S)) - (U1 - v * W1 + la)) + 3 * x03 ^ 5 * k30 * (1 + s3))) := by
  subst h02 h03
  linear_combination (2 + L) * hoL - (S * ((-x02 ^ 3 - L) * (th * (u * S) - (U1 + u * W1 + la)) - 3 * x02 ^ 5 * k20 * (1 + s2))) * hl2
    - (S * ((x03 ^ 3 - L) * (th * (-(v * S)) - (U1 - v * W1 + la)) + 3 * x03 ^ 5 * k30 * (1 + s3))) * hl3 + (om * S ^ 2 * th) * hx

/-! ## rows give `Lin` -/

theorem lin_of_kin [CharZero K] {p : Pt K} (hp : Good p) {al be : Fin 4 → K} {z : Un K} {th la U1 W1 V1 : K} (h : Kin p al be z th la U1 W1 V1)
    {pa pb : Fin 4 → K} (hA : ∀ i, rowA p al be i = pa i) (hB : ∀ i, rowB p al be i = pb i) :
    Lin p ⟨(pa 2 + pb 2) / 2, (pa 3 + pb 3) / 2, (pa 2 - pb 2) / 2, (pa 3 - pb 3) / 2, (pa 0 + pb 0) / (2 * p.om)⟩ z := by
  obtain ⟨k20, h20⟩ : ∃ k, k = (1 + p.s2) * (U1 + p.u * W1 + la) + p.u * p.S * (z.G + p.u * V1) := ⟨_, rfl⟩
  obtain ⟨k21, h21⟩ : ∃ k, k = p.s2 * (U1 + p.u * W1) + p.u * p.S * (z.G + p.u * V1) := ⟨_, rfl⟩
  obtain ⟨k30, h30⟩ : ∃ k, k = (1 + p.s3) * (U1 - p.v * W1 + la) - p.v * p.S * (z.G - p.v * V1) := ⟨_, rfl⟩
  obtain ⟨k31, h31⟩ : ∃ k, k = p.s3 * (U1 - p.v * W1) - p.v * p.S * (z.G - p.v * V1) := ⟨_, rfl⟩
  have H20 : K20 p z = p.S * k20 := by unfold K20 Nu2; rw [h.hU, h.hW, h.hL, h.hV, h20]; ring
  have H21 : K21 p z = p.S * k21 := by unfold K21 Nu2; rw [h.hU, h.hW, h.hV, h21]; ring
  have H30 : K30 p z = p.S * k30 := by unfold K30 Nu3; rw [h.hU, h.hW, h.hL, h.hV, h30]; ring
  have H31 : K31 p z = p.S * k31 := by unfold K31 Nu3; rw [h.hU, h.hW, h.hV, h31]; ring
  have hQ : p.c ^ 2 * z.Q = p.S ^ 2 * V1 - p.S * W1 := by have := h.hV; unfold Vv at this; rw [h.hW] at this; linear_combination this
  -- the pairs
  have a20 : p.a2 - -1 = (1 + p.s2) + (-(p.u * p.S)) := by unfold Pt.a2 Pt.s2; ring
  have b20 : p.b2 - -1 = (1 + p.s2) - (-(p.u * p.S)) := by unfold Pt.b2 Pt.s2; ring
  have a21 : p.a2 - 0 = p.s2 + (-(p.u * p.S)) := by unfold Pt.a2 Pt.s2; ring
  have b21 : p.b2 - 0 = p.s2 - (-(p.u * p.S)) := by unfold Pt.b2 Pt.s2; ring
  have a23 : p.a2 - p.a3 = -p.rho + (-(p.rho * p.S)) := by unfold Pt.a2 Pt.a3 Pt.rho; ring
  have b23 : p.b2 - p.b3 = -p.rho - (-(p.rho * p.S)) := by unfold Pt.b2 Pt.b3 Pt.rho; ring
  have a30 : p.a3 - -1 = (1 + p.s3) + p.v * p.S := by unfold Pt.a3 Pt.s3; ring
  have b30 : p.b3 - -1 = (1 + p.s3) - p.v * p.S := by unfold Pt.b3 Pt.s3; ring
  have a31 : p.a3 - 0 = p.s3 + p.v * p.S := by unfold Pt.a3 Pt.s3; ring
  have b31 : p.b3 - 0 = p.s3 - p.v * p.S := by unfold Pt.b3 Pt.s3; ring
  have a32 : p.a3 - p.a2 = p.rho + p.rho * p.S := by unfold Pt.a2 Pt.a3 Pt.rho; ring
  have b32 : p.b3 - p.b2 = p.rho - p.rho * p.S := by unfold Pt.b2 Pt.b3 Pt.rho; ring
  have a01 : (-1 : K) - 0 = -1 + 0 := by ring
  have b01 : (-1 : K) - 0 = -1 - 0 := by ring
  have a02 : -1 - p.a2 = -(1 + p.s2) + p.u * p.S := by unfold Pt.a2 Pt.s2; ring
  have b02 : -1 - p.b2 = -(1 + p.s2) - p.u * p.S := by unfold Pt.b2 Pt.s2; ring
  have a03 : -1 - p.a3 = -(1 + p.s3) + (-(p.v * p.S)) := by unfold Pt.a3 Pt.s3; ring
  have b03 : -1 - p.b3 = -(1 + p.s3) - (-(p.v * p.S)) := by unfold Pt.b3 Pt.s3; ring
  have d20 : al 2 - al 0 = th * (p.a2 - -1) + (U1 + p.u * W1 + la) + (z.G + p.u * V1) := by linear_combination h.d2 - h.d0
  have e20 : be 2 - be 0 = -(th * (p.b2 - -1)) + (U1 + p.u * W1 + la) - (z.G + p.u * V1) := by linear_combination h.e2 - h.e0
  have d21 : al 2 - al 1 = th * (p.a2 - 0) + (U1 + p.u * W1) + (z.G + p.u * V1) := by linear_combination h.d2
  have e21 : be 2 - be 1 = -(th * (p.b2 - 0)) + (U1 + p.u * W1) - (z.G + p.u * V1) := by linear_combination h.e2
  have d23 : al 2 - al 3 = th * (p.a2 - p.a3) + p.rho * W1 + p.rho * V1 := by unfold Pt.rho; linear_combination h.d2 - h.d3
  have e23 : be 2 - be 3 = -(th * (p.b2 - p.b3)) + p.rho * W1 - p.rho * V1 := by unfold Pt.rho; linear_combination h.e2 - h.e3
  have d30 : al 3 - al 0 = th * (p.a3 - -1) + (U1 - p.v * W1 + la) + (z.G - p.v * V1) := by linear_combination h.d3 - h.d0
  have e30 : be 3 - be 0 = -(th * (p.b3 - -1)) + (U1 - p.v * W1 + la) - (z.G - p.v * V1) := by linear_combination h.e3 - h.e0
  have d31 : al 3 - al 1 = th * (p.a3 - 0) + (U1 - p.v * W1) + (z.G - p.v * V1) := by linear_combination h.d3
  have e31 : be 3 - be 1 = -(th * (p.b3 - 0)) + (U1 - p.v * W1) - (z.G - p.v * V1) := by linear_combination h.e3
  have d32 : al 3 - al 2 = th * (p.a3 - p.a2) + (-(p.rho * W1)) + (-(p.rho * V1)) := by unfold Pt.rho; linear_combination h.d3 - h.d2
  have e32 : be 3 - be 2 = -(th * (p.b3 - p.b2)) + (-(p.rho * W1)) - (-(p.rho * V1)) := by unfold Pt.rho; linear_combination h.e3 - h.e2
  have d01 : al 0 - al 1 = th * (-1 - 0) + (-la) + 0 := by linear_combination h.d0
  have e01 : be 0 - be 1 = -(th * (-1 - 0)) + (-la) - 0 := by linear_combination h.e0
  have d02 : al 0 - al 2 = th * (-1 - p.a2) + (-(U1 + p.u * W1 + la)) + (-(z.G + p.u * V1)) := by linear_combination h.d0 - h.d2
  have e02 : be 0 - be 2 = -(th * (-1 - p.b2)) + (-(U1 + p.u * W1 + la)) - (-(z.G + p.u * V1)) := by linear_combination h.e0 - h.e2
  have d03 : al 0 - al 3 = th * (-1 - p.a3) + (-(U1 - p.v * W1 + la)) + (-(z.G - p.v * V1)) := by linear_combination h.d0 - h.d3
  have e03 : be 0 - be 3 = -(th * (-1 - p.b3)) + (-(U1 - p.v * W1 + la)) - (-(z.G - p.v * V1)) := by linear_combination h.e0 - h.e3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- S2
    have hs : (pa 2 + pb 2) / 2 = p.R * ((-p.x02 ^ 3 - p.L) * (th * (-(p.u * p.S)) + (U1 + p.u * W1 + la)) + 3 * p.x02 ^ 5 * k20 * (1 + p.s2))
        + ((p.x12 ^ 3 - p.L) * (th * (-(p.u * p.S)) + (U1 + p.u * W1)) - 3 * p.x12 ^ 5 * k21 * p.s2)
        + p.l3 * ((-p.y23 ^ 3 - p.L) * (th * (-(p.rho * p.S)) + p.rho * W1) + 3 * p.y23 ^ 5 * (p.rho ^ 2 * (p.S * V1 - W1)) * (-p.rho)) := by
      rw [← hA 2, ← hB 2, rowA2, rowB2, h20, h21]
      linear_combination p.R / 2 * pr_add (L := p.L) (x := -p.x02) _ _ _ _ _ a20 b20 d20 e20 + 1 / 2 * pr_add (L := p.L) (x := p.x12) _ _ _ _ _ a21 b21 d21 e21
        + p.l3 / 2 * pr_add (L := p.L) (x := -p.y23) _ _ _ _ _ a23 b23 d23 e23
    show p.a12 * z.U + (1 + p.t) * (X2 p z - 3 * p.ue3 * z.Q) = (1 + p.t) * (p.S * ((pa 2 + pb 2) / 2))
    unfold X2; rw [hs, H20, H21, h.hU, h.hL]
    exact alg_S2 rfl rfl hp.E1 (fM3 hp) (fE23 hp) hQ
  · -- S3
    have hs : (pa 3 + pb 3) / 2 = p.R * ((p.x03 ^ 3 - p.L) * (th * (p.v * p.S) + (U1 - p.v * W1 + la)) - 3 * p.x03 ^ 5 * k30 * (1 + p.s3))
        + ((p.x13 ^ 3 - p.L) * (th * (p.v * p.S) + (U1 - p.v * W1)) - 3 * p.x13 ^ 5 * k31 * p.s3)
        + p.l2 * ((-p.y23 ^ 3 - p.L) * (th * (p.rho * p.S) - p.rho * W1) + 3 * p.y23 ^ 5 * (p.rho ^ 2 * (p.S * V1 - W1)) * p.rho) := by
      rw [← hA 3, ← hB 3, rowA3, rowB3, h30, h31]
      linear_combination p.R / 2 * pr_add (L := p.L) (x := p.x03) _ _ _ _ _ a30 b30 d30 e30 + 1 / 2 * pr_add (L := p.L) (x := p.x13) _ _ _ _ _ a31 b31 d31 e31
        + p.l2 / 2 * pr_add (L := p.L) (x := -p.y23) _ _ _ _ _ a32 b32 d32 e32
    show p.a13 * z.U + (1 + p.t) * (X3 p z + 3 * p.ve2 * z.Q) = (1 + p.t) * (p.S * ((pa 3 + pb 3) / 2))
    unfold X3; rw [hs, H30, H31, h.hU, h.hL]
    exact alg_S3 rfl rfl hp.E2 (fM2 hp) (fE32 hp) hQ
  · -- N2
    have hs : (pa 2 - pb 2) / 2 = p.R * ((-p.x02 ^ 3 - p.L) * (th * (1 + p.s2) + (z.G + p.u * V1)) + 3 * p.x02 ^ 5 * k20 * (-(p.u * p.S)))
        + ((p.x12 ^ 3 - p.L) * (th * p.s2 + (z.G + p.u * V1)) - 3 * p.x12 ^ 5 * k21 * (-(p.u * p.S)))
        + p.l3 * ((-p.y23 ^ 3 - p.L) * (th * (-p.rho) + p.rho * V1) + 3 * p.y23 ^ 5 * (p.rho ^ 2 * (p.S * V1 - W1)) * (-(p.rho * p.S))) := by
      rw [← hA 2, ← hB 2, rowA2, rowB2, h20, h21]
      linear_combination p.R / 2 * pr_sub (L := p.L) (x := -p.x02) _ _ _ _ _ a20 b20 d20 e20 + 1 / 2 * pr_sub (L := p.L) (x := p.x12) _ _ _ _ _ a21 b21 d21 e21
        + p.l3 / 2 * pr_sub (L := p.L) (x := -p.y23) _ _ _ _ _ a23 b23 d23 e23
    show p.a12 * z.G - (1 + p.t) * (p.u * (3 * p.R * p.x02 ^ 5 * K20 p z - 3 * p.x12 ^ 5 * K21 p z) + 3 * p.ue3 * z.Q) = (1 + p.t) * ((pa 2 - pb 2) / 2)
    rw [hs, H20, H21]
    exact alg_N2 rfl rfl rfl hp.E1 (fM3 hp) (fE23 hp) hQ
  · -- N3
    have hs : (pa 3 - pb 3) / 2 = p.R * ((p.x03 ^ 3 - p.L) * (th * (1 + p.s3) + (z.G - p.v * V1)) - 3 * p.x03 ^ 5 * k30 * (p.v * p.S))
        + ((p.x13 ^ 3 - p.L) * (th * p.s3 + (z.G - p.v * V1)) - 3 * p.x13 ^ 5 * k31 * (p.v * p.S))
        + p.l2 * ((-p.y23 ^ 3 - p.L) * (th * p.rho - p.rho * V1) + 3 * p.y23 ^ 5 * (p.rho ^ 2 * (p.S * V1 - W1)) * (p.rho * p.S)) := by
      rw [← hA 3, ← hB 3, rowA3, rowB3, h30, h31]
      linear_combination p.R / 2 * pr_sub (L := p.L) (x := p.x03) _ _ _ _ _ a30 b30 d30 e30 + 1 / 2 * pr_sub (L := p.L) (x := p.x13) _ _ _ _ _ a31 b31 d31 e31
        + p.l2 / 2 * pr_sub (L := p.L) (x := -p.y23) _ _ _ _ _ a32 b32 d32 e32
    show p.a13 * z.G - (1 + p.t) * (p.v * (3 * p.R * p.x03 ^ 5 * K30 p z + 3 * p.x13 ^ 5 * K31 p z) - 3 * p.ve2 * z.Q) = (1 + p.t) * ((pa 3 - pb 3) / 2)
    rw [hs, H30, H31]
    exact alg_N3 rfl rfl rfl hp.E2 (fM2 hp) (fE32 hp) hQ
  · -- Z0
    have ho := om_ne hp
    have hs : (pa 0 + pb 0) / 2 = ((1 - p.L) * (-la) + 3 * la)
        + p.l2 * ((-p.x02 ^ 3 - p.L) * (th * (p.u * p.S) - (U1 + p.u * W1 + la)) - 3 * p.x02 ^ 5 * k20 * (1 + p.s2))
        + p.l3 * ((p.x03 ^ 3 - p.L) * (th * (-(p.v * p.S)) - (U1 - p.v * W1 + la)) + 3 * p.x03 ^ 5 * k30 * (1 + p.s3)) := by
      rw [← hA 0, ← hB 0, rowA0, rowB0, h20, h30]
      linear_combination 1 / 2 * pr_add (L := p.L) (x := 1) _ _ _ _ _ a01 b01 d01 e01 + p.l2 / 2 * pr_add (L := p.L) (x := -p.x02) _ _ _ _ _ a02 b02 d02 e02
        + p.l3 / 2 * pr_add (L := p.L) (x := p.x03) _ _ _ _ _ a03 b03 d03 e03
    show (2 + p.L) * z.La + p.ve2 * (p.a02 * (z.U + p.u * z.W + oL p z) - 3 * p.x02 ^ 5 * (1 + p.s2) * K20 p z)
        + p.ue3 * (p.a03 * (z.U - p.v * z.W + oL p z) + 3 * p.x03 ^ 5 * (1 + p.s3) * K30 p z) = p.S * ((pa 0 + pb 0) / (2 * p.om))
    have hz : (pa 0 + pb 0) / (2 * p.om) = ((pa 0 + pb 0) / 2) / p.om := by field_simp
    rw [hz, hs, H20, H30, h.hU, h.hW, h.hL]
    apply mul_left_cancel₀ ho
    rw [alg_Z0 (S := p.S) (L := p.L) (th := th) (k20 := k20) (k30 := k30) (s2 := p.s2) (s3 := p.s3) (U1 := U1) (W1 := W1) (x02 := p.x02) (x03 := p.x03)
      (a02 := p.a02) (a03 := p.a03) rfl rfl (show p.l2 = p.om * p.ve2 from rfl) (show p.l3 = p.om * p.ue3 from rfl) (show p.om * z.La = p.S * la from h.hL) (fx hp)]
    field_simp

/-! ## the sum `sum m' q al = 0` in the letters -/

theorem HH_of_kin {p : Pt K} (hp : Good p) {al be : Fin 4 → K} {z : Un K} {th la U1 W1 V1 : K} (h : Kin p al be z th la U1 W1 V1) {q0 q1 q2 q3 : K}
    (hq : p.R * q0 * al 0 + q1 * al 1 + p.l2 * q2 * al 2 + p.l3 * q3 * al 3 = 0) (hs : p.R * q0 + q1 + p.l2 * q2 + p.l3 * q3 = 0)
    (hr : -(p.R * q0) + p.l2 * q2 * p.a2 + p.l3 * q3 * p.a3 = 0) : HH p z q0 q2 q3 = 0 := by
  have ho := om_ne hp
  have e : p.l2 * q2 * (U1 + p.u * W1 + (z.G + p.u * V1)) + p.l3 * q3 * (U1 - p.v * W1 + (z.G - p.v * V1)) - p.R * q0 * la = 0 := by
    linear_combination hq - al 1 * hs - th * hr - p.R * q0 * h.d0 - p.l2 * q2 * h.d2 - p.l3 * q3 * h.d3
  have hL : p.om * z.La = p.S * la := h.hL
  apply mul_left_cancel₀ ho
  unfold HH; rw [h.hU, h.hW, h.hV]
  have e2 : p.l2 = p.om * p.ve2 := rfl
  have e3 : p.l3 = p.om * p.ue3 := rfl
  rw [e2, e3] at e
  linear_combination p.S ^ 2 * e - p.S * p.R * q0 * hL

/-- letters 0, `al 0 = 0`, centres of mass at 0: the displacement is 0 -/
theorem zero_of_kin {p : Pt K} (hp : Good p) {al be : Fin 4 → K} {th la U1 W1 V1 : K} (h : Kin p al be ⟨0, 0, 0, 0, 0⟩ th la U1 W1 V1) (h0 : al 0 = 0)
    (ha : p.R * al 0 + al 1 + p.l2 * al 2 + p.l3 * al 3 = 0) (hb : p.R * be 0 + be 1 + p.l2 * be 2 + p.l3 * be 3 = 0)
    (hN : 1 + p.l2 * (1 + p.a2) + p.l3 * (1 + p.a3) ≠ 0) (hM : p.R + 1 + p.l2 + p.l3 ≠ 0) : ∀ i, al i = 0 ∧ be i = 0 := by
  have hS := hp.S0
  have u1 : U1 = 0 := by
    have : (0 : K) = p.S * U1 := h.hU
    exact (mul_eq_zero.mp this.symm).resolve_left hS
  have w1 : W1 = 0 := by
    have : (0 : K) = p.S * W1 := h.hW
    exact (mul_eq_zero.mp this.symm).resolve_left hS
  have l1 : la = 0 := by
    have : p.om * 0 = p.S * la := h.hL
    rw [mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hS
  have v1 : V1 = 0 := by
    have : 0 + p.c ^ 2 * 0 = p.S ^ 2 * V1 := h.hV
    rw [mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 hS)
  subst u1 w1 l1 v1
  have d0 := h.d0; have d2 := h.d2; have d3 := h.d3; have e0 := h.e0; have e2 := h.e2; have e3 := h.e3
  simp only [mul_zero, add_zero, sub_zero] at d0 d2 d3 e0 e2 e3
  have t0 : th = 0 := by
    have : th * (1 + p.l2 * (1 + p.a2) + p.l3 * (1 + p.a3)) = 0 := by
      linear_combination ha - p.l2 * d2 - p.l3 * d3 + (1 + p.l2 + p.l3) * d0 - (1 + p.l2 + p.l3 + p.R) * h0
    exact (mul_eq_zero.mp this).resolve_right hN
  subst t0
  simp only [zero_mul, neg_zero] at d0 d2 d3 e0 e2 e3
  have a1 : al 1 = 0 := by linear_combination h0 - d0
  have b1 : be 1 = 0 := by
    have : (p.R + 1 + p.l2 + p.l3) * be 1 = 0 := by linear_combination hb - p.R * e0 - p.l2 * e2 - p.l3 * e3
    exact (mul_eq_zero.mp this).resolve_left hM
  have a2 : al 2 = 0 := by linear_combination d2 + a1
  have a3 : al 3 = 0 := by linear_combination d3 + a1
  have b0 : be 0 = 0 := by linear_combination e0 + b1
  have b2 : be 2 = 0 := by linear_combination e2 + b1
  have b3 : be 3 = 0 := by linear_combination e3 + b1
  intro i
  fin_cases i
  · exact ⟨h0, b0⟩
  · exact ⟨a1, b1⟩
  · exact ⟨a2, b2⟩
  · exact ⟨a3, b3⟩

end P32L

#print axioms P32L.kin_letters
#print axioms P32L.lin_of_kin
#print axioms P32L.HH_of_kin
#print axioms P32L.zero_of_kin

import L1

set_option autoImplicit false

/-!
# Sw.lean: exchange of the bodies 2 and 3

`D3`, the relations and the form `HH` under `KD.swap` / `KT.swap`: `D3` is the same, `EE s2 s3` becomes `EE s3 s2`, `HH u w` becomes `HH (ex3 u) (ex3 w)`.
So a statement that is proved for `x3 < x2` holds for all kites (EE, antiphase, `D3 /= 0`). The class OO is not symmetric (its relation changes).
-/

namespace KS

namespace KD

variable (k : KD)

/-- exchange of the components of the pairs 02 and 03 -/
def exV (x : Vec) : Vec := ⟨x.e01, x.r03, x.j03, x.r02, x.j02, x.e23, x.eps, x.om, x.al⟩

theorem swap_AC (x y : Vec) : k.swap.AC (exV x) (exV y) = k.AC x y := by
  have h : k.swap.K * k.swap.S22 = -(k.X3 * k.Y3) := k.swap.hS22
  have h' : k.K * k.swap.S22 = -(k.X3 * k.Y3) := h
  have h1 := k.hS22
  have h2 := k.XB
  have h3 := k.YB
  have e : k.swap.AC (exV x) (exV y) = x.al * y.al + k.T ^ 2 * (x.eps * y.eps) - k.T * (x.al * y.eps + x.eps * y.al) +
    k.T * k.K * k.B3 * k.B2 / 2 * (x.al * y.om + x.om * y.al) - k.T ^ 2 * k.K * k.B3 * k.B2 / 2 * (x.eps * y.om + x.om * y.eps) -
    k.K * k.swap.S22 * k.B2 ^ 2 * (x.om * y.om) := rfl
  rw [e]
  unfold AC
  linear_combination -(k.B2 ^ 2 * (x.om * y.om)) * h' + (k.B3 ^ 2 * (x.om * y.om)) * h1 - (x.om * y.om * k.Y3 * k.B2) * h2 - (x.om * y.om * k.X2 * k.B3) * h3

theorem swap_Q (x y : Vec) : k.swap.Q (exV x) (exV y) = k.Q x y := by
  have e : k.swap.Q (exV x) (exV y) = k.K * (x.e01 * y.e01 / k.pi ^ 5 +
    2 * k.n * ((x.r03 * y.r03 - x.j03 * y.j03) * k5r k.a3 k.b3 - (x.r03 * y.j03 + x.j03 * y.r03) * k5i k.a3 k.b3) +
    2 * k.m * ((x.r02 * y.r02 - x.j02 * y.j02) * k5r k.a2 k.b2 - (x.r02 * y.j02 + x.j02 * y.r02) * k5i k.a2 k.b2) +
    k.n * k.m / k.g ^ 5 * (x.e23 * y.e23)) - 12 * k.t0 / k.E * k.swap.AC (exV x) (exV y) := rfl
  rw [e, swap_AC]
  unfold Q
  ring

theorem swap_Xe : k.swap.Xe = exV k.Xe := rfl
theorem swap_Xa : k.swap.Xa = exV k.Xa := rfl
theorem swap_F2 : k.swap.F2 = exV k.F3 := rfl
theorem swap_F3 : k.swap.F3 = exV k.F2 := rfl
theorem swap_Xw : k.swap.Xw = exV k.Xw := by
  have e : k.swap.Xw = ⟨k.t0 * (k.B3 + k.B2), k.v * k.B2, k.v * k.B2 * k.T, k.u * k.B3, k.u * k.B3 * k.T, 0, 0, 1, 0⟩ := rfl
  rw [e, add_comm k.B3 k.B2]; rfl

/-- `D3` does not change when the bodies 2 and 3 are exchanged -/
theorem swap_D3 : k.swap.D3 = k.D3 := by
  unfold D3
  rw [swap_Xe, swap_Xw, swap_Xa]
  simp only [swap_Q]

theorem swap_N (x y : Vec) : k.swap.N (exV x) (exV y) = k.N x y := by
  unfold N
  rw [swap_Xe, swap_Xw, swap_Xa]
  simp only [swap_Q]

theorem swap_H (f2 f3 g2 g3 : ℝ) : k.swap.H f3 f2 g3 g2 = k.H f2 f3 g2 g3 := by
  have e2 : k.swap.B2 = k.B3 := rfl
  have e3 : k.swap.B3 = k.B2 := rfl
  unfold H
  rw [swap_F2, swap_F3, swap_N, swap_N, swap_N, k.N_symm k.F3 k.F2, e2, e3]
  ring

end KD

/-- exchange of the bodies 2 and 3 -/
def KT.swap (K : KT) : KT where
  toKD := K.toKD.swap
  y2 := K.y3
  y3 := K.y2
  p := K.p
  q := K.q
  hy2 := K.hy3
  hy3 := K.hy2
  hp := K.hp
  hq := K.hq
  hy2s := by
    have h := K.hy3s
    have e : K.toKD.swap.z2 = K.toKD.z3 := by
      show 2 * K.x3 + K.m * (K.x3 - K.x2) = 2 * K.x3 - K.m * (K.x2 - K.x3); ring
    rw [e]; exact h
  hy3s := by
    have h := K.hy2s
    have e : K.toKD.swap.z3 = K.toKD.z2 := by
      show 2 * K.x2 - K.n * (K.x3 - K.x2) = 2 * K.x2 + K.n * (K.x2 - K.x3); ring
    rw [e]; exact h
  hpr := by
    have h := K.hpr
    have e : K.toKD.swap.z0 = K.toKD.z0 := by show -(K.n * K.x3 + K.m * K.x2) = -(K.m * K.x2 + K.n * K.x3); ring
    have e1 : K.toKD.swap.M = K.toKD.M := by show 2 + K.n + K.m = 2 + K.m + K.n; ring
    rw [e, e1]; exact h
  hpi := by
    have h := K.hpi
    have e : K.toKD.swap.z0 = K.toKD.z0 := by show -(K.n * K.x3 + K.m * K.x2) = -(K.m * K.x2 + K.n * K.x3); ring
    have e1 : K.toKD.swap.M = K.toKD.M := by show 2 + K.n + K.m = 2 + K.m + K.n; ring
    rw [e, e1]; exact h

namespace KT

variable (K : KT)

/-- exchange of the last two components of a forcing -/
def ex3 (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (u.1, u.2.2, u.2.1)

theorem swap_M : K.swap.toKD.M = K.toKD.M := by show 2 + K.n + K.m = 2 + K.m + K.n; ring

theorem swap_EE (s2 s3 : ℝ) : K.swap.EE s3 s2 ↔ K.EE s2 s3 := by
  show 2 * K.p + s3 * (K.n * K.y3) + s2 * (K.m * K.y2) = 0 ↔ 2 * K.p + s2 * (K.m * K.y2) + s3 * (K.n * K.y3) = 0
  constructor <;> intro h <;> linarith

theorem swap_Anti (s2 s3 : ℝ) : K.swap.Anti s3 s2 ↔ K.Anti s2 s3 := by
  show -2 * K.q + s3 * (K.n * K.y3) + s2 * (K.m * K.y2) = 0 ↔ -2 * K.q + s2 * (K.m * K.y2) + s3 * (K.n * K.y3) = 0
  constructor <;> intro h <;> linarith

theorem swap_Mx : K.swap.Mx ↔ K.Mx := by
  show K.n * K.y3 = K.m * K.y2 ↔ K.m * K.y2 = K.n * K.y3
  exact eq_comm

theorem swap_Abr (s2 s3 : ℝ) : K.swap.Abr s3 s2 = K.Abr s2 s3 := by
  have e0 : K.swap.toKD.w0 = K.toKD.w0 := by show -(K.n * K.W3 + K.m * K.W2) = -(K.m * K.W2 + K.n * K.W3); ring
  have e2 : K.swap.toKD.w2 = K.toKD.w3 := by show 2 * K.W3 + K.m * (K.W3 - K.W2) = 2 * K.W3 - K.m * (K.W2 - K.W3); ring
  have e3 : K.swap.toKD.w3 = K.toKD.w2 := by show 2 * K.W2 - K.n * (K.W3 - K.W2) = 2 * K.W2 + K.n * (K.W2 - K.W3); ring
  unfold Abr
  rw [e0, e2, e3, swap_M]
  show 2 * (K.toKD.w0 * K.p - K.toKD.M * K.q) + s3 * (K.n * K.toKD.w3 * K.y3) + s2 * (K.m * K.toKD.w2 * K.y2) = _
  ring

theorem swap_HH (u w : ℝ × ℝ × ℝ) : K.swap.HH (ex3 u) (ex3 w) = K.HH u w := by
  have e2 : ∀ v : ℝ × ℝ × ℝ, K.swap.f2 (ex3 v).1 (ex3 v).2.1 (ex3 v).2.2 = K.f3 v.1 v.2.1 v.2.2 := by
    intro v; unfold f2 f3; rw [swap_M]
    show K.toKD.M * v.2.2 - (2 * v.1 + K.n * v.2.2 + K.m * v.2.1) = K.toKD.M * v.2.2 - (2 * v.1 + K.m * v.2.1 + K.n * v.2.2); ring
  have e3 : ∀ v : ℝ × ℝ × ℝ, K.swap.f3 (ex3 v).1 (ex3 v).2.1 (ex3 v).2.2 = K.f2 v.1 v.2.1 v.2.2 := by
    intro v; unfold f2 f3; rw [swap_M]
    show K.toKD.M * v.2.1 - (2 * v.1 + K.n * v.2.2 + K.m * v.2.1) = K.toKD.M * v.2.1 - (2 * v.1 + K.m * v.2.1 + K.n * v.2.2); ring
  unfold HH
  rw [e2, e2, e3, e3]
  exact K.toKD.swap_H _ _ _ _

theorem swap_bEE (s2 s3 : ℝ) : K.swap.bEE s3 s2 = ex3 (K.bEE s2 s3) := rfl
theorem swap_bAnti (s2 s3 : ℝ) : K.swap.bAnti s3 s2 = ex3 (K.bAnti s2 s3) := rfl

theorem swap_D3 : K.swap.toKD.D3 = K.toKD.D3 := K.toKD.swap_D3

end KT

end KS

#print axioms KS.KD.swap_D3
#print axioms KS.KT.swap_HH
#print axioms KS.KT.swap_Abr

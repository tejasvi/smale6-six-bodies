import BSw
import MD3

set_option autoImplicit false

/-!
# HA.lean: solutions of the linear rows with forcing in both kinds of rows

For the kites with `H = 0`: the solution itself is needed, not only the value of the form.
* `rep_solve`: the vector of a solution is `C0 Xe + C1 Xw + C2 Xa + y`, `y` from the forcing, `C` from the 3 x 3 system (`D3 /= 0`).
* `disp_vals`: the displacement from its vector.
* `sol_sym`: a solution in the gauge `dz_2 = 0` with conjugate symmetric forcing is conjugate symmetric; `rowsG_of_main`: its rows in the frame.
-/

namespace KS

namespace KD

variable {k : KD}

/-- the rows of the linearized core for the vector `x`, forcing `(f2, f3, f0)` in the rows W and `(g2, g3, g0)` in the rows Z -/
structure RowsG (k : KD) (x : Vec) (f2 f3 f0 g2 g3 g0 : ℝ) : Prop where
  z2 : 2 * (x.r02 * k.x2 + x.j02) + k.n * x.e23 * (k.x2 - k.x3) = 2 * k.u * k.dZ x - g2
  z3 : 2 * (x.r03 * k.x3 + x.j03) - k.m * x.e23 * (k.x2 - k.x3) = 2 * k.v * k.dZ x - g3
  z0 : 2 * x.e01 + k.m * (x.r02 - x.j02 * k.x2) + k.n * (x.r03 - x.j03 * k.x3) = 2 * k.t0 / k.E * k.T * k.dZ x - g0
  w2 : 2 * (x.r02 * k.W2 + x.j02) + k.n * x.e23 * (k.W2 - k.W3) = 2 * k.u * k.dW x - f2
  w3 : 2 * (x.r03 * k.W3 + x.j03) - k.m * x.e23 * (k.W2 - k.W3) = 2 * k.v * k.dW x - f3
  w0 : 2 * x.e01 + k.m * (x.r02 - x.j02 * k.W2) + k.n * (x.r03 - x.j03 * k.W3) = 2 * k.t0 / k.E * k.T * k.dW x - f0

/-- the part of the solution that comes from the forcing: five numbers; `y1` from the row `w0` or from the row `z0` -/
structure Fpart (k : KD) (f2 f3 f0 g2 g3 g0 y1 y2 z2 y3 z3 : ℝ) : Prop where
  a2 : 2 * (y2 * k.x2 + z2) = -g2
  b2 : 2 * (y2 * k.W2 + z2) = -f2
  a3 : 2 * (y3 * k.x3 + z3) = -g3
  b3 : 2 * (y3 * k.W3 + z3) = -f3
  b0 : 2 * y1 + k.m * (y2 - z2 * k.W2) + k.n * (y3 - z3 * k.W3) = -f0 ∨ 2 * y1 + k.m * (y2 - z2 * k.x2) + k.n * (y3 - z3 * k.x3) = -g0

/-- `x = c1 Xe + c2 Xw + c3 Xa + y` -/
structure IsRep (k : KD) (x : Vec) (c1 c2 c3 y1 y2 z2 y3 z3 : ℝ) : Prop where
  e01 : x.e01 = c1 * k.Xe.e01 + c2 * k.Xw.e01 + c3 * k.Xa.e01 + y1
  r02 : x.r02 = c1 * k.Xe.r02 + c2 * k.Xw.r02 + c3 * k.Xa.r02 + y2
  j02 : x.j02 = c1 * k.Xe.j02 + c2 * k.Xw.j02 + c3 * k.Xa.j02 + z2
  r03 : x.r03 = c1 * k.Xe.r03 + c2 * k.Xw.r03 + c3 * k.Xa.r03 + y3
  j03 : x.j03 = c1 * k.Xe.j03 + c2 * k.Xw.j03 + c3 * k.Xa.j03 + z3
  e23 : x.e23 = c1 * k.t3
  dZ : k.dZ x = -k.T * c1 + k.X2 * k.B3 * c2 + c3
  dW : k.dW x = -k.T * c1 + k.Y2 * k.B3 * c2 + c3

theorem rep {x : Vec} {f2 f3 f0 g2 g3 g0 y1 y2 z2 y3 z3 : ℝ} (hB3 : k.B3 ≠ 0) (hr : RowsG k x f2 f3 f0 g2 g3 g0) (hy : Fpart k f2 f3 f0 g2 g3 g0 y1 y2 z2 y3 z3) :
    ∃ c1 c2 c3 : ℝ, IsRep k x c1 c2 c3 y1 y2 z2 y3 z3 := by
  have ht3 := k.t3_ne
  have hd2 := k.d2_ne
  have hd3 := k.d3_ne
  have hXY : k.X2 - k.Y2 ≠ 0 := by
    have : k.X2 - k.Y2 = k.x2 - k.W2 := by unfold X2 Y2; ring
    rw [this]; exact hd2
  obtain ⟨c1, h1⟩ : ∃ c, x.e23 = c * k.t3 := ⟨x.e23 / k.t3, by field_simp⟩
  obtain ⟨c2, h2⟩ : ∃ c, k.dZ x - k.dW x = (k.X2 - k.Y2) * k.B3 * c := ⟨(k.dZ x - k.dW x) / ((k.X2 - k.Y2) * k.B3), by field_simp⟩
  obtain ⟨c3, h3⟩ : ∃ c, c = k.dZ x + k.T * c1 - k.X2 * k.B3 * c2 := ⟨_, rfl⟩
  have eZ : k.dZ x = -k.T * c1 + k.X2 * k.B3 * c2 + c3 := by linear_combination -h3
  have eW : k.dW x = -k.T * c1 + k.Y2 * k.B3 * c2 + c3 := by linear_combination -h3 - h2
  obtain ⟨z1, z2', z3', -, -⟩ := k.dZ_vals
  obtain ⟨w1, w2', w3', -, -⟩ := k.dW_vals
  obtain ⟨v1, v2, v3, -, -⟩ := k.e23_vals
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := k.rows_Xe
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := k.rows_Xw
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := k.rows_Xa
  rw [v1, z1] at a1 a2
  rw [v1, w1] at a4 a5
  rw [w1] at a6
  rw [z1] at a3
  rw [v2, z2'] at b1 b2
  rw [v2, w2'] at b4 b5
  rw [w2'] at b6
  rw [z2'] at b3
  rw [v3, z3'] at d1 d2
  rw [v3, w3'] at d4 d5
  rw [w3'] at d6
  rw [z3'] at d3
  have p1 : (k.x2 - k.W2) * (x.r02 - (c1 * k.Xe.r02 + c2 * k.Xw.r02 + c3 * k.Xa.r02 + y2)) = 0 := by
    linear_combination (1 / 2) * (hr.z2 - hr.w2) - (c1 / 2) * (a1 - a4) - (c2 / 2) * (b1 - b4) - (c3 / 2) * (d1 - d4) - (1 / 2) * (hy.a2 - hy.b2) -
      (k.n / 2 * ((k.x2 - k.x3) - (k.W2 - k.W3))) * h1 + k.u * (eZ - eW)
  have p2 : (k.x3 - k.W3) * (x.r03 - (c1 * k.Xe.r03 + c2 * k.Xw.r03 + c3 * k.Xa.r03 + y3)) = 0 := by
    linear_combination (1 / 2) * (hr.z3 - hr.w3) - (c1 / 2) * (a2 - a5) - (c2 / 2) * (b2 - b5) - (c3 / 2) * (d2 - d5) - (1 / 2) * (hy.a3 - hy.b3) +
      (k.m / 2 * ((k.x2 - k.x3) - (k.W2 - k.W3))) * h1 + k.v * (eZ - eW)
  have e2 := sub_eq_zero.mp ((mul_eq_zero.mp p1).resolve_left hd2)
  have e3 := sub_eq_zero.mp ((mul_eq_zero.mp p2).resolve_left hd3)
  have f2 : x.j02 = c1 * k.Xe.j02 + c2 * k.Xw.j02 + c3 * k.Xa.j02 + z2 := by
    linear_combination (1 / 2) * hr.z2 - (c1 / 2) * a1 - (c2 / 2) * b1 - (c3 / 2) * d1 - (1 / 2) * hy.a2 - (k.n / 2 * (k.x2 - k.x3)) * h1 + k.u * eZ - k.x2 * e2
  have f3 : x.j03 = c1 * k.Xe.j03 + c2 * k.Xw.j03 + c3 * k.Xa.j03 + z3 := by
    linear_combination (1 / 2) * hr.z3 - (c1 / 2) * a2 - (c2 / 2) * b2 - (c3 / 2) * d2 - (1 / 2) * hy.a3 + (k.m / 2 * (k.x2 - k.x3)) * h1 + k.v * eZ - k.x3 * e3
  refine ⟨c1, c2, c3, ?_, e2, f2, e3, f3, h1, eZ, eW⟩
  rcases hy.b0 with b0 | b0
  · linear_combination (1 / 2) * hr.w0 - (c1 / 2) * a6 - (c2 / 2) * b6 - (c3 / 2) * d6 - (1 / 2) * b0 + (k.t0 / k.E * k.T) * eW - (k.m / 2) * (e2 - k.W2 * f2) -
      (k.n / 2) * (e3 - k.W3 * f3)
  · linear_combination (1 / 2) * hr.z0 - (c1 / 2) * a3 - (c2 / 2) * b3 - (c3 / 2) * d3 - (1 / 2) * b0 + (k.t0 / k.E * k.T) * eZ - (k.m / 2) * (e2 - k.x2 * f2) -
      (k.n / 2) * (e3 - k.x3 * f3)

/-- the vector of the forcing part -/
def yV (y1 y2 z2 y3 z3 : ℝ) : Vec := ⟨y1, y2, z2, y3, z3, 0, 0, 0, 0⟩

theorem Q_rep {x : Vec} {c1 c2 c3 y1 y2 z2 y3 z3 : ℝ} (h : IsRep k x c1 c2 c3 y1 y2 z2 y3 z3) (z : Vec) :
    k.Q x z = c1 * k.Q k.Xe z + c2 * k.Q k.Xw z + c3 * k.Q k.Xa z + k.Q (yV y1 y2 z2 y3 z3) z := by
  obtain ⟨z1, z2', z3', -, -⟩ := k.dZ_vals
  obtain ⟨w1, w2', w3', -, -⟩ := k.dW_vals
  obtain ⟨v1, v2, v3, -, -⟩ := k.e23_vals
  have hz : k.dZ (yV y1 y2 z2 y3 z3) = 0 := by simp only [KD.dZ, yV]; ring
  have hw : k.dW (yV y1 y2 z2 y3 z3) = 0 := by simp only [KD.dW, yV]; ring
  unfold Q
  rw [k.AC_eq, k.AC_eq, k.AC_eq, k.AC_eq, k.AC_eq, h.e01, h.r02, h.j02, h.r03, h.j03, h.e23, h.dZ, h.dW, z1, z2', z3', w1, w2', w3', v1, v2, v3, hz, hw]
  simp only [yV]
  ring

/-- the three equations of the numbers `C` -/
structure Csol (k : KD) (C0 C1 C2 y1 y2 z2 y3 z3 : ℝ) : Prop where
  e : C0 * k.Q k.Xe k.Xe + C1 * k.Q k.Xw k.Xe + C2 * k.Q k.Xa k.Xe + k.Q (yV y1 y2 z2 y3 z3) k.Xe = 0
  w : C0 * k.Q k.Xe k.Xw + C1 * k.Q k.Xw k.Xw + C2 * k.Q k.Xa k.Xw + k.Q (yV y1 y2 z2 y3 z3) k.Xw = 0
  a : C0 * k.Q k.Xe k.Xa + C1 * k.Q k.Xw k.Xa + C2 * k.Q k.Xa k.Xa + k.Q (yV y1 y2 z2 y3 z3) k.Xa = 0

/-- **the vector of a solution** -/
theorem rep_solve {x : Vec} {a b q a' b' q' f2 f3 f0 g2 g3 g0 y1 y2 z2 y3 z3 C0 C1 C2 : ℝ} (hD : k.D3 ≠ 0) (hx : k.IsX x a b q a' b' q') (hr : RowsG k x f2 f3 f0 g2 g3 g0)
    (hy : Fpart k f2 f3 f0 g2 g3 g0 y1 y2 z2 y3 z3) (hC : Csol k C0 C1 C2 y1 y2 z2 y3 z3) : IsRep k x C0 C1 C2 y1 y2 z2 y3 z3 := by
  obtain ⟨c1, c2, c3, h⟩ := rep (k.Bne_of_D3 hD) hr hy
  have q1 := Q_adj hx k.rows_Xe
  have q2 := Q_adj hx k.rows_Xw
  have q3 := Q_adj hx k.rows_Xa
  rw [Q_rep h] at q1 q2 q3
  obtain ⟨d1, d2, d3⟩ := cram0 (c1 := c1 - C0) (c2 := c2 - C1) (c3 := c3 - C2) (by linear_combination q1 - hC.e) (by linear_combination q2 - hC.w) (by linear_combination q3 - hC.a) hD
  have e1 : c1 = C0 := by linarith
  have e2 : c2 = C1 := by linarith
  have e3 : c3 = C2 := by linarith
  rw [e1, e2, e3] at h
  exact h

/-! ### the displacement from its vector -/

theorem disp_vals {x : Vec} {a b q a' b' q' : ℝ} (hx : k.IsX x a b q a' b' q') {s S2 U2 S3 U3 : ℝ} (hs : 6 * k.pi ^ 5 * s = -(k.K * x.e01))
    (h2 : 3 * S2 = 2 * k.K * (x.r02 * k5r k.a2 k.b2 - x.j02 * k5i k.a2 k.b2)) (u2 : 3 * U2 = 2 * k.K * (x.r02 * k5i k.a2 k.b2 + x.j02 * k5r k.a2 k.b2))
    (h3 : 3 * S3 = 2 * k.K * (x.r03 * k5r k.a3 k.b3 - x.j03 * k5i k.a3 k.b3)) (u3 : 3 * U3 = 2 * k.K * (x.r03 * k5i k.a3 k.b3 + x.j03 * k5r k.a3 k.b3)) :
    q + q' = s ∧ (k.x2 - k.W2) * (a + k.x2 * q) = k.x2 * U2 + S2 + s * (1 + k.x2 * k.x2) ∧ (k.x3 - k.W3) * (b + k.x3 * q) = k.x3 * U3 + S3 + s * (1 + k.x3 * k.x3) ∧
      a' = U2 + k.x2 * s - (a + k.x2 * q) + k.W2 * q ∧ b' = U3 + k.x3 * s - (b + k.x3 * q) + k.W3 * q := by
  obtain ⟨s2, s2'⟩ := k5_inv k.N2_ne hx.r02 hx.j02
  obtain ⟨s3, s3'⟩ := k5_inv k.N3_ne hx.r03 hx.j03
  have e1 : q + q' = s := by
    have h1 : (6 * k.pi ^ 5) * (q + q' - s) = 0 := by linear_combination hx.e01 - hs
    have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 5 k.pi_ne))
    linarith
  have e2 : S2 = -(k.W2 * a + q + k.x2 * a' + q') := by linear_combination (1 / 3) * h2 + (2 / 3) * s2
  have e2' : U2 = a - k.W2 * q + a' - k.x2 * q' := by linear_combination (1 / 3) * u2 + (2 / 3) * s2'
  have e3 : S3 = -(k.W3 * b + q + k.x3 * b' + q') := by linear_combination (1 / 3) * h3 + (2 / 3) * s3
  have e3' : U3 = b - k.W3 * q + b' - k.x3 * q' := by linear_combination (1 / 3) * u3 + (2 / 3) * s3'
  refine ⟨e1, ?_, ?_, ?_, ?_⟩
  · rw [e2, e2', ← e1]; ring
  · rw [e3, e3', ← e1]; ring
  · rw [e2', ← e1]; ring
  · rw [e3', ← e1]; ring

end KD

end KS

namespace KSB

open KS KSM

variable {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

/-- conjugate symmetric displacement -/
def CSym (dz : Fin 4 → ℂ) : Prop := dz 1 = starRingEnd ℂ (dz 0) ∧ (dz 2).im = 0 ∧ (dz 3).im = 0

/-- **a solution in the gauge `dz_2 = 0` is conjugate symmetric** if the forcing is -/
theorem sol_sym (h : Frame k m0 c c' s Z W P) (hD : k.D3 ≠ 0) {dz dw g f : Fin 4 → ℂ} (hg : ∀ i, starRingEnd ℂ (g (Equiv.swap 0 1 i)) = g i)
    (hf : ∀ i, starRingEnd ℂ (f (Equiv.swap 0 1 i)) = f i) (h2 : dz 2 = 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = g i)
    (hW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = f i) : CSym dz ∧ CSym dw := by
  have hm := mass_s01 m0 (m0 * k.m) (m0 * k.n)
  have hcZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P (cs dz) (cs dw) i = g i := by
    intro i; rw [rowZ_cs hm (frame_Z h) (frame_W h) (frame_P h), hZ, hg]
  have hcW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P (cs dz) (cs dw) i = f i := by
    intro i; rw [linW_eq, rowZ_cs hm (frame_W h) (frame_Z h) (frame_P h), ← linW_eq, hW, hf]
  have key := inj_frame h hD (dz := fun i => 1 * cs dz i + (-1) * dz i) (dw := fun i => 1 * cs dw i + (-1) * dw i) (j0 := 2)
    (by simp only [cs, s01_2, h2, map_zero]; ring) (by intro i; rw [rowZ_lin, hcZ, hZ]; ring) (by intro i; rw [rowW_lin, hcW, hW]; ring)
  have e1 : ∀ i, starRingEnd ℂ (dz (Equiv.swap 0 1 i)) = dz i := fun i => by have h1 := (key i).1; simp only [cs] at h1; linear_combination h1
  have e2 : ∀ i, starRingEnd ℂ (dw (Equiv.swap 0 1 i)) = dw i := fun i => by have h1 := (key i).2; simp only [cs] at h1; linear_combination h1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have h1 := e1 1; rw [s01_1] at h1; exact h1.symm
  · have h1 := e1 2; rw [s01_2] at h1; exact Complex.conj_eq_iff_im.mp h1
  · have h1 := e1 3; rw [s01_3] at h1; exact Complex.conj_eq_iff_im.mp h1
  · have h1 := e2 1; rw [s01_1] at h1; exact h1.symm
  · have h1 := e2 2; rw [s01_2] at h1; exact Complex.conj_eq_iff_im.mp h1
  · have h1 := e2 3; rw [s01_3] at h1; exact Complex.conj_eq_iff_im.mp h1

/-- **the full proof's linear rows with forcing in the frame** -/
theorem rowsG_of_main (h : Frame k m0 c c' s Z W P) {dz dw : Fin 4 → ℂ} {d0 q d2 d3 d0' q' d2' d3' : ℝ}
    (hdz : HalfD c (2 + k.m + k.n) d0 q d2 d3 dz) (hdw : HalfD c' (2 + k.m + k.n) d0' q' d2' d3' dw)
    {x : KD.Vec} (hx : k.IsX x (d0 - d2) (d0 - d3) q (d0' - d2') (d0' - d3') q') {gr gi g2 g3 fr fi f2 f3 : ℝ}
    (hZ0 : K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw 0 = ((m0 * c : ℝ) : ℂ) * ((gr : ℂ) + (gi : ℂ) * Complex.I))
    (hZ2 : K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw 2 = ((m0 * k.m * c : ℝ) : ℂ) * (g2 : ℂ))
    (hZ3 : K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw 3 = ((m0 * k.n * c : ℝ) : ℂ) * (g3 : ℂ))
    (hW0 : K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw 0 = ((m0 * c' : ℝ) : ℂ) * ((fr : ℂ) + (fi : ℂ) * Complex.I))
    (hW2 : K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw 2 = ((m0 * k.m * c' : ℝ) : ℂ) * (f2 : ℂ))
    (hW3 : K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw 3 = ((m0 * k.n * c' : ℝ) : ℂ) * (f3 : ℂ)) :
    k.M * (2 * d0 + k.m * d2 + k.n * d3) = 2 * gr + k.m * g2 + k.n * g3 ∧ k.M * (2 * d0' + k.m * d2' + k.n * d3') = 2 * fr + k.m * f2 + k.n * f3 ∧
    KD.RowsG k x (f2 - (2 * d0' + k.m * d2' + k.n * d3')) (f3 - (2 * d0' + k.m * d2' + k.n * d3')) fi (g2 - (2 * d0 + k.m * d2 + k.n * d3)) (g3 - (2 * d0 + k.m * d2 + k.n * d3)) gi := by
  have hm0 := h.hm0.ne'
  have hM := M_pos k
  have hs := h.hq.ne'
  have hK := k.K_pos.ne'
  have hc := h.hc.ne'
  have hc' := h.hc'.ne
  have hm := k.hm.ne'
  have hn := k.hn.ne'
  have eM : k.M = 2 + k.m + k.n := rfl
  have hs3 : s ^ 3 = m0 * (2 + k.m + k.n) := h.hq3
  have hcc : c * c' * (k.K * (2 + k.m + k.n) ^ 2) = -s ^ 2 := h.hcc
  have hcc2 : c' * c * (k.K * (2 + k.m + k.n) ^ 2) = -s ^ 2 := by rw [mul_comm c' c]; exact hcc
  obtain ⟨z0, -, z2, z3⟩ := rowZ_real hm0 hM.ne' hs hK hs3 hcc k.c2r k.c2i k.c3r k.c3i (pairs_of h) (half_Z h) (half_W h) hdz hdw (ev_of hx)
  obtain ⟨w0, -, w2, w3⟩ := rowZ_real hm0 hM.ne' hs hK hs3 hcc2 k.c2r k.c2i k.c3r k.c3i (pairs_of h) (half_W h) (half_Z h) hdw hdz (ev_of hx).symm
  rw [hZ0] at z0
  rw [hZ2] at z2
  rw [hZ3] at z3
  rw [← linW_eq, hW0] at w0
  rw [← linW_eq, hW2] at w2
  rw [← linW_eq, hW3] at w3
  obtain ⟨A0r, A0i⟩ := re_im_eq (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero hm0 hc)) z0)
  have A2 := Complex.ofReal_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm0 hm) hc)) z2)
  have A3 := Complex.ofReal_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm0 hn) hc)) z3)
  obtain ⟨B0r, B0i⟩ := re_im_eq (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero hm0 hc')) w0)
  have B2 := Complex.ofReal_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm0 hm) hc')) w2)
  have B3 := Complex.ofReal_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm0 hn) hc')) w3)
  have rX2 : k.n * k.t3 * (k.X2 - k.X3) = -(2 * k.u * k.X2) := by rw [k.X23]; exact k.r2z
  have rX3 : k.m * k.t3 * (k.X2 - k.X3) = 2 * k.v * k.X3 := by rw [k.X23]; exact k.r3z
  have rY2 : k.n * k.t3 * (k.Y2 - k.Y3) = -(2 * k.u * k.Y2) := by rw [k.Y23]; exact k.r2w
  have rY3 : k.m * k.t3 * (k.Y2 - k.Y3) = 2 * k.v * k.Y3 := by rw [k.Y23]; exact k.r3w
  have hg : k.g ^ 3 = k.t3 + 1 := by unfold KD.t3; ring
  have hp : k.pi ^ 3 = k.t0 + 1 := by unfold KD.t0; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eM]; linear_combination -2 * A0r - k.m * A2 - k.n * A3
  · rw [eM]; linear_combination -2 * B0r - k.m * B2 - k.n * B3
  · apply mul_left_cancel₀ k.X23_ne
    linear_combination (k.X2 - k.X3) * A2 - (d2 - d3) * rX2 - 2 * k.u * hx.dz - (k.X2 - k.X3) * k.n * (d2 - d3) * hg
  · apply mul_left_cancel₀ k.X23_ne
    linear_combination (k.X2 - k.X3) * A3 + (d2 - d3) * rX3 - 2 * k.v * hx.dz + (k.X2 - k.X3) * k.m * (d2 - d3) * hg
  · linear_combination A0i - 2 * q * hp + q * k.t0E - (q + k.T * (d0 - d2)) * k.mu_rr - (q + k.T * (d0 - d3)) * k.nv_rr +
      (q + k.T * (k.dZ x + k.T * q)) * k.rr_t0 - k.T * k.rr * hx.dz - 2 * k.t0 / k.E * q * k.hE
  · apply mul_left_cancel₀ k.Y23_ne
    linear_combination (k.Y2 - k.Y3) * B2 - (d2' - d3') * rY2 - 2 * k.u * hx.dw - (k.Y2 - k.Y3) * k.n * (d2' - d3') * hg
  · apply mul_left_cancel₀ k.Y23_ne
    linear_combination (k.Y2 - k.Y3) * B3 + (d2' - d3') * rY3 - 2 * k.v * hx.dw + (k.Y2 - k.Y3) * k.m * (d2' - d3') * hg
  · linear_combination B0i - 2 * q' * hp + q' * k.t0E - (q' + k.T * (d0' - d2')) * k.mu_ss - (q' + k.T * (d0' - d3')) * k.nv_ss +
      (q' + k.T * (k.dW x + k.T * q')) * k.ss_t0 - k.T * k.ss * hx.dw - 2 * k.t0 / k.E * q' * k.hE

end KSB

#print axioms KS.KD.rep_solve
#print axioms KSB.sol_sym
#print axioms KSB.rowsG_of_main

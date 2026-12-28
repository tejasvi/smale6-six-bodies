import StripSmall
import TileLetters

set_option autoImplicit false

/-! # StripAct (INPUT 32, the strip): S5, the letters of a tile at a point of the strip

`T1eq`: the hypotheses of `small_of_strip` in one structure.  `actQ`: the letters `TL ℝ` of the tile.
`actQ_posF`: the 15 equations.  `actQ_balls`: the wide balls.  `actQ_out`: value = base + `c^3 * outF`.
`act_of_strip`: the same as one existence statement. -/

namespace P32S

open P32T P32L

/-- T1 in the letters (STRIP.md section 4): `y_k`, the ratio `mu`, the class `(s2, s3, t2, t3)` -/
structure T1eq (S v R l2 l3 t u y0 y1 y2 y3 mu s2 s3 t2 t3 : ℝ) : Prop where
  y0p : 0 < y0
  y1p : 0 < y1
  y2p : 0 < y2
  y3p : 0 < y3
  mup : 0 < mu
  hs2 : s2 = 1 ∨ s2 = -1
  hs3 : s3 = 1 ∨ s3 = -1
  ht2 : t2 = 1 ∨ t2 = -1
  ht3 : t3 = 1 ∨ t3 = -1
  e0 : y0^2*(1 + l2*(1+(t - u*(1+S))) + l3*(1+(t + v*(1+S)))) = 1
  e1 : y1^2*(R - l2*(t - u*(1+S)) - l3*(t + v*(1+S))) = 1
  e2 : y2^2*((R - l2*(t - u*(1+S)) - l3*(t + v*(1+S))) + (R + 1 + l2 + l3)*(t - u*(1+S))) = 1
  e3 : y3^2*((R - l2*(t - u*(1+S)) - l3*(t + v*(1+S))) + (R + 1 + l2 + l3)*(t + v*(1+S))) = 1
  E1 : mu*R*y0 = y1 + s2*l2*y2 + s3*l3*y3
  E2 : R*y0 = mu*(y1 + t2*l2*y2 + t3*l3*y3)

/-- the letters of the tile -/
noncomputable def actQ (T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3 : ℝ) : TL ℝ where
  S := S
  c := c
  v := v
  L := L
  R := R
  t := t
  u := u
  x12 := x12
  x13 := x13
  x02 := x02
  x03 := x03
  J := J
  T := T
  y2 := y2
  y3 := y3
  y0h := (y0-1)/((u+v)^2*c^3)
  y1h := (y1-1)/((u+v)^2*c^3)
  rr := (R-1)/((u+v)^2*c^3)
  mh := (mu-1)/((u+v)^2*c^3)
  mu := mu
  y0 := y0
  y1 := y1
  eJ := 1 + L*((u+v)^3*c^3)
  N1 := R - l2*(t - u*(1+S)) - l3*(t + v*(1+S))
  Mp := R + 1 + l2 + l3
  Y1S := y1 + t2*l2*y2 + t3*l3*y3
  s2c := s2
  s3c := s3
  t2c := t2
  t3c := t3

section
variable {T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3 : ℝ}

/-- **S5 (a)**: the 15 equations of the position tile. -/
theorem actQ_posF (h : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J)
    (k : T1eq S v R l2 l3 t u y0 y1 y2 y3 mu s2 s3 t2 t3) :
    ∀ i < 15, posF (actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3) i = 0 := by
  obtain ⟨-, hh⟩ := small_of_strip h k.y0p k.y1p k.y2p k.y3p k.mup k.hs2 k.hs3 k.ht2 k.ht3 rfl rfl rfl rfl k.e0 k.e1 k.e2 k.e3
    k.E1 k.E2
  obtain ⟨h11, h12, h13, h14⟩ := hh _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  have p := h.pos
  intro i hi
  interval_cases i
  · show (1+T^2)*S - 2*T = 0
    exact sub_eq_zero.mpr h.hS
  · show (1+T^2)*c - (1-T^2) = 0
    exact sub_eq_zero.mpr h.hc
  · show t*(x12^3-L) - (1+t)*R*(L+x02^3) = 0
    exact sub_eq_zero.mpr p.E1
  · show t*(x13^3-L) - (1+t)*R*(L-x03^3) = 0
    exact sub_eq_zero.mpr p.E2
  · show x12^2*((t-u)^2 - (u*S)^2) - 1 = 0
    exact sub_eq_zero.mpr p.q12
  · show x13^2*((t+v)^2 - (v*S)^2) - 1 = 0
    exact sub_eq_zero.mpr p.q13
  · show x02^2*((1+(t-u))^2 - (u*S)^2) - 1 = 0
    exact sub_eq_zero.mpr p.q02
  · show x03^2*((1+(t+v))^2 - (v*S)^2) - 1 = 0
    exact sub_eq_zero.mpr p.q03
  · exact sub_eq_zero.mpr k.e2
  · exact sub_eq_zero.mpr k.e3
  · show J*(1+t)*(1 + L*((u+v)^3*c^3)) - 1 = 0
    exact sub_eq_zero.mpr h.hJ
  · exact h11
  · exact h12
  · exact sub_eq_zero.mpr h13
  · exact sub_eq_zero.mpr h14

/-- **S5 (b)**: the wide balls. -/
theorem actQ_balls {q : TL ℝ} (hq : q = actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3)
    (h : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) (k : T1eq S v R l2 l3 t u y0 y1 y2 y3 mu s2 s3 t2 t3) :
    (998/1000 ≤ q.L ∧ q.L ≤ 1) ∧ (998/1000 ≤ q.R ∧ q.R ≤ 1003/1000) ∧ (9978/10000 ≤ q.mu ∧ q.mu ≤ 10022/10000) ∧
      (9982/10000 ≤ q.y0 ∧ q.y0 ≤ 1) ∧ (9985/10000 ≤ q.y1 ∧ q.y1 ≤ 10019/10000) ∧ (1 ≤ q.eJ ∧ q.eJ ≤ 10006/10000) ∧
      (9964/10000 ≤ q.N1 ∧ q.N1 ≤ 1003/1000) ∧ (1998/1000 ≤ q.Mp ∧ q.Mp ≤ 20051/10000) ∧
      (9964/10000 ≤ q.Y1S ∧ q.Y1S ≤ 1004/1000) := by
  obtain ⟨⟨b0, b1, b2, b3, b4, b5, b6⟩, -⟩ := small_of_strip h k.y0p k.y1p k.y2p k.y3p k.mup k.hs2 k.hs3 k.ht2 k.ht3 rfl rfl
    rfl rfl k.e0 k.e1 k.e2 k.e3 k.E1 k.E2
  rw [hq]
  exact ⟨⟨h.L0, h.L1.le⟩, ⟨h.R0, h.R1⟩, b2, b0, b1, b3, b4, b5, b6⟩

/-- **S5 (c)**: value = base + `c^3 * outF`. -/
theorem actQ_out {q : TL ℝ} (hq : q = actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3)
    (h : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) :
    q.L = 1 + c^3*outF q 0 ∧ q.R = 1 + c^3*outF q 1 ∧ q.mu = 1 + c^3*outF q 2 ∧ q.y0 = 1 + c^3*outF q 3 ∧
      q.y1 = 1 + c^3*outF q 4 ∧ q.eJ = 1 + c^3*outF q 5 ∧ q.N1 = 1 + c^3*outF q 6 ∧ q.Mp = 2 + c^3*outF q 7 ∧
      q.Y1S = 1 + c^3*outF q 8 ∧ l2 = c^3*outF q 9 ∧ l3 = c^3*outF q 10 := by
  have r0 : u+v ≠ 0 := (add_pos h.u0 h.v0).ne'
  have c0 : c ≠ 0 := h.c0.ne'
  have key : ∀ x : ℝ, (u+v)^2*c^3*(x/((u+v)^2*c^3)) = x := by intro x; field_simp
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = (R-1)/((u+v)^2*c^3) := ⟨_, rfl⟩
  obtain ⟨mh, hmh⟩ : ∃ mh, mh = (mu-1)/((u+v)^2*c^3) := ⟨_, rfl⟩
  obtain ⟨y0h, hy0⟩ : ∃ y0h, y0h = (y0-1)/((u+v)^2*c^3) := ⟨_, rfl⟩
  obtain ⟨y1h, hy1⟩ : ∃ y1h, y1h = (y1-1)/((u+v)^2*c^3) := ⟨_, rfl⟩
  have kr : (u+v)^2*c^3*rr = R - 1 := by rw [hrr]; exact key _
  have km : (u+v)^2*c^3*mh = mu - 1 := by rw [hmh]; exact key _
  have k0 : (u+v)^2*c^3*y0h = y0 - 1 := by rw [hy0]; exact key _
  have k1 : (u+v)^2*c^3*y1h = y1 - 1 := by rw [hy1]; exact key _
  have hl2 := h.hl2
  have hl3 := h.hl3
  rw [hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show L = 1 + c^3*(-((u+v)^3*(L+x02^3)*(x13^3-L)*J*(1+t)))
    linear_combination (-1)*h.hL
  · show R = 1 + c^3*((u+v)^2*((R-1)/((u+v)^2*c^3)))
    rw [← hrr]; linear_combination (-1)*kr
  · show mu = 1 + c^3*((u+v)^2*((mu-1)/((u+v)^2*c^3)))
    rw [← hmh]; linear_combination (-1)*km
  · show y0 = 1 + c^3*((u+v)^2*((y0-1)/((u+v)^2*c^3)))
    rw [← hy0]; linear_combination (-1)*k0
  · show y1 = 1 + c^3*((u+v)^2*((y1-1)/((u+v)^2*c^3)))
    rw [← hy1]; linear_combination (-1)*k1
  · show 1 + L*((u+v)^3*c^3) = 1 + c^3*(L*(u+v)^3)
    ring
  · show R - l2*(t - u*(1+S)) - l3*(t + v*(1+S)) = 1 + c^3*((u+v)^2*((R-1)/((u+v)^2*c^3) -
      (v*(x13^3-L)*J*(t - u*(1+S)) + u*(x12^3-L)*J*(t + v*(1+S)))))
    rw [← hrr]; linear_combination (-1)*kr - (t - u*(1+S))*hl2 - (t + v*(1+S))*hl3
  · show R + 1 + l2 + l3 = 2 + c^3*((u+v)^2*((R-1)/((u+v)^2*c^3) + v*(x13^3-L)*J + u*(x12^3-L)*J))
    rw [← hrr]; linear_combination (-1)*kr + hl2 + hl3
  · show y1 + t2*l2*y2 + t3*l3*y3 = 1 + c^3*((u+v)^2*((y1-1)/((u+v)^2*c^3) +
      (t2*(v*(x13^3-L)*J*y2) + t3*(u*(x12^3-L)*J*y3))))
    rw [← hy1]; linear_combination (-1)*k1 + t2*y2*hl2 + t3*y3*hl3
  · show l2 = c^3*((u+v)^2*(v*(x13^3-L)*J))
    linear_combination hl2
  · show l3 = c^3*((u+v)^2*(u*(x12^3-L)*J))
    linear_combination hl3

/-- **S5**: a point of the strip with T1 gives letters of a tile. -/
theorem act_of_strip (h : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J)
    (k : T1eq S v R l2 l3 t u y0 y1 y2 y3 mu s2 s3 t2 t3) :
    ∃ q : TL ℝ, q = actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3 ∧
      (∀ i < 15, posF q i = 0) ∧
      ((998/1000 ≤ q.L ∧ q.L ≤ 1) ∧ (998/1000 ≤ q.R ∧ q.R ≤ 1003/1000) ∧ (9978/10000 ≤ q.mu ∧ q.mu ≤ 10022/10000) ∧
        (9982/10000 ≤ q.y0 ∧ q.y0 ≤ 1) ∧ (9985/10000 ≤ q.y1 ∧ q.y1 ≤ 10019/10000) ∧ (1 ≤ q.eJ ∧ q.eJ ≤ 10006/10000) ∧
        (9964/10000 ≤ q.N1 ∧ q.N1 ≤ 1003/1000) ∧ (1998/1000 ≤ q.Mp ∧ q.Mp ≤ 20051/10000) ∧
        (9964/10000 ≤ q.Y1S ∧ q.Y1S ≤ 1004/1000)) ∧
      (q.L = 1 + c^3*outF q 0 ∧ q.R = 1 + c^3*outF q 1 ∧ q.mu = 1 + c^3*outF q 2 ∧ q.y0 = 1 + c^3*outF q 3 ∧
        q.y1 = 1 + c^3*outF q 4 ∧ q.eJ = 1 + c^3*outF q 5 ∧ q.N1 = 1 + c^3*outF q 6 ∧ q.Mp = 2 + c^3*outF q 7 ∧
        q.Y1S = 1 + c^3*outF q 8 ∧ l2 = c^3*outF q 9 ∧ l3 = c^3*outF q 10) :=
  ⟨_, rfl, actQ_posF h k, actQ_balls rfl h k, actQ_out rfl h⟩

end

end P32S

#print axioms P32S.actQ_posF
#print axioms P32S.actQ_balls
#print axioms P32S.actQ_out
#print axioms P32S.act_of_strip

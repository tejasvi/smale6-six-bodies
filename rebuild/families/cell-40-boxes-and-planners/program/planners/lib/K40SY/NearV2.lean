import K40SY.NearV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.NearV2` (k40Leaf1, 2026-12-24): the register of the root nearest to one of the four polynomials of a tube box

* `stepH`: the quartic and its three Taylor coefficients at a register (four Horner rows); `stepH_ok`;
* `lowE`: lower bound in units `2 ^ -QE`; `nr0`, `nr1`: the bounds `near0`, `near1` in integers (units `2 ^ -64`); `nr0_ok`, `nr1_ok`;
* **`nearP`**, **`nearP_ok`**: for a register `a` and three others: the distance of the root nearest to `a`.
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE K40G RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

section Prg

variable {A : Type}

/-- the quartic, its derivative, half the second and a sixth of the third derivative at `w` -/
def stepH (c4 c3 c2 c1 c0 w : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  mulF c4 w fun h1 => addF h1 c3 fun h2 => mulF h2 w fun h3 => addF h3 c2 fun h4 => mulF h4 w fun h5 => addF h5 c1 fun h6 => mulF h6 w fun h7 => addF h7 c0 fun pw =>
  addF h1 h2 fun g2 => mulF g2 w fun g3 => addF g3 h4 fun g4 => mulF g4 w fun g5 => addF g5 h6 fun dp =>
  addF h1 g2 fun k2 => mulF k2 w fun k3 => addF k3 g4 fun p2 => addF h1 k2 fun p3 => K pw dp p2 p3

theorem stepH_ok {c4 c3 c2 c1 c0 w : FR} {K : FR → FR → FR → FR → Option A} {r : A} (h : stepH c4 c3 c2 c1 c0 w K = some r) : ∃ pw dp p2 p3 : FR, K pw dp p2 p3 = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 a : P → ℂ, HolF μ c4 C4 → HolF μ c3 C3 → HolF μ c2 C2 → HolF μ c1 C1 → HolF μ c0 C0 → HolF μ w a →
      HolF μ pw (fun p => (((C4 p * a p + C3 p) * a p + C2 p) * a p + C1 p) * a p + C0 p) ∧ HolF μ dp (fun p => 4 * C4 p * a p ^ 3 + 3 * C3 p * a p ^ 2 + 2 * C2 p * a p + C1 p) ∧
      HolF μ p2 (fun p => 6 * C4 p * a p ^ 2 + 3 * C3 p * a p + C2 p) ∧ HolF μ p3 (fun p => 4 * C4 p * a p + C3 p) := by
  unfold stepH at h
  obtain ⟨h1, h, H1⟩ := mulF_ok h
  obtain ⟨h2, h, H2⟩ := addF_ok h
  obtain ⟨h3, h, H3⟩ := mulF_ok h
  obtain ⟨h4, h, H4⟩ := addF_ok h
  obtain ⟨h5, h, H5⟩ := mulF_ok h
  obtain ⟨h6, h, H6⟩ := addF_ok h
  obtain ⟨h7, h, H7⟩ := mulF_ok h
  obtain ⟨pw, h, H8⟩ := addF_ok h
  obtain ⟨g2, h, H9⟩ := addF_ok h
  obtain ⟨g3, h, H10⟩ := mulF_ok h
  obtain ⟨g4, h, H11⟩ := addF_ok h
  obtain ⟨g5, h, H12⟩ := mulF_ok h
  obtain ⟨dp, h, H13⟩ := addF_ok h
  obtain ⟨k2, h, H14⟩ := addF_ok h
  obtain ⟨k3, h, H15⟩ := mulF_ok h
  obtain ⟨p2, h, H16⟩ := addF_ok h
  obtain ⟨p3, h, H17⟩ := addF_ok h
  refine ⟨pw, dp, p2, p3, h, fun μ hμ C4 C3 C2 C1 C0 a k4 k3' k2' k1 k0 ka => ?_⟩
  have s1 := H1 μ hμ _ _ k4 ka
  have s2 := H2 μ hμ _ _ s1 k3'
  have s3 := H3 μ hμ _ _ s2 ka
  have s4 := H4 μ hμ _ _ s3 k2'
  have s5 := H5 μ hμ _ _ s4 ka
  have s6 := H6 μ hμ _ _ s5 k1
  have s7 := H7 μ hμ _ _ s6 ka
  have s8 := H8 μ hμ _ _ s7 k0
  have t2 := H9 μ hμ _ _ s1 s2
  have t3 := H10 μ hμ _ _ t2 ka
  have t4 := H11 μ hμ _ _ t3 s4
  have t5 := H12 μ hμ _ _ t4 ka
  have t6 := H13 μ hμ _ _ t5 s6
  have v2 := H14 μ hμ _ _ s1 t2
  have v3 := H15 μ hμ _ _ v2 ka
  have v4 := H16 μ hμ _ _ v3 t4
  have v5 := H17 μ hμ _ _ s1 v2
  exact ⟨s8, t6.congr fun p => by ring, v4.congr fun p => by ring, v5.congr fun p => by ring⟩

end Prg

/-! ## integers, units `2 ^ -64` -/

/-- lower bound of `‖f‖ 2 ^ QE` from the register of `f` -/
def lowE (x : FR) (QE : ℕ) : ℕ := Miss.lo x.a x.b x.m * 2 ^ QE / 2 ^ x.q

theorem lowE_le {z : ℝ} {x : FR} (QE : ℕ) (h : ((Miss.lo x.a x.b x.m : ℕ) : ℝ) ≤ z * 2 ^ x.q) : (lowE x QE : ℝ) ≤ z * 2 ^ QE := by
  have d : ((lowE x QE : ℕ) : ℝ) ≤ ((Miss.lo x.a x.b x.m * 2 ^ QE : ℕ) : ℝ) / ((2 ^ x.q : ℕ) : ℝ) := Nat.cast_div_le
  refine d.trans ?_
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ QE)
  linarith

/-- the first bound -/
def nr0 (c R s1 s2 s3 : ℕ) : ℕ := 16 * R * 2 ^ 256 / (c * (s1 * s2 * s3)) + 1
/-- a better bound from an old one -/
def nr1 (c R E1 E2 E3 s1 s2 s3 x : ℕ) : ℕ :=
  bsel (Nat.ble (x + 1) s1 && (Nat.ble (x + 1) s2 && Nat.ble (x + 1) s3)) (frc ((R * 2 ^ 192 + E1 * x * 2 ^ 128 + E2 * x ^ 2 * 2 ^ 64 + E3 * x ^ 3) * 2 ^ 64 / (c * ((s1 - x) * (s2 - x) * (s3 - x))) + 1) fun z => bsel (Nat.ble z x) z x) x
/-- the conditions of the first bound -/
def nrc (c E1 E2 E3 s1 s2 s3 : ℕ) : Bool :=
  Nat.ble 1 (c * (s1 * s2 * s3)) && (Nat.ble (48 * E1 * 2 ^ 192) (c * (s1 * s2 * s3)) && (Nat.ble (24 * E2 * 2 ^ 128) (c * (s2 * s3)) && Nat.ble (12 * E3 * 2 ^ 64) (c * s3)))

/-- the numbers behind the integers -/
structure NrD (c R E1 E2 E3 s1 s2 s3 : ℕ) (C R' F1 F2 F3 D M1 M2 M3 S1 S2 S3 : ℝ) : Prop where
  hc : (c : ℝ) ≤ C * 2 ^ 64
  hR : R' * 2 ^ 64 ≤ R
  h1 : F1 * 2 ^ 64 ≤ E1
  h2 : F2 * 2 ^ 64 ≤ E2
  h3 : F3 * 2 ^ 64 ≤ E3
  k1 : (s1 : ℝ) ≤ S1 * 2 ^ 64
  k2 : (s2 : ℝ) ≤ S2 * 2 ^ 64
  k3 : (s3 : ℝ) ≤ S3 * 2 ^ 64
  hD : 0 ≤ D
  d1 : D ≤ M1
  d2 : D ≤ M2
  d3 : D ≤ M3
  l1 : S1 - D ≤ M1
  l2 : S2 - D ≤ M2
  l3 : S3 - D ≤ M3
  main : C * D * M1 * M2 * M3 ≤ R' + F1 * D + F2 * D ^ 2 + F3 * D ^ 3

variable {c R E1 E2 E3 s1 s2 s3 : ℕ} {C R' F1 F2 F3 D M1 M2 M3 S1 S2 S3 : ℝ}

/-- the inequality with the integers in place of the numbers -/
theorem NrD.int (h : NrD c R E1 E2 E3 s1 s2 s3 C R' F1 F2 F3 D M1 M2 M3 S1 S2 S3) :
    (c / 2 ^ 64 : ℝ) * D * M1 * M2 * M3 ≤ R / 2 ^ 64 + E1 / 2 ^ 64 * D + E2 / 2 ^ 64 * D ^ 2 + E3 / 2 ^ 64 * D ^ 3 := by
  have p : (0 : ℝ) < 2 ^ 64 := by positivity
  have a1 : (c / 2 ^ 64 : ℝ) ≤ C := by rw [div_le_iff₀ p]; exact h.hc
  have a2 : R' ≤ (R / 2 ^ 64 : ℝ) := by rw [le_div_iff₀ p]; exact h.hR
  have a3 : F1 ≤ (E1 / 2 ^ 64 : ℝ) := by rw [le_div_iff₀ p]; exact h.h1
  have a4 : F2 ≤ (E2 / 2 ^ 64 : ℝ) := by rw [le_div_iff₀ p]; exact h.h2
  have a5 : F3 ≤ (E3 / 2 ^ 64 : ℝ) := by rw [le_div_iff₀ p]; exact h.h3
  have q0 := h.hD
  have q : 0 ≤ D * M1 * M2 * M3 := mul_nonneg (mul_nonneg (mul_nonneg q0 (q0.trans h.d1)) (q0.trans h.d2)) (q0.trans h.d3)
  have b1 := mul_le_mul_of_nonneg_right a1 q
  have b2 := mul_le_mul_of_nonneg_right a3 q0
  have b3 := mul_le_mul_of_nonneg_right a4 (pow_nonneg q0 2)
  have b4 := mul_le_mul_of_nonneg_right a5 (pow_nonneg q0 3)
  have m := h.main
  calc (c / 2 ^ 64 : ℝ) * D * M1 * M2 * M3 = c / 2 ^ 64 * (D * M1 * M2 * M3) := by ring
    _ ≤ C * (D * M1 * M2 * M3) := b1
    _ = C * D * M1 * M2 * M3 := by ring
    _ ≤ _ := m
    _ ≤ _ := by linarith

theorem nr0_ok (h : NrD c R E1 E2 E3 s1 s2 s3 C R' F1 F2 F3 D M1 M2 M3 S1 S2 S3) (hc : nrc c E1 E2 E3 s1 s2 s3 = true) : D * 2 ^ 64 ≤ (nr0 c R s1 s2 s3 : ℝ) := by
  simp only [nrc, Bool.and_eq_true] at hc
  obtain ⟨c0, c1, c2, c3⟩ := hc
  have c0 := Nat.le_of_ble_eq_true c0
  have c1 := Nat.le_of_ble_eq_true c1
  have c2 := Nat.le_of_ble_eq_true c2
  have c3 := Nat.le_of_ble_eq_true c3
  have n0 : c * (s1 * s2 * s3) ≠ 0 := by omega
  have p0 : 0 < c := Nat.pos_of_ne_zero fun e => n0 (by rw [e, zero_mul])
  have p1 : 0 < s1 := Nat.pos_of_ne_zero fun e => n0 (by rw [e]; ring)
  have p2 : 0 < s2 := Nat.pos_of_ne_zero fun e => n0 (by rw [e]; ring)
  have p3 : 0 < s3 := Nat.pos_of_ne_zero fun e => n0 (by rw [e]; ring)
  have r0 : (0 : ℝ) < c := by exact_mod_cast p0
  have r1 : (0 : ℝ) < s1 := by exact_mod_cast p1
  have r2 : (0 : ℝ) < s2 := by exact_mod_cast p2
  have r3 : (0 : ℝ) < s3 := by exact_mod_cast p3
  have d1 : (48 : ℝ) * E1 * 2 ^ 192 ≤ c * (s1 * s2 * s3) := by exact_mod_cast c1
  have d2 : (24 : ℝ) * E2 * 2 ^ 128 ≤ c * (s2 * s3) := by exact_mod_cast c2
  have d3 : (12 : ℝ) * E3 * 2 ^ 64 ≤ c * s3 := by exact_mod_cast c3
  have t (s : ℕ) (S M : ℝ) (a : (s : ℝ) ≤ S * 2 ^ 64) (b : S - D ≤ M) (e : D ≤ M) : (s / 2 ^ 64 / 2 : ℝ) ≤ M := by
    have : (s / 2 ^ 64 : ℝ) ≤ S := by rw [div_le_iff₀ (by positivity)]; exact a
    linarith
  have k := near0 (c := (c / 2 ^ 64 : ℝ)) (R := (R / 2 ^ 64 : ℝ)) (E1 := (E1 / 2 ^ 64 : ℝ)) (E2 := (E2 / 2 ^ 64 : ℝ)) (E3 := (E3 / 2 ^ 64 : ℝ)) (m1 := (s1 / 2 ^ 64 / 2 : ℝ)) (m2 := (s2 / 2 ^ 64 / 2 : ℝ)) (m3 := (s3 / 2 ^ 64 / 2 : ℝ))
    (by positivity) (by positivity) (by positivity) (by positivity) h.hD h.d1 h.d2 h.d3 (t _ _ _ h.k1 h.l1 h.d1) (t _ _ _ h.k2 h.l2 h.d2) (t _ _ _ h.k3 h.l3 h.d3)
    (by
      have e : (c / 2 ^ 64 : ℝ) * (s1 / 2 ^ 64 / 2 * (s2 / 2 ^ 64 / 2) * (s3 / 2 ^ 64 / 2)) = c * (s1 * s2 * s3) / (8 * 2 ^ 256) := by first | (field_simp; ring) | field_simp
      rw [e, le_div_iff₀ (by positivity)]
      calc 6 * ((E1 : ℝ) / 2 ^ 64) * (8 * 2 ^ 256) = 48 * E1 * 2 ^ 192 := by ring
        _ ≤ _ := d1)
    (by
      have e : (c / 2 ^ 64 : ℝ) * (s2 / 2 ^ 64 / 2 * (s3 / 2 ^ 64 / 2)) = c * (s2 * s3) / (4 * 2 ^ 192) := by first | (field_simp; ring) | field_simp
      rw [e, le_div_iff₀ (by positivity)]
      calc 6 * ((E2 : ℝ) / 2 ^ 64) * (4 * 2 ^ 192) = 24 * E2 * 2 ^ 128 := by ring
        _ ≤ _ := d2)
    (by
      have e : (c / 2 ^ 64 : ℝ) * (s3 / 2 ^ 64 / 2) = c * s3 / (2 * 2 ^ 128) := by first | (field_simp; ring) | field_simp
      rw [e, le_div_iff₀ (by positivity)]
      calc 6 * ((E3 : ℝ) / 2 ^ 64) * (2 * 2 ^ 128) = 12 * E3 * 2 ^ 64 := by ring
        _ ≤ _ := d3) h.int
  have k' : D * 2 ^ 64 * (c * (s1 * s2 * s3)) ≤ 16 * R * 2 ^ 256 := by
    have e : D * ((c : ℝ) / 2 ^ 64 * (s1 / 2 ^ 64 / 2 * (s2 / 2 ^ 64 / 2) * (s3 / 2 ^ 64 / 2))) = D * (c * (s1 * s2 * s3)) / (8 * 2 ^ 256) := by first | (field_simp; ring) | field_simp
    rw [e, div_le_iff₀ (by positivity)] at k
    calc D * 2 ^ 64 * ((c : ℝ) * (s1 * s2 * s3)) = 2 ^ 64 * (D * (c * (s1 * s2 * s3))) := by ring
      _ ≤ 2 ^ 64 * (2 * ((R : ℝ) / 2 ^ 64) * (8 * 2 ^ 256)) := mul_le_mul_of_nonneg_left k (by positivity)
      _ = 16 * R * 2 ^ 256 := by first | (field_simp; ring) | field_simp
  have w := div_le_succ (16 * R * 2 ^ 256) (c * (s1 * s2 * s3)) (Nat.pos_of_ne_zero n0)
  have z : D * 2 ^ 64 ≤ ((16 * R * 2 ^ 256 : ℕ) : ℝ) / ((c * (s1 * s2 * s3) : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero n0)]; push_cast; linarith [k']
  exact z.trans w

theorem nr1_ok (h : NrD c R E1 E2 E3 s1 s2 s3 C R' F1 F2 F3 D M1 M2 M3 S1 S2 S3) (h0 : 0 < c) {x : ℕ} (hx : D * 2 ^ 64 ≤ (x : ℝ)) : D * 2 ^ 64 ≤ (nr1 c R E1 E2 E3 s1 s2 s3 x : ℝ) := by
  cases hc : (Nat.ble (x + 1) s1 && (Nat.ble (x + 1) s2 && Nat.ble (x + 1) s3)) with
  | false =>
    have e : nr1 c R E1 E2 E3 s1 s2 s3 x = x := by unfold nr1; rw [hc, bsel_f]
    rw [e]; exact hx
  | true =>
  obtain ⟨z, hz⟩ : ∃ z, z = (R * 2 ^ 192 + E1 * x * 2 ^ 128 + E2 * x ^ 2 * 2 ^ 64 + E3 * x ^ 3) * 2 ^ 64 / (c * ((s1 - x) * (s2 - x) * (s3 - x))) + 1 := ⟨_, rfl⟩
  have e : nr1 c R E1 E2 E3 s1 s2 s3 x = bsel (Nat.ble z x) z x := by
    have f : ∀ X : ℕ, frc X (fun z => bsel (Nat.ble z x) z x) = bsel (Nat.ble X x) X x := fun _ => rfl
    unfold nr1; rw [hc, bsel_t, f, hz]
  rw [e]
  cases Nat.ble z x with
  | false => rw [bsel_f]; exact hx
  | true =>
  rw [bsel_t]
  simp only [Bool.and_eq_true] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  have c1 := Nat.le_of_ble_eq_true c1
  have c2 := Nat.le_of_ble_eq_true c2
  have c3 := Nat.le_of_ble_eq_true c3
  have r0 : (0 : ℝ) < c := by exact_mod_cast h0
  have p : (0 : ℝ) < 2 ^ 64 := by positivity
  have y1 : (x : ℝ) < s1 := by exact_mod_cast c1
  have y2 : (x : ℝ) < s2 := by exact_mod_cast c2
  have y3 : (x : ℝ) < s3 := by exact_mod_cast c3
  have t (s : ℕ) (S M : ℝ) (a : (s : ℝ) ≤ S * 2 ^ 64) (b : S - D ≤ M) : (s / 2 ^ 64 : ℝ) - D ≤ M := by
    have : (s / 2 ^ 64 : ℝ) ≤ S := by rw [div_le_iff₀ p]; exact a
    linarith
  have k := near1 (c := (c / 2 ^ 64 : ℝ)) (R := (R / 2 ^ 64 : ℝ)) (E1 := (E1 / 2 ^ 64 : ℝ)) (E2 := (E2 / 2 ^ 64 : ℝ)) (E3 := (E3 / 2 ^ 64 : ℝ)) (s1 := (s1 / 2 ^ 64 : ℝ)) (s2 := (s2 / 2 ^ 64 : ℝ)) (s3 := (s3 / 2 ^ 64 : ℝ)) (x := (x / 2 ^ 64 : ℝ))
    (by positivity) h.hD (by rw [le_div_iff₀ p]; exact hx) (div_lt_div_of_pos_right y1 p) (div_lt_div_of_pos_right y2 p) (div_lt_div_of_pos_right y3 p) (t _ _ _ h.k1 h.l1) (t _ _ _ h.k2 h.l2) (t _ _ _ h.k3 h.l3)
    (by positivity) (by positivity) (by positivity) h.int
  have q1 : ((s1 - x : ℕ) : ℝ) = s1 - x := Nat.cast_sub (by omega)
  have q2 : ((s2 - x : ℕ) : ℝ) = s2 - x := Nat.cast_sub (by omega)
  have q3 : ((s3 - x : ℕ) : ℝ) = s3 - x := Nat.cast_sub (by omega)
  have n0 : 0 < c * ((s1 - x) * (s2 - x) * (s3 - x)) := Nat.mul_pos h0 (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have w := div_le_succ ((R * 2 ^ 192 + E1 * x * 2 ^ 128 + E2 * x ^ 2 * 2 ^ 64 + E3 * x ^ 3) * 2 ^ 64) (c * ((s1 - x) * (s2 - x) * (s3 - x))) n0
  rw [hz]
  refine le_trans ?_ w
  rw [le_div_iff₀ (by exact_mod_cast n0)]
  push_cast
  rw [q1, q2, q3]
  have e1 : D * ((c : ℝ) / 2 ^ 64 * ((s1 / 2 ^ 64 - x / 2 ^ 64) * (s2 / 2 ^ 64 - x / 2 ^ 64) * (s3 / 2 ^ 64 - x / 2 ^ 64))) = D * (c * ((s1 - x) * (s2 - x) * (s3 - x))) / 2 ^ 256 := by first | (field_simp; ring) | field_simp
  rw [e1, div_le_iff₀ (by positivity)] at k
  calc D * 2 ^ 64 * ((c : ℝ) * ((s1 - x) * (s2 - x) * (s3 - x))) = 2 ^ 64 * (D * (c * ((s1 - x) * (s2 - x) * (s3 - x)))) := by ring
    _ ≤ 2 ^ 64 * (((R : ℝ) / 2 ^ 64 + E1 / 2 ^ 64 * (x / 2 ^ 64) + E2 / 2 ^ 64 * (x / 2 ^ 64) ^ 2 + E3 / 2 ^ 64 * (x / 2 ^ 64) ^ 3) * 2 ^ 256) := mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by first | (field_simp; ring) | field_simp

end K40SY

#print axioms K40SY.stepH_ok
#print axioms K40SY.nr0_ok
#print axioms K40SY.nr1_ok

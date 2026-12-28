import K40W.FilV5

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FilV6` (k40Leaf1, 2026-12-23): the tests of the three rows next to a POLE of the light mass

Where `D = 0` the light mass `f = g T / (B D)` has a pole and no register; but `psi = 1 / f = B D / (g T)` has one, and at a datum it is real. Hoelder for a large mass: with `W = V / f^2`
`P^3 <= (M |psi| + K) |psi|^3 W`. `W = (psi k + z_p / A_p)^2 (Q_H / (u^2 v^2))^3`.
* `bgT`: the Hoelder inequality for a large mass fails; `bigC`: the tests of one relative sign; `bigF`: both signs (the pairs 0, 3 and 1, 2 have the same row `p`); **`bigF_ok`**; `bigQ`, `bigJ`: the same with the rows `q`, `j` (**`bigQ_ok`**, **`bigJ_ok`**);
* `fil6`: the mixed pair on every square, or `bigF` where it has no registers, then the fold; **`fil6_ok`** (the statement `T5` of `K40W.FilV5`).
-/

namespace K40W

/-! ## algebra -/

section Alg

variable {C : CC} {u v hq hj eq ej : ℂ} {f V : ℝ} {th : ℂ}

/-- **the row of `p` without a denominator** -/
theorem f_dn (nM : C.M ≠ 0) (np : C.Ap ≠ 0) (nq : C.Aq ≠ 0) (nj : C.Aj ≠ 0) (P : C.KP u v (eq * hq) (ej * hj) f V th) :
    (f : ℂ) * Flt.dnV C u v = Flt.gnV C u v * (ej * (u ^ 3 * hj) - eq * (v ^ 3 * hq)) := by
  have e := P.e1 _ (Or.inr (Or.inr rfl))
  have k : (f : ℂ) * Flt.dnV C u v = -((f : ℂ) * ((C.Aj * v ^ 2 - C.Aq * u ^ 2) * C.Dj u v)) / (C.M * (C.Aq * C.Aj)) := by unfold Flt.dnV CC.Dj; field_simp; try ring
  rw [k, e]
  unfold CC.L0 Flt.gnV; field_simp; try ring

/-- **the reciprocal of the light mass and `V / f^2`** for the letters `(σ t hq, σ hj)` -/
theorem big_val {σ t : ℂ} (nM : C.M ≠ 0) (np : C.Ap ≠ 0) (nq : C.Aq ≠ 0) (nj : C.Aj ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0) (nf : (f : ℂ) ≠ 0) (nG : Flt.gnV C u v * (u ^ 3 * hj - t * (v ^ 3 * hq)) ≠ 0)
    (P : C.KP u v (σ * t * hq) (σ * hj) f V th) : Flt.dnV C u v * (Flt.gnV C u v * (u ^ 3 * hj - t * (v ^ 3 * hq)))⁻¹ = σ / f ∧
      (Flt.dnV C u v * (Flt.gnV C u v * (u ^ 3 * hj - t * (v ^ 3 * hq)))⁻¹ * (C.mq * (C.Ap - C.Aq) / C.Ap * (u ^ 3 * hj) - t * (C.mj * (C.Aj - C.Ap) / C.Ap * (v ^ 3 * hq))) + C.zp / C.Ap) ^ 2 * (Flt.qhV C u v * (u ^ 2 * v ^ 2)⁻¹) ^ 3 = V / f ^ 2 := by
  have e := f_dn nM np nq nj P
  have h1 : Flt.dnV C u v * (Flt.gnV C u v * (u ^ 3 * hj - t * (v ^ 3 * hq)))⁻¹ = σ / f := by
    rw [← div_eq_mul_inv, div_eq_div_iff nG nf]
    linear_combination e
  refine ⟨h1, ?_⟩
  rw [h1]
  have k := P.en (1 / u ^ 2) (1 / v ^ 2) (mul_one_div_cancel (pow_ne_zero 2 nu)) (mul_one_div_cancel (pow_ne_zero 2 nv))
  have ht : th = f * (σ / f * (C.mq * (C.Ap - C.Aq) / C.Ap * (u ^ 3 * hj) - t * (C.mj * (C.Aj - C.Ap) / C.Ap * (v ^ 3 * hq))) + C.zp / C.Ap) := by
    refine mul_right_cancel₀ np ?_
    rw [P.e2]; field_simp; try ring
  have q : C.Q (1 / u ^ 2) (1 / v ^ 2) = Flt.qhV C u v * (u ^ 2 * v ^ 2)⁻¹ := by unfold CC.Q Flt.qhV; field_simp
  rw [k, ht, q]
  field_simp

/-- **the reciprocal and `V / f^2` from the row of `q`** (letters `hp`, `t hj`) -/
theorem big_valQ {hp t : ℂ} (nM : C.M ≠ 0) (np : C.Ap ≠ 0) (nq : C.Aq ≠ 0) (nj : C.Aj ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0) (nf : (f : ℂ) ≠ 0) (nG : Flt.gnV C u v * u * (v ^ 3 * hp - t * hj) ≠ 0) (P : C.KQ u v (t * hj) hp f V th) :
    (C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * (C.D0 - C.D1 * u ^ 3) * (Flt.gnV C u v * u * (v ^ 3 * hp - t * hj))⁻¹ = 1 / f ∧
      ((C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * (C.D0 - C.D1 * u ^ 3) * (Flt.gnV C u v * u * (v ^ 3 * hp - t * hj))⁻¹ * (C.mj * (C.Aq - C.Aj) / C.Aq * (v ^ 3 * hp) - t * (C.mp * (C.Ap - C.Aq) / C.Aq * hj)) + C.zq / C.Aq) ^ 2 * (Flt.qhV C u v * (v ^ 2)⁻¹) ^ 3 = V / f ^ 2 := by
  have e : (f : ℂ) * ((C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * (C.D0 - C.D1 * u ^ 3)) = Flt.gnV C u v * u * (v ^ 3 * hp - t * hj) := by
    have e := P.e1 _ (Or.inr (Or.inr rfl))
    have k : (f : ℂ) * ((C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * (C.D0 - C.D1 * u ^ 3)) = -((f : ℂ) * ((C.Ap - C.Aj * v ^ 2) * C.Dj u v)) / (C.M * (C.Aj * C.Ap)) := by unfold CC.D0 CC.D1 CC.Dj; field_simp; try ring
    rw [k, e]; unfold CC.L0 Flt.gnV; field_simp; try ring
  have h1 : (C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * (C.D0 - C.D1 * u ^ 3) * (Flt.gnV C u v * u * (v ^ 3 * hp - t * hj))⁻¹ = 1 / f := by
    rw [← div_eq_mul_inv, div_eq_div_iff nG nf]; linear_combination e
  refine ⟨h1, ?_⟩
  rw [h1]
  have k := P.en (1 / u ^ 2) (1 / v ^ 2) (mul_one_div_cancel (pow_ne_zero 2 nu)) (mul_one_div_cancel (pow_ne_zero 2 nv))
  have ht : th = f * (u ^ 3 * (1 / f * (C.mj * (C.Aq - C.Aj) / C.Aq * (v ^ 3 * hp) - t * (C.mp * (C.Ap - C.Aq) / C.Aq * hj)) + C.zq / C.Aq)) := by
    refine mul_right_cancel₀ nq ?_
    rw [P.e2]; field_simp; try ring
  have q : C.Q (1 / u ^ 2) (1 / v ^ 2) = Flt.qhV C u v * (v ^ 2)⁻¹ * (u ^ 2)⁻¹ := by unfold CC.Q Flt.qhV; field_simp
  rw [k, ht, q]
  field_simp

/-- **the reciprocal and `V / f^2` from the row of `j`** (letters `hp`, `t hq`) -/
theorem big_valJ {hp t : ℂ} (nM : C.M ≠ 0) (np : C.Ap ≠ 0) (nq : C.Aq ≠ 0) (nj : C.Aj ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0) (nf : (f : ℂ) ≠ 0) (nG : Flt.gnV C u v * v * (u ^ 3 * hp - t * hq) ≠ 0) (P : C.KJ u v hp (t * hq) f V th) :
    -((C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * (C.D0 - C.D1 * u ^ 3)) * (Flt.gnV C u v * v * (u ^ 3 * hp - t * hq))⁻¹ = 1 / f ∧
      (-((C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * (C.D0 - C.D1 * u ^ 3)) * (Flt.gnV C u v * v * (u ^ 3 * hp - t * hq))⁻¹ * (-(C.mq * (C.Aq - C.Aj) / C.Aj * (u ^ 3 * hp)) - t * -(C.mp * (C.Aj - C.Ap) / C.Aj * hq)) + C.zj / C.Aj) ^ 2 * (Flt.qhV C u v * (u ^ 2)⁻¹) ^ 3 = V / f ^ 2 := by
  have e : (f : ℂ) * -((C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * (C.D0 - C.D1 * u ^ 3)) = Flt.gnV C u v * v * (u ^ 3 * hp - t * hq) := by
    have e := P.e1 _ (Or.inr (Or.inr rfl))
    have k : (f : ℂ) * -((C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * (C.D0 - C.D1 * u ^ 3)) = (f : ℂ) * ((C.Aq * u ^ 2 - C.Ap) * C.Dj u v) / (C.M * (C.Ap * C.Aq)) := by unfold CC.D0 CC.D1 CC.Dj; field_simp; try ring
    rw [k, e]; unfold CC.L0 Flt.gnV; field_simp; try ring
  have h1 : -((C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * (C.D0 - C.D1 * u ^ 3)) * (Flt.gnV C u v * v * (u ^ 3 * hp - t * hq))⁻¹ = 1 / f := by
    rw [← div_eq_mul_inv, div_eq_div_iff nG nf]; linear_combination e
  refine ⟨h1, ?_⟩
  rw [h1]
  have k := P.en (1 / u ^ 2) (1 / v ^ 2) (mul_one_div_cancel (pow_ne_zero 2 nu)) (mul_one_div_cancel (pow_ne_zero 2 nv))
  have ht : th = f * (v ^ 3 * (1 / f * (-(C.mq * (C.Aq - C.Aj) / C.Aj * (u ^ 3 * hp)) - t * -(C.mp * (C.Aj - C.Ap) / C.Aj * hq)) + C.zj / C.Aj)) := by
    refine mul_right_cancel₀ nj ?_
    rw [P.e2]; field_simp; try ring
  have q : C.Q (1 / u ^ 2) (1 / v ^ 2) = Flt.qhV C u v * (u ^ 2)⁻¹ * (v ^ 2)⁻¹ := by unfold CC.Q Flt.qhV; field_simp
  rw [k, ht, q]
  field_simp

end Alg

/-- **the Hoelder inequality for a large mass** -/
theorem hoel_big {S M g f V : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M) (hg : 0 ≤ g) (n : NumF S M g f V) : (g ^ 4 + g ^ 3) ^ 3 ≤ (M * |1 / f| + (1 + g ^ 3)) * |1 / f| ^ 3 * (V / f ^ 2) := by
  have hf : 0 < |f| := abs_pos.mpr n.ne
  have h := n.hoel
  unfold HoelM at h
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = |f| := ⟨_, rfl⟩
  have e2 : f ^ 2 = φ ^ 2 := by rw [hφ, sq_abs]
  rw [abs_div, abs_one, e2, ← hφ]
  rw [← hφ] at h hf
  have p1 : 0 ≤ g ^ 4 + g ^ 3 := by positivity
  have p2 : ((g ^ 4 + g ^ 3) * φ ^ 2) ^ 3 ≤ (S + (1 + g ^ 3) * M * φ + (g ^ 4 + g ^ 3) * φ ^ 2) ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have : 0 ≤ (1 + g ^ 3) * M * φ := by positivity
    linarith
  have p3 := p2.trans h
  have k : (M * (1 / φ) + (1 + g ^ 3)) * (1 / φ) ^ 3 * (V / φ ^ 2) = (M + (1 + g ^ 3) * φ) * V / φ ^ 6 := by field_simp
  rw [k, le_div_iff₀ (by positivity)]
  calc (g ^ 4 + g ^ 3) ^ 3 * φ ^ 6 = ((g ^ 4 + g ^ 3) * φ ^ 2) ^ 3 := by ring
    _ ≤ _ := p3

namespace Flt

open PT PT.L35 PT.T1b K40F K40COV

variable {A : Type}

/-! ## the test for a large mass -/

/-- `16 |r| 2^q` at most, for a real number `r` in the register -/
def upA (x : FR) : ℕ := Nat.add (Nat.mul (nat_lit 16) (Nat.succ (L35.lo (rwa x)))) (rSR x)
/-- `16 V 2^q` at most, for a real number `V` in the register -/
def upV (x : FR) : ℕ := Nat.sub (uVr x) (nat_lit 0x800000000000000000000)

/-- `(M |r| + K) |r|^3 W < P^3` for `r` in `x`, `W` in `z` -/
def bgT (K1 M1 P0 : ℕ) (x z : FR) : Bool :=
  frc (upA x) fun a => frc (upV z) fun w => frc (Nat.add x.q 4) fun e => frc (Nat.add z.q 4) fun h =>
    Nat.blt (Nat.shiftLeft (Nat.mul (Nat.mul (Nat.add (Nat.mul M1 a) (Nat.shiftLeft K1 e)) (Nat.mul a (Nat.mul a a))) w) 60) (Nat.shiftLeft (Nat.mul P0 (Nat.mul P0 P0)) (Nat.add (Nat.add 20 (Nat.mul 4 e)) h))

theorem bgT_ok {μ : ℕ → ℂ} (h : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) {x z : FR} {r W : ℝ} {K1 M1 P0 : ℕ} (hx : Rg L35.y μ 1 x.q x.a x.b x.m (r : ℂ)) (hz : Rg L35.y μ 1 z.q z.a z.b z.m (W : ℂ)) (hW : 0 ≤ W)
    (ht : bgT K1 M1 P0 x z = true) {K M P : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hK1 : K * 2 ^ 20 ≤ K1) (hM1 : M * 2 ^ 20 ≤ M1) (hP : (P0 : ℝ) ≤ P * 2 ^ 20) : (M * |r| + K) * |r| ^ 3 * W < P ^ 3 := by
  obtain ⟨f0, g0, -, e2, -, -, e5⟩ := L35.sgn h hpr hx (by norm_num)
  rw [Complex.ofReal_re] at e5
  have up1 := abs_up e5
  have up2 := (up_ok' h hpr hz).trans (sub_ge _ _)
  unfold bgT at ht
  rw [frc_eq, frc_eq, frc_eq, frc_eq] at ht
  have ha : 16 * (|r| * 2 ^ x.q) ≤ ((upA x : ℕ) : ℝ) := by
    have : upA x = Nat.add (Nat.mul (nat_lit 16) (Nat.succ (ab1 f0))) (rSR x) := by unfold upA; rw [show L35.lo (rwa x) = ab1 f0 from e2]
    rw [this]; exact up1
  have hw : 16 * (W * 2 ^ z.q) ≤ ((upV z : ℕ) : ℝ) := up2
  obtain ⟨a, ea⟩ : ∃ a, a = upA x := ⟨_, rfl⟩
  obtain ⟨w, ew⟩ : ∃ w, w = upV z := ⟨_, rfl⟩
  rw [← ea] at ha ht
  rw [← ew] at hw ht
  have c := Nat.le_of_ble_eq_true ht
  simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.add_eq, Nat.mul_eq] at c
  have c' : ((M1 * a + K1 * 2 ^ (x.q + 4)) * (a * (a * a)) * w * 2 ^ 60 : ℝ) + 1 ≤ P0 * (P0 * P0) * 2 ^ (20 + 4 * (x.q + 4) + (z.q + 4)) := by exact_mod_cast c
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (x.q + 4) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ (z.q + 4) := ⟨_, rfl⟩
  have pE : 0 < E := by rw [hE]; positivity
  have pT : 0 < T := by rw [hT]; positivity
  have ha' : |r| * E ≤ a := by rw [hE, pow_add]; linarith
  have hw' : W * T ≤ w := by rw [hT, pow_add]; linarith
  have e4 : (2 : ℝ) ^ (20 + 4 * (x.q + 4) + (z.q + 4)) = 2 ^ 20 * E ^ 4 * T := by rw [pow_add, pow_add, hE, hT, ← pow_mul, mul_comm 4 (x.q + 4)]
  rw [e4, ← hE] at c'
  have a0 : 0 ≤ |r| * E := by positivity
  have w0 : 0 ≤ W * T := by positivity
  have b1 : (M * |r| + K) * E * 2 ^ 20 ≤ M1 * a + K1 * E := by
    have q1 : M * 2 ^ 20 * (|r| * E) ≤ M1 * a := mul_le_mul hM1 ha' a0 (Nat.cast_nonneg _)
    have q2 := mul_le_mul_of_nonneg_right hK1 pE.le
    calc (M * |r| + K) * E * 2 ^ 20 = M * 2 ^ 20 * (|r| * E) + K * 2 ^ 20 * E := by ring
      _ ≤ _ := add_le_add q1 q2
  have b2 : (|r| * E) ^ 3 ≤ (a : ℝ) ^ 3 := pow_le_pow_left₀ a0 ha' 3
  have b3 : (M * |r| + K) * E * 2 ^ 20 * (|r| * E) ^ 3 * (W * T) ≤ (M1 * a + K1 * E) * (a : ℝ) ^ 3 * w := by
    refine mul_le_mul (mul_le_mul b1 b2 (by positivity) (by positivity)) hw' w0 (by positivity)
  have b4 : (P0 : ℝ) ^ 3 ≤ (P * 2 ^ 20) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP 3
  have pos : (0 : ℝ) < E ^ 4 * T * 2 ^ 80 := by positivity
  refine lt_of_mul_lt_mul_right ?_ pos.le
  calc (M * |r| + K) * |r| ^ 3 * W * (E ^ 4 * T * 2 ^ 80) = (M * |r| + K) * E * 2 ^ 20 * (|r| * E) ^ 3 * (W * T) * 2 ^ 60 := by ring
    _ ≤ (M1 * a + K1 * E) * (a : ℝ) ^ 3 * w * 2 ^ 60 := mul_le_mul_of_nonneg_right b3 (by positivity)
    _ = (M1 * a + K1 * E) * (a * (a * a)) * w * 2 ^ 60 := by ring
    _ < P0 * (P0 * P0) * (2 ^ 20 * E ^ 4 * T) := lt_of_lt_of_le (lt_add_one _) c'
    _ = (P0 : ℝ) ^ 3 * (2 ^ 20 * E ^ 4 * T) := by ring
    _ ≤ (P * 2 ^ 20) ^ 3 * (2 ^ 20 * E ^ 4 * T) := mul_le_mul_of_nonneg_right b4 (by positivity)
    _ = P ^ 3 * (E ^ 4 * T * 2 ^ 80) := by ring

/-! ## the filter -/

/-- one relative sign `t`: `psi = B D / (g (tj - t tq))`; `cj, eq` = the letters with the factors of the energy, `q3 = (Q_H / (u^2 v^2))^3`; `true`: no datum -/
def bigC (H : HNum) (t : Bool) (BD g tj tq cj eq wp q3 : FR) : Option Bool :=
  pmF (!t) tj tq fun T => mulF g T fun G => invF G fun i => mulF BD i fun x => bsel (imT x) (some true)
    (pmF (!t) cj eq fun k => mulF x k fun h => addF h wp fun h => mulF h h fun h2 => mulF h2 q3 fun W => some (orB (imT W) (orB (ngT W) (bgT H.K1 H.M1 H.P0 x W))))

def orB2 (o : Option Bool) : Bool := match o with | some true => true | _ => false

/-- **the tests of the row `p` with the reciprocal of the light mass** -/
def bigF (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  mulF (sP1 c R) N.v2 fun a => mulF (sP2 c R) N.u2 fun b => subF a b fun B => mulF (sD1 c R) N.u3 fun e => subF (sD0 c R) e fun D => mulF B D fun BD =>
    mulF N.u2 N.v2 fun w => mulF (sap c R) w fun g1 => mulF (saq c R) N.v2 fun g2 => mulF (saj c R) N.u2 fun g3 => addF g1 g2 fun g4 => addF g4 g3 fun g => qhF c R N w fun Q => cubQ Q w fun q3 =>
      mulF N.u3 N.hj fun tj => mulF N.v3 N.hq fun tq => mulF (sCp c R) tj fun cj => mulF (sEp c R) tq fun eq =>
        frc (bsel (ddB d 0 && ddB d 3) 0 (bsel (orB2 (bigC H true BD g tj tq cj eq (sWp c R) q3)) 9 0)) fun m => frc (bsel (ddB d 1 && ddB d 2) 0 (bsel (orB2 (bigC H false BD g tj tq cj eq (sWp c R) q3)) 6 0)) fun m' => some (Nat.lor m m')

/-- the same with the row of `q`: the pairs 0, 1 (`e3 = +`) and 2, 3 -/
def bigQ (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  mulF (sP3 c R) N.v2 fun a => subF (sP2 c R) a fun B => mulF (sD1 c R) N.u3 fun e => subF (sD0 c R) e fun D => mulF B D fun BD =>
    mulF N.u2 N.v2 fun w => mulF (sap c R) w fun g1 => mulF (saq c R) N.v2 fun g2 => mulF (saj c R) N.u2 fun g3 => addF g1 g2 fun g4 => addF g4 g3 fun g => mulF g N.u fun g => qhF c R N w fun Q => cubQ Q N.v2 fun q3 =>
      mulF N.v3 N.hp fun tj => mulF (sCq c R) tj fun cj => mulF (sEq c R) N.hj fun eq =>
        frc (bsel (ddB d 0 && ddB d 1) 0 (bsel (orB2 (bigC H true BD g tj N.hj cj eq (sWq c R) q3)) 3 0)) fun m => frc (bsel (ddB d 2 && ddB d 3) 0 (bsel (orB2 (bigC H false BD g tj N.hj cj eq (sWq c R) q3)) 12 0)) fun m' => some (Nat.lor m m')

/-- the same with the row of `j`: the pairs 0, 2 (`e2 = +`) and 1, 3 -/
def bigJ (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  mulF (sP3 c R) N.u2 fun a => subF a (sP1 c R) fun B => mulF (sD1 c R) N.u3 fun e => subF (sD0 c R) e fun D => mulF B D fun BD =>
    mulF N.u2 N.v2 fun w => mulF (sap c R) w fun g1 => mulF (saq c R) N.v2 fun g2 => mulF (saj c R) N.u2 fun g3 => addF g1 g2 fun g4 => addF g4 g3 fun g => mulF g N.v fun g => qhF c R N w fun Q => cubQ Q N.u2 fun q3 =>
      mulF N.u3 N.hp fun tj => mulF (sEj c R) tj fun cj => mulF (sCj c R) N.hq fun eq =>
        frc (bsel (ddB d 0 && ddB d 2) 0 (bsel (orB2 (bigC H true (ngF BD) g tj N.hq (ngF cj) (ngF eq) (sWj c R) q3)) 5 0)) fun m => frc (bsel (ddB d 1 && ddB d 3) 0 (bsel (orB2 (bigC H false (ngF BD) g tj N.hq (ngF cj) (ngF eq) (sWj c R) q3)) 10 0)) fun m' => some (Nat.lor m m')

section Snd

variable {c : Fin 6} {R : MR2} {N : NR} {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 : ℂ}

theorem invT {x : FR} {k : FR → Option A} {r : A} (h : invF x k = some r) : ∃ z : FR, k z = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a : ℂ}, Ho μ x a → a ≠ 0 ∧ Ho μ z a⁻¹ := invH h

/-- one relative sign -/
theorem bigC_ok {H : HNum} {t : Bool} {BD g tj tq cj eq wp q3 : FR} (h : orB2 (bigC H t BD g tj tq cj eq wp q3) = true) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) {vB vg vj vq v1 v2 v3 v4 : ℂ}
    (k1 : Ho μ BD vB) (k2 : Ho μ g vg) (k3 : Ho μ tj vj) (k4 : Ho μ tq vq) (k5 : Ho μ cj v1) (k6 : Ho μ eq v2) (k7 : Ho μ wp v3) (k8 : Ho μ q3 v4) {S M' gg : ℝ} (HO : H.Ok S M' gg) (hM : 0 ≤ M') (hg : 0 ≤ gg) :
    vg * (vj - sgn t * vq) ≠ 0 ∧ ∀ r W : ℝ, vB * (vg * (vj - sgn t * vq))⁻¹ = r → (vB * (vg * (vj - sgn t * vq))⁻¹ * (v1 - sgn t * v2) + v3) ^ 2 * v4 = W → 0 < W → (gg ^ 4 + gg ^ 3) ^ 3 ≤ (M' * |r| + (1 + gg ^ 3)) * |r| ^ 3 * W → False := by
  have e : sgn (!t) = -sgn t := by cases t <;> simp [sgn]
  unfold orB2 at h
  split at h
  · rename_i heq
    unfold bigC at heq
    obtain ⟨_, heq, A1⟩ := pmH heq
    obtain ⟨_, heq, A2⟩ := mulH heq
    obtain ⟨_, heq, A3⟩ := invH heq
    obtain ⟨x, heq, A4⟩ := mulH heq
    have w1 := A2 hμ k2 (A1 hμ k3 k4)
    rw [show vj + sgn (!t) * vq = vj - sgn t * vq by rw [e]; ring] at w1
    obtain ⟨n1, w2'⟩ := A3 hμ w1
    have w3' := A4 hμ k1 w2'
    refine ⟨n1, fun r W e1 e2 hW hh => ?_⟩
    rw [e1] at w3' e2
    cases hi : imT x with
    | true => exact imT_ok hμ hpr (w3' ()).1 hi
    | false =>
      rw [hi, bsel_f] at heq
      obtain ⟨_, heq, B1⟩ := pmH heq
      obtain ⟨_, heq, B2⟩ := mulH heq
      obtain ⟨_, heq, B3⟩ := addH heq
      obtain ⟨_, heq, B4⟩ := mulH heq
      obtain ⟨z, heq, B5⟩ := mulH heq
      have s1 := B1 hμ k5 k6
      rw [show v1 + sgn (!t) * v2 = v1 - sgn t * v2 by rw [e]; ring] at s1
      have s3 := B3 hμ (B2 hμ w3' s1) k7
      have s5 : Ho μ z (W : ℂ) := (B5 hμ (B4 hμ s3 s3) k8).cg (by rw [← e2]; ring)
      rw [Option.some.injEq] at heq
      rcases orB_t heq with u1 | u1
      · exact imT_ok hμ hpr (s5 ()).1 u1
      · rcases orB_t u1 with u2 | u2
        · exact ngT_ok hμ hpr (s5 ()).1 hW u2
        · exact absurd hh (not_le.mpr (bgT_ok hμ hpr (w3' ()).1 (s5 ()).1 hW.le u2 (by positivity) hM HO.K1 HO.M1 HO.P0))
  · exact absurd h (by simp)

/-- **the tests of the row `p` with the reciprocal of the light mass** -/
theorem bigF_ok {H : HNum} {d m : ℕ} (h : bigF c R H d N = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) {u v hp hq hj : ℂ}
    (O : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) (nu : u ≠ 0) (nv : v ≠ 0) {S N' g : ℝ} (HO : H.Ok S N' g) (hS : 0 ≤ S) (hM : 0 ≤ N') (hg : 0 ≤ g) :
    ∀ i < 4, m.testBit i = true → (ccOf c x y w2 w3 z2 z3 A2 A3).NoA S N' g u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) := by
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  obtain ⟨C, hC⟩ : ∃ C, C = ccOf c x y w2 w3 z2 z3 A2 A3 := ⟨_, rfl⟩
  have nM : C.M ≠ 0 := by rw [hC]; exact mul_ne_zero V.nx V.ny
  have nA : C.Ap ≠ 0 ∧ C.Aq ≠ 0 ∧ C.Aj ≠ 0 := by rw [hC]; exact oPQJ_ne V.nA2 V.nA3 c
  unfold bigF at h
  obtain ⟨_, h, A1⟩ := mulH h
  obtain ⟨_, h, A2'⟩ := mulH h
  obtain ⟨_, h, A3'⟩ := subH h
  obtain ⟨_, h, A4⟩ := mulH h
  obtain ⟨_, h, A5⟩ := subH h
  obtain ⟨BD, h, A6⟩ := mulH h
  obtain ⟨w, h, A7⟩ := mulH h
  obtain ⟨_, h, A8⟩ := mulH h
  obtain ⟨_, h, A9⟩ := mulH h
  obtain ⟨_, h, A10⟩ := mulH h
  obtain ⟨_, h, A11⟩ := addH h
  obtain ⟨gr, h, A12⟩ := addH h
  obtain ⟨Q, h, HQ⟩ := qhF_ok h
  obtain ⟨q3, h, H3⟩ := cubQ_ok h
  obtain ⟨tj, h, B1⟩ := mulH h
  obtain ⟨tq, h, B2⟩ := mulH h
  obtain ⟨cj, h, B3⟩ := mulH h
  obtain ⟨eq, h, B4⟩ := mulH h
  rw [frc_eq, frc_eq, Option.some.injEq] at h
  have o3 : Ho μ N.u2 (u ^ 2) := O.u2
  have o4 : Ho μ N.v2 (v ^ 2) := O.v2
  have k7 := A7 hμ o3 o4
  have kB := A6 hμ (A3' hμ (A1 hμ (sP1_ok hU V c) o4) (A2' hμ (sP2_ok hU V c) o3)) (A5 hμ (sD0_ok hU V c) (A4 hμ (sD1_ok hU V c) O.u3))
  have kg := A12 hμ (A11 hμ (A8 hμ (sap_ok hU V c) k7) (A9 hμ (saq_ok hU V c) o4)) (A10 hμ (saj_ok hU V c) o3)
  have kQ := HQ _ hU V _ _ _ _ _ O k7
  have k3 : Ho μ q3 ((qhV (ccOf c x y w2 w3 z2 z3 A2 A3) u v * (u ^ 2 * v ^ 2)⁻¹) ^ 3) := (H3 _ hU _ _ kQ k7).2
  have kj := B1 hμ O.u3 O.hj
  have kq := B2 hμ O.v3 O.hq
  have kc := B3 hμ (sCp_ok hU V c) kj
  have ke := B4 hμ (sEp_ok hU V c) kq
  have kw := sWp_ok hU V c
  rw [← hC] at kB kg k3 kc ke kw ⊢
  -- one relative sign, both common signs
  have key (t : Bool) (h : orB2 (bigC H t BD gr tj tq cj eq (sWp c R) q3) = true) (s : Bool) : C.NoA S N' g u v hp (sgn s * sgn t * hq) (sgn s * hj) := by
    obtain ⟨n1, F⟩ := bigC_ok h hμ hpr kB kg kj kq kc ke kw k3 HO hM hg
    intro f W th n P _ _
    have nf : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n.ne
    obtain ⟨e1, e2⟩ := big_val (σ := sgn s) (t := sgn t) nM nA.1 nA.2.1 nA.2.2 nu nv nf n1 P
    have es : ∃ r : ℝ, (sgn s : ℂ) = (r : ℂ) ∧ |r| = 1 := by cases s; exacts [⟨-1, by simp [sgn], by norm_num⟩, ⟨1, by simp [sgn], by norm_num⟩]
    obtain ⟨r, hr, hr1⟩ := es
    refine F (r / f) (W / f ^ 2) ?_ ?_ (div_pos n.pos (pow_pos (abs_pos.mpr n.ne) 2 |>.trans_eq (sq_abs f))) ?_
    · rw [Complex.ofReal_div, ← hr]; exact e1
    · push_cast; exact e2
    · have e3 : |r / f| = |1 / f| := by rw [abs_div, abs_div, hr1, abs_one]
      rw [e3]; exact hoel_big hS hM hg n
  have s0 : T2c.e2 0 = sgn true * sgn true ∧ T2c.e3 0 = sgn true ∧ T2c.e2 1 = sgn true * sgn false ∧ T2c.e3 1 = sgn true ∧ T2c.e2 2 = sgn false * sgn false ∧ T2c.e3 2 = sgn false ∧ T2c.e2 3 = sgn false * sgn true ∧ T2c.e3 3 = sgn false := by
    unfold T2c.e2 T2c.e3 sgn; norm_num
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := s0
  -- the bits
  have b1 : ∀ b b' : Bool, (Nat.lor (bsel b 9 0) (bsel b' 6 0)).testBit 0 = b ∧ (Nat.lor (bsel b 9 0) (bsel b' 6 0)).testBit 3 = b ∧ (Nat.lor (bsel b 9 0) (bsel b' 6 0)).testBit 1 = b' ∧ (Nat.lor (bsel b 9 0) (bsel b' 6 0)).testBit 2 = b' := by decide
  have b2 (a b : Bool) (n : ℕ) : bsel a 0 (bsel b n 0) = bsel (!a && b) n 0 := by cases a <;> cases b <;> rfl
  rw [b2, b2] at h
  obtain ⟨t0, t3, t1, t2⟩ := b1 (!(ddB d 0 && ddB d 3) && orB2 (bigC H true BD gr tj tq cj eq (sWp c R) q3)) (!(ddB d 1 && ddB d 2) && orB2 (bigC H false BD gr tj tq cj eq (sWp c R) q3))
  rw [← h]
  refine T2c.lt4 ?_ ?_ ?_ ?_
  · intro hi; rw [t0, Bool.and_eq_true] at hi; rw [u1, u2]; exact key true hi.2 true
  · intro hi; rw [t1, Bool.and_eq_true] at hi; rw [u3, u4]; exact key false hi.2 true
  · intro hi; rw [t2, Bool.and_eq_true] at hi; rw [u5, u6]; exact key false hi.2 false
  · intro hi; rw [t3, Bool.and_eq_true] at hi; rw [u7, u8]; exact key true hi.2 false

/-- **the tests of the row `q` with the reciprocal of the light mass** -/
theorem bigQ_ok {H : HNum} {d m : ℕ} (h : bigQ c R H d N = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) {u v hp hq hj : ℂ}
    (O : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) (nu : u ≠ 0) (nv : v ≠ 0) {S N' g : ℝ} (HO : H.Ok S N' g) (hS : 0 ≤ S) (hM : 0 ≤ N') (hg : 0 ≤ g) :
    ∀ i < 4, m.testBit i = true → (ccOf c x y w2 w3 z2 z3 A2 A3).NoA S N' g u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) := by
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  obtain ⟨C, hC⟩ : ∃ C, C = ccOf c x y w2 w3 z2 z3 A2 A3 := ⟨_, rfl⟩
  have nM : C.M ≠ 0 := by rw [hC]; exact mul_ne_zero V.nx V.ny
  have nA : C.Ap ≠ 0 ∧ C.Aq ≠ 0 ∧ C.Aj ≠ 0 := by rw [hC]; exact oPQJ_ne V.nA2 V.nA3 c
  unfold bigQ at h
  obtain ⟨_, h, A1⟩ := mulH h
  obtain ⟨_, h, A3'⟩ := subH h
  obtain ⟨_, h, A4⟩ := mulH h
  obtain ⟨_, h, A5⟩ := subH h
  obtain ⟨BD, h, A6⟩ := mulH h
  obtain ⟨w, h, A7⟩ := mulH h
  obtain ⟨_, h, A8⟩ := mulH h
  obtain ⟨_, h, A9⟩ := mulH h
  obtain ⟨_, h, A10⟩ := mulH h
  obtain ⟨_, h, A11⟩ := addH h
  obtain ⟨_, h, A12⟩ := addH h
  obtain ⟨gr, h, A13⟩ := mulH h
  obtain ⟨Q, h, HQ⟩ := qhF_ok h
  obtain ⟨q3, h, H3⟩ := cubQ_ok h
  obtain ⟨tj, h, B1⟩ := mulH h
  obtain ⟨cj, h, B3⟩ := mulH h
  obtain ⟨eq, h, B4⟩ := mulH h
  rw [frc_eq, frc_eq, Option.some.injEq] at h
  have o1 : Ho μ N.u u := O.u
  have o2 : Ho μ N.v v := O.v
  have o3 : Ho μ N.u2 (u ^ 2) := O.u2
  have o4 : Ho μ N.v2 (v ^ 2) := O.v2
  have k7 := A7 hμ o3 o4
  have kD := A5 hμ (sD0_ok hU V c) (A4 hμ (sD1_ok hU V c) O.u3)
  have kg0 := A12 hμ (A11 hμ (A8 hμ (sap_ok hU V c) k7) (A9 hμ (saq_ok hU V c) o4)) (A10 hμ (saj_ok hU V c) o3)
  have kQ := HQ _ hU V _ _ _ _ _ O k7
  have kB := A6 hμ (A3' hμ (sP2_ok hU V c) (A1 hμ (sP3_ok hU V c) o4)) kD
  have kg := A13 hμ kg0 o1
  have k3 : Ho μ q3 ((qhV (ccOf c x y w2 w3 z2 z3 A2 A3) u v * (v ^ 2)⁻¹) ^ 3) := (H3 _ hU _ _ kQ o4).2
  have kj := B1 hμ O.v3 O.hp
  have kq : Ho μ N.hj hj := O.hj
  have kc := B3 hμ (sCq_ok hU V c) kj
  have ke := B4 hμ (sEq_ok hU V c) kq
  have kw := sWq_ok hU V c
  rw [← hC] at kB kg k3 kc ke kw ⊢
  have key (t : Bool) (h : orB2 (bigC H t BD gr tj N.hj cj eq (sWq c R) q3) = true) (hq' : ℂ) : C.NoA S N' g u v hp hq' (sgn t * hj) := by
    obtain ⟨n1, F⟩ := bigC_ok h hμ hpr kB kg kj kq kc ke kw k3 HO hM hg
    intro f W th n _ P _
    have nf : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n.ne
    obtain ⟨e1, e2⟩ := big_valQ (t := sgn t) nM nA.1 nA.2.1 nA.2.2 nu nv nf n1 P
    refine F (1 / f) (W / f ^ 2) ?_ ?_ (div_pos n.pos (pow_pos (abs_pos.mpr n.ne) 2 |>.trans_eq (sq_abs f))) (hoel_big hS hM hg n)
    · push_cast; exact e1
    · push_cast; exact e2
  have s0 : T2c.e3 0 = sgn true ∧ T2c.e3 1 = sgn true ∧ T2c.e3 2 = sgn false ∧ T2c.e3 3 = sgn false := by
    unfold T2c.e3 sgn; norm_num
  obtain ⟨u1, u2, u3, u4⟩ := s0
  have b1 : ∀ b b' : Bool, (Nat.lor (bsel b 3 0) (bsel b' 12 0)).testBit 0 = b ∧ (Nat.lor (bsel b 3 0) (bsel b' 12 0)).testBit 1 = b ∧ (Nat.lor (bsel b 3 0) (bsel b' 12 0)).testBit 2 = b' ∧ (Nat.lor (bsel b 3 0) (bsel b' 12 0)).testBit 3 = b' := by decide
  have b2 (a b : Bool) (n : ℕ) : bsel a 0 (bsel b n 0) = bsel (!a && b) n 0 := by cases a <;> cases b <;> rfl
  rw [b2, b2] at h
  obtain ⟨t1, t2, t3, t4⟩ := b1 (!(ddB d 0 && ddB d 1) && orB2 (bigC H true BD gr tj N.hj cj eq (sWq c R) q3)) (!(ddB d 2 && ddB d 3) && orB2 (bigC H false BD gr tj N.hj cj eq (sWq c R) q3))
  rw [← h]
  refine T2c.lt4 ?_ ?_ ?_ ?_
  · intro hi; rw [t1, Bool.and_eq_true] at hi; rw [u1]; exact key true hi.2 _
  · intro hi; rw [t2, Bool.and_eq_true] at hi; rw [u2]; exact key true hi.2 _
  · intro hi; rw [t3, Bool.and_eq_true] at hi; rw [u3]; exact key false hi.2 _
  · intro hi; rw [t4, Bool.and_eq_true] at hi; rw [u4]; exact key false hi.2 _

/-- **the tests of the row `j` with the reciprocal of the light mass** -/
theorem bigJ_ok {H : HNum} {d m : ℕ} (h : bigJ c R H d N = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) {u v hp hq hj : ℂ}
    (O : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) (nu : u ≠ 0) (nv : v ≠ 0) {S N' g : ℝ} (HO : H.Ok S N' g) (hS : 0 ≤ S) (hM : 0 ≤ N') (hg : 0 ≤ g) :
    ∀ i < 4, m.testBit i = true → (ccOf c x y w2 w3 z2 z3 A2 A3).NoA S N' g u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) := by
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  obtain ⟨C, hC⟩ : ∃ C, C = ccOf c x y w2 w3 z2 z3 A2 A3 := ⟨_, rfl⟩
  have nM : C.M ≠ 0 := by rw [hC]; exact mul_ne_zero V.nx V.ny
  have nA : C.Ap ≠ 0 ∧ C.Aq ≠ 0 ∧ C.Aj ≠ 0 := by rw [hC]; exact oPQJ_ne V.nA2 V.nA3 c
  unfold bigJ at h
  obtain ⟨_, h, A1⟩ := mulH h
  obtain ⟨_, h, A3'⟩ := subH h
  obtain ⟨_, h, A4⟩ := mulH h
  obtain ⟨_, h, A5⟩ := subH h
  obtain ⟨BD, h, A6⟩ := mulH h
  obtain ⟨w, h, A7⟩ := mulH h
  obtain ⟨_, h, A8⟩ := mulH h
  obtain ⟨_, h, A9⟩ := mulH h
  obtain ⟨_, h, A10⟩ := mulH h
  obtain ⟨_, h, A11⟩ := addH h
  obtain ⟨_, h, A12⟩ := addH h
  obtain ⟨gr, h, A13⟩ := mulH h
  obtain ⟨Q, h, HQ⟩ := qhF_ok h
  obtain ⟨q3, h, H3⟩ := cubQ_ok h
  obtain ⟨tj, h, B1⟩ := mulH h
  obtain ⟨cj, h, B3⟩ := mulH h
  obtain ⟨eq, h, B4⟩ := mulH h
  rw [frc_eq, frc_eq, Option.some.injEq] at h
  have o1 : Ho μ N.u u := O.u
  have o2 : Ho μ N.v v := O.v
  have o3 : Ho μ N.u2 (u ^ 2) := O.u2
  have o4 : Ho μ N.v2 (v ^ 2) := O.v2
  have k7 := A7 hμ o3 o4
  have kD := A5 hμ (sD0_ok hU V c) (A4 hμ (sD1_ok hU V c) O.u3)
  have kg0 := A12 hμ (A11 hμ (A8 hμ (sap_ok hU V c) k7) (A9 hμ (saq_ok hU V c) o4)) (A10 hμ (saj_ok hU V c) o3)
  have kQ := HQ _ hU V _ _ _ _ _ O k7
  have kB := ngH hμ (A6 hμ (A3' hμ (A1 hμ (sP3_ok hU V c) o3) (sP1_ok hU V c)) kD)
  have kg := A13 hμ kg0 o2
  have k3 : Ho μ q3 ((qhV (ccOf c x y w2 w3 z2 z3 A2 A3) u v * (u ^ 2)⁻¹) ^ 3) := (H3 _ hU _ _ kQ o3).2
  have kj := B1 hμ O.u3 O.hp
  have kq : Ho μ N.hq hq := O.hq
  have kc := ngH hμ (B3 hμ (sEj_ok hU V c) kj)
  have ke := ngH hμ (B4 hμ (sCj_ok hU V c) kq)
  have kw := sWj_ok hU V c
  rw [← hC] at kB kg k3 kc ke kw ⊢
  have key (t : Bool) (h : orB2 (bigC H t (ngF BD) gr tj N.hq (ngF cj) (ngF eq) (sWj c R) q3) = true) (hj' : ℂ) : C.NoA S N' g u v hp (sgn t * hq) hj' := by
    obtain ⟨n1, F⟩ := bigC_ok h hμ hpr kB kg kj kq kc ke kw k3 HO hM hg
    intro f W th n _ _ P
    have nf : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n.ne
    obtain ⟨e1, e2⟩ := big_valJ (t := sgn t) nM nA.1 nA.2.1 nA.2.2 nu nv nf n1 P
    refine F (1 / f) (W / f ^ 2) ?_ ?_ (div_pos n.pos (pow_pos (abs_pos.mpr n.ne) 2 |>.trans_eq (sq_abs f))) (hoel_big hS hM hg n)
    · push_cast; exact e1
    · push_cast; exact e2
  have s0 : T2c.e2 0 = sgn true ∧ T2c.e2 2 = sgn true ∧ T2c.e2 1 = sgn false ∧ T2c.e2 3 = sgn false := by
    unfold T2c.e2 sgn; norm_num
  obtain ⟨u1, u2, u3, u4⟩ := s0
  have b1 : ∀ b b' : Bool, (Nat.lor (bsel b 5 0) (bsel b' 10 0)).testBit 0 = b ∧ (Nat.lor (bsel b 5 0) (bsel b' 10 0)).testBit 2 = b ∧ (Nat.lor (bsel b 5 0) (bsel b' 10 0)).testBit 1 = b' ∧ (Nat.lor (bsel b 5 0) (bsel b' 10 0)).testBit 3 = b' := by decide
  have b2 (a b : Bool) (n : ℕ) : bsel a 0 (bsel b n 0) = bsel (!a && b) n 0 := by cases a <;> cases b <;> rfl
  rw [b2, b2] at h
  obtain ⟨t1, t2, t3, t4⟩ := b1 (!(ddB d 0 && ddB d 2) && orB2 (bigC H true (ngF BD) gr tj N.hq (ngF cj) (ngF eq) (sWj c R) q3)) (!(ddB d 1 && ddB d 3) && orB2 (bigC H false (ngF BD) gr tj N.hq (ngF cj) (ngF eq) (sWj c R) q3))
  rw [← h]
  refine T2c.lt4 ?_ ?_ ?_ ?_
  · intro hi; rw [t1, Bool.and_eq_true] at hi; rw [u1]; exact key true hi.2 _
  · intro hi; rw [t3, Bool.and_eq_true] at hi; rw [u3]; exact key false hi.2 _
  · intro hi; rw [t2, Bool.and_eq_true] at hi; rw [u2]; exact key true hi.2 _
  · intro hi; rw [t4, Bool.and_eq_true] at hi; rw [u4]; exact key false hi.2 _

end Snd

/-- the mixed pair, or the tests with the reciprocal where the light mass has no register -/
def mixB (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : ℕ := match mixA c R H d N with
  | some m => m
  | none => frc (orZ (bigF c R H d N)) fun a => bsel (Nat.beq (Nat.lor d a) 15) a (frc (Nat.lor a (orZ (bigQ c R H (Nat.lor d a) N))) fun a => bsel (Nat.beq (Nat.lor d a) 15) a (Nat.lor a (orZ (bigJ c R H (Nat.lor d a) N))))

/-- **the mixed pair (or the reciprocal), then the fold** for the classes that are still alive -/
def fil6 (c : Fin 6) (R : MR2) (H : HNum) (F : FC) (d : ℕ) (N : NR) : Option ℕ :=
  frc (mixB c R H d N) fun m => bsel (Nat.beq (Nat.lor d m) 15) (some m) (frc (orZ (folF c R F (Nat.lor d m) N)) fun m' => some (Nat.lor m m'))

theorem lor_bit {a b i : ℕ} (h : (Nat.lor a b).testBit i = true) : a.testBit i = true ∨ b.testBit i = true := by
  have e : (a ||| b).testBit i = true := h
  rwa [Nat.testBit_or, Bool.or_eq_true] at e

/-- a bit of `mixB` comes from one of the four tests -/
theorem mixB_bit {c : Fin 6} {R : MR2} {H : HNum} {N : NR} {d i : ℕ} (h : (mixB c R H d N).testBit i = true) : (∃ d' m, mixA c R H d' N = some m ∧ m.testBit i = true) ∨ (∃ d' m, bigF c R H d' N = some m ∧ m.testBit i = true) ∨
    (∃ d' m, bigQ c R H d' N = some m ∧ m.testBit i = true) ∨ ∃ d' m, bigJ c R H d' N = some m ∧ m.testBit i = true := by
  unfold mixB at h
  split at h
  · rename_i m heq; exact Or.inl ⟨_, m, heq, h⟩
  · rw [frc_eq] at h
    have pF {d' : ℕ} (h : (orZ (bigF c R H d' N)).testBit i = true) := orZ_bit h
    cases h1 : Nat.beq (Nat.lor d (orZ (bigF c R H d N))) 15 with
    | true => rw [h1, bsel_t] at h; obtain ⟨m, a, b⟩ := orZ_bit h; exact Or.inr (Or.inl ⟨_, m, a, b⟩)
    | false =>
      rw [h1, bsel_f, frc_eq] at h
      have two (h : (Nat.lor (orZ (bigF c R H d N)) (orZ (bigQ c R H (Nat.lor d (orZ (bigF c R H d N))) N))).testBit i = true) : (∃ d' m, bigF c R H d' N = some m ∧ m.testBit i = true) ∨ (∃ d' m, bigQ c R H d' N = some m ∧ m.testBit i = true) := by
        rcases lor_bit h with h | h
        · obtain ⟨m, a, b⟩ := orZ_bit h; exact Or.inl ⟨_, m, a, b⟩
        · obtain ⟨m, a, b⟩ := orZ_bit h; exact Or.inr ⟨_, m, a, b⟩
      cases h2 : Nat.beq (Nat.lor d (Nat.lor (orZ (bigF c R H d N)) (orZ (bigQ c R H (Nat.lor d (orZ (bigF c R H d N))) N)))) 15 with
      | true =>
        rw [h2, bsel_t] at h
        rcases two h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      | false =>
        rw [h2, bsel_f] at h
        rcases lor_bit h with h | h
        · rcases two h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · obtain ⟨m, a, b⟩ := orZ_bit h; exact Or.inr (Or.inr (Or.inr ⟨_, m, a, b⟩))

theorem fil6_bit {c : Fin 6} {R : MR2} {H : HNum} {F : FC} {N : NR} {d m i : ℕ} (h : fil6 c R H F d N = some m) (hi : m.testBit i = true) : (mixB c R H d N).testBit i = true ∨ ∃ d' m', folF c R F d' N = some m' ∧ m'.testBit i = true := by
  unfold fil6 at h
  rw [frc_eq] at h
  cases hb : Nat.beq (Nat.lor d (mixB c R H d N)) 15 with
  | true => rw [hb, bsel_t, Option.some.injEq] at h; rw [← h] at hi; exact Or.inl hi
  | false =>
    rw [hb, bsel_f, frc_eq, Option.some.injEq] at h
    rw [← h] at hi
    have e : (mixB c R H d N ||| orZ (folF c R F (Nat.lor d (mixB c R H d N)) N)).testBit i = true := hi
    rw [Nat.testBit_or, Bool.or_eq_true] at e
    rcases e with e | e
    · exact Or.inl e
    · obtain ⟨m', h1, h2⟩ := orZ_bit e
      exact Or.inr ⟨_, m', h1, h2⟩

end Flt

open K40F K40COV PT PT.L35 K40W.Flt in
/-- **`fil6` is right at a point**, with the statement `T5` -/
theorem fil6_ok {c : Fin 6} {x y g : ℝ} {A2 A3 w2 w3 z2 z3 α1 α2 α3 : ℂ} {R : MR2} {H : HNum} {F : FC} {μ : ℕ → ℂ} (hx : 0 < x) (hy : 0 < y) (hg : 0 ≤ g) (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3)
    (HO : H.Ok (x + y + x * y) (1 + x + y) g) (G : ∃ δ2 δ3 la1 la2 la3 : ℂ, FS (x : ℂ) (y : ℂ) A2 A3 δ2 δ3 la1 la2 la3 ∧ F.Ok μ (ccOf c x y w2 w3 z2 z3 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3)) :
    FlOk μ (fil6 c R H F) (T5 c x y g A2 A3 w2 w3 z2 z3) := by
  intro k N m h u v hp hq hj O nu nv i hi hb
  rcases fil6_bit h hb with h1 | ⟨d', m', h1, h2⟩
  · rcases mixB_bit h1 with ⟨d', m', h1, h2⟩ | ⟨d', m', h1, h2⟩ | ⟨d', m', h1, h2⟩ | ⟨d', m', h1, h2⟩
    · exact Or.inl (mixA_ok h1 hμ hpr V O nu nv HO i hi h2)
    · exact Or.inl (bigF_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2)
    · exact Or.inl (bigQ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2)
    · exact Or.inl (bigJ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2)
  · obtain ⟨δ2, δ3, la1, la2, la3, S, G⟩ := G
    exact Or.inr ⟨δ2, δ3, la1, la2, la3, S, folF_ok h1 hμ V O G i hi h2⟩

end K40W

#print axioms K40W.Flt.bigF_ok
#print axioms K40W.fil6_ok

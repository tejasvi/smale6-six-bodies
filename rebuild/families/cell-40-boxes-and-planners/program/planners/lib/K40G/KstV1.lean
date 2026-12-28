import K40G.DrvV1

set_option autoImplicit false

/-! # `K40G.KstV1` (hDiagLead1, 2026-12-23): named constants of a chart, their values, and the relations under the map "value alone"

* `Kst`: a dyadic constant given as data; `Kst.v` its value, `Kst.d` the same in `D2`; `cD` = a constant in `D2`;
* `Rel.bas`: the relations of a list hold also for the numbers without their derivatives;
* uniqueness: a square root with positive real part, a cube root in the sector of 60 degrees. -/

namespace K40G

open K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

/-- a dyadic constant -/
structure Kst where
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
  q : ℕ

noncomputable def Kst.v (k : Kst) : ℂ := cstV k.a1 k.a2 k.b1 k.b2 k.q
/-- a constant in `D2` -/
noncomputable def cD (a1 a2 b1 b2 q : ℕ) : D2 := mk2 (cstV a1 a2 b1 b2 q) 0 0
noncomputable def Kst.d (k : Kst) : D2 := cD k.a1 k.a2 k.b1 k.b2 k.q
theorem Kst.d_fst (k : Kst) : k.d.fst = k.v := rfl
/-- the negative constant -/
def Kst.neg (k : Kst) : Kst := ⟨k.a2, k.a1, k.b2, k.b1, k.q⟩
theorem Kst.neg_v (k : Kst) : k.neg.v = -k.v := by
  show cstV _ _ _ _ _ = -cstV _ _ _ _ _
  unfold cstV Kst.neg; push_cast; ring

theorem cst_oneV : cstV 1 0 0 0 0 = 1 := by unfold cstV; norm_num
theorem cst_zeroV : cstV 0 0 0 0 0 = 0 := by unfold cstV; norm_num
theorem cst_IV : cstV 0 0 1 0 0 = Complex.I := by unfold cstV; norm_num
theorem cst_oneD : cD 1 0 0 0 0 = 1 := by unfold cD; rw [cst_oneV]; rfl
theorem cst_zeroD : cD 0 0 0 0 0 = 0 := by unfold cD; rw [cst_zeroV]; rfl
theorem cst_ID : cD 0 0 1 0 0 = mk2 Complex.I 0 0 := by unfold cD; rw [cst_IV]

/-! ## the values alone -/

/-- "value alone" is a ring map -/
noncomputable def basH : D2 →+* D2 := (TrivSqZeroExt.inlHom ℂ (ℂ × ℂ)).comp (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toRingHom
theorem basH_eq (z : D2) : basH z = bas z := rfl

theorem getD_map_bas (v : List D2) (i : ℕ) : (v.map bas).getD i 0 = bas (v.getD i 0) := by
  induction v generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem bas_fst (z : D2) : (bas z).fst = z.fst := rfl

/-- **the relations for the values alone, still in `D2`** -/
theorem Rel.bas {P : List Op} : ∀ {v v' : List D2}, Rel P v v' → Rel P (v.map bas) (v'.map bas) := by
  induction P with
  | nil => intro v v' h; exact congrArg _ (h : v' = v)
  | cons o P ih =>
    intro v v' h
    obtain ⟨z, h1, h2⟩ := h
    refine ⟨K40G.bas z, ?_, ih h2⟩
    have g (i : ℕ) := getD_map_bas v i
    have k {a b : D2} (e : a = b) : basH a = basH b := congrArg basH e
    cases o with
    | cst a1 a2 b1 b2 q => exact k h1
    | add i j => show K40G.bas z = _ + _; rw [g, g, ← basH_eq, ← basH_eq, ← basH_eq, ← map_add]; exact k h1
    | sub i j => show K40G.bas z = _ - _; rw [g, g, ← basH_eq, ← basH_eq, ← basH_eq, ← map_sub]; exact k h1
    | mul i j => show K40G.bas z = _ * _; rw [g, g, ← basH_eq, ← basH_eq, ← basH_eq, ← map_mul]; exact k h1
    | hlf i e => show K40G.bas z * (2 : D2) ^ e = _; rw [g, ← basH_eq, ← basH_eq]; have := k h1; rw [map_mul, map_pow, map_ofNat] at this; exact this
    | inv i => show K40G.bas z * _ = 1; rw [g, ← basH_eq, ← basH_eq, ← map_mul]; exact (k h1).trans (map_one _)
    | isq i => show K40G.bas z ^ 2 * _ = 1; rw [g, ← basH_eq, ← basH_eq, ← map_pow, ← map_mul]; exact (k h1).trans (map_one _)
    | isp i => refine ⟨?_, h1.2⟩; rw [g, ← basH_eq, ← basH_eq, ← map_pow, ← map_mul]; exact (k h1.1).trans (map_one _)
    | cbr i => show K40G.bas z ^ 3 = _; rw [g, ← basH_eq, ← basH_eq, ← map_pow]; exact k h1
    | cbp i => refine ⟨?_, h1.2⟩; rw [g, ← basH_eq, ← basH_eq, ← map_pow]; exact k h1.1

theorem pickN_false (I : List ℕ) (v : List D2) : pickN false I v = pickN true I (v.map bas) := by
  unfold pickN
  refine List.map_congr_left fun i _ => ?_
  show K40G.bas (v.getD i 0) = (v.map K40G.bas).getD i 0
  rw [getD_map_bas]

theorem bas_const (c : ℂ) : bas (mk2 c 0 0) = mk2 c 0 0 := rfl

/-! ## roots that are fixed by their sector -/

/-- two square roots of `1 / a` with positive real parts agree -/
theorem isp_unique {r r' a : ℂ} (h : r ^ 2 * a = 1) (h' : r' ^ 2 * a = 1) (p : 0 < r.re) (p' : 0 < r'.re) : r = r' := by
  have ha : a ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
  have e : r ^ 2 = r' ^ 2 := mul_right_cancel₀ ha (h.trans h'.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
  · exact e
  · rw [e, Complex.neg_re] at p; linarith

/-- the sector of 60 degrees on both sides of the positive axis -/
def Sec (z : ℂ) : Prop := 0 < z.re ∧ z.im ^ 2 < 3 * z.re ^ 2

/-- two cube roots in the sector agree -/
theorem cbp_unique {z z' : ℂ} (h : z ^ 3 = z' ^ 3) (p : Sec z) (p' : Sec z') : z = z' := by
  have s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have key : ∀ {a b : ℂ}, Sec a → Sec b → a ≠ om * b := by
    intro a b ha hb e
    obtain ⟨a1, a2⟩ := ha
    obtain ⟨b1, b2⟩ := hb
    have e1 : a.re = -(b.re / 2) - Real.sqrt 3 / 2 * b.im := by
      rw [e, Complex.mul_re]; show -1 / 2 * b.re - Real.sqrt 3 / 2 * b.im = _; ring
    have e2 : a.im = -(b.im / 2) + Real.sqrt 3 / 2 * b.re := by
      rw [e, Complex.mul_im]; show -1 / 2 * b.im + Real.sqrt 3 / 2 * b.re = _; ring
    -- `im b < 0`, and then `im a > 0`
    have c1 : Real.sqrt 3 * b.im < -b.re := by linarith
    have b3 : b.im < 0 := by
      by_contra hh
      have : 0 ≤ Real.sqrt 3 * b.im := mul_nonneg s0.le (not_lt.mp hh)
      linarith
    have c2 : -b.im < Real.sqrt 3 * b.re := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      calc (-b.im) ^ 2 = b.im ^ 2 := by ring
        _ < 3 * b.re ^ 2 := b2
        _ = (Real.sqrt 3 * b.re) ^ 2 := by rw [mul_pow, pow_two (Real.sqrt 3), s3]
    have c3 : a.im < Real.sqrt 3 * a.re := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      calc a.im ^ 2 < 3 * a.re ^ 2 := a2
        _ = (Real.sqrt 3 * a.re) ^ 2 := by rw [mul_pow, pow_two (Real.sqrt 3), s3]
    rw [e1, e2] at c3
    have c4 : Real.sqrt 3 * (-(b.re / 2) - Real.sqrt 3 / 2 * b.im) = -(Real.sqrt 3 / 2 * b.re) - 3 / 2 * b.im := by linear_combination (-(b.im / 2)) * s3
    rw [c4] at c3
    linarith
  obtain ⟨m, hm⟩ := eq_om_of_cube h
  fin_cases m
  · simpa using hm
  · exact absurd (by simpa using hm) (key p p')
  · refine absurd ?_ (key p' p)
    have h2 : z = om ^ 2 * z' := by simpa using hm
    rw [h2]; linear_combination (-z') * om_cube

end K40G

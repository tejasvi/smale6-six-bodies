import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

/-!
# `SCLeaf1.K40Q.TMV1` (scLeaf1, 2026-12-23): exact Taylor models in `t = (t1, t2, t3) ∈ [-1, 1] ^ 3` with Gaussian-integer coefficients

For cell 40 (inputs 30 / 31), page, section 3 (the check in the kernel).
Exact python mirror: k40q_tm_v1.py (same operations in the same order).

* a `Term` `(m, re, im)` has the value `(re + i im) t1 ^ m.1 t2 ^ m.2.1 t3 ^ m.2.2`; `lv L` is the sum over a list;
* a `TM` `⟨L, r, q⟩` represents `z` at `t` (`TM.Rep`) when `‖z 2 ^ q - lv L‖ ≤ r`;
* `tmul DT`: all products of terms, the terms of total degree `≤ DT` kept and collected, the others bounded by `|re| + |im|`
  (no rounding, the scales add up); `tadd` (common scale), `tneg`, `tsub`; soundness `Rep_tmul`, `Rep_tadd`, `Rep_tneg`, `Rep_tsub`;
* `norm_lv_le`: `‖lv L‖ ≤ lnb L` on the cube.
-/

namespace SCLeaf1.K40Q

/-- exponents of `t1, t2, t3` -/
abbrev Mon := ℕ × ℕ × ℕ

/-- a term: monomial, real and imaginary part of its coefficient -/
abbrev Term := Mon × ℤ × ℤ

def mdeg (m : Mon) : ℕ := m.1 + m.2.1 + m.2.2

def madd (a b : Mon) : Mon := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- the product of two terms -/
def tmt (a b : Term) : Term := (madd a.1 b.1, a.2.1 * b.2.1 - a.2.2 * b.2.2, a.2.1 * b.2.2 + a.2.2 * b.2.1)

/-- bound of the modulus of the coefficient: `|re| + |im|` -/
def tnb (e : Term) : ℕ := e.2.1.natAbs + e.2.2.natAbs

def lnb (L : List Term) : ℕ := (L.map tnb).sum

/-- add a term into a list, collecting equal monomials -/
def ins (e : Term) : List Term → List Term
  | [] => [e]
  | h :: t => if h.1 = e.1 then (h.1, h.2.1 + e.2.1, h.2.2 + e.2.2) :: t else h :: ins e t

def collect (L : List Term) : List Term := L.foldr ins []

/-- drop the terms with zero coefficient -/
def clean : List Term → List Term
  | [] => []
  | e :: L => if e.2.1 = 0 ∧ e.2.2 = 0 then clean L else e :: clean L

/-- all products of a term of `A` with a term of `B` -/
def pl (A B : List Term) : List Term := List.flatMap (fun a => B.map (tmt a)) A

/-- the terms of total degree `≤ DT` and the others -/
def split (DT : ℕ) : List Term → List Term × List Term
  | [] => ([], [])
  | e :: L =>
    match split DT L with
    | (k, d) => if mdeg e.1 ≤ DT then (e :: k, d) else (k, e :: d)

/-- times `2 ^ k` -/
def sterm (k : ℕ) (e : Term) : Term := (e.1, e.2.1 * 2 ^ k, e.2.2 * 2 ^ k)

def nterm (e : Term) : Term := (e.1, -e.2.1, -e.2.2)

/-! ## values -/

noncomputable def mval (t1 t2 t3 : ℝ) (m : Mon) : ℂ := (t1 : ℂ) ^ m.1 * (t2 : ℂ) ^ m.2.1 * (t3 : ℂ) ^ m.2.2

noncomputable def cv (e : Term) : ℂ := (e.2.1 : ℂ) + (e.2.2 : ℂ) * Complex.I

noncomputable def tv (t1 t2 t3 : ℝ) (e : Term) : ℂ := cv e * mval t1 t2 t3 e.1

noncomputable def lv (t1 t2 t3 : ℝ) (L : List Term) : ℂ := (L.map (tv t1 t2 t3)).sum

section values

variable (t1 t2 t3 : ℝ)

theorem lv_nil : lv t1 t2 t3 [] = 0 := by simp [lv]

theorem lv_cons (e : Term) (L : List Term) : lv t1 t2 t3 (e :: L) = tv t1 t2 t3 e + lv t1 t2 t3 L := by simp [lv]

theorem lv_append (A B : List Term) : lv t1 t2 t3 (A ++ B) = lv t1 t2 t3 A + lv t1 t2 t3 B := by simp [lv]

theorem mval_madd (a b : Mon) : mval t1 t2 t3 (madd a b) = mval t1 t2 t3 a * mval t1 t2 t3 b := by
  simp only [mval, madd, pow_add]; ring

theorem tv_tmt (a b : Term) : tv t1 t2 t3 (tmt a b) = tv t1 t2 t3 a * tv t1 t2 t3 b := by
  simp only [tv, tmt, cv, mval_madd]
  push_cast
  linear_combination (-((a.2.2 : ℂ) * (b.2.2 : ℂ) * mval t1 t2 t3 a.1 * mval t1 t2 t3 b.1)) * Complex.I_mul_I

theorem tv_same (h e : Term) (he : h.1 = e.1) :
    tv t1 t2 t3 (h.1, h.2.1 + e.2.1, h.2.2 + e.2.2) = tv t1 t2 t3 h + tv t1 t2 t3 e := by
  simp only [tv, cv]
  rw [he]
  push_cast
  ring

theorem lv_ins (e : Term) : ∀ L : List Term, lv t1 t2 t3 (ins e L) = tv t1 t2 t3 e + lv t1 t2 t3 L
  | [] => by simp [ins, lv]
  | h :: L => by
      simp only [ins]
      split_ifs with he
      · rw [lv_cons, lv_cons, tv_same t1 t2 t3 h e he]; ring
      · rw [lv_cons, lv_cons, lv_ins e L]; ring

theorem lv_collect (L : List Term) : lv t1 t2 t3 (collect L) = lv t1 t2 t3 L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      have e1 : collect (e :: L) = ins e (collect L) := rfl
      rw [e1, lv_ins, ih, lv_cons]

theorem lv_clean : ∀ L : List Term, lv t1 t2 t3 (clean L) = lv t1 t2 t3 L
  | [] => rfl
  | e :: L => by
      simp only [clean]
      split_ifs with h
      · rw [lv_clean L, lv_cons]
        have z : tv t1 t2 t3 e = 0 := by simp [tv, cv, h.1, h.2]
        rw [z, zero_add]
      · rw [lv_cons, lv_cons, lv_clean L]

theorem lv_map_tmt (a : Term) (B : List Term) : lv t1 t2 t3 (B.map (tmt a)) = tv t1 t2 t3 a * lv t1 t2 t3 B := by
  induction B with
  | nil => simp [lv]
  | cons b B ih => rw [List.map_cons, lv_cons, lv_cons, ih, tv_tmt]; ring

theorem lv_pl (A B : List Term) : lv t1 t2 t3 (pl A B) = lv t1 t2 t3 A * lv t1 t2 t3 B := by
  induction A with
  | nil => simp [pl, lv]
  | cons a A ih =>
      have e1 : pl (a :: A) B = B.map (tmt a) ++ pl A B := by simp [pl]
      rw [e1, lv_append, lv_map_tmt, ih, lv_cons]; ring

theorem lv_split (DT : ℕ) : ∀ L : List Term, lv t1 t2 t3 (split DT L).1 + lv t1 t2 t3 (split DT L).2 = lv t1 t2 t3 L
  | [] => by simp [split, lv]
  | e :: L => by
      have ih := lv_split DT L
      rcases hs : split DT L with ⟨k, d⟩
      rw [hs] at ih
      simp only [split, hs]
      split_ifs with h
      · simp only [lv_cons]; linear_combination ih
      · simp only [lv_cons]; linear_combination ih

theorem lv_sterm (k : ℕ) (L : List Term) : lv t1 t2 t3 (L.map (sterm k)) = 2 ^ k * lv t1 t2 t3 L := by
  induction L with
  | nil => simp [lv]
  | cons e L ih =>
      rw [List.map_cons, lv_cons, lv_cons, ih]
      simp only [tv, cv, sterm]
      push_cast
      ring

theorem lv_nterm (L : List Term) : lv t1 t2 t3 (L.map nterm) = -lv t1 t2 t3 L := by
  induction L with
  | nil => simp [lv]
  | cons e L ih =>
      rw [List.map_cons, lv_cons, lv_cons, ih]
      simp only [tv, cv, nterm]
      push_cast
      ring

end values

/-! ## sizes on the cube -/

theorem natAbs_cast (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem norm_cv_le (e : Term) : ‖cv e‖ ≤ tnb e := by
  have h1 : ‖cv e‖ ≤ ‖(e.2.1 : ℂ)‖ + ‖(e.2.2 : ℂ) * Complex.I‖ := norm_add_le _ _
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast] at h1
  have h2 : ((tnb e : ℕ) : ℝ) = |(e.2.1 : ℝ)| + |(e.2.2 : ℝ)| := by
    simp only [tnb, Nat.cast_add, natAbs_cast]
  rw [h2]; exact h1

theorem norm_mval_le {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (m : Mon) : ‖mval t1 t2 t3 m‖ ≤ 1 := by
  unfold mval
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have a : |t1| ^ m.1 ≤ 1 := pow_le_one₀ (abs_nonneg t1) h1
  have b : |t2| ^ m.2.1 ≤ 1 := pow_le_one₀ (abs_nonneg t2) h2
  have c : |t3| ^ m.2.2 ≤ 1 := pow_le_one₀ (abs_nonneg t3) h3
  exact mul_le_one₀ (mul_le_one₀ a (by positivity) b) (by positivity) c

theorem norm_tv_le {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (e : Term) : ‖tv t1 t2 t3 e‖ ≤ tnb e := by
  unfold tv
  rw [norm_mul]
  calc ‖cv e‖ * ‖mval t1 t2 t3 e.1‖ ≤ (tnb e : ℝ) * 1 :=
        mul_le_mul (norm_cv_le e) (norm_mval_le h1 h2 h3 _) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = tnb e := mul_one _

theorem lnb_cons (e : Term) (L : List Term) : lnb (e :: L) = tnb e + lnb L := by simp [lnb]

theorem norm_lv_le {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) : ∀ L : List Term, ‖lv t1 t2 t3 L‖ ≤ lnb L
  | [] => by simp [lv, lnb]
  | e :: L => by
      rw [lv_cons, lnb_cons, Nat.cast_add]
      exact (norm_add_le _ _).trans (add_le_add (norm_tv_le h1 h2 h3 e) (norm_lv_le h1 h2 h3 L))

/-! ## Taylor models -/

structure TM where
  L : List Term
  r : ℕ
  q : ℕ

/-- `T` represents `z` at the point `t` -/
def TM.Rep (T : TM) (t1 t2 t3 : ℝ) (z : ℂ) : Prop := ‖z * 2 ^ T.q - lv t1 t2 t3 T.L‖ ≤ T.r

def tmul (DT : ℕ) (A B : TM) : TM :=
  match split DT (pl A.L B.L) with
  | (k, d) => ⟨clean (collect k), lnb d + lnb A.L * B.r + A.r * lnb B.L + A.r * B.r, A.q + B.q⟩

def tadd (A B : TM) : TM :=
  ⟨clean (collect (A.L.map (sterm (max A.q B.q - A.q)) ++ B.L.map (sterm (max A.q B.q - B.q)))),
    A.r * 2 ^ (max A.q B.q - A.q) + B.r * 2 ^ (max A.q B.q - B.q), max A.q B.q⟩

def tneg (A : TM) : TM := ⟨A.L.map nterm, A.r, A.q⟩

def tsub (A B : TM) : TM := tadd A (tneg B)

/-- the exact constant `(re + i im) / 2 ^ q` -/
def tconst (re im : ℤ) (q : ℕ) : TM := ⟨[((0, 0, 0), re, im)], 0, q⟩

section sound

variable {t1 t2 t3 : ℝ}

theorem Rep_tmul (DT : ℕ) {A B : TM} {za zb : ℂ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1)
    (hA : A.Rep t1 t2 t3 za) (hB : B.Rep t1 t2 t3 zb) : (tmul DT A B).Rep t1 t2 t3 (za * zb) := by
  unfold tmul
  rcases hs : split DT (pl A.L B.L) with ⟨k, d⟩
  have hsp := lv_split t1 t2 t3 DT (pl A.L B.L)
  rw [hs, lv_pl] at hsp
  simp only at hsp
  unfold TM.Rep at hA hB ⊢
  simp only
  rw [lv_clean, lv_collect]
  have e : za * zb * 2 ^ (A.q + B.q) - lv t1 t2 t3 k =
      lv t1 t2 t3 d + lv t1 t2 t3 A.L * (zb * 2 ^ B.q - lv t1 t2 t3 B.L) + (za * 2 ^ A.q - lv t1 t2 t3 A.L) * lv t1 t2 t3 B.L +
        (za * 2 ^ A.q - lv t1 t2 t3 A.L) * (zb * 2 ^ B.q - lv t1 t2 t3 B.L) := by
    rw [pow_add]; linear_combination -hsp
  rw [e]
  have nd := norm_lv_le h1 h2 h3 d
  have nA := norm_lv_le h1 h2 h3 A.L
  have nB := norm_lv_le h1 h2 h3 B.L
  have m1 : ‖lv t1 t2 t3 A.L * (zb * 2 ^ B.q - lv t1 t2 t3 B.L)‖ ≤ (lnb A.L : ℝ) * B.r := by
    rw [norm_mul]; exact mul_le_mul nA hB (norm_nonneg _) (Nat.cast_nonneg _)
  have m2 : ‖(za * 2 ^ A.q - lv t1 t2 t3 A.L) * lv t1 t2 t3 B.L‖ ≤ (A.r : ℝ) * lnb B.L := by
    rw [norm_mul]; exact mul_le_mul hA nB (norm_nonneg _) (Nat.cast_nonneg _)
  have m3 : ‖(za * 2 ^ A.q - lv t1 t2 t3 A.L) * (zb * 2 ^ B.q - lv t1 t2 t3 B.L)‖ ≤ (A.r : ℝ) * B.r := by
    rw [norm_mul]; exact mul_le_mul hA hB (norm_nonneg _) (Nat.cast_nonneg _)
  have t := norm_add_le (lv t1 t2 t3 d + lv t1 t2 t3 A.L * (zb * 2 ^ B.q - lv t1 t2 t3 B.L) +
      (za * 2 ^ A.q - lv t1 t2 t3 A.L) * lv t1 t2 t3 B.L) ((za * 2 ^ A.q - lv t1 t2 t3 A.L) * (zb * 2 ^ B.q - lv t1 t2 t3 B.L))
  have t' := norm_add_le (lv t1 t2 t3 d + lv t1 t2 t3 A.L * (zb * 2 ^ B.q - lv t1 t2 t3 B.L)) ((za * 2 ^ A.q - lv t1 t2 t3 A.L) * lv t1 t2 t3 B.L)
  have t'' := norm_add_le (lv t1 t2 t3 d) (lv t1 t2 t3 A.L * (zb * 2 ^ B.q - lv t1 t2 t3 B.L))
  push_cast
  linarith

theorem Rep_tadd {A B : TM} {za zb : ℂ} (hA : A.Rep t1 t2 t3 za) (hB : B.Rep t1 t2 t3 zb) :
    (tadd A B).Rep t1 t2 t3 (za + zb) := by
  unfold tadd TM.Rep at *
  simp only
  rw [lv_clean, lv_collect, lv_append, lv_sterm, lv_sterm]
  have ea : (2 : ℂ) ^ (max A.q B.q) = 2 ^ (max A.q B.q - A.q) * 2 ^ A.q := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
  have eb : (2 : ℂ) ^ (max A.q B.q) = 2 ^ (max A.q B.q - B.q) * 2 ^ B.q := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
  have e : (za + zb) * 2 ^ (max A.q B.q) - (2 ^ (max A.q B.q - A.q) * lv t1 t2 t3 A.L + 2 ^ (max A.q B.q - B.q) * lv t1 t2 t3 B.L) =
      2 ^ (max A.q B.q - A.q) * (za * 2 ^ A.q - lv t1 t2 t3 A.L) + 2 ^ (max A.q B.q - B.q) * (zb * 2 ^ B.q - lv t1 t2 t3 B.L) := by
    linear_combination za * ea + zb * eb
  rw [e]
  have na : ‖(2 : ℂ) ^ (max A.q B.q - A.q)‖ = (2 : ℝ) ^ (max A.q B.q - A.q) := by
    rw [norm_pow, Complex.norm_ofNat]
  have nb : ‖(2 : ℂ) ^ (max A.q B.q - B.q)‖ = (2 : ℝ) ^ (max A.q B.q - B.q) := by
    rw [norm_pow, Complex.norm_ofNat]
  have t := norm_add_le (2 ^ (max A.q B.q - A.q) * (za * 2 ^ A.q - lv t1 t2 t3 A.L)) (2 ^ (max A.q B.q - B.q) * (zb * 2 ^ B.q - lv t1 t2 t3 B.L))
  rw [norm_mul, norm_mul, na, nb] at t
  have pa : (0 : ℝ) ≤ 2 ^ (max A.q B.q - A.q) := by positivity
  have pb : (0 : ℝ) ≤ 2 ^ (max A.q B.q - B.q) := by positivity
  have ma := mul_le_mul_of_nonneg_left hA pa
  have mb := mul_le_mul_of_nonneg_left hB pb
  calc _ ≤ _ := t
    _ ≤ (2 : ℝ) ^ (max A.q B.q - A.q) * (A.r : ℝ) + (2 : ℝ) ^ (max A.q B.q - B.q) * (B.r : ℝ) := add_le_add ma mb
    _ = ((A.r * 2 ^ (max A.q B.q - A.q) + B.r * 2 ^ (max A.q B.q - B.q) : ℕ) : ℝ) := by push_cast; ring

theorem Rep_tneg {A : TM} {z : ℂ} (hA : A.Rep t1 t2 t3 z) : (tneg A).Rep t1 t2 t3 (-z) := by
  unfold tneg TM.Rep at *
  simp only
  rw [lv_nterm]
  have e : -z * 2 ^ A.q - -lv t1 t2 t3 A.L = -(z * 2 ^ A.q - lv t1 t2 t3 A.L) := by ring
  rw [e, norm_neg]; exact hA

theorem Rep_tsub {A B : TM} {za zb : ℂ} (hA : A.Rep t1 t2 t3 za) (hB : B.Rep t1 t2 t3 zb) :
    (tsub A B).Rep t1 t2 t3 (za - zb) := by
  have := Rep_tadd hA (Rep_tneg hB)
  rw [sub_eq_add_neg]; exact this

theorem Rep_tconst (re im : ℤ) (q : ℕ) {z : ℂ} (hz : z * 2 ^ q = (re : ℂ) + (im : ℂ) * Complex.I) :
    (tconst re im q).Rep t1 t2 t3 z := by
  have e : lv t1 t2 t3 [((0, 0, 0), re, im)] = (re : ℂ) + (im : ℂ) * Complex.I := by
    simp [lv, tv, cv, mval]
  unfold tconst TM.Rep
  simp only [e, hz, sub_self, norm_zero, Nat.cast_zero, le_refl]

/-- an exact list -/
theorem Rep_exact (L : List Term) (q : ℕ) : (TM.mk L 0 q).Rep t1 t2 t3 (lv t1 t2 t3 L / 2 ^ q) := by
  unfold TM.Rep
  simp only
  rw [div_mul_cancel₀ _ (pow_ne_zero q two_ne_zero), sub_self, norm_zero, Nat.cast_zero]

/-- the error bound of a model: `‖z‖ ≤ (lnb L + r) / 2 ^ q` -/
theorem norm_le_of_Rep {T : TM} {z : ℂ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (h : T.Rep t1 t2 t3 z) :
    ‖z‖ * 2 ^ T.q ≤ lnb T.L + T.r := by
  unfold TM.Rep at h
  have n := norm_lv_le h1 h2 h3 T.L
  have e : ‖z * 2 ^ T.q‖ = ‖z‖ * 2 ^ T.q := by rw [norm_mul, norm_pow, Complex.norm_ofNat]
  have t := norm_add_le (z * 2 ^ T.q - lv t1 t2 t3 T.L) (lv t1 t2 t3 T.L)
  rw [sub_add_cancel, e] at t
  linarith

end sound

end SCLeaf1.K40Q

#print axioms SCLeaf1.K40Q.Rep_tmul
#print axioms SCLeaf1.K40Q.Rep_tadd
#print axioms SCLeaf1.K40Q.Rep_tsub
#print axioms SCLeaf1.K40Q.Rep_tconst
#print axioms SCLeaf1.K40Q.Rep_exact
#print axioms SCLeaf1.K40Q.norm_le_of_Rep

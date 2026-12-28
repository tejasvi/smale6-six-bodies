import K40W.TwoV1

set_option autoImplicit false

/-!
# `K40W.ClsV1` (k40Leaf1, 2026-12-23): an excluded class of two letters gives dead pairs

* `aO c`: the constants of the letters in the order of the chart, with the factor `oI c`; `hO_eq`: `α_k σ_k ^ 3` in the order of the chart;
* `ccAt`: the constants at a mass point; `GLow b2 b3 s g`: `g` is a lower bound of `t + 1 / t`;
* **`dead_NoP`, `dead_NoQ`, `dead_NoJ`**: if the evaluator excludes the two letters `(q, j)`, `(j, p)`, `(p, q)` with the signs of the pair `i`, the pair `i` is dead; only these two letters need approximations;
* **`none_NoP`, `none_NoQ`, `none_NoJ`**: if it excludes both relative signs, there is no datum at all (nodes in which the third letter does not exist).
-/

namespace K40W

open K40F K40COV

theorem oP_cube (c : Fin 6) (a1 a2 a3 s1 s2 s3 : ℂ) : oP c (a1 * s1 ^ 3) (a2 * s2 ^ 3) (a3 * s3 ^ 3) = oI c * oP c a1 a2 a3 * (oI c * oP c s1 s2 s3) ^ 3 := by
  rw [oI_four]; fin_cases c <;> rfl
theorem oQ_cube (c : Fin 6) (a1 a2 a3 s1 s2 s3 : ℂ) : oQ c (a1 * s1 ^ 3) (a2 * s2 ^ 3) (a3 * s3 ^ 3) = oI c * oQ c a1 a2 a3 * (oI c * oQ c s1 s2 s3) ^ 3 := by
  rw [oI_four]; fin_cases c <;> rfl
theorem oJ_cube (c : Fin 6) (a1 a2 a3 s1 s2 s3 : ℂ) : oJ c (a1 * s1 ^ 3) (a2 * s2 ^ 3) (a3 * s3 ^ 3) = oI c * oJ c a1 a2 a3 * (oI c * oJ c s1 s2 s3) ^ 3 := by
  rw [oI_four]; fin_cases c <;> rfl

/-- `g` is a lower bound of `t + 1 / t` for every `t` that belongs to `s` -/
def GLow (b2 b3 : Bool) (s g : ℝ) : Prop := 0 ≤ g ∧ ∀ t : ℝ, 1 < t → SLink s t b2 b3 → g ≤ t + 1 / t

section Cx

variable {c : Fin 6} {x y s g : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 α1 α2 α3 u v ρp ρq ρj : ℂ} {σ : Sig} {l : Lam}

/-- the numbers of a datum in the order of the chart -/
theorem DatO.three (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g) :
    NumF (x + y + x * y) (1 + x + y) g σ.f σ.V ∧ ∃ th : ℂ,
      (ccOf c x y w2 w3 z2 z3 A2 A3).KP u v (oI c * oQ c α1 α2 α3 * σ.σ2 ^ 3) (oI c * oJ c α1 α2 α3 * σ.σ3 ^ 3) σ.f σ.V th ∧
      (ccOf c x y w2 w3 z2 z3 A2 A3).KQ u v (oI c * oJ c α1 α2 α3 * σ.σ3 ^ 3) (oI c * oP c α1 α2 α3 * σ.σ1 ^ 3) σ.f σ.V th ∧
      (ccOf c x y w2 w3 z2 z3 A2 A3).KJ u v (oI c * oP c α1 α2 α3 * σ.σ1 ^ 3) (oI c * oQ c α1 α2 α3 * σ.σ2 ^ 3) σ.f σ.V th := by
  obtain ⟨-, hN, hf, -, τ1, τ2, τ3, e1, e2, e3, G⟩ := h
  refine ⟨numF_of hx hy hN hg.1 (hg.2 _ hN.t_gt hN.link) hf, ?_⟩
  have h3 := (G.valO hx.ne' hy.ne' hz2 hz3).three
  rw [oP_cube, oQ_cube, oJ_cube, ← e1, ← e2, ← e3] at h3
  exact h3

/-- a sign in front of both letters -/
theorem two_sgn (b : Bool) {C : CC} {S M g f V : ℝ} {th hq hj : ℂ} (n : NumF S M g f V) (h : C.KP u v hq hj f V th) : ∃ (f' : ℝ) (th' : ℂ), NumF S M g f' V ∧ C.KP u v (sgn b * hq) (sgn b * hj) f' V th' := by
  cases b with
  | true => exact ⟨f, th, n, by rw [sgn, cond_true, one_mul, one_mul]; exact h⟩
  | false => exact ⟨-f, -th, n.neg, by rw [sgn, cond_false, neg_one_mul, neg_one_mul]; exact h.neg⟩
theorem two_sgnQ (b : Bool) {C : CC} {S M g f V : ℝ} {th hj hp : ℂ} (n : NumF S M g f V) (h : C.KQ u v hj hp f V th) : ∃ (f' : ℝ) (th' : ℂ), NumF S M g f' V ∧ C.KQ u v (sgn b * hj) (sgn b * hp) f' V th' := by
  cases b with
  | true => exact ⟨f, th, n, by rw [sgn, cond_true, one_mul, one_mul]; exact h⟩
  | false => exact ⟨-f, -th, n.neg, by rw [sgn, cond_false, neg_one_mul, neg_one_mul]; exact h.neg⟩
theorem two_sgnJ (b : Bool) {C : CC} {S M g f V : ℝ} {th hp hq : ℂ} (n : NumF S M g f V) (h : C.KJ u v hp hq f V th) : ∃ (f' : ℝ) (th' : ℂ), NumF S M g f' V ∧ C.KJ u v (sgn b * hp) (sgn b * hq) f' V th' := by
  cases b with
  | true => exact ⟨f, th, n, by rw [sgn, cond_true, one_mul, one_mul]; exact h⟩
  | false => exact ⟨-f, -th, n.neg, by rw [sgn, cond_false, neg_one_mul, neg_one_mul]; exact h.neg⟩

/-- **letters `q, j` excluded with the signs of the pair `i`** -/
theorem dead_NoP (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    (r2 : RootOf l.l2 (1 - v ^ 2) ρq) (r3 : RootOf l.l3 (u ^ 2 - 1) ρj) {i : Fin 4}
    (H : (ccOf c x y w2 w3 z2 z3 A2 A3).NoP (x + y + x * y) (1 + x + y) g u v (oI c * oQ c α1 α2 α3 * (sgn (e2of i) * ρq)) (oI c * oJ c α1 α2 α3 * (sgn (e3of i) * ρj))) : pairOf l σ ≠ i := by
  intro hi
  obtain ⟨n, th, h1, -, -⟩ := h.three hx hy hz2 hz3 hg
  obtain ⟨f', th', n', h'⟩ := two_sgn (sb l.l1 σ.σ1) n h1
  refine H f' σ.V th' n' ?_
  rw [r2 _ h.1.dq, r3 _ h.1.dj] at h'
  rw [← hi, e2_pairOf, e3_pairOf, ← sgn_mul, ← sgn_mul]
  convert h' using 1 <;> ring

/-- **letters `j, p` excluded with the signs of the pair `i`** -/
theorem dead_NoQ (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    (r1 : RootOf l.l1 (v ^ 2 - u ^ 2) ρp) (r3 : RootOf l.l3 (u ^ 2 - 1) ρj) {i : Fin 4}
    (H : (ccOf c x y w2 w3 z2 z3 A2 A3).NoQ (x + y + x * y) (1 + x + y) g u v (oI c * oJ c α1 α2 α3 * (sgn (e3of i) * ρj)) (oI c * oP c α1 α2 α3 * ρp)) : pairOf l σ ≠ i := by
  intro hi
  obtain ⟨n, th, -, h1, -⟩ := h.three hx hy hz2 hz3 hg
  obtain ⟨f', th', n', h'⟩ := two_sgnQ (sb l.l1 σ.σ1) n h1
  refine H f' σ.V th' n' ?_
  rw [r1 _ h.1.dp, r3 _ h.1.dj] at h'
  rw [← hi, e3_pairOf, ← sgn_mul]
  have e : sgn (sb l.l1 σ.σ1) * (oI c * oP c α1 α2 α3 * (sgn (sb l.l1 σ.σ1) * ρp)) = oI c * oP c α1 α2 α3 * ρp := by linear_combination (oI c * oP c α1 α2 α3 * ρp) * sgn_sq (sb l.l1 σ.σ1)
  rw [e] at h'
  convert h' using 1; ring

/-- **letters `p, q` excluded with the signs of the pair `i`** -/
theorem dead_NoJ (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    (r1 : RootOf l.l1 (v ^ 2 - u ^ 2) ρp) (r2 : RootOf l.l2 (1 - v ^ 2) ρq) {i : Fin 4}
    (H : (ccOf c x y w2 w3 z2 z3 A2 A3).NoJ (x + y + x * y) (1 + x + y) g u v (oI c * oP c α1 α2 α3 * ρp) (oI c * oQ c α1 α2 α3 * (sgn (e2of i) * ρq))) : pairOf l σ ≠ i := by
  intro hi
  obtain ⟨n, th, -, -, h1⟩ := h.three hx hy hz2 hz3 hg
  obtain ⟨f', th', n', h'⟩ := two_sgnJ (sb l.l1 σ.σ1) n h1
  refine H f' σ.V th' n' ?_
  rw [r1 _ h.1.dp, r2 _ h.1.dq] at h'
  rw [← hi, e2_pairOf, ← sgn_mul]
  have e : sgn (sb l.l1 σ.σ1) * (oI c * oP c α1 α2 α3 * (sgn (sb l.l1 σ.σ1) * ρp)) = oI c * oP c α1 α2 α3 * ρp := by linear_combination (oI c * oP c α1 α2 α3 * ρp) * sgn_sq (sb l.l1 σ.σ1)
  rw [e] at h'
  convert h' using 1; ring

/-! ## the third letter does not exist -/

/-- **both relative signs of `q, j` excluded: no datum** -/
theorem none_NoP (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    (r2 : RootOf l.l2 (1 - v ^ 2) ρq) (r3 : RootOf l.l3 (u ^ 2 - 1) ρj)
    (H : ∀ e : Bool, (ccOf c x y w2 w3 z2 z3 A2 A3).NoP (x + y + x * y) (1 + x + y) g u v (oI c * oQ c α1 α2 α3 * ρq) (oI c * oJ c α1 α2 α3 * (sgn e * ρj))) : False := by
  obtain ⟨n, th, h1, -, -⟩ := h.three hx hy hz2 hz3 hg
  obtain ⟨f', th', n', h'⟩ := two_sgn (sb l.l2 σ.σ2) n h1
  refine H (sb l.l2 σ.σ2 == sb l.l3 σ.σ3) f' σ.V th' n' ?_
  rw [r2 _ h.1.dq, r3 _ h.1.dj] at h'
  rw [← sgn_mul]
  have e : sgn (sb l.l2 σ.σ2) * (oI c * oQ c α1 α2 α3 * (sgn (sb l.l2 σ.σ2) * ρq)) = oI c * oQ c α1 α2 α3 * ρq := by linear_combination (oI c * oQ c α1 α2 α3 * ρq) * sgn_sq (sb l.l2 σ.σ2)
  rw [e] at h'
  convert h' using 1; ring

/-- **both relative signs of `j, p` excluded: no datum** -/
theorem none_NoQ (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    (r1 : RootOf l.l1 (v ^ 2 - u ^ 2) ρp) (r3 : RootOf l.l3 (u ^ 2 - 1) ρj)
    (H : ∀ e : Bool, (ccOf c x y w2 w3 z2 z3 A2 A3).NoQ (x + y + x * y) (1 + x + y) g u v (oI c * oJ c α1 α2 α3 * (sgn e * ρj)) (oI c * oP c α1 α2 α3 * ρp)) : False := by
  obtain ⟨n, th, -, h1, -⟩ := h.three hx hy hz2 hz3 hg
  obtain ⟨f', th', n', h'⟩ := two_sgnQ (sb l.l1 σ.σ1) n h1
  refine H (sb l.l1 σ.σ1 == sb l.l3 σ.σ3) f' σ.V th' n' ?_
  rw [r1 _ h.1.dp, r3 _ h.1.dj] at h'
  rw [← sgn_mul]
  have e : sgn (sb l.l1 σ.σ1) * (oI c * oP c α1 α2 α3 * (sgn (sb l.l1 σ.σ1) * ρp)) = oI c * oP c α1 α2 α3 * ρp := by linear_combination (oI c * oP c α1 α2 α3 * ρp) * sgn_sq (sb l.l1 σ.σ1)
  rw [e] at h'
  convert h' using 1; ring

/-- **both relative signs of `p, q` excluded: no datum** -/
theorem none_NoJ (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    (r1 : RootOf l.l1 (v ^ 2 - u ^ 2) ρp) (r2 : RootOf l.l2 (1 - v ^ 2) ρq)
    (H : ∀ e : Bool, (ccOf c x y w2 w3 z2 z3 A2 A3).NoJ (x + y + x * y) (1 + x + y) g u v (oI c * oP c α1 α2 α3 * ρp) (oI c * oQ c α1 α2 α3 * (sgn e * ρq))) : False := by
  obtain ⟨n, th, -, -, h1⟩ := h.three hx hy hz2 hz3 hg
  obtain ⟨f', th', n', h'⟩ := two_sgnJ (sb l.l1 σ.σ1) n h1
  refine H (sb l.l1 σ.σ1 == sb l.l2 σ.σ2) f' σ.V th' n' ?_
  rw [r1 _ h.1.dp, r2 _ h.1.dq] at h'
  rw [← sgn_mul]
  have e : sgn (sb l.l1 σ.σ1) * (oI c * oP c α1 α2 α3 * (sgn (sb l.l1 σ.σ1) * ρp)) = oI c * oP c α1 α2 α3 * ρp := by linear_combination (oI c * oP c α1 α2 α3 * ρp) * sgn_sq (sb l.l1 σ.σ1)
  rw [e] at h'
  convert h' using 1; ring

end Cx

end K40W

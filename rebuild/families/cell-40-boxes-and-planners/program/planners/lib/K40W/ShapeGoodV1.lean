import K40W.LeafKV1
import K40W.DriveCubV1

set_option autoImplicit false

/-!
# `K40W.ShapeGoodV1` (k40Leaf1, 2026-12-23): the root letters of a datum in the shape chart, and their names

As `K40W.RedRowV1` / `DriveCubV1` for the cubic chart. Letters `σp ^ 2 Xp = 1`, `σq ^ 2 Xq = 1`, `σj ^ 2 Xj = 1`; light terms `kp σp ^ 3`, `kq σq ^ 3`, `kj σj ^ 3`.
* `sF`, `sE`: `1 / m5 ^ 2` and `V / m5 ^ 2` as polynomials in the letters (forms of kd8 / kc1);
* **`GoodS`**: the letters that belong to a datum: ALL SIGNS PLUS: the last equation, `sF = q ^ 2`, `sE = E` with `q = 1 / m5`; **`ShapePt.goodS`**, `GoodS.neg`;
* names as in the cubic chart (`Lam`, `Sig`, `pairOf`) with the order `p, q, j`: bit 0: sign of `q` differs from sign of `p`, bit 1: sign of `j` differs from sign of `p` (= the mask bits of kd8 / kc1);
* **`GoodS.named`**: good letters with the signs of their name; `dead_of_T1S`, `dead_of_valsS`.
-/

namespace K40W

open K40F K40COV

/-- `1 / m5 ^ 2` in the chart `(j, sg)`; `tp, tq` = light terms at `p, q` -/
def sF (j : Fin 3) (sg : Bool) (x y A2 A3 α1 α2 α3 iM k W tp tq : ℂ) : ℂ :=
  sN (sj j 1 A2 A3) (sp j 1 A2 A3) (sq j 1 A2 A3) (sj j α1 α2 α3) (sp j α1 α2 α3) (sq j α1 α2 α3) k (sgn sg * Complex.I) W *
    (D1 (sp j 1 x y) (sq j 1 x y) (sp j 1 A2 A3) (sq j 1 A2 A3) tp tq * iM) ^ 2

/-- `V / m5 ^ 2`; `ρj` = the cube of the letter at `j` -/
def sE (j : Fin 3) (sg : Bool) (x y A2 A3 α1 α2 α3 i2 i3 iM k W tp tq ρj : ℂ) : ℂ :=
  sN (sj j 1 A2 A3) (sp j 1 A2 A3) (sq j 1 A2 A3) (sj j α1 α2 α3) (sp j α1 α2 α3) (sq j α1 α2 α3) k (sgn sg * Complex.I) W *
    (sh (sp j 1 x y) (sq j 1 x y) (sj j 1 A2 A3) (sp j 1 A2 A3) (sq j 1 A2 A3) (sp j α1 α2 α3) (sq j α1 α2 α3) (sgn sg * Complex.I) W (sj j 1 i2 i3) *
        (D1 (sp j 1 x y) (sq j 1 x y) (sp j 1 A2 A3) (sq j 1 A2 A3) tp tq * iM) +
      sN (sj j 1 A2 A3) (sp j 1 A2 A3) (sq j 1 A2 A3) (sj j α1 α2 α3) (sp j α1 α2 α3) (sq j α1 α2 α3) k (sgn sg * Complex.I) W * (sj j 1 i2 i3 ^ 3 * ρj)) ^ 2 *
    sQ (sj j 1 x y) (sp j 1 x y) (sj j 1 A2 A3) (sp j 1 A2 A3) k ^ 3

/-- **the root letters that belong to a datum** in the shape chart: all signs are plus -/
structure GoodS (j : Fin 3) (sg : Bool) (x y : ℝ) (A2 A3 α1 α2 α3 i2 i3 iM k W σp σq σj : ℂ) (q E : ℝ) : Prop where
  dp : σp ^ 2 * kXp j sg A2 A3 α1 α2 α3 k W = 1
  dq : σq ^ 2 * kXq j sg A2 A3 α1 α2 α3 k W = 1
  dj : σj ^ 2 * kXj j sg A2 A3 α1 α2 α3 k W = 1
  T : kp j x y i2 i3 * σp ^ 3 + kq j x y i2 i3 * σq ^ 3 + kj j x y i2 i3 k * σj ^ 3 = 0
  F : sF j sg x y A2 A3 α1 α2 α3 iM k W (kp j x y i2 i3 * σp ^ 3) (kq j x y i2 i3 * σq ^ 3) = ((q ^ 2 : ℝ) : ℂ)
  E : sE j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W (kp j x y i2 i3 * σp ^ 3) (kq j x y i2 i3 * σq ^ 3) (σj ^ 3) = (E : ℂ)

section Cx

variable {j : Fin 3} {sg : Bool} {x y : ℝ} {A2 A3 α1 α2 α3 i2 i3 iM k W σp σq σj ρp ρq ρj : ℂ} {q E : ℝ}

/-- **every datum in the shape chart has good letters** -/
theorem ShapePt.goodS (P : ShapeAt j x y A2 A3 α1 α2 α3 k W sg q E) (h2 : A2 * i2 = 1) (h3 : A3 * i3 = 1)
    (hM : sj j 1 (x : ℂ) (y : ℂ) * sp j 1 (x : ℂ) (y : ℂ) * sq j 1 (x : ℂ) (y : ℂ) * iM = 1) : ∃ σp σq σj : ℂ, GoodS j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W σp σq σj q E := by
  have one {d : ℂ} (hd : d ≠ 0) : ∃ σ : ℂ, σ ^ 2 * d = 1 := by
    obtain ⟨σ, h⟩ := IsAlgClosed.exists_pow_nat_eq (d⁻¹) (n := 2) (by norm_num)
    exact ⟨σ, by rw [h, inv_mul_cancel₀ hd]⟩
  have cu {σ d : ℂ} (h : σ ^ 2 * d = 1) : (σ ^ 3) ^ 2 * d ^ 3 = 1 := by
    calc (σ ^ 3) ^ 2 * d ^ 3 = (σ ^ 2 * d) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  obtain ⟨a1, a2, a3⟩ := inv_pos h2 h3 j
  obtain ⟨tp, hp⟩ := one P.Xp_ne
  obtain ⟨tq, hq⟩ := one P.Xq_ne
  obtain ⟨tj, hj⟩ := one P.Xj_ne
  obtain ⟨u1, u2, T⟩ := P.tests _ _ _ iM (tj ^ 3) (tp ^ 3) (tq ^ 3) a1 a2 a3 hM (cu hj) (cu hp) (cu hq)
  have e1 : kq j x y i2 i3 * (sgn u1 * tq) ^ 3 = lq (sq j 1 (x : ℂ) (y : ℂ)) (sq j 1 i2 i3) (tq ^ 3) u1 := by
    unfold kq lq; linear_combination (sq j 1 (x : ℂ) (y : ℂ) * sq j 1 i2 i3 ^ 2 * tq ^ 3) * sgn_cube u1
  have e2 : sj j 1 i2 i3 ^ 3 * (sgn u2 * tj) ^ 3 = lj (sj j 1 i2 i3) (tj ^ 3) u2 := by
    unfold lj; linear_combination (sj j 1 i2 i3 ^ 3 * tj ^ 3) * sgn_cube u2
  have e0 : kp j x y i2 i3 * tp ^ 3 = lp (sp j 1 (x : ℂ) (y : ℂ)) (sp j 1 i2 i3) (tp ^ 3) := by unfold kp lp; ring
  refine ⟨tp, sgn u1 * tq, sgn u2 * tj, hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, sgn_sq, one_mul]; exact hq
  · rw [mul_pow, sgn_sq, one_mul]; exact hj
  · have := T.T
    unfold TT at this
    rw [← e0, ← e1, ← e2] at this
    unfold kj
    linear_combination this - (sj j 1 (x : ℂ) (y : ℂ) * sj j 1 i2 i3 ^ 2 * k ^ 3 * (sgn u2 * tj) ^ 3) * a1
  · have := T.F
    unfold FF at this
    rw [← e0, ← e1] at this
    unfold sF; exact this
  · have := T.E
    unfold EE bb at this
    rw [← e0, ← e1, ← e2] at this
    unfold sE; exact this

/-- the good letters are fixed up to one common sign -/
theorem GoodS.neg (g : GoodS j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W σp σq σj q E) : GoodS j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W (-σp) (-σq) (-σj) q E := by
  refine ⟨by rw [neg_sq]; exact g.dp, by rw [neg_sq]; exact g.dq, by rw [neg_sq]; exact g.dj, by linear_combination -g.T, ?_, ?_⟩
  · rw [← g.F]; unfold sF D1; ring
  · rw [← g.E]; unfold sE D1; ring

/-- **good letters with the signs of their name** -/
theorem GoodS.named {l : Lam} {φ V t f : ℝ} (g : GoodS j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W σp σq σj q E) (r1 : RootOf l.l1 (kXp j sg A2 A3 α1 α2 α3 k W) ρp)
    (r2 : RootOf l.l2 (kXq j sg A2 A3 α1 α2 α3 k W) ρq) (r3 : RootOf l.l3 (kXj j sg A2 A3 α1 α2 α3 k W) ρj) :
    ∃ τp τq τj : ℂ, GoodS j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W τp τq τj q E ∧ τp ^ 3 = ρp ∧ τq ^ 3 = sgn (e2of (pairOf l ⟨σp, σq, σj, f, φ, V, t⟩)) * ρq ∧
      τj ^ 3 = sgn (e3of (pairOf l ⟨σp, σq, σj, f, φ, V, t⟩)) * ρj := by
  have k1 := r1 _ g.dp; have k2 := r2 _ g.dq; have k3 := r3 _ g.dj
  rw [e2_pairOf, e3_pairOf]
  cases hb : sb l.l1 σp with
  | true =>
    refine ⟨σp, σq, σj, g, ?_, ?_, ?_⟩
    · rw [k1, hb]; simp [sgn]
    · rw [k2]; cases sb l.l2 σq <;> rfl
    · rw [k3]; cases sb l.l3 σj <;> rfl
  | false =>
    refine ⟨-σp, -σq, -σj, g.neg, ?_, ?_, ?_⟩
    · have e : (-σp) ^ 3 = -(σp ^ 3) := by ring
      rw [e, k1, hb]; simp [sgn]
    · have e : (-σq) ^ 3 = -(σq ^ 3) := by ring
      rw [e, k2]; cases sb l.l2 σq <;> simp [sgn]
    · have e : (-σj) ^ 3 = -(σj ^ 3) := by ring
      rw [e, k3]; cases sb l.l3 σj <;> simp [sgn]

/-- **a pair is dead if the facts of a datum contradict each other** in the shape chart: the last equation, `sF = q ^ 2`, `sE = E` for the letters with the signs of the pair -/
theorem dead_of_valsS {l : Lam} {φ V t f : ℝ} (g : GoodS j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W σp σq σj q E) (r1 : RootOf l.l1 (kXp j sg A2 A3 α1 α2 α3 k W) ρp)
    (r2 : RootOf l.l2 (kXq j sg A2 A3 α1 α2 α3 k W) ρq) (r3 : RootOf l.l3 (kXj j sg A2 A3 α1 α2 α3 k W) ρj) {i : Fin 4}
    (h : kp j x y i2 i3 * ρp + kq j x y i2 i3 * (sgn (e2of i) * ρq) + kj j x y i2 i3 k * (sgn (e3of i) * ρj) = 0 →
      sF j sg x y A2 A3 α1 α2 α3 iM k W (kp j x y i2 i3 * ρp) (kq j x y i2 i3 * (sgn (e2of i) * ρq)) = ((q ^ 2 : ℝ) : ℂ) →
      sE j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W (kp j x y i2 i3 * ρp) (kq j x y i2 i3 * (sgn (e2of i) * ρq)) (sgn (e3of i) * ρj) = (E : ℂ) → False) :
    pairOf l ⟨σp, σq, σj, f, φ, V, t⟩ ≠ i := by
  intro hi
  obtain ⟨τp, τq, τj, g', q1, q2, q3⟩ := g.named (φ := φ) (V := V) (t := t) (f := f) r1 r2 r3
  rw [hi] at q2 q3
  have a := g'.T; have b := g'.F; have c := g'.E
  rw [q1, q2, q3] at a c
  rw [q1, q2] at b
  exact h a b c

/-- **test T1 in the shape chart** for a named pair -/
theorem dead_of_T1S {l : Lam} {φ V t f : ℝ} (g : GoodS j sg x y A2 A3 α1 α2 α3 i2 i3 iM k W σp σq σj q E) (r1 : RootOf l.l1 (kXp j sg A2 A3 α1 α2 α3 k W) ρp)
    (r2 : RootOf l.l2 (kXq j sg A2 A3 α1 α2 α3 k W) ρq) (r3 : RootOf l.l3 (kXj j sg A2 A3 α1 α2 α3 k W) ρj) {i : Fin 4}
    (h : kp j x y i2 i3 * ρp + kq j x y i2 i3 * (sgn (e2of i) * ρq) + kj j x y i2 i3 k * (sgn (e3of i) * ρj) ≠ 0) : pairOf l ⟨σp, σq, σj, f, φ, V, t⟩ ≠ i :=
  dead_of_valsS g r1 r2 r3 fun a _ _ => h a

end Cx

end K40W

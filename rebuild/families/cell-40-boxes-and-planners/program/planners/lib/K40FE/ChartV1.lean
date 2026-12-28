import K40FE.DatV1
import K40FE.ProgV1
import K40W.FilV8

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 4000000

/-!
# `K40FE.ChartV1` (stripLow1, 2026-12-23): the test "cubic number not 0" for the squares of the tree run (registers of `K40W`)

* `x1O, x2O, x3O`: the letters `X1, X2, X3` in the order of the chart (`X_p = 1`, `X_q = u`, `X_j = v`); `e1O, e2O, e3O`: the edges of the pairs 23, 13, 12 from `hp, hq, hj`;
* `CuR`, `cuM`: the numbers of a mass point from the registers `MR2`;
* `cuP`: one sign pair: the relation or the cubic form is not 0; `cuF`: all four sign pairs; **`cuG c R d N`** (arguments of `K40W.Flt.rkF`): 15 = all four classes are dead, or nothing;
* `EdO`: what `hp, hq, hj` are; `T7`: "there is no datum with the cubic condition at `(u, v)`"; **`cuG_ok`**: `FlOk` with `T7` (form of `K40W.setG_ok`).
The test uses the cubic condition of a datum with ITS sign pair, which is not known; so it needs all four sign pairs at once.
-/

namespace K40FE

open K40F K40COV K40W K40W.Flt K40G PT PT.L35 TrivSqZeroExt

/-! ## 1. the order of the chart -/

section Ord

variable {T : Type}

def x1O (c : Fin 6) (o u v : T) : T := ![o, o, u, v, v, u] c
def x2O (c : Fin 6) (o u v : T) : T := ![v, u, o, o, u, v] c
def x3O (c : Fin 6) (o u v : T) : T := ![u, v, v, u, o, o] c
def e1O (c : Fin 6) (hp hq hj : T) : T := ![hp, hp, hq, hj, hj, hq] c
def e2O (c : Fin 6) (hp hq hj : T) : T := ![hj, hq, hp, hp, hq, hj] c
def e3O (c : Fin 6) (hp hq hj : T) : T := ![hq, hj, hj, hq, hp, hp] c

end Ord

/-! ## 2. the numbers of a mass point -/

structure CuR where
  nu : FR
  phi : FR
  A2 : FR
  A3 : FR
  w2 : FR
  w3 : FR
  ep : FR
  i1 : FR
  i2 : FR
  i3 : FR

def cuM {A : Type} (R : MR2) (K : CuR → Option A) : Option A :=
  addF R.c12 R.n2 fun x => subF R.n3 R.c13 fun y => mulF R.n2 R.u2 fun w2 => mulF R.n3 R.u3 fun w3 => invF R.n2 fun j => mulF (ngF R.n3) j fun ep => invF R.a1 fun i1 => invF (ngF R.a2) fun i2 => invF R.a3 fun i3 =>
    K ⟨x, y, R.A2, R.A3, w2, w3, ep, i1, i2, i3⟩

/-- what they hold -/
structure CuR.Ok (μ : ℕ → ℂ) (U : CuR) (nu phi A2 A3 w2 w3 ep i1 i2 i3 : ℂ) : Prop where
  hnu : Ho μ U.nu nu
  hphi : Ho μ U.phi phi
  hA2 : Ho μ U.A2 A2
  hA3 : Ho μ U.A3 A3
  hw2 : Ho μ U.w2 w2
  hw3 : Ho μ U.w3 w3
  hep : Ho μ U.ep ep
  hi1 : Ho μ U.i1 i1
  hi2 : Ho μ U.i2 i2
  hi3 : Ho μ U.i3 i3
  e0 : ep * (nu * A2) = -(phi * A3)
  n0 : nu * A2 ≠ 0
  e1 : i1 * (A2 - A3) = 1
  e2 : i2 * (1 - A3) = 1
  e3 : i3 * (1 - A2) = 1

theorem cuM_ok {A : Type} {R : MR2} {K : CuR → Option A} {r : A} (h : cuM R K = some r) : ∃ U : CuR, K U = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 : ℂ},
    R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3 → ∃ ep i1 i2 i3 : ℂ, U.Ok μ x y A2 A3 w2 w3 ep i1 i2 i3 := by
  unfold cuM at h
  obtain ⟨x', h, H1⟩ := addH h
  obtain ⟨y', h, H2⟩ := subH h
  obtain ⟨w2', h, H3⟩ := mulH h
  obtain ⟨w3', h, H4⟩ := mulH h
  obtain ⟨j', h, H5⟩ := invH h
  obtain ⟨ep', h, H6⟩ := mulH h
  obtain ⟨i1', h, H7⟩ := invH h
  obtain ⟨i2', h, H8⟩ := invH h
  obtain ⟨i3', h, H9⟩ := invH h
  refine ⟨_, h, fun {μ} hμ {x y w2 w3 z2 z3 A2 A3 α1 α2 α3} V => ?_⟩
  have n2 : Ho μ R.n2 (x * A2) := V.hn2
  have n3 : Ho μ R.n3 (y * A3) := V.hn3
  have c12 : Ho μ R.c12 (x * (1 - A2)) := V.hc12
  have c13 : Ho μ R.c13 (y * (A3 - 1)) := V.hc13
  have u2 : Ho μ R.u2 (z2 * A2⁻¹) := V.hu2
  have u3 : Ho μ R.u3 (z3 * A3⁻¹) := V.hu3
  have a1 : Ho μ R.a1 (A2 - A3) := V.ha1
  have a2 : Ho μ R.a2 (A3 - 1) := V.ha2
  have a3 : Ho μ R.a3 (1 - A2) := V.ha3
  obtain ⟨nn, j⟩ := H5 hμ n2
  obtain ⟨m1, g1⟩ := H7 hμ a1
  obtain ⟨m2, g2⟩ := H8 hμ (ngH hμ a2)
  obtain ⟨m3, g3⟩ := H9 hμ a3
  have m2' : (1 - A3) ≠ 0 := by rwa [show -(A3 - 1) = 1 - A3 by ring] at m2
  refine ⟨-(y * A3) * (x * A2)⁻¹, (A2 - A3)⁻¹, (1 - A3)⁻¹, (1 - A2)⁻¹, ⟨(H1 hμ c12 n2).cg (by ring), (H2 hμ n3 c13).cg (by ring), V.hA2, V.hA3, (H3 hμ n2 u2).cg ?_, (H4 hμ n3 u3).cg ?_, H6 hμ (ngH hμ n3) j, g1, ?_, g3,
    inv_mul_cancel_right₀ nn _, nn, inv_mul_cancel₀ m1, inv_mul_cancel₀ m2', inv_mul_cancel₀ m3⟩⟩
  · rw [← V.ez2]; field_simp [V.nA2]
  · rw [← V.ez3]; field_simp [V.nA3]
  · exact g2.cg (by rw [show -(A3 - 1) = 1 - A3 by ring])

/-! ## 3. the test -/

/-- one sign pair -/
def cuP (c : Fin 6) (U : CuR) (u v hp hq hj : FR) : Option Bool :=
  FC (e3O c hp hq hj) (e2O c hp hq hj) (e1O c hp hq hj) (x3O c oneF u v) (x2O c oneF u v) (x1O c oneF u v) U.i3 U.i2 U.i1 U.ep U.w3 U.w2 U.A3 U.A2 U.phi U.nu

/-- all four sign pairs -/
def cuF (c : Fin 6) (U : CuR) (N : NR) : Option ℕ :=
  onlyIf (isT (cuP c U N.u N.v N.hp N.hq N.hj)) (onlyIf (isT (cuP c U N.u N.v N.hp (ngF N.hq) N.hj)) (onlyIf (isT (cuP c U N.u N.v N.hp N.hq (ngF N.hj))) (onlyIf (isT (cuP c U N.u N.v N.hp (ngF N.hq) (ngF N.hj))) (some 15))))

/-- **the test in the form of the tree run** -/
def cuG (c : Fin 6) (R : MR2) (d : ℕ) (N : NR) : Option ℕ := bsel (Nat.beq d 15) none (cuM R fun U => cuF c U N)

/-- what the letters `hp, hq, hj` are: roots of the edges, any signs -/
def EdO (c : Fin 6) (A2 A3 u v hp hq hj : ℂ) : Prop :=
  e1O c hp hq hj ^ 2 * ((A2 - A3) * (x3O c 1 u v ^ 2 - x2O c 1 u v ^ 2)) ^ 3 = 1 ∧ e2O c hp hq hj ^ 2 * ((1 - A3) * (x3O c 1 u v ^ 2 - x1O c 1 u v ^ 2)) ^ 3 = 1 ∧ e3O c hp hq hj ^ 2 * ((1 - A2) * (x2O c 1 u v ^ 2 - x1O c 1 u v ^ 2)) ^ 3 = 1

/-- **no datum with the cubic condition at `(u, v)`** -/
def T7 (c : Fin 6) (x y A2 A3 w2 w3 u v hp hq hj : ℂ) : Prop := EdO c A2 A3 u v hp hq hj → ¬ CzD x y A2 A3 w2 w3 (x1O c 1 u v) (x2O c 1 u v) (x3O c 1 u v)

section Snd

variable {c : Fin 6} {U : CuR} {nu phi A2 A3 w2 w3 ep i1 i2 i3 u v hp hq hj : ℂ} {μ : ℕ → ℂ}

theorem sel_ok {x0 x1 x2 x3 x4 x5 : FR} {y0 y1 y2 y3 y4 y5 : ℂ} (h0 : Ho μ x0 y0) (h1 : Ho μ x1 y1) (h2 : Ho μ x2 y2) (h3 : Ho μ x3 y3) (h4 : Ho μ x4 y4) (h5 : Ho μ x5 y5) (c : Fin 6) : Ho μ (![x0, x1, x2, x3, x4, x5] c) (![y0, y1, y2, y3, y4, y5] c) := by
  fin_cases c <;> assumption

theorem ne_sel (hu : u ≠ 0) (hv : v ≠ 0) (c : Fin 6) : x1O c 1 u v ≠ 0 ∧ x2O c 1 u v ≠ 0 ∧ x3O c 1 u v ≠ 0 := by
  fin_cases c <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact one_ne_zero | exact hu | exact hv

/-- **one sign pair at a point**: no datum with exactly these edges -/
theorem cuP_ok {fu fv fp fq fj : FR} (h : isT (cuP c U fu fv fp fq fj) = true) (hμ : Mo L35.y μ) (O : U.Ok μ nu phi A2 A3 w2 w3 ep i1 i2 i3) (gu : Ho μ fu u) (gv : Ho μ fv v) (gp : Ho μ fp hp) (gq : Ho μ fq hq) (gj : Ho μ fj hj)
    (hu : u ≠ 0) (hv : v ≠ 0) : ¬ DatE nu phi A2 A3 w2 w3 (x1O c 1 u v) (x2O c 1 u v) (x3O c 1 u v) (e1O c hp hq hj) (e2O c hp hq hj) (e3O c hp hq hj) := by
  intro D
  have o := oneH hμ
  obtain ⟨n1, n2, n3⟩ := ne_sel hu hv c
  obtain ⟨v', r, t⟩ := FC_ok (isT_ok h) hμ (sel_ok gq gj gj gq gp gp c) (sel_ok gj gq gp gp gq gj c) (sel_ok gp gp gq gj gj gq c) (sel_ok gu gv gv gu o o c) (sel_ok gv gu o o gu gv c) (sel_ok o o gu gv gv gu c)
    O.hi3 O.hi2 O.hi1 O.hep O.hw3 O.hw2 O.hA3 O.hA2 O.hphi O.hnu
  exact t (run_LC r O.e0 O.n0 O.e1 O.e2 O.e3 n1 n2 n3 D)

/-- **all four sign pairs dead: no datum** -/
theorem cuF_ok {N : NR} {m : ℕ} (h : cuF c U N = some m) (hμ : Mo L35.y μ) (O : U.Ok μ nu phi A2 A3 w2 w3 ep i1 i2 i3) (ON : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) (hu : u ≠ 0) (hv : v ≠ 0)
    (E : EdO c A2 A3 u v hp hq hj) : ¬ CzD nu phi A2 A3 w2 w3 (x1O c 1 u v) (x2O c 1 u v) (x3O c 1 u v) := by
  intro D
  unfold cuF at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  obtain ⟨c3, h⟩ := onlyIf_ok h
  obtain ⟨c4, -⟩ := onlyIf_ok h
  have gu : Ho μ N.u u := ON.u
  have gv : Ho μ N.v v := ON.v
  have gp : Ho μ N.hp hp := ON.hp
  have gq : Ho μ N.hq hq := ON.hq
  have gj : Ho μ N.hj hj := ON.hj
  have d1 := cuP_ok c1 hμ O gu gv gp gq gj hu hv
  have d2 := cuP_ok c2 hμ O gu gv gp (ngH hμ gq) gj hu hv
  have d3 := cuP_ok c3 hμ O gu gv gp gq (ngH hμ gj) hu hv
  have d4 := cuP_ok c4 hμ O gu gv gp (ngH hμ gq) (ngH hμ gj) hu hv
  obtain ⟨n1, n2, n3⟩ := ne_sel hu hv c
  obtain ⟨s1, s2, s3, h1, h2, h3, K⟩ := D.dat n1 n2 n3 E.1 E.2.1 E.2.2
  have K' := K.neg
  -- the signs of `hp, hq, hj`
  have key : ∀ sp sq sj : ℂ, (sp = 1 ∨ sp = -1) → (sq = 1 ∨ sq = -1) → (sj = 1 ∨ sj = -1) → e1O c sp sq sj = s1 → e2O c sp sq sj = s2 → e3O c sp sq sj = s3 → False := by
    intro sp sq sj a1 a2 a3 b1 b2 b3
    rw [← b1, ← b2, ← b3] at K K'
    have fin1 : ∀ x1 x2 x3 e1 e2 e3 e1' e2' e3' : ℂ, DatE nu phi A2 A3 w2 w3 x1 x2 x3 e1 e2 e3 → e1 = e1' → e2 = e2' → e3 = e3' → DatE nu phi A2 A3 w2 w3 x1 x2 x3 e1' e2' e3' := fun _ _ _ _ _ _ _ _ _ K a b d => by rw [← a, ← b, ← d]; exact K
    rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a3 with rfl | rfl
    · exact d1 (fin1 _ _ _ _ _ _ _ _ _ K (by fin_cases c <;> exact one_mul _) (by fin_cases c <;> exact one_mul _) (by fin_cases c <;> exact one_mul _))
    · exact d3 (fin1 _ _ _ _ _ _ _ _ _ K (by fin_cases c <;> first | exact one_mul _ | exact neg_one_mul _) (by fin_cases c <;> first | exact one_mul _ | exact neg_one_mul _) (by fin_cases c <;> first | exact one_mul _ | exact neg_one_mul _))
    · exact d2 (fin1 _ _ _ _ _ _ _ _ _ K (by fin_cases c <;> first | exact one_mul _ | exact neg_one_mul _) (by fin_cases c <;> first | exact one_mul _ | exact neg_one_mul _) (by fin_cases c <;> first | exact one_mul _ | exact neg_one_mul _))
    · exact d4 (fin1 _ _ _ _ _ _ _ _ _ K (by fin_cases c <;> first | exact one_mul _ | exact neg_one_mul _) (by fin_cases c <;> first | exact one_mul _ | exact neg_one_mul _) (by fin_cases c <;> first | exact one_mul _ | exact neg_one_mul _))
    · have nn (z : ℂ) : -(-1 * z) = z := by ring
      have pn (z : ℂ) : -(1 * z) = -z := by ring
      exact d4 (fin1 _ _ _ _ _ _ _ _ _ K' (by fin_cases c <;> first | exact nn _ | exact pn _) (by fin_cases c <;> first | exact nn _ | exact pn _) (by fin_cases c <;> first | exact nn _ | exact pn _))
    · have nn (z : ℂ) : -(-1 * z) = z := by ring
      have pn (z : ℂ) : -(1 * z) = -z := by ring
      exact d2 (fin1 _ _ _ _ _ _ _ _ _ K' (by fin_cases c <;> first | exact nn _ | exact pn _) (by fin_cases c <;> first | exact nn _ | exact pn _) (by fin_cases c <;> first | exact nn _ | exact pn _))
    · have nn (z : ℂ) : -(-1 * z) = z := by ring
      have pn (z : ℂ) : -(1 * z) = -z := by ring
      exact d3 (fin1 _ _ _ _ _ _ _ _ _ K' (by fin_cases c <;> first | exact nn _ | exact pn _) (by fin_cases c <;> first | exact nn _ | exact pn _) (by fin_cases c <;> first | exact nn _ | exact pn _))
    · have nn (z : ℂ) : -(-1 * z) = z := by ring
      exact d1 (fin1 _ _ _ _ _ _ _ _ _ K' (by fin_cases c <;> exact nn _) (by fin_cases c <;> exact nn _) (by fin_cases c <;> exact nn _))
  -- the sign of the letter of the chart from the sign of the edge
  have ex : ∃ sp sq sj : ℂ, (sp = 1 ∨ sp = -1) ∧ (sq = 1 ∨ sq = -1) ∧ (sj = 1 ∨ sj = -1) ∧ e1O c sp sq sj = s1 ∧ e2O c sp sq sj = s2 ∧ e3O c sp sq sj = s3 := by
    fin_cases c
    · exact ⟨s1, s3, s2, h1, h3, h2, rfl, rfl, rfl⟩
    · exact ⟨s1, s2, s3, h1, h2, h3, rfl, rfl, rfl⟩
    · exact ⟨s2, s1, s3, h2, h1, h3, rfl, rfl, rfl⟩
    · exact ⟨s2, s3, s1, h2, h3, h1, rfl, rfl, rfl⟩
    · exact ⟨s3, s2, s1, h3, h2, h1, rfl, rfl, rfl⟩
    · exact ⟨s3, s1, s2, h3, h1, h2, rfl, rfl, rfl⟩
  obtain ⟨sp, sq, sj, a1, a2, a3, b1, b2, b3⟩ := ex
  exact key sp sq sj a1 a2 a3 b1 b2 b3

/-- the letters with other signs are roots too -/
theorem EdO.sgn {s t : ℂ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (E : EdO c A2 A3 u v hp (s * hq) (t * hj)) : EdO c A2 A3 u v hp hq hj := by
  obtain ⟨a, b, d⟩ := E
  have q (r z M : ℂ) (hr : r ^ 2 = 1) (h : (r * z) ^ 2 * M = 1) : z ^ 2 * M = 1 := by rw [mul_pow, hr, one_mul] at h; exact h
  unfold EdO
  fin_cases c
  · exact ⟨a, q t _ _ ht b, q s _ _ hs d⟩
  · exact ⟨a, q s _ _ hs b, q t _ _ ht d⟩
  · exact ⟨q s _ _ hs a, b, q t _ _ ht d⟩
  · exact ⟨q t _ _ ht a, b, q s _ _ hs d⟩
  · exact ⟨q t _ _ ht a, q s _ _ hs b, d⟩
  · exact ⟨q s _ _ hs a, q t _ _ ht b, d⟩

/-- **the test is right at a point** (form of `K40W.setG_ok`) -/
theorem cuG_ok {R : MR2} {x y z2 z3 α1 α2 α3 : ℂ} (hμ : Mo L35.y μ) (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) : FlOk μ (cuG c R) (T7 c x y A2 A3 w2 w3) := by
  intro d N m h u v hp hq hj O nu nv i hi hb E
  unfold cuG at h
  cases hd : Nat.beq d 15 with
  | true => rw [hd, bsel_t] at h; exact absurd h (by simp)
  | false =>
    rw [hd, bsel_f] at h
    obtain ⟨U, h, HU⟩ := cuM_ok h
    obtain ⟨ep, i1, i2, i3, OU⟩ := HU hμ V
    have s1 : T2c.e2 i ^ 2 = 1 := by unfold T2c.e2; split <;> norm_num
    have s2 : T2c.e3 i ^ 2 = 1 := by unfold T2c.e3; split <;> norm_num
    exact cuF_ok h hμ OU O nu nv (E.sgn s1 s2)

end Snd

end K40FE

#print axioms K40FE.cuG_ok

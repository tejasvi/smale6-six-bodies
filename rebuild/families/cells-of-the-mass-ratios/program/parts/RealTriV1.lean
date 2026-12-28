import C31R.RealPairV1
import FWT3.TriK

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # C31R.RealTriV1: A BOX WITH THREE REAL ZEROS NEEDS NO KILL (boxes `FWT3.BoxK3`, unknowns `P`)

A box with three zeros holds `c + h v + h^2 w` over the roots of `h^3 = P h + Q` (`v_J = 1`, `w_J = 0`), and `(c, v, w, P, Q)` is unique over every mass.  If its centre is symmetric under conjugation
(with a sign on `d` when `d` is imaginary, as in `C31R.RealPairV1`), `(c, v, w, P, Q)` is its own image; so `P` is real and `Q` real (imaginary, when `J` is one of the imaginary `d`).
If besides `27 Q^2 <= 4 P^3` over the whole box, the three roots are real (imaginary), and the three zeros are real.
* `N3` is respected by conjugation (`Cj`), so every row is, without expansion of the rows;
* **`disc3 T b`**: the light test of the discriminant (`decide +kernel`): tangent of `4 P^3` at the centre, equal monomials of `P` and `Q` taken together, so that the test stays sharp near a fold;
* **`kr_real3`**: the kill `KR` at every zero of the box.  Standard axioms only. -/

namespace C31R

open ComplexConjugate MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG FWSG.Z FWSG.K
open FWT3 (cOf vOf wOf cOf_pad vOf_pad wOf_pad N3 qx3 rowP3 cub3 K3 BoxK3 k3P Z3 row3 row3_iff)

noncomputable section

/-! ### 1. conjugation of the numbers with three parts -/

def Cj (s : ℂ) (x : N3) : N3 := ⟨conj x.a, s * conj x.b, conj x.d⟩

variable {s : ℂ}

theorem Cj_ad (s : ℂ) (x y : N3) : Cj s (N3.ad x y) = N3.ad (Cj s x) (Cj s y) := by ext <;> simp only [Cj, N3.ad, map_add] <;> ring
theorem Cj_sb (s : ℂ) (x y : N3) : Cj s (N3.sb x y) = N3.sb (Cj s x) (Cj s y) := by ext <;> simp only [Cj, N3.sb, map_sub] <;> ring
theorem Cj_ml (hs : s = 1 ∨ s = -1) (P Q : ℂ) (x y : N3) : Cj s (N3.ml P Q x y) = N3.ml (conj P) (s * conj Q) (Cj s x) (Cj s y) := by
  rcases hs with rfl | rfl <;> ext <;> simp only [Cj, N3.ml, map_add, map_mul] <;> ring
theorem Cj_sc (s : ℂ) {c : ℂ} (hc : conj c = c) (x : N3) : Cj s (N3.sc c x) = N3.sc c (Cj s x) := by ext <;> simp only [Cj, N3.sc, map_mul, hc] <;> ring
theorem Cj_ct1 (s : ℂ) : Cj s (N3.ct 1) = N3.ct 1 := by ext <;> simp [Cj, N3.ct]
theorem sc_one (x : N3) : N3.sc 1 x = x := by ext <;> simp [N3.sc]
theorem sc_m (m : ℂ) (x : N3) : N3.sc m (N3.sc (-1) x) = N3.sc (-1) (N3.sc m x) := by ext <;> simp only [N3.sc] <;> ring
theorem ml_nl (P Q : ℂ) (x y : N3) : N3.ml P Q (N3.sc (-1) x) y = N3.sc (-1) (N3.ml P Q x y) := by ext <;> simp only [N3.ml, N3.sc] <;> ring
theorem ml_nr (P Q : ℂ) (x y : N3) : N3.ml P Q x (N3.sc (-1) y) = N3.sc (-1) (N3.ml P Q x y) := by ext <;> simp only [N3.ml, N3.sc] <;> ring
theorem sc_nn (x : N3) : N3.sc (-1) (N3.sc (-1) x) = x := by ext <;> simp only [N3.sc] <;> ring
theorem ad_n (x y : N3) : N3.ad (N3.sc (-1) x) (N3.sc (-1) y) = N3.sc (-1) (N3.ad x y) := by ext <;> simp only [N3.ad, N3.sc] <;> ring
theorem sb_n (x y : N3) : N3.sb (N3.sc (-1) x) (N3.sc (-1) y) = N3.sc (-1) (N3.sb x y) := by ext <;> simp only [N3.sb, N3.sc] <;> ring

theorem rowP3_cj (im : Bool) (hs : s = 1 ∨ s = -1) (M : Fin 4 → ℂ) (hM : ∀ i, conj (M i) = M i) (P Q : ℂ) (x : ℕ → N3) : ∀ i < 10,
    rowP3 (conj P) (s * conj Q) M (fun j => N3.sc (sn (nb im j)) (Cj s (x j))) i = N3.sc (sn (nb im i)) (Cj s (rowP3 P Q M x i)) := by
  intro i hi
  cases im
  · have e : ∀ j, sn (nb false j) = 1 := fun j => by simp [nb, sn]
    simp only [e, sc_one]
    interval_cases i <;> simp only [rowP3, cub3, Cj_ad, Cj_sb, Cj_ml hs, Cj_sc s (hM _), Cj_ct1]
  · have n0 : sn (nb true 0) = -1 := by simp [nb, sn]
    have n1 : sn (nb true 1) = -1 := by simp [nb, sn]
    have n2 : sn (nb true 2) = -1 := by simp [nb, sn]
    have n3 : sn (nb true 3) = -1 := by simp [nb, sn]
    have n4 : sn (nb true 4) = 1 := by simp [nb, sn]
    have n5 : sn (nb true 5) = 1 := by simp [nb, sn]
    have n6 : sn (nb true 6) = 1 := by simp [nb, sn]
    have n7 : sn (nb true 7) = 1 := by simp [nb, sn]
    have n8 : sn (nb true 8) = 1 := by simp [nb, sn]
    have n9 : sn (nb true 9) = 1 := by simp [nb, sn]
    interval_cases i <;> simp only [rowP3, cub3, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, sc_one, sc_nn, sc_m, ml_nl, ml_nr, ad_n, sb_n, Cj_ad, Cj_sb, Cj_ml hs, Cj_sc s (hM _), Cj_ct1]

/-! ### 2. the signs of the thirty unknowns -/

def nb3 (im : Bool) (J a : ℕ) : Bool :=
  if a < 10 then nb im a else if a < 19 then xor (nb im J) (nb im (if a < 10 + J then a - 10 else a - 9))
  else if a < 28 then nb im (if a < 19 + J then a - 19 else a - 18) else if a = 29 then nb im J else false

theorem cOf_cj3 (im : Bool) (J : ℕ) (y : ℕ → ℂ) (j : ℕ) : cOf (cj (nb3 im J) y) j = sn (nb im j) * conj (cOf y j) := by
  unfold cOf
  by_cases hj : j < 10
  · simp only [hj, ite_true]; unfold cj nb3; simp only [hj, ite_true]
  · simp only [hj, ite_false, map_zero, mul_zero]

theorem vOf_cj3 (im : Bool) {J : ℕ} (hJ : J < 10) (y : ℕ → ℂ) (j : ℕ) : vOf J (cj (nb3 im J) y) j = sn (nb im J) * sn (nb im j) * conj (vOf J y j) := by
  unfold vOf
  by_cases hj : j < 10
  · simp only [hj, ite_true]
    rcases lt_trichotomy j J with h | h | h
    · simp only [h, ite_true]
      unfold cj nb3
      have h1 : ¬ 10 + j < 10 := by omega
      have h2 : 10 + j < 19 := by omega
      have h3 : 10 + j < 10 + J := by omega
      have h4 : 10 + j - 10 = j := by omega
      simp only [h1, h2, h3, h4, ite_true, ite_false, sn_xor]
    · subst h
      simp only [lt_irrefl, ite_false, ite_true, map_one, mul_one]
      exact (sn_sq _).symm
    · have h0 : ¬ j < J := by omega
      have h0' : ¬ j = J := by omega
      simp only [h0, h0', ite_false]
      unfold cj nb3
      have h1 : ¬ 9 + j < 10 := by omega
      have h2 : 9 + j < 19 := by omega
      have h3 : ¬ 9 + j < 10 + J := by omega
      have h4 : 9 + j - 9 = j := by omega
      simp only [h1, h2, h3, h4, ite_true, ite_false, sn_xor]
  · simp only [hj, ite_false, map_zero, mul_zero]

theorem wOf_cj3 (im : Bool) {J : ℕ} (hJ : J < 10) (y : ℕ → ℂ) (j : ℕ) : wOf J (cj (nb3 im J) y) j = sn (nb im j) * conj (wOf J y j) := by
  unfold wOf
  by_cases hj : j < 10
  · simp only [hj, ite_true]
    rcases lt_trichotomy j J with h | h | h
    · simp only [h, ite_true]
      unfold cj nb3
      have h1 : ¬ 19 + j < 10 := by omega
      have h2 : ¬ 19 + j < 19 := by omega
      have h2' : 19 + j < 28 := by omega
      have h3 : 19 + j < 19 + J := by omega
      have h4 : 19 + j - 19 = j := by omega
      simp only [h1, h2, h2', h3, h4, ite_true, ite_false]
    · subst h
      simp only [lt_irrefl, ite_false, ite_true, map_zero, mul_zero]
    · have h0 : ¬ j < J := by omega
      have h0' : ¬ j = J := by omega
      simp only [h0, h0', ite_false]
      unfold cj nb3
      have h1 : ¬ 18 + j < 10 := by omega
      have h2 : ¬ 18 + j < 19 := by omega
      have h2' : 18 + j < 28 := by omega
      have h3 : ¬ 18 + j < 19 + J := by omega
      have h4 : 18 + j - 18 = j := by omega
      simp only [h1, h2, h2', h3, h4, ite_true, ite_false]
  · simp only [hj, ite_false, map_zero, mul_zero]

theorem cj_28 (im : Bool) (J : ℕ) (y : ℕ → ℂ) : cj (nb3 im J) y 28 = conj (y 28) := by unfold cj nb3; simp [sn]
theorem cj_29 (im : Bool) (J : ℕ) (y : ℕ → ℂ) : cj (nb3 im J) y 29 = sn (nb im J) * conj (y 29) := by unfold cj nb3; simp

variable {C : CD} {T : PTube1} {c h : ℤ × ℤ × ℤ}

theorem zr3_iff {K : KD} {k2 : K2 K} {k : K3 K k2} {J : ℕ} (hc : BoxK3 k J C T) {ρ : Fin 3 → ℝ} (hM : MOK ρ) {y : ℕ → ℂ} :
    T.zero (C.psi ρ, y) ↔ k.Z30 (fun i => mU ρ (K.σ i)) (cOf y) (vOf J y) (wOf J y) (y 28) (y 29) := by
  rw [hc.zero_iff, row3_iff]
  have e : C.M (C.psi ρ) = fun i => Mm C.E (C.psi ρ) 0 * mU ρ (K.σ i) := by
    funext i; unfold CD.M; rw [Mm_psi C hc.cd hM, hc.hσ]
  rw [e]
  exact k.hom3 (Mm0_ne C ρ) _ _ _ _ _ _

theorem pad3 {K : KD} {k2 : K2 K} {k : K3 K k2} {J : ℕ} (hc : BoxK3 k J C T) {c : (ℕ → ℂ) × (ℕ → ℂ)} (h : c ∈ T.Tc) : ∀ j, 30 ≤ j → c.2 j = 0 := by
  obtain ⟨qy, -, e⟩ := h
  intro j hj
  have := T.cpt_snd_ge qy j (by rw [hc.hN]; exact hj)
  rw [e] at this
  exact this

theorem zero_cj3 {J : ℕ} (hJ : J < 10) (hc : BoxK3 k3P J C T) (im : Bool) {ρ : Fin 3 → ℝ} (hM : MOK ρ) {y : ℕ → ℂ} (hz : T.zero (C.psi ρ, y)) : T.zero (C.psi ρ, cj (nb3 im J) y) := by
  have hzr := (zr3_iff hc hM).mp hz
  have hs : sn (nb im J) = 1 ∨ sn (nb im J) = -1 := by cases nb im J <;> simp [sn]
  refine (zr3_iff hc hM).mpr fun i hi => ?_
  have e1 : (fun j => N3.sc (sn (nb im j)) (Cj (sn (nb im J)) (qx3 (cOf y) (vOf J y) (wOf J y) j))) = qx3 (cOf (cj (nb3 im J) y)) (vOf J (cj (nb3 im J) y)) (wOf J (cj (nb3 im J) y)) := by
    funext j
    ext
    · exact (cOf_cj3 im J y j).symm
    · show sn (nb im j) * (sn (nb im J) * conj (vOf J y j)) = vOf J (cj (nb3 im J) y) j
      rw [vOf_cj3 im hJ y j]; ring
    · exact (wOf_cj3 im hJ y j).symm
  have k := rowP3_cj im hs (fun i => mU ρ (kP.σ i)) (fun i => conj_mU ρ _) (y 28) (y 29) (qx3 (cOf y) (vOf J y) (wOf J y)) i hi
  rw [e1, ← cj_28 im J y, ← cj_29 im J y] at k
  have z : (rowP3 (y 28) (y 29) (fun i => mU ρ (kP.σ i)) (qx3 (cOf y) (vOf J y) (wOf J y)) i).a = 0 ∧ (rowP3 (y 28) (y 29) (fun i => mU ρ (kP.σ i)) (qx3 (cOf y) (vOf J y) (wOf J y)) i).b = 0 ∧
      (rowP3 (y 28) (y 29) (fun i => mU ρ (kP.σ i)) (qx3 (cOf y) (vOf J y) (wOf J y)) i).d = 0 := hzr i hi
  show (rowP3 (cj (nb3 im J) y 28) (cj (nb3 im J) y 29) (fun i => mU ρ (kP.σ i)) (qx3 (cOf (cj (nb3 im J) y)) (vOf J (cj (nb3 im J) y)) (wOf J (cj (nb3 im J) y))) i).a = 0 ∧
    (rowP3 (cj (nb3 im J) y 28) (cj (nb3 im J) y 29) (fun i => mU ρ (kP.σ i)) (qx3 (cOf (cj (nb3 im J) y)) (vOf J (cj (nb3 im J) y)) (wOf J (cj (nb3 im J) y))) i).b = 0 ∧
    (rowP3 (cj (nb3 im J) y 28) (cj (nb3 im J) y 29) (fun i => mU ρ (kP.σ i)) (qx3 (cOf (cj (nb3 im J) y)) (vOf J (cj (nb3 im J) y)) (wOf J (cj (nb3 im J) y))) i).d = 0
  rw [k]
  simp only [N3.sc, Cj, z.1, z.2.1, z.2.2, map_zero, mul_zero, and_self]

/-! ### 3. the roots of a real cubic -/

/-- a real cubic with `27 Q^2 <= 4 P^3` has only real roots -/
theorem im_zero {g : ℂ} {p q : ℝ} (e : g ^ 3 = (p : ℂ) * g + (q : ℂ)) (hd : 27 * q ^ 2 ≤ 4 * p ^ 3) : g.im = 0 := by
  by_contra hb
  set a := g.re with ha
  set b := g.im with hbd
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  have r3 : (g ^ 3).re = a ^ 3 - 3 * a * b ^ 2 := by simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; rw [← ha, ← hbd]; ring
  have i3 : (g ^ 3).im = 3 * a ^ 2 * b - b ^ 3 := by simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; rw [← ha, ← hbd]; ring
  rw [r3] at r
  rw [i3] at i
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at r i
  rw [← ha] at r
  rw [← hbd] at i
  have p0 : p = 3 * a ^ 2 - b ^ 2 := by
    have : b * (3 * a ^ 2 - b ^ 2 - p) = 0 := by linear_combination i
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hb
    · linarith
  have q0 : q = -(2 * a * (a ^ 2 + b ^ 2)) := by rw [p0] at r; linear_combination -r
  rw [p0, q0] at hd
  have k : 4 * (3 * a ^ 2 - b ^ 2) ^ 3 - 27 * (-(2 * a * (a ^ 2 + b ^ 2))) ^ 2 = -(4 * b ^ 2 * (9 * a ^ 2 + b ^ 2) ^ 2) := by ring
  have b2 : 0 < b ^ 2 := by positivity
  have : 0 < 4 * b ^ 2 * (9 * a ^ 2 + b ^ 2) ^ 2 := by positivity
  linarith

/-- the root with its sign: `b = false` real `P`, `Q`; `b = true` real `P`, imaginary `Q` -/
theorem root_cj3 {g P Q : ℂ} (e : g ^ 3 = P * g + Q) (b : Bool) (hP : conj P = P) (hQ : sn b * conj Q = Q)
    (hd : (b = false → 27 * Q.re ^ 2 ≤ 4 * P.re ^ 3) ∧ (b = true → 27 * Q.im ^ 2 ≤ 4 * (-P.re) ^ 3)) : conj g = sn b * g := by
  have Pi : P = ((P.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.mp hP).symm
  cases b
  · rw [sn_f, one_mul] at hQ ⊢
    have Qi : Q = ((Q.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.mp hQ).symm
    have := im_zero (g := g) (p := P.re) (q := Q.re) (by rw [← Pi, ← Qi]; exact e) (hd.1 rfl)
    exact Complex.conj_eq_iff_im.mpr this
  · rw [sn_t] at hQ ⊢
    have Qr : Q.re = 0 := by
      have := congrArg Complex.re hQ
      simp only [neg_one_mul, Complex.neg_re, Complex.conj_re] at this; linarith
    have Qi : Q = Complex.I * ((Q.im : ℝ) : ℂ) := by apply Complex.ext <;> simp [Qr]
    have h1 := im_zero (g := Complex.I * g) (p := -P.re) (q := Q.im) (by
      have h3 : (Complex.I * g) ^ 3 = -Complex.I * g ^ 3 := by
        have : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        rw [mul_pow, this]
      rw [h3, e]
      conv_lhs => rw [Pi, Qi]
      push_cast
      linear_combination -((Q.im : ℝ) : ℂ) * Complex.I_mul_I) (hd.2 rfl)
    have h2 : g.re = 0 := by simpa [Complex.mul_im] using h1
    apply Complex.ext
    · simp [h2]
    · simp

/-! ### 4. the light test of the discriminant -/

abbrev Dg := (ℕ × ℕ × ℕ) × ℤ

/-- constant term and the rest -/
def spl : List Dg → ℤ × List Dg
  | [] => (0, [])
  | e :: t => if e.1 = (0, 0, 0) then (e.2, t) else (0, e :: t)

theorem spl_ok (l : List Dg) (q : ℕ → ℝ) : pvL l q = ((spl l).1 : ℝ) + pvL (spl l).2 q := by
  cases l with
  | nil => simp [spl, pvL_nil]
  | cons e t =>
    by_cases h : e.1 = (0, 0, 0)
    · simp only [spl, h, ite_true]; rw [pvL_cons, h]; unfold MixTMS.mono; simp
    · simp only [spl, h, ite_false]; simp

/-- take the first term with the monomial `m` out of a list -/
def pick (m : ℕ × ℕ × ℕ) : List Dg → Option (ℤ × List Dg)
  | [] => none
  | e :: t => if e.1 = m then some (e.2, t) else match pick m t with
    | some r => some (r.1, e :: r.2)
    | none => none

theorem pick_ok (m : ℕ × ℕ × ℕ) (q : ℕ → ℝ) : ∀ (l : List Dg) (r : ℤ × List Dg), pick m l = some r → pvL l q = (r.1 : ℝ) * MixTMS.mono q m + pvL r.2 q
  | [], r, h => by simp [pick] at h
  | e :: t, r, h => by
    unfold pick at h
    split_ifs at h with h1
    · simp only [Option.some.injEq] at h
      subst h
      rw [pvL_cons, h1]
    · cases hp : pick m t with
      | none => rw [hp] at h; simp at h
      | some r' =>
        rw [hp] at h
        simp only [Option.some.injEq] at h
        subst h
        show pvL (e :: t) q = _ + pvL (e :: r'.2) q
        rw [pvL_cons, pvL_cons, pick_ok m q t r' hp]; ring

/-- `|a p + b q|` over the box, equal monomials taken together -/
def nB (a b : ℤ) : List Dg → List Dg → ℕ
  | [], l => b.natAbs * l1L l
  | e :: t, l => match pick e.1 l with
    | some r => (a * e.2 + b * r.1).natAbs + nB a b t r.2
    | none => (a * e.2).natAbs + nB a b t l

theorem mono_le (m : ℕ × ℕ × ℕ) (q : ℕ → ℝ) : |MixTMS.mono (MixTMS.clamp q) m| ≤ 1 := by
  have := abs_pvL_le [((m, 1) : Dg)] (MixTMS.clamp q) (MixTMS.clamp_inBox q)
  rw [pvL_cons] at this
  simpa [pvL_nil, l1L] using this

theorem nB_ok (a b : ℤ) (q : ℕ → ℝ) : ∀ (p l : List Dg), |(a : ℝ) * pvL p (MixTMS.clamp q) + (b : ℝ) * pvL l (MixTMS.clamp q)| ≤ (nB a b p l : ℝ)
  | [], l => by
    have h := abs_pvL_le l (MixTMS.clamp q) (MixTMS.clamp_inBox q)
    show _ ≤ ((b.natAbs * l1L l : ℕ) : ℝ)
    rw [pvL_nil, mul_zero, zero_add, abs_mul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  | e :: t, l => by
    have m1 := mono_le e.1 q
    have ab : ∀ z : ℤ, |(z : ℝ) * MixTMS.mono (MixTMS.clamp q) e.1| ≤ (z.natAbs : ℝ) := fun z => by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      calc _ ≤ |(z : ℝ)| * 1 := mul_le_mul_of_nonneg_left m1 (abs_nonneg _)
        _ = _ := mul_one _
    unfold nB
    split
    · next r hr =>
      have k := nB_ok a b q t r.2
      rw [pvL_cons, pick_ok e.1 (MixTMS.clamp q) l r hr]
      have e1 : (a : ℝ) * ((e.2 : ℝ) * MixTMS.mono (MixTMS.clamp q) e.1 + pvL t (MixTMS.clamp q)) + (b : ℝ) * ((r.1 : ℝ) * MixTMS.mono (MixTMS.clamp q) e.1 + pvL r.2 (MixTMS.clamp q)) =
          ((a * e.2 + b * r.1 : ℤ) : ℝ) * MixTMS.mono (MixTMS.clamp q) e.1 + ((a : ℝ) * pvL t (MixTMS.clamp q) + (b : ℝ) * pvL r.2 (MixTMS.clamp q)) := by push_cast; ring
      rw [e1]
      push_cast
      exact (abs_add_le _ _).trans (add_le_add (by have := ab (a * e.2 + b * r.1); push_cast at this; exact this) k)
    · have k := nB_ok a b q t l
      rw [pvL_cons]
      have e1 : (a : ℝ) * ((e.2 : ℝ) * MixTMS.mono (MixTMS.clamp q) e.1 + pvL t (MixTMS.clamp q)) + (b : ℝ) * pvL l (MixTMS.clamp q) =
          ((a * e.2 : ℤ) : ℝ) * MixTMS.mono (MixTMS.clamp q) e.1 + ((a : ℝ) * pvL t (MixTMS.clamp q) + (b : ℝ) * pvL l (MixTMS.clamp q)) := by push_cast; ring
      rw [e1]
      push_cast
      exact (abs_add_le _ _).trans (add_le_add (by have := ab (a * e.2); push_cast at this; exact this) k)

/-- `27 Q^2 <= 4 P^3` from the digits of `P` (with the sign `g`), of `Q`, their radii, scale `2^S` -/
def dT (g : ℤ) (lp lq : List Dg) (rp rq S : ℕ) : Bool :=
  let p := spl lp
  let q := spl lq
  let p0 := g * p.1
  decide (0 ≤ p0) && (decide ((l1L p.2 : ℤ) + rp ≤ 3 * p0) &&
    decide ((nB (12 * p0 ^ 2 * g) (-(54 * 2 ^ S * q.1)) p.2 q.2 : ℤ) + 12 * p0 ^ 2 * rp + 54 * 2 ^ S * (q.1.natAbs : ℤ) * rq + 27 * 2 ^ S * ((l1L q.2 : ℤ) + rq) ^ 2 ≤ 4 * p0 ^ 3 - 27 * 2 ^ S * q.1 ^ 2))

theorem dT_ok {g : ℤ} (hg : g = 1 ∨ g = -1) {lp lq : List Dg} {rp rq S : ℕ} (h : dT g lp lq rp rq S = true) (q : ℕ → ℝ) {A B : ℝ} (hA : |A * 2 ^ S - (g : ℝ) * pvL lp (MixTMS.clamp q)| ≤ (rp : ℝ))
    (hB : |B * 2 ^ S - pvL lq (MixTMS.clamp q)| ≤ (rq : ℝ)) : 27 * B ^ 2 ≤ 4 * A ^ 3 := by
  simp only [dT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [spl_ok lp] at hA
  rw [spl_ok lq] at hB
  set p0 : ℤ := g * (spl lp).1 with hp0
  set q0 : ℤ := (spl lq).1
  set lp' := (spl lp).2
  set lq' := (spl lq).2
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  have h1' : (0 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast h1
  have h2' : (l1L lp' : ℝ) + (rp : ℝ) ≤ 3 * (p0 : ℝ) := by exact_mod_cast h2
  have h3' : (nB (12 * p0 ^ 2 * g) (-(54 * 2 ^ S * q0)) lp' lq' : ℝ) + 12 * (p0 : ℝ) ^ 2 * (rp : ℝ) + 54 * 2 ^ S * |(q0 : ℝ)| * (rq : ℝ) + 27 * 2 ^ S * ((l1L lq' : ℝ) + (rq : ℝ)) ^ 2 ≤ 4 * (p0 : ℝ) ^ 3 - 27 * 2 ^ S * (q0 : ℝ) ^ 2 := by
    have := (Int.cast_le (R := ℝ)).mpr h3
    push_cast at this
    exact this
  have np := nB_ok (12 * p0 ^ 2 * g) (-(54 * 2 ^ S * q0)) q lp' lq'
  have ap := abs_pvL_le lp' (MixTMS.clamp q) (MixTMS.clamp_inBox q)
  have aq := abs_pvL_le lq' (MixTMS.clamp q) (MixTMS.clamp_inBox q)
  set x := pvL lp' (MixTMS.clamp q)
  set y := pvL lq' (MixTMS.clamp q)
  have gg : |(g : ℝ)| = 1 := by rcases hg with h | h <;> rw [h] <;> norm_num
  -- `A 2^S = p0 + a`, `B 2^S = q0 + b`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = A * 2 ^ S - p0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = B * 2 ^ S - q0 := ⟨_, rfl⟩
  have da : |a - (g : ℝ) * x| ≤ rp := by
    have : a - (g : ℝ) * x = A * 2 ^ S - (g : ℝ) * (((spl lp).1 : ℝ) + x) := by rw [ha, hp0]; push_cast; ring
    rw [this]; exact hA
  have db : |b - y| ≤ rq := by
    have : b - y = B * 2 ^ S - ((q0 : ℝ) + y) := by rw [hb]; ring
    rw [this]; exact hB
  have na : |a| ≤ (l1L lp' : ℝ) + rp := by
    have : a = (g : ℝ) * x + (a - (g : ℝ) * x) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ da)
    rw [abs_mul, gg, one_mul]; exact ap
  have nb' : |b| ≤ (l1L lq' : ℝ) + rq := by
    have : b = y + (b - y) := by ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add aq db)
  -- the part of first order
  have li : |12 * (p0 : ℝ) ^ 2 * a - 54 * 2 ^ S * (q0 : ℝ) * b| ≤ (nB (12 * p0 ^ 2 * g) (-(54 * 2 ^ S * q0)) lp' lq' : ℝ) + 12 * (p0 : ℝ) ^ 2 * (rp : ℝ) + 54 * 2 ^ S * |(q0 : ℝ)| * (rq : ℝ) := by
    have e1 : 12 * (p0 : ℝ) ^ 2 * a - 54 * 2 ^ S * (q0 : ℝ) * b = (((12 * p0 ^ 2 * g : ℤ) : ℝ) * x + ((-(54 * 2 ^ S * q0) : ℤ) : ℝ) * y) + 12 * (p0 : ℝ) ^ 2 * (a - (g : ℝ) * x) + -(54 * 2 ^ S * (q0 : ℝ) * (b - y)) := by push_cast; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add np ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 12 * (p0 : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left da (by positivity)
    · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 54 * 2 ^ S)]
      exact mul_le_mul_of_nonneg_left db (by positivity)
  have b2 : b ^ 2 ≤ ((l1L lq' : ℝ) + rq) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) nb' 2
  have key : 27 * 2 ^ S * ((q0 : ℝ) + b) ^ 2 ≤ 4 * ((p0 : ℝ) + a) ^ 3 := by
    have l1 := (abs_le.mp li).1
    have c1 : 0 ≤ 4 * a ^ 2 * (3 * (p0 : ℝ) + a) := by
      have : 0 ≤ 3 * (p0 : ℝ) + a := by linarith [(abs_le.mp na).1]
      positivity
    have c2 : 27 * (2 : ℝ) ^ S * b ^ 2 ≤ 27 * 2 ^ S * ((l1L lq' : ℝ) + rq) ^ 2 := mul_le_mul_of_nonneg_left b2 (by positivity)
    have c3 : 4 * ((p0 : ℝ) + a) ^ 3 = 4 * (p0 : ℝ) ^ 3 + 12 * (p0 : ℝ) ^ 2 * a + 4 * a ^ 2 * (3 * (p0 : ℝ) + a) := by ring
    have c4 : 27 * (2 : ℝ) ^ S * ((q0 : ℝ) + b) ^ 2 = 27 * 2 ^ S * (q0 : ℝ) ^ 2 + 54 * 2 ^ S * (q0 : ℝ) * b + 27 * 2 ^ S * b ^ 2 := by ring
    rw [c3, c4]; linarith
  have eA : (p0 : ℝ) + a = A * 2 ^ S := by rw [ha]; ring
  have eB : (q0 : ℝ) + b = B * 2 ^ S := by rw [hb]; ring
  rw [eA, eB] at key
  have k2 : 27 * B ^ 2 * ((2 : ℝ) ^ S) ^ 3 ≤ 4 * A ^ 3 * ((2 : ℝ) ^ S) ^ 3 := by
    calc 27 * B ^ 2 * ((2 : ℝ) ^ S) ^ 3 = 27 * 2 ^ S * (B * 2 ^ S) ^ 2 := by ring
      _ ≤ 4 * (A * 2 ^ S) ^ 3 := key
      _ = _ := by ring
  exact le_of_mul_le_mul_right k2 (by positivity)

/-- **the light test**: `b = false`: `P`, `Q` real; `b = true`: `P` real, `Q` imaginary -/
def disc3 (T : PTube1) (b : Bool) : Bool :=
  if b = true then dT (-1) (T.digJ 28) (T.digJ (T.N + 29)) (T.radN.getD 28 0) (T.radN.getD (T.N + 29) 0) T.K.S
  else dT 1 (T.digJ 28) (T.digJ 29) (T.radN.getD 28 0) (T.radN.getD 29 0) T.K.S

/-- the unknowns of a point of the tube against the digits, at one parameter -/
theorem dig_ok (hoc : OKC T c h) {p x : ℕ → ℂ} (hTc : (p, x) ∈ T.Tc) : ∃ q : ℕ → ℝ, ∀ j < T.N,
    |(x j).re * 2 ^ T.K.S - pvL (T.digJ j) (MixTMS.clamp q)| ≤ (T.radN.getD j 0 : ℝ) ∧ |(x j).im * 2 ^ T.K.S - pvL (T.digJ (T.N + j)) (MixTMS.clamp q)| ≤ (T.radN.getD (T.N + j) 0 : ℝ) := by
  have h3 : T.pcs.length = 3 := (shape_facts hoc.ok.shape).1
  obtain ⟨⟨q, y⟩, ⟨hq, hg, hbox⟩, e⟩ := hTc
  have e2 : (T.cpt (q, y)).2 = x := congrArg Prod.snd e
  refine ⟨q, fun j hj => ?_⟩
  have hx : x j = y j := by
    have b := T.cpt_snd_lt (q, y) j hj
    rw [T.xv1_eq h3 hoc.ok.hpar q _ j hj, bF0 (hoc.hB j hj), zero_add] at b
    rw [← e2]; exact b
  have z1 := T.zrN_cen hoc.hcen1 hoc.hsgd q j (by omega)
  have z2 := T.zrN_cen hoc.hcen1 hoc.hsgd q (T.N + j) (by omega)
  rw [(zrn (n := T.N) (x := T.cen q) hj).1] at z1
  rw [(zrn (n := T.N) (x := T.cen q) hj).2] at z2
  obtain ⟨b1, b2⟩ := hbox j hj
  have hS : (0 : ℝ) < 2 ^ T.K.S := by positivity
  unfold radR at b1 b2
  rw [z1] at b1
  rw [z2] at b2
  have mv : ∀ {r v ρ' : ℝ}, |r - v / 2 ^ T.K.S| ≤ ρ' / 2 ^ T.K.S → |r * 2 ^ T.K.S - v| ≤ ρ' := fun {r v ρ'} hh => by
    have k : r * 2 ^ T.K.S - v = (r - v / 2 ^ T.K.S) * 2 ^ T.K.S := by rw [sub_mul, div_mul_cancel₀ _ hS.ne']
    rw [k, abs_mul, abs_of_pos hS]
    calc _ ≤ ρ' / 2 ^ T.K.S * 2 ^ T.K.S := by gcongr
      _ = _ := div_mul_cancel₀ _ hS.ne'
  rw [hx]
  exact ⟨mv b1, mv b2⟩

theorem disc3_ok (hoc : OKC T c h) (hN : T.N = 30) {b : Bool} (hd : disc3 T b = true) {p x : ℕ → ℂ} (hTc : (p, x) ∈ T.Tc) :
    (b = false → 27 * (x 29).re ^ 2 ≤ 4 * (x 28).re ^ 3) ∧ (b = true → 27 * (x 29).im ^ 2 ≤ 4 * (-(x 28).re) ^ 3) := by
  obtain ⟨q, hq⟩ := dig_ok hoc hTc
  have h28 := hq 28 (by omega)
  have h29 := hq 29 (by omega)
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · subst hb
    simp only [disc3, Bool.false_eq_true, ite_false] at hd
    exact dT_ok (Or.inl rfl) hd q (by rw [Int.cast_one, one_mul]; exact h28.1) h29.1
  · subst hb
    simp only [disc3, ite_true] at hd
    refine dT_ok (Or.inr rfl) hd q ?_ h29.2
    have : -(x 28).re * 2 ^ T.K.S - ((-1 : ℤ) : ℝ) * pvL (T.digJ 28) (MixTMS.clamp q) = -((x 28).re * 2 ^ T.K.S - pvL (T.digJ 28) (MixTMS.clamp q)) := by push_cast; ring
    rw [this, abs_neg]; exact h28.1

/-! ### 5. the kill -/

/-- **a box with three real zeros** -/
theorem kl_real3 {J : ℕ} (hJ : J < 10) (hoc : OKC T c h) (hc : BoxK3 k3P J C T) (im : Bool) (hs : symF T (nb3 im J) = true) (hd : disc3 T (nb im J) = true) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z3 J (ZK C T) → kP.Rel x u → Z10 ρ u → RealQ (ρ, u) := by
  intro ρ u x hT hu _
  have hu : u = uX x := hu
  obtain ⟨y, g, ⟨hM, hTc, hz⟩, hg, hx⟩ := hT
  have hx : x = fun j => cOf y j + g * vOf J y j + g ^ 2 * wOf J y j := hx
  have hTc : (C.psi ρ, y) ∈ T.Tc := hTc
  have hz' := zero_cj3 hJ hc im hM.1 hz
  have hfix := hc.hu _ hTc _ (tc_cj hoc hs hTc) rfl hz hz'
  have hy : y = cj (nb3 im J) y := congrArg Prod.snd hfix
  have hP : conj (y 28) = y 28 := by
    have := congrFun hy 28
    rw [cj_28] at this
    exact this.symm
  have hQ : sn (nb im J) * conj (y 29) = y 29 := by
    have := congrFun hy 29
    rw [cj_29] at this
    exact this.symm
  have hr := root_cj3 hg (nb im J) hP hQ (disc3_ok hoc hc.hN hd hTc)
  refine ⟨1, one_pow 3, fun j hj => ⟨(x j).re, ?_⟩⟩
  rw [one_mul, hu]
  change x j = _
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  have m1 : conj (cOf y j) = cOf y j := by
    have := cOf_cj3 im J y j
    rw [← hy, nb_hi im hj, sn_f, one_mul] at this
    exact this.symm
  have v1 : conj (vOf J y j) = sn (nb im J) * vOf J y j := by
    have := vOf_cj3 im hJ y j
    rw [← hy, nb_hi im hj, sn_f, mul_one] at this
    calc conj (vOf J y j) = sn (nb im J) * sn (nb im J) * conj (vOf J y j) := by rw [sn_sq, one_mul]
      _ = sn (nb im J) * (sn (nb im J) * conj (vOf J y j)) := by ring
      _ = _ := by rw [← this]
  have w1 : conj (wOf J y j) = wOf J y j := by
    have := wOf_cj3 im hJ y j
    rw [← hy, nb_hi im hj, sn_f, one_mul] at this
    exact this.symm
  rw [hx]
  change conj (cOf y j + g * vOf J y j + g ^ 2 * wOf J y j) = cOf y j + g * vOf J y j + g ^ 2 * wOf J y j
  rw [map_add, map_add, map_mul, map_mul, map_pow, m1, v1, w1, hr]
  linear_combination (g * vOf J y j + g ^ 2 * wOf J y j) * sn_sq (nb im J)

/-- the kill parameter of a box with three real zeros -/
theorem kr_real3 {J : ℕ} (hJ : J < 10) (hoc : OKC T c h) (hc : BoxK3 k3P J C T) (im : Bool) (hs : symF T (nb3 im J) = true) (hd : disc3 T (nb im J) = true) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z3 J (ZK C T) → kP.Rel x u → Z10 ρ u → KR (ρ, u) := fun ρ u x a b c => Or.inr (kl_real3 hJ hoc hc im hs hd ρ u x a b c)

end

end C31R

#print axioms C31R.kr_real3

import FWT3.TriS
import FWSG.PairT

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # GBT3.TriBallV1 (gbipbnd7h3Sb, 2026-12-24; input 33b, region A1): THE USUAL KILL `TriHoldQ` AT THE THREE ZEROS OF A BOX, BY BALLS OVER THE WHOLE BOX

The kill program of `FWT3.pk3` bounds `h T1` and `h^2 T2` one by one with a factor 2 and the roots by `|2 P| < ρ^2`, `|2 Q| < ρ^3`; boxes across a surface T with
`|h|` near .26 miss it by that alone.  Here everything is made once more in whole numbers (balls `FWSG.K.Bl` of famsWrapB1's `FWSG.PairT`):
* `root_sharp`: `|P| ρ + |Q| ≤ ρ^3` gives `|h| ≤ ρ` for every root of `h^3 = P h + Q`;  `rtB`: its check;
* `B3`, `bad`, `bsc`, `bml`: numbers with three parts (`FWT3.N3`) in balls;  `RT3`: `S` and the three parts of `T` in balls from the thirty unknowns and the masses (kinds `Z`: `rtZ`, `P`: `rtP`);
* `hlB`: the forms `c S + Re (κ T) > 0` with `|h T1 + h^2 T2| ≤ w |T1| + w^2 |T2|`;
* **`hold_three`**: `TriHoldQ` at all three zeros (`FWT3.Z3`);  `ka_of_hold`: `FWSG.X.KA`.
Standard axioms only. -/

namespace GBT3

open Set Filter Topology MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG FWSG.Z FWSG.K C143CORNR.NK.ZeroPart FWT3
open GBC127A1.TP hiding mU RN
open NKTube.DC hiding rowZ
open FFarGap1.T1Disc (Dat gN)
open N3

/-! ### 1. a sharp bound of the roots -/

theorem root_sharp {P Q r : ℂ} (hr : r ^ 3 = P * r + Q) {ρ : ℝ} (hρ : 0 < ρ) (h : ‖P‖ * ρ + ‖Q‖ ≤ ρ ^ 3) : ‖r‖ ≤ ρ := by
  by_contra hc
  push Not at hc
  have e : ‖r‖ ^ 3 ≤ ‖P‖ * ‖r‖ + ‖Q‖ := by rw [← norm_pow, hr]; exact (norm_add_le _ _).trans (by rw [norm_mul])
  have r0 : 0 < ‖r‖ := hρ.trans hc
  have e1 : ρ * ‖r‖ ^ 3 ≤ ‖r‖ * ρ ^ 3 := by
    have a1 := mul_le_mul_of_nonneg_left e hρ.le
    have a2 := mul_le_mul_of_nonneg_left h r0.le
    have a3 := mul_le_mul_of_nonneg_right hc.le (norm_nonneg Q)
    nlinarith
  have e2 : ‖r‖ ^ 2 ≤ ρ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hρ r0)
    calc ρ * ‖r‖ * ‖r‖ ^ 2 = ρ * ‖r‖ ^ 3 := by ring
      _ ≤ ‖r‖ * ρ ^ 3 := e1
      _ = ρ * ‖r‖ * ρ ^ 2 := by ring
  exact absurd e2 (not_le.mpr (pow_lt_pow_left₀ hc hρ.le (by norm_num)))

/-- `m` bounds the numbers of a ball (`sqrt 2 ≤ 3/2`) -/
def nmB (x : Bl) (m : ℕ) : Bool := decide (3 * x.r ≤ 2 * m) && decide (4 * (x.a ^ 2 + x.b ^ 2) ≤ (2 * (m : ℤ) - 3 * (x.r : ℤ)) ^ 2)

theorem two64 (z : ℂ) : ‖z * 2 ^ 64‖ = ‖z‖ * 2 ^ 64 := by rw [norm_mul]; congr 1; rw [norm_pow]; norm_num

theorem re64 (z : ℂ) : (z * 2 ^ 64).re = z.re * 2 ^ 64 ∧ (z * 2 ^ 64).im = z.im * 2 ^ 64 := by
  have : (2 : ℂ) ^ 64 = ((2 ^ 64 : ℝ) : ℂ) := by push_cast; rfl
  rw [this]; exact ⟨Complex.re_mul_ofReal _ _, Complex.im_mul_ofReal _ _⟩

theorem nmB_sound {x : Bl} {m : ℕ} (t : nmB x m = true) {z : ℂ} (h : x.M z) : ‖z‖ * 2 ^ 64 ≤ (m : ℝ) := by
  unfold nmB at t
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at t
  obtain ⟨t1, t2⟩ := t
  obtain ⟨h1, h2⟩ := h
  have t1' : (3 : ℝ) * x.r ≤ 2 * m := by exact_mod_cast t1
  have t2' : (4 : ℝ) * ((x.a : ℝ) ^ 2 + (x.b : ℝ) ^ 2) ≤ (2 * (m : ℝ) - 3 * (x.r : ℝ)) ^ 2 := by exact_mod_cast t2
  have r0 : (0 : ℝ) ≤ x.r := Nat.cast_nonneg _
  have n1 : ‖(⟨(x.a : ℝ), (x.b : ℝ)⟩ : ℂ)‖ ≤ (2 * (m : ℝ) - 3 * x.r) / 2 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [Complex.sq_norm, Complex.normSq_apply]
    show (x.a : ℝ) * x.a + (x.b : ℝ) * x.b ≤ _
    nlinarith [t2']
  have n2 : ‖z * 2 ^ 64 - (⟨(x.a : ℝ), (x.b : ℝ)⟩ : ℂ)‖ ≤ 3 * (x.r : ℝ) / 2 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [Complex.sq_norm, Complex.normSq_apply]
    have e1 : (z * 2 ^ 64 - (⟨(x.a : ℝ), (x.b : ℝ)⟩ : ℂ)).re = z.re * 2 ^ 64 - x.a := by rw [Complex.sub_re, (re64 z).1]
    have e2 : (z * 2 ^ 64 - (⟨(x.a : ℝ), (x.b : ℝ)⟩ : ℂ)).im = z.im * 2 ^ 64 - x.b := by rw [Complex.sub_im, (re64 z).2]
    rw [e1, e2]
    have s1 : (z.re * 2 ^ 64 - x.a) ^ 2 ≤ (x.r : ℝ) ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    have s2 : (z.im * 2 ^ 64 - x.b) ^ 2 ≤ (x.r : ℝ) ^ 2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
    nlinarith [sq_nonneg (x.r : ℝ)]
  rw [← two64 z]
  have e : z * 2 ^ 64 = (⟨(x.a : ℝ), (x.b : ℝ)⟩ : ℂ) + (z * 2 ^ 64 - (⟨(x.a : ℝ), (x.b : ℝ)⟩ : ℂ)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans (le_of_eq ?_))
  ring

/-- the roots of `s^3 = P s + Q` have `|s| 2^64 ≤ w` -/
def rtB (p q : Bl) (mp mq w : ℕ) : Bool := decide (0 < w) && (nmB p mp && (nmB q mq && decide (mp * w * 2 ^ 64 + mq * 2 ^ 128 ≤ w ^ 3)))

theorem rtB_sound {p q : Bl} {mp mq w : ℕ} (t : rtB p q mp mq w = true) {P Q s : ℂ} (hP : p.M P) (hQ : q.M Q) (hs : s ^ 3 = P * s + Q) : ‖s‖ * 2 ^ 64 ≤ (w : ℝ) := by
  unfold rtB at t
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨w0, t1, t2, t3⟩ := t
  have a1 := nmB_sound t1 hP
  have a2 := nmB_sound t2 hQ
  have p64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  have t3' : (mp : ℝ) * w * 2 ^ 64 + mq * 2 ^ 128 ≤ (w : ℝ) ^ 3 := by exact_mod_cast t3
  have key : ‖s‖ ≤ (w : ℝ) / 2 ^ 64 := by
    refine root_sharp hs (by positivity) ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have e : (‖P‖ * ((w : ℝ) / 2 ^ 64) + ‖Q‖) * (2 ^ 64) ^ 3 = (‖P‖ * 2 ^ 64) * (w * 2 ^ 64) + (‖Q‖ * 2 ^ 64) * 2 ^ 128 := by field_simp
    rw [e]
    refine le_trans ?_ t3'
    have b1 : (‖P‖ * 2 ^ 64) * ((w : ℝ) * 2 ^ 64) ≤ mp * (w * 2 ^ 64) := mul_le_mul_of_nonneg_right a1 (by positivity)
    have b2 : (‖Q‖ * 2 ^ 64) * (2 : ℝ) ^ 128 ≤ mq * 2 ^ 128 := mul_le_mul_of_nonneg_right a2 (by positivity)
    linarith
  exact (le_div_iff₀ p64).mp key

/-! ### 2. the thirty unknowns in balls -/

/-- the places of `v_j` and `w_j` -/
def vpl (J j : ℕ) : ℕ := if j < J then 10 + j else 9 + j
def wpl (J j : ℕ) : ℕ := if j < J then 19 + j else 18 + j
/-- the balls of `v_j` and `w_j` -/
def vB (J : ℕ) (Y : List Bl) (j : ℕ) : Bl := if j = J then Bl.one else gB Y (vpl J j)
def wB (J : ℕ) (Y : List Bl) (j : ℕ) : Bl := if j = J then ⟨0, 0, 0⟩ else gB Y (wpl J j)

theorem M_zero : (⟨0, 0, 0⟩ : Bl).M 0 := by constructor <;> simp

theorem vB_M {J : ℕ} {Y : List Bl} {y : ℕ → ℂ} {j : ℕ} (hj : j < 10) (hY : j ≠ J → (gB Y (vpl J j)).M (y (vpl J j))) : (vB J Y j).M (vOf J y j) := by
  unfold vB vOf
  simp only [hj, ite_true]
  by_cases h1 : j = J
  · subst h1; simp only [lt_irrefl, ite_true, ite_false]; exact Bl.M_one
  · have := hY h1
    unfold vpl at this ⊢
    by_cases h2 : j < J
    · simp only [h1, h2, ite_true, ite_false] at this ⊢; exact this
    · simp only [h1, h2, ite_false] at this ⊢; exact this

theorem wB_M {J : ℕ} {Y : List Bl} {y : ℕ → ℂ} {j : ℕ} (hj : j < 10) (hY : j ≠ J → (gB Y (wpl J j)).M (y (wpl J j))) : (wB J Y j).M (wOf J y j) := by
  unfold wB wOf
  simp only [hj, ite_true]
  by_cases h1 : j = J
  · subst h1; simp only [lt_irrefl, ite_true, ite_false]; exact M_zero
  · have := hY h1
    unfold wpl at this ⊢
    by_cases h2 : j < J
    · simp only [h1, h2, ite_true, ite_false] at this ⊢; exact this
    · simp only [h1, h2, ite_false] at this ⊢; exact this

/-- the places that the balls `js` of the chart need -/
def jsT (J : ℕ) (js : List ℕ) : List ℕ := 28 :: 29 :: (js ++ ((js.filter fun j => !Nat.beq j J).map (vpl J) ++ (js.filter fun j => !Nat.beq j J).map (wpl J)))

theorem jsT_mem {J : ℕ} {js : List ℕ} : 28 ∈ jsT J js ∧ 29 ∈ jsT J js ∧ ∀ j ∈ js, j ∈ jsT J js ∧ (j ≠ J → vpl J j ∈ jsT J js ∧ wpl J j ∈ jsT J js) := by
  unfold jsT
  refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun j hj => ⟨?_, fun hne => ?_⟩⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
  · have hf : j ∈ js.filter fun j => !Nat.beq j J := by
      refine List.mem_filter.mpr ⟨hj, ?_⟩
      cases hb : Nat.beq j J with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne
      | false => rfl
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, hf, rfl⟩)))),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hf, rfl⟩))))⟩

/-! ### 3. numbers with three parts in balls -/

abbrev B3 := Bl × Bl × Bl
def MB (x : B3) (z : N3) : Prop := x.1.M z.a ∧ x.2.1.M z.b ∧ x.2.2.M z.d
def bad (x y : B3) : B3 := (x.1.add y.1, x.2.1.add y.2.1, x.2.2.add y.2.2)
def bsc (c : Bl) (x : B3) : B3 := (c.mul x.1, c.mul x.2.1, c.mul x.2.2)
def bml (p q : Bl) (x y : B3) : B3 :=
  ((x.1.mul y.1).add (q.mul ((x.2.1.mul y.2.2).add (x.2.2.mul y.2.1))),
    (((x.1.mul y.2.1).add (x.2.1.mul y.1)).add (p.mul ((x.2.1.mul y.2.2).add (x.2.2.mul y.2.1)))).add (q.mul (x.2.2.mul y.2.2)),
    (((x.1.mul y.2.2).add (x.2.2.mul y.1)).add (x.2.1.mul y.2.1)).add (p.mul (x.2.2.mul y.2.2)))
def bin (x y : B3) : Bool := Bl.inn x.1 y.1 && (Bl.inn x.2.1 y.2.1 && Bl.inn x.2.2 y.2.2)
/-- three balls of a list -/
def g3 (W : List Bl) (n : ℕ) : B3 := (gB W n, gB W (n + 1), gB W (n + 2))

variable {x y : B3} {u v : N3}
theorem bad_M (h : MB x u) (k : MB y v) : MB (bad x y) (ad u v) := ⟨Bl.M_add h.1 k.1, Bl.M_add h.2.1 k.2.1, Bl.M_add h.2.2 k.2.2⟩
theorem bsc_M {c : Bl} {γ : ℂ} (hc : c.M γ) (h : MB x u) : MB (bsc c x) (sc γ u) := ⟨Bl.M_mul hc h.1, Bl.M_mul hc h.2.1, Bl.M_mul hc h.2.2⟩
theorem bml_M {p q : Bl} {P Q : ℂ} (hp : p.M P) (hq : q.M Q) (h : MB x u) (k : MB y v) : MB (bml p q x y) (ml P Q u v) :=
  ⟨Bl.M_add (Bl.M_mul h.1 k.1) (Bl.M_mul hq (Bl.M_add (Bl.M_mul h.2.1 k.2.2) (Bl.M_mul h.2.2 k.2.1))),
    Bl.M_add (Bl.M_add (Bl.M_add (Bl.M_mul h.1 k.2.1) (Bl.M_mul h.2.1 k.1)) (Bl.M_mul hp (Bl.M_add (Bl.M_mul h.2.1 k.2.2) (Bl.M_mul h.2.2 k.2.1)))) (Bl.M_mul hq (Bl.M_mul h.2.2 k.2.2)),
    Bl.M_add (Bl.M_add (Bl.M_add (Bl.M_mul h.1 k.2.2) (Bl.M_mul h.2.2 k.1)) (Bl.M_mul h.2.1 k.2.1)) (Bl.M_mul hp (Bl.M_mul h.2.2 k.2.2))⟩
theorem bin_M (t : bin x y = true) (h : MB x u) : MB y u := by
  unfold bin at t
  rw [Bool.and_eq_true, Bool.and_eq_true] at t
  exact ⟨Bl.M_inn t.1 h.1, Bl.M_inn t.2.1 h.2.1, Bl.M_inn t.2.2 h.2.2⟩

noncomputable section

variable {K : KD}

/-- the chart entry `j` in three balls -/
def xB (J : ℕ) (Y : List Bl) (j : ℕ) : B3 := (gB Y j, vB J Y j, wB J Y j)

/-- `S` (place 3 of `W`) and the three parts of `T` (places 0, 1, 2) in balls -/
structure RT3 {O : KO K} {Fk : KF O} (F3 : KF3 Fk) (J : ℕ) where
  js : List ℕ
  lt : ∀ j ∈ js, j < 10
  t : List Bl → List Bl → List Bl → Bool
  s : ∀ {Y Mb W : List Bl} {y : ℕ → ℂ} {M : Fin 4 → ℂ}, t Y Mb W = true → (∀ i : Fin 4, (gB Mb i.val).M (M i)) → (gB Y 28).M (y 28) → (gB Y 29).M (y 29) →
    (∀ j ∈ js, MB (xB J Y j) (qx3 (cOf y) (vOf J y) (wOf J y) j)) →
      (gB W 3).M (Fk.S M) ∧ MB (g3 W 0) (F3.TN3 (y 28) (y 29) M (qx3 (cOf y) (vOf J y) (wOf J y)))

/-- the sum `S` in balls -/
def sB (Mb : List Bl) : Bl :=
  ((gB Mb 0).mul (((gB Mb 1).add (gB Mb 2)).add (gB Mb 3))).add (((gB Mb 1).mul ((gB Mb 2).add (gB Mb 3))).add ((gB Mb 2).mul (gB Mb 3)))

theorem sB_M {Mb : List Bl} {M : Fin 4 → ℂ} (h : ∀ i : Fin 4, (gB Mb i.val).M (M i)) : (sB Mb).M (SS M) :=
  Bl.M_add (Bl.M_mul (h 0) (Bl.M_add (Bl.M_add (h 1) (h 2)) (h 3))) (Bl.M_add (Bl.M_mul (h 1) (Bl.M_add (h 2) (h 3))) (Bl.M_mul (h 2) (h 3)))

/-- the kind `Z`: places 4 to 6 hold `s^2`, places 7 to 9 the sum of the three products without the special body -/
def rtZ (σ : Equiv.Perm (Fin 4)) (J : ℕ) : RT3 (f3Z σ) J where
  js := [3, 4, 5, 6, 7, 8, 9]
  lt := by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  t := fun Y Mb W => Bl.inn (sB Mb) (gB W 3) && (bin (bml (gB Y 28) (gB Y 29) (xB J Y 3) (xB J Y 3)) (g3 W 4) &&
    (bin (bad (bsc (gB Mb 0) (bad (bsc (gB Mb 1) (xB J Y 4)) (bsc (gB Mb 2) (xB J Y 5)))) (bsc (gB Mb 1) (bsc (gB Mb 2) (xB J Y 6)))) (g3 W 7) &&
      bin (bad (bml (gB Y 28) (gB Y 29) (g3 W 4) (g3 W 7)) (bsc (gB Mb 3) (bad (bad (bsc (gB Mb 0) (xB J Y 7)) (bsc (gB Mb 1) (xB J Y 8))) (bsc (gB Mb 2) (xB J Y 9))))) (g3 W 0)))
  s := by
    intro Y Mb W y M t hM hP hQ hX
    simp only [Bool.and_eq_true] at t
    obtain ⟨t1, t2, t3, t4⟩ := t
    have x3 := hX 3 (by simp); have x4 := hX 4 (by simp); have x5 := hX 5 (by simp); have x6 := hX 6 (by simp)
    have x7 := hX 7 (by simp); have x8 := hX 8 (by simp); have x9 := hX 9 (by simp)
    have m0 := hM 0; have m1 := hM 1; have m2 := hM 2; have m3 := hM 3
    refine ⟨Bl.M_inn t1 (sB_M hM), ?_⟩
    have a := bin_M t2 (bml_M hP hQ x3 x3)
    have b := bin_M t3 (bad_M (bsc_M m0 (bad_M (bsc_M m1 x4) (bsc_M m2 x5))) (bsc_M m1 (bsc_M m2 x6)))
    exact bin_M t4 (bad_M (bml_M hP hQ a b) (bsc_M m3 (bad_M (bad_M (bsc_M m0 x7) (bsc_M m1 x8)) (bsc_M m2 x9))))

/-- the unknowns `P` -/
def rtP (J : ℕ) : RT3 f3P J where
  js := [4, 5, 6, 7, 8, 9]
  lt := by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  t := fun Y Mb W => Bl.inn (sB Mb) (gB W 3) &&
    bin (bad (bad (bsc (gB Mb 0) (bad (bad (bsc (gB Mb 1) (xB J Y 4)) (bsc (gB Mb 2) (xB J Y 5))) (bsc (gB Mb 3) (xB J Y 6)))) (bsc (gB Mb 1) (bad (bsc (gB Mb 2) (xB J Y 7)) (bsc (gB Mb 3) (xB J Y 8)))))
      (bsc (gB Mb 2) (bsc (gB Mb 3) (xB J Y 9)))) (g3 W 0)
  s := by
    intro Y Mb W y M t hM hP hQ hX
    simp only [Bool.and_eq_true] at t
    obtain ⟨t1, t4⟩ := t
    have x4 := hX 4 (by simp); have x5 := hX 5 (by simp); have x6 := hX 6 (by simp)
    have x7 := hX 7 (by simp); have x8 := hX 8 (by simp); have x9 := hX 9 (by simp)
    have m0 := hM 0; have m1 := hM 1; have m2 := hM 2; have m3 := hM 3
    refine ⟨Bl.M_inn t1 (sB_M hM), ?_⟩
    exact bin_M t4 (bad_M (bad_M (bsc_M m0 (bad_M (bad_M (bsc_M m1 x4) (bsc_M m2 x5)) (bsc_M m3 x6))) (bsc_M m1 (bad_M (bsc_M m2 x7) (bsc_M m3 x8)))) (bsc_M m2 (bsc_M m3 x9)))

/-! ### 4. the forms -/

/-- a quotient of whole numbers -/
theorem nd_errk (k R : ℕ) : (R : ℝ) / 2 ^ k ≤ ((R / 2 ^ k : ℕ) : ℝ) + 1 := by
  have h1 := Nat.mod_add_div R (2 ^ k)
  have h3 := Nat.mod_lt R (show 0 < 2 ^ k by positivity)
  have e : (R : ℝ) = ((R % 2 ^ k : ℕ) : ℝ) + 2 ^ k * ((R / 2 ^ k : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h4 : ((R % 2 ^ k : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast h3.le
  rw [div_le_iff₀ (by positivity), e]
  generalize ((R % 2 ^ k : ℕ) : ℝ) = m at h4 ⊢
  generalize ((R / 2 ^ k : ℕ) : ℝ) = q
  linarith

/-- the bound of `|h T1 + h^2 T2| 2^64` -/
def eT (w m1 m2 : ℕ) : ℕ := w * m1 / 2 ^ 64 + 1 + (w * w * m2 / 2 ^ 128 + 1)

/-- one form `(c, Re κ, Im κ, bound of |κ|)` -/
def frm (f : ℤ × ℤ × ℤ × ℤ) (S T0 : Bl) (e : ℕ) : Bool :=
  decide (0 ≤ f.1) && decide (f.2.2.2 * (e : ℤ) + (((f.2.1.natAbs + f.2.2.1.natAbs) * T0.r : ℕ) : ℤ) < f.1 * (S.a - (S.r : ℤ)) + (f.2.1 * T0.a - f.2.2.1 * T0.b))

def hlB (F : List (ℤ × ℤ × ℤ × ℤ)) (n : ℕ) (W : List Bl) (w m1 m2 : ℕ) : Bool :=
  nmB (gB W 1) m1 && (nmB (gB W 2) m2 && (List.range n).all fun i => frm (F.getD i (0, 0, 0, 0)) (gB W 3) (gB W 0) (eT w m1 m2))

theorem eT_sound {w m1 m2 : ℕ} {s B1 B2 : ℂ} (hs : ‖s‖ * 2 ^ 64 ≤ (w : ℝ)) (h1 : ‖B1‖ * 2 ^ 64 ≤ (m1 : ℝ)) (h2 : ‖B2‖ * 2 ^ 64 ≤ (m2 : ℝ)) : ‖s * B1 + s ^ 2 * B2‖ * 2 ^ 64 ≤ (eT w m1 m2 : ℕ) := by
  have p64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have q1 : ‖s * B1‖ * 2 ^ 64 ≤ ((w * m1 / 2 ^ 64 : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ (nd_errk 64 (w * m1))
    rw [le_div_iff₀ p64, norm_mul]; push_cast
    calc ‖s‖ * ‖B1‖ * 2 ^ 64 * 2 ^ 64 = ‖s‖ * 2 ^ 64 * (‖B1‖ * 2 ^ 64) := by ring
      _ ≤ (w : ℝ) * m1 := mul_le_mul hs h1 (by positivity) (Nat.cast_nonneg _)
  have q2 : ‖s ^ 2 * B2‖ * 2 ^ 64 ≤ ((w * w * m2 / 2 ^ 128 : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ (nd_errk 128 (w * w * m2))
    rw [le_div_iff₀ (by positivity), norm_mul, norm_pow]; push_cast
    calc ‖s‖ ^ 2 * ‖B2‖ * 2 ^ 64 * 2 ^ 128 = (‖s‖ * 2 ^ 64) * (‖s‖ * 2 ^ 64) * (‖B2‖ * 2 ^ 64) := by ring
      _ ≤ (w : ℝ) * w * m2 := mul_le_mul (mul_le_mul hs hs (by positivity) (Nat.cast_nonneg _)) h2 (by positivity) (by positivity)
  have q3 := mul_le_mul_of_nonneg_right (norm_add_le (s * B1) (s ^ 2 * B2)) p64.le
  unfold eT; push_cast at *
  linarith

/-- **the forms at a root** -/
theorem hl_sound {O : KO K} {Fk : KF O} (F3 : KF3 Fk) {M : Fin 4 → ℂ} {x : ℕ → N3} {P Q s : ℂ} (hs : s ^ 3 = P * s + Q) {W : List Bl} {w m1 m2 : ℕ} (t : hlB Fk.F O.n W w m1 m2 = true)
    (hw : ‖s‖ * 2 ^ 64 ≤ (w : ℝ)) (hS : (gB W 3).M (Fk.S M)) (hT : MB (g3 W 0) (F3.TN3 P Q M x)) : ∀ i < O.n, 0 < (O.f M (fun j => ev s (x j)) i).re := by
  unfold hlB at t
  rw [Bool.and_eq_true, Bool.and_eq_true] at t
  obtain ⟨t1, t2, t3⟩ := t
  have hE := eT_sound hw (nmB_sound t1 hT.2.1) (nmB_sound t2 hT.2.2)
  intro i hi
  have t' := List.all_eq_true.mp t3 i (List.mem_range.mpr hi)
  rw [Fk.form M _ i hi, F3.val3 hs]
  obtain ⟨hb0, hb⟩ := Fk.bd i hi
  have hA : (gB W 0).M (F3.TN3 P Q M x).a := hT.1
  generalize Fk.F.getD i (0, 0, 0, 0) = f at t' hb0 hb ⊢
  generalize F3.TN3 P Q M x = X at hE hA ⊢
  generalize gB W 0 = T0 at t' hA
  generalize gB W 3 = S0 at t' hS
  generalize Fk.S M = S1 at hS ⊢
  generalize eT w m1 m2 = E at t' hE
  obtain ⟨c, p, q, b⟩ := f
  simp only at t' hb0 hb ⊢
  unfold frm at t'
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at t'
  simp only at t'
  obtain ⟨c0, tt⟩ := t'
  have p64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have c0' : (0 : ℝ) ≤ c := by exact_mod_cast c0
  have ep : |(p : ℝ)| = (p.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have eq' : |(q : ℝ)| = (q.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  generalize p.natAbs = np at tt ep
  generalize q.natAbs = nq at tt eq'
  have tt' := (Int.cast_lt (R := ℝ)).mpr tt
  push_cast at tt'
  have hk : ‖kc p q‖ ≤ b := by
    have h2 : ‖kc p q‖ ^ 2 = (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; show (p : ℝ) * p + (q : ℝ) * q = _; ring
    refine le_of_sq_le_sq ?_ (by exact_mod_cast hb0)
    rw [h2]; exact_mod_cast hb
  have b0 : (0 : ℝ) ≤ b := by exact_mod_cast hb0
  -- the small part
  have hn : ‖kc p q * (s * X.b + s ^ 2 * X.d)‖ * 2 ^ 64 ≤ b * E := by
    rw [norm_mul, mul_assoc]; exact mul_le_mul hk hE (by positivity) b0
  have hre := (abs_le.mp (Complex.abs_re_le_norm (kc p q * (s * X.b + s ^ 2 * X.d)))).1
  -- the large part
  have hSr := (abs_le.mp hS.1).1
  have hS2 : (c : ℝ) * ((S0.a : ℝ) - S0.r) ≤ c * (S1.re * 2 ^ 64) := mul_le_mul_of_nonneg_left (by linarith) c0'
  have g1 : |(p : ℝ) * (X.a.re * 2 ^ 64 - T0.a)| ≤ (np : ℝ) * T0.r := by rw [abs_mul, ep]; exact mul_le_mul_of_nonneg_left hA.1 (Nat.cast_nonneg _)
  have g2 : |(q : ℝ) * (X.a.im * 2 ^ 64 - T0.b)| ≤ (nq : ℝ) * T0.r := by rw [abs_mul, eq']; exact mul_le_mul_of_nonneg_left hA.2 (Nat.cast_nonneg _)
  have g1' := (abs_le.mp g1).1
  have g2' := (abs_le.mp g2).2
  have e : (kc c 0 * S1 + kc p q * ev s X).re = c * S1.re + (p * X.a.re - q * X.a.im) + (kc p q * (s * X.b + s ^ 2 * X.d)).re := by
    have e1 : kc p q * ev s X = kc p q * X.a + kc p q * (s * X.b + s ^ 2 * X.d) := by unfold ev; ring
    rw [e1, Complex.add_re, Complex.add_re, kc_mul_re c 0, kc_mul_re p q X.a]; push_cast; ring
  rw [e]
  refine (mul_pos_iff_of_pos_right p64).mp ?_
  have hre' := mul_le_mul_of_nonneg_right hre p64.le
  generalize (kc p q * (s * X.b + s ^ 2 * X.d)).re = Zr at hre' ⊢
  generalize ‖kc p q * (s * X.b + s ^ 2 * X.d)‖ = Zn at hre' hn
  have e3 : ((c : ℝ) * S1.re + (p * X.a.re - q * X.a.im) + Zr) * 2 ^ 64 = c * (S1.re * 2 ^ 64) + (p * (X.a.re * 2 ^ 64 - T0.a) + p * T0.a) - (q * (X.a.im * 2 ^ 64 - T0.b) + q * T0.b) + Zr * 2 ^ 64 := by ring
  rw [e3]
  linarith

/-! ### 5. the masses -/

/-- the balls hold the masses in the order of the chart -/
def msB (σ : Equiv.Perm (Fin 4)) (Mb : List Bl) (D : Dat) : Bool :=
  (List.finRange 4).all fun i => decide ((gB Mb i.val).b = 0) && (decide ((gB Mb i.val).a - ((gB Mb i.val).r : ℤ) ≤ (gN D.ml (σ i).val : ℤ)) && decide ((gN D.mh (σ i).val : ℤ) ≤ (gB Mb i.val).a + ((gB Mb i.val).r : ℤ)))

theorem msB_sound {σ : Equiv.Perm (Fin 4)} {Mb : List Bl} {D : Dat} (t : msB σ Mb D = true) {ρ : Fin 3 → ℝ} {s : ℝ} (h1 : ∀ a, a < 4 → (gN D.ml a : ℝ) ≤ s * mB ρ a) (h2 : ∀ a, a < 4 → s * mB ρ a ≤ (gN D.mh a : ℝ)) :
    ∀ i : Fin 4, (gB Mb i.val).M ((((s / 2 ^ 64 : ℝ)) : ℂ) * mU ρ (σ i)) := by
  intro i
  have t' := List.all_eq_true.mp t i (List.mem_finRange i)
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at t'
  obtain ⟨b0, l1, l2⟩ := t'
  have m : mU ρ (σ i) = ((mB ρ (σ i).val : ℝ) : ℂ) := by generalize σ i = a; fin_cases a <;> simp [mU, mB, FFarGap1.ZFBoxPhi.mN]
  have a1 := h1 (σ i).val (σ i).isLt
  have a2 := h2 (σ i).val (σ i).isLt
  have l1' : ((gB Mb i.val).a : ℝ) - (gB Mb i.val).r ≤ (gN D.ml (σ i).val : ℝ) := by exact_mod_cast l1
  have l2' : (gN D.mh (σ i).val : ℝ) ≤ ((gB Mb i.val).a : ℝ) + (gB Mb i.val).r := by exact_mod_cast l2
  rw [m, ← Complex.ofReal_mul]
  constructor
  · rw [Complex.ofReal_re, show s / 2 ^ 64 * mB ρ (σ i).val * 2 ^ 64 = s * mB ρ (σ i).val by field_simp]
    rw [abs_le]; constructor <;> linarith
  · rw [Complex.ofReal_im, b0]; simp

/-! ### 6. the kill at the three zeros -/

variable {C : CD} {T : PTube1} {c h : ℤ × ℤ × ℤ} {rin : List ℕ} {J : ℕ}

/-- **the usual kill at the three zeros, by balls over the whole box** -/
theorem hold_three {O : KO K} {Fk : KF O} {F3 : KF3 Fk} (rt : RT3 F3 J) (hC : C.ok) (o : OKC T c h) (hloc : LocP T rin) (hS : T.K.S = 64) {Y Mb W : List Bl} {mp mq w m1 m2 : ℕ} {r : Fin 4} {S : ℕ} {D : Dat}
    (h1 : rngB T Y rin (jsT J rt.js) = true) (h2 : rtB (gB Y 28) (gB Y 29) mp mq w = true) (h3 : msOK C c h r S D = true) (h4 : msB K.σ Mb D = true) (h5 : rt.t Y Mb W = true)
    (h6 : hlB Fk.F O.n W w m1 m2 = true) : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z3 J (ZK C T) → K.Rel x u → Z10 ρ u → TriHoldQ (ρ, u) := by
  rintro ρ u x ⟨y, s, ⟨hm, hT, h0⟩, hs, e⟩ hr hz
  simp only at e hs hm hT h0
  subst e
  have hb := (mem_MTZ o hS).mp hm
  have ry := rngB_sound o hloc hS h1 hT h0
  simp only at ry
  obtain ⟨i28, i29, ij⟩ := jsT_mem (J := J) (js := rt.js)
  obtain ⟨g, hg, g1, g2⟩ := ms_sound hC hb.1 hb.2 h3
  have mB' := msB_sound h4 g1 g2
  have hP := ry 28 i28
  have hQ := ry 29 i29
  obtain ⟨hSb, hTb⟩ := rt.s h5 mB' hP hQ fun j hj => by
    have lt := rt.lt j hj
    refine ⟨?_, vB_M lt fun hne => ry _ ((ij j hj).2 hne).1, wB_M lt fun hne => ry _ ((ij j hj).2 hne).2⟩
    show (gB Y j).M (cOf y j)
    rw [cOf_lt y lt]; exact ry j (ij j hj).1
  have k := hl_sound F3 hs h6 (rtB_sound h2 hP hQ hs) hSb hTb
  exact O.hold (div_pos hg (by positivity)) hr hz k

/-- the kill in the form of the pieces -/
theorem ka_of_hold {Z : Set ((Fin 3 → ℝ) × (ℕ → ℂ))} (h : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z → K.Rel x u → Z10 ρ u → TriHoldQ (ρ, u)) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z → K.Rel x u → Z10 ρ u → FWSG.X.KA (ρ, u) := fun ρ u x a b c => Or.inl (h ρ u x a b c)

end

end GBT3

#print axioms GBT3.root_sharp
#print axioms GBT3.hl_sound
#print axioms GBT3.hold_three
#print axioms GBT3.rtZ
#print axioms GBT3.rtP

import EqMass.Kit3V1

set_option autoImplicit false
set_option linter.unusedVariables false

/-! EqMass.Q1KitV1 (eqMass1, 2026-12-13): kit for the NSRegQOne blown-up two-point contraction.
* Gaussian rationals `QI`, `qpevalI`, `qpeval_I` (exact evaluation of a `Poly` at Gaussian-rational points), `toI`;
* `pythCheck` / `cen_norm_I`: exact norms of Pythagorean centres (re^2 + im^2 = m^2);
* real-part / imaginary-part bounds `abs_re_le`, `abs_im_le`, `norm_le_re_im`, the norm-square divided difference `normSq_dd`;
* list linear algebra over ℚ acting on real vectors: `dotQ`, `addL`, `smulL`, `combQ`, `unitL`, `errRow`, `dotAbs` with
  `dotQ_combQ`, `dotQ_errRow`, `abs_dotQ_le`;
* the contraction: `coord_step` (|d_i| ≤ (Σ_r |M_ir| β_r + Σ_j |E_ij| s_j) N from row bounds, E_i = Σ_r M_ir A_r - e_i) and
  `contract_zero` (κ < 1 forces d = 0).
Standard axioms only. -/

namespace EqMass.Q1Kit

open EqMass.Kit EqMass.Kit3

/-! ### Gaussian rationals -/

structure QI where
  re : ℚ
  im : ℚ
deriving DecidableEq, Repr

namespace QI
def zero : QI := ⟨0, 0⟩
def one : QI := ⟨1, 0⟩
def ofInt (n : ℤ) : QI := ⟨n, 0⟩
def add (x y : QI) : QI := ⟨x.re + y.re, x.im + y.im⟩
def mul (x y : QI) : QI := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def pow (x : QI) : ℕ → QI
  | 0 => one
  | n + 1 => mul (pow x n) x
end QI

def qmonoI : List ℕ → (ℕ → QI) → QI
  | [], _ => QI.one
  | e :: m, g => QI.mul (QI.pow (g 0) e) (qmonoI m (fun i => g (i + 1)))

def qpevalI : Poly → (ℕ → QI) → QI
  | [], _ => QI.zero
  | t :: p, g => QI.add (QI.mul (QI.ofInt t.2) (qmonoI t.1 g)) (qpevalI p g)

/-- Pythagorean check: every entry of `L` has `re ^ 2 + im ^ 2 = m ^ 2` with the matching `m ≥ 0` of `Ms` -/
def pythCheck : List QI → List ℚ → Bool
  | [], [] => true
  | x :: L, m :: Ms => (decide (x.re * x.re + x.im * x.im = m * m) && decide (0 ≤ m)) && pythCheck L Ms
  | _, _ => false

/-- every `Gs[j]` evaluated at `cen` lies within `e` (in `|Δre| + |Δim|`) of `gL[j]` -/
def apxCheck (Gs : List Poly) (cen gL : List QI) (e : ℚ) : Bool :=
  (List.range Gs.length).all (fun j =>
    decide (|(qpevalI (Gs.getD j []) (fun t => cen.getD t QI.zero)).re - (gL.getD j QI.zero).re|
      + |(qpevalI (Gs.getD j []) (fun t => cen.getD t QI.zero)).im - (gL.getD j QI.zero).im| ≤ e))

theorem apxCheck_spec (Gs : List Poly) (cen gL : List QI) (e : ℚ) (h : apxCheck Gs cen gL e = true) (j : ℕ)
    (hj : j < Gs.length) :
    |(qpevalI (Gs.getD j []) (fun t => cen.getD t QI.zero)).re - (gL.getD j QI.zero).re|
      + |(qpevalI (Gs.getD j []) (fun t => cen.getD t QI.zero)).im - (gL.getD j QI.zero).im| ≤ e := by
  unfold apxCheck at h
  rw [List.all_eq_true] at h
  have h1 := h j (List.mem_range.mpr hj)
  simpa using h1

theorem getD_mem_of_lt : ∀ (w : List ℚ) (i : ℕ), i < w.length → w.getD i 0 ∈ w
  | [], i, h => by simp at h
  | x :: w, 0, _ => by simp
  | x :: w, i + 1, h => by
    simp only [List.getD_cons_succ]
    exact List.mem_cons_of_mem x (getD_mem_of_lt w i (by simpa using h))

/-- positivity of the weights -/
def wposCheck (w : List ℚ) : Bool := w.all (fun x => decide (0 < x))

theorem wposCheck_spec (w : List ℚ) (h : wposCheck w = true) : ∀ i, i < w.length → 0 < w.getD i 0 := by
  intro i hi
  unfold wposCheck at h
  rw [List.all_eq_true] at h
  simpa using h _ (getD_mem_of_lt w i hi)

noncomputable section

/-- `re + im i` in `ℂ` -/
def toI (x : QI) : ℂ := ⟨(x.re : ℝ), (x.im : ℝ)⟩

theorem toI_re (x : QI) : (toI x).re = (x.re : ℝ) := rfl

theorem toI_im (x : QI) : (toI x).im = (x.im : ℝ) := rfl

theorem toI_zero : toI QI.zero = 0 := by
  apply Complex.ext <;> simp [toI, QI.zero]

theorem toI_one : toI QI.one = 1 := by
  apply Complex.ext <;> simp [toI, QI.one]

theorem toI_ofInt (n : ℤ) : toI (QI.ofInt n) = (n : ℂ) := by
  apply Complex.ext <;> simp [toI, QI.ofInt]

theorem toI_add (x y : QI) : toI (QI.add x y) = toI x + toI y := by
  apply Complex.ext <;> simp [toI, QI.add]

theorem toI_mul (x y : QI) : toI (QI.mul x y) = toI x * toI y := by
  apply Complex.ext <;> simp [toI, QI.mul, Complex.mul_re, Complex.mul_im]

theorem toI_pow (x : QI) : ∀ n : ℕ, toI (QI.pow x n) = toI x ^ n
  | 0 => by simp [QI.pow, toI_one]
  | n + 1 => by rw [QI.pow, toI_mul, toI_pow x n, pow_succ]

theorem qmono_I : ∀ (m : List ℕ) (g : ℕ → QI), qmono m (fun i => toI (g i)) = toI (qmonoI m g)
  | [], _ => by simp [qmono, qmonoI, toI_one]
  | e :: m, g => by
    have ih := qmono_I m (fun i => g (i + 1))
    show toI (g 0) ^ e * qmono m (fun i => toI (g (i + 1)))
      = toI (QI.mul (QI.pow (g 0) e) (qmonoI m (fun i => g (i + 1))))
    rw [ih, toI_mul, toI_pow]

/-- **exact evaluation at a Gaussian-rational point** -/
theorem qpeval_I (g : ℕ → QI) : ∀ P : Poly, qpeval P (fun i => toI (g i)) = toI (qpevalI P g)
  | [] => by simp [qpeval, qpevalI, toI_zero]
  | t :: p => by
    have ih := qpeval_I g p
    show (t.2 : ℂ) * qmono t.1 (fun i => toI (g i)) + qpeval p (fun i => toI (g i))
      = toI (QI.add (QI.mul (QI.ofInt t.2) (qmonoI t.1 g)) (qpevalI p g))
    rw [ih, qmono_I, toI_add, toI_mul, toI_ofInt]

theorem norm_toI_pyth (x : QI) (m : ℚ) (hm : 0 ≤ m) (h : x.re * x.re + x.im * x.im = m * m) : ‖toI x‖ = (m : ℝ) := by
  have h' : (x.re : ℝ) * (x.re : ℝ) + (x.im : ℝ) * (x.im : ℝ) = (m : ℝ) * (m : ℝ) := by exact_mod_cast h
  have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Complex.norm_def, Complex.normSq_apply, toI_re, toI_im, h']
  exact Real.sqrt_mul_self hm'

theorem cen_norm_I : ∀ (L : List QI) (Ms : List ℚ), pythCheck L Ms = true →
    ∀ t : ℕ, ‖toI (L.getD t QI.zero)‖ = ((Ms.getD t 0 : ℚ) : ℝ)
  | [], [], _, t => by simp [toI_zero]
  | x :: L, m :: Ms, h, t => by
    simp only [pythCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases t with
    | zero => simpa using norm_toI_pyth x m h2 h1
    | succ t => simpa using cen_norm_I L Ms h3 t
  | [], _ :: _, h, _ => by simp [pythCheck] at h
  | _ :: _, [], h, _ => by simp [pythCheck] at h

/-! ### real / imaginary parts -/

theorem abs_re_le (z : ℂ) : |z.re| ≤ ‖z‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]
  exact Real.abs_le_sqrt (by nlinarith [mul_self_nonneg z.im])

theorem abs_im_le (z : ℂ) : |z.im| ≤ ‖z‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]
  exact Real.abs_le_sqrt (by nlinarith [mul_self_nonneg z.re])

theorem norm_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have h0 : 0 ≤ |z.re| + |z.im| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : z.re * z.re + z.im * z.im ≤ (|z.re| + |z.im|) ^ 2 := by
    have e1 : z.re * z.re = |z.re| ^ 2 := by rw [sq_abs]; ring
    have e2 : z.im * z.im = |z.im| ^ 2 := by rw [sq_abs]; ring
    rw [e1, e2]; nlinarith [abs_nonneg z.re, abs_nonneg z.im]
  calc Real.sqrt (z.re * z.re + z.im * z.im) ≤ Real.sqrt ((|z.re| + |z.im|) ^ 2) := Real.sqrt_le_sqrt h1
    _ = |z.re| + |z.im| := Real.sqrt_sq h0

/-- complex coordinate bound: `‖Δ‖ ≤ (sa + sb) N` from `|re Δ| ≤ sa N`, `|im Δ| ≤ sb N` -/
theorem norm_of_coords (z : ℂ) (sa sb N : ℝ) (ha : |z.re| ≤ sa * N) (hb : |z.im| ≤ sb * N) : ‖z‖ ≤ (sa + sb) * N := by
  have := norm_le_re_im z
  linarith

/-- the divided difference of `normSq` at two points of norm 1 near the centre `c` -/
theorem normSq_dd (z s c : ℂ) (ρ : ℝ) (hz : ‖z - c‖ ≤ ρ) (hs : ‖s - c‖ ≤ ρ) (hzn : Complex.normSq z = 1)
    (hsn : Complex.normSq s = 1) : |2 * c.re * (z - s).re + 2 * c.im * (z - s).im| ≤ 2 * ρ * ‖z - s‖ := by
  set w : ℂ := z + s - 2 * c with hw
  have hzs : z.re * z.re + z.im * z.im = s.re * s.re + s.im * s.im := by
    rw [← Complex.normSq_apply, ← Complex.normSq_apply, hzn, hsn]
  have hkey : 2 * c.re * (z - s).re + 2 * c.im * (z - s).im = -((z - s) * (starRingEnd ℂ) w).re := by
    simp only [hw, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [hzs]
  have hwn : ‖w‖ ≤ 2 * ρ := by
    calc ‖w‖ = ‖(z - c) + (s - c)‖ := by rw [hw]; congr 1; ring
      _ ≤ ‖z - c‖ + ‖s - c‖ := norm_add_le _ _
      _ ≤ 2 * ρ := by linarith
  rw [hkey, abs_neg]
  calc |((z - s) * (starRingEnd ℂ) w).re| ≤ ‖(z - s) * (starRingEnd ℂ) w‖ := abs_re_le _
    _ = ‖z - s‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]
    _ ≤ ‖z - s‖ * (2 * ρ) := mul_le_mul_of_nonneg_left hwn (norm_nonneg _)
    _ = 2 * ρ * ‖z - s‖ := by ring

/-! ### list linear algebra -/

/-- `Σ a_i x_i` (truncated at the shorter list) -/
def dotQ : List ℚ → List ℝ → ℝ
  | a :: as, x :: xs => (a : ℝ) * x + dotQ as xs
  | _, _ => 0

theorem dotQ_nil_left (x : List ℝ) : dotQ [] x = 0 := by cases x <;> rfl

theorem dotQ_nil_right (a : List ℚ) : dotQ a [] = 0 := by cases a <;> rfl

theorem dotQ_cons (a : ℚ) (as : List ℚ) (x : ℝ) (xs : List ℝ) : dotQ (a :: as) (x :: xs) = (a : ℝ) * x + dotQ as xs := rfl

def addL : List ℚ → List ℚ → List ℚ
  | a :: as, b :: bs => (a + b) :: addL as bs
  | [], bs => bs
  | as, [] => as

theorem dotQ_addL : ∀ (a b : List ℚ) (x : List ℝ), dotQ (addL a b) x = dotQ a x + dotQ b x
  | a :: as, b :: bs, x :: xs => by
    simp only [addL, dotQ_cons, dotQ_addL as bs xs]
    push_cast; ring
  | a :: as, b :: bs, [] => by simp [addL, dotQ_nil_right]
  | [], bs, x => by simp [addL, dotQ_nil_left]
  | a :: as, [], x => by simp [addL, dotQ_nil_left]

def smulL (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: as => (c * a) :: smulL c as

theorem dotQ_smulL (c : ℚ) : ∀ (a : List ℚ) (x : List ℝ), dotQ (smulL c a) x = (c : ℝ) * dotQ a x
  | a :: as, x :: xs => by
    simp only [smulL, dotQ_cons, dotQ_smulL c as xs]
    push_cast; ring
  | a :: as, [] => by simp [smulL, dotQ_nil_right]
  | [], x => by simp [smulL, dotQ_nil_left]

/-- `Σ_r m_r A_r` -/
def combQ : List ℚ → List (List ℚ) → List ℚ
  | m :: ms, a :: as => addL (smulL m a) (combQ ms as)
  | _, _ => []

theorem dotQ_combQ : ∀ (m : List ℚ) (A : List (List ℚ)) (x : List ℝ),
    dotQ (combQ m A) x = dotQ m (A.map (fun a => dotQ a x))
  | m :: ms, a :: as, x => by
    simp only [combQ, dotQ_addL, dotQ_smulL, dotQ_combQ ms as x, List.map_cons, dotQ_cons]
  | [], A, x => by simp [combQ, dotQ_nil_left]
  | m :: ms, [], x => by simp [combQ, dotQ_nil_left, dotQ_nil_right]

def unitL : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => 0 :: unitL n

theorem dotQ_unitL : ∀ (i : ℕ) (x : List ℝ), dotQ (unitL i) x = x.getD i 0
  | 0, x :: xs => by simp [unitL, dotQ_cons, dotQ_nil_left]
  | 0, [] => by simp [unitL, dotQ_nil_right]
  | n + 1, x :: xs => by simp [unitL, dotQ_cons, dotQ_unitL n xs]
  | n + 1, [] => by simp [unitL, dotQ_nil_right]

/-- row `i` of `E = M A - I` -/
def errRow (mi : List ℚ) (A : List (List ℚ)) (i : ℕ) : List ℚ := addL (combQ mi A) (smulL (-1) (unitL i))

theorem dotQ_errRow (mi : List ℚ) (A : List (List ℚ)) (i : ℕ) (x : List ℝ) :
    dotQ (errRow mi A i) x = dotQ mi (A.map (fun a => dotQ a x)) - x.getD i 0 := by
  rw [errRow, dotQ_addL, dotQ_smulL, dotQ_combQ, dotQ_unitL]
  push_cast; ring

/-- `Σ |a_i| b_i` -/
def dotAbs : List ℚ → List ℚ → ℚ
  | a :: as, b :: bs => |a| * b + dotAbs as bs
  | _, _ => 0

theorem abs_dotQ_le (N : ℝ) (hN : 0 ≤ N) : ∀ (a : List ℚ) (x : List ℝ) (b : List ℚ),
    List.Forall₂ (fun x b => |x| ≤ ((b : ℚ) : ℝ) * N) x b → |dotQ a x| ≤ ((dotAbs a b : ℚ) : ℝ) * N
  | a :: as, x :: xs, b :: bs, h => by
    rcases h with _ | ⟨hxb, hrest⟩
    have ih := abs_dotQ_le N hN as xs bs hrest
    simp only [dotQ_cons, dotAbs]
    push_cast
    have h1 : |(a : ℝ) * x| ≤ |(a : ℝ)| * ((b : ℝ) * N) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxb (abs_nonneg _)
    calc |(a : ℝ) * x + dotQ as xs| ≤ |(a : ℝ) * x| + |dotQ as xs| := abs_add_le _ _
      _ ≤ |(a : ℝ)| * ((b : ℝ) * N) + ((dotAbs as bs : ℚ) : ℝ) * N := add_le_add h1 ih
      _ = (|(a : ℝ)| * (b : ℝ) + ((dotAbs as bs : ℚ) : ℝ)) * N := by ring
  | [], x, b, h => by
    simp only [dotQ_nil_left, abs_zero]
    cases b <;> simp [dotAbs]
  | a :: as, [], [], h => by simp [dotQ_nil_right, dotAbs]
  | a :: as, [], b :: bs, h => by cases h
  | a :: as, x :: xs, [], h => by cases h

/-! ### the contraction -/

theorem coord_step (mi : List ℚ) (A : List (List ℚ)) (β s : List ℚ) (i : ℕ) (d : List ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hR : List.Forall₂ (fun r b => |r| ≤ ((b : ℚ) : ℝ) * N) (A.map (fun a => dotQ a d)) β)
    (hd : List.Forall₂ (fun x b => |x| ≤ ((b : ℚ) : ℝ) * N) d s) :
    |d.getD i 0| ≤ ((dotAbs mi β + dotAbs (errRow mi A i) s : ℚ) : ℝ) * N := by
  have he := dotQ_errRow mi A i d
  have h1 := abs_dotQ_le N hN mi _ β hR
  have h2 := abs_dotQ_le N hN (errRow mi A i) d s hd
  have hdi : d.getD i 0 = dotQ mi (A.map (fun a => dotQ a d)) - dotQ (errRow mi A i) d := by linarith
  rw [hdi]
  push_cast
  calc |dotQ mi (A.map (fun a => dotQ a d)) - dotQ (errRow mi A i) d|
      ≤ |dotQ mi (A.map (fun a => dotQ a d))| + |dotQ (errRow mi A i) d| := abs_sub _ _
    _ ≤ ((dotAbs mi β : ℚ) : ℝ) * N + ((dotAbs (errRow mi A i) s : ℚ) : ℝ) * N := add_le_add h1 h2
    _ = (((dotAbs mi β : ℚ) : ℝ) + ((dotAbs (errRow mi A i) s : ℚ) : ℝ)) * N := by ring

end

/-- the per-coordinate contraction inequalities `Σ_r |M_ir| β_r + Σ_j |E_ij| w_j ≤ κ w_i` -/
def finalCheck (M A : List (List ℚ)) (B w : List ℚ) (κ : ℚ) : Bool :=
  (List.range w.length).all (fun i =>
    decide (dotAbs (M.getD i []) B + dotAbs (errRow (M.getD i []) A i) w ≤ κ * w.getD i 0))

theorem finalCheck_spec (M A : List (List ℚ)) (B w : List ℚ) (κ : ℚ) (h : finalCheck M A B w κ = true) (i : ℕ)
    (hi : i < w.length) : dotAbs (M.getD i []) B + dotAbs (errRow (M.getD i []) A i) w ≤ κ * w.getD i 0 := by
  unfold finalCheck at h
  rw [List.all_eq_true] at h
  simpa using h i (List.mem_range.mpr hi)

noncomputable section

theorem forall2_of_getD (d : List ℝ) (s : List ℚ) (hl : d.length = s.length) (P : ℝ → ℝ → Prop)
    (h : ∀ i, i < d.length → P (d.getD i 0) ((s.getD i 0 : ℚ) : ℝ)) :
    List.Forall₂ (fun x b => P x ((b : ℚ) : ℝ)) d s := by
  induction d generalizing s with
  | nil => cases s with
    | nil => exact List.Forall₂.nil
    | cons b s => simp at hl
  | cons x d ih =>
    cases s with
    | nil => simp at hl
    | cons b s =>
      refine List.Forall₂.cons ?_ ?_
      · simpa using h 0 (by simp)
      · apply ih s (by simpa using hl)
        intro i hi
        simpa using h (i + 1) (by simp; omega)

theorem getD_of_forall2 (d : List ℝ) (s : List ℚ) (P : ℝ → ℝ → Prop)
    (h : List.Forall₂ (fun x b => P x ((b : ℚ) : ℝ)) d s) :
    ∀ i, i < d.length → P (d.getD i 0) ((s.getD i 0 : ℚ) : ℝ) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hab _ ih =>
    intro i hi
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i (by simpa using hi)

/-- the weighted max-norm argument: if every coordinate bound `|d_j| ≤ s_j N` improves to `|d_j| ≤ κ s_j N` with `κ < 1`,
then `d = 0` -/
theorem contract_zero (d : List ℝ) (s : List ℚ) (κ : ℚ) (hκ : κ < 1) (hl : d.length = s.length)
    (hs : ∀ i, i < s.length → 0 < s.getD i 0)
    (hstep : ∀ N : ℝ, 0 ≤ N → List.Forall₂ (fun x b => |x| ≤ ((b : ℚ) : ℝ) * N) d s →
      ∀ i, i < d.length → |d.getD i 0| ≤ (κ : ℝ) * ((s.getD i 0 : ℚ) : ℝ) * N) :
    ∀ i, i < d.length → d.getD i 0 = 0 := by
  set N : ℝ := lmax ((List.range d.length).map (fun i => |d.getD i 0| / ((s.getD i 0 : ℚ) : ℝ))) with hNdef
  have hN0 : 0 ≤ N := lmax_nonneg _
  have hspos : ∀ i, i < d.length → (0 : ℝ) < ((s.getD i 0 : ℚ) : ℝ) := by
    intro i hi; exact_mod_cast hs i (by omega)
  have hle : ∀ i, i < d.length → |d.getD i 0| / ((s.getD i 0 : ℚ) : ℝ) ≤ N := by
    intro i hi
    apply le_lmax
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hb : ∀ i, i < d.length → |d.getD i 0| ≤ ((s.getD i 0 : ℚ) : ℝ) * N := by
    intro i hi
    exact le_mul_of_div_le (hspos i hi) (hle i hi)
  have hF := forall2_of_getD d s hl (fun x b => |x| ≤ b * N) hb
  have hst := hstep N hN0 hF
  have hNle : N ≤ max ((κ : ℝ) * N) 0 := by
    apply lmax_le _ _ (le_max_right _ _)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    have h1 := hst i hi'
    have h2 : |d.getD i 0| / ((s.getD i 0 : ℚ) : ℝ) ≤ (κ : ℝ) * N := by
      rw [div_le_iff₀ (hspos i hi')]; linarith
    exact le_trans h2 (le_max_left _ _)
  have hN : N = 0 := by
    rcases le_total ((κ : ℝ) * N) 0 with h | h
    · rw [max_eq_right h] at hNle; linarith
    · rw [max_eq_left h] at hNle
      have hk : (κ : ℝ) < 1 := by exact_mod_cast hκ
      nlinarith
  intro i hi
  have h1 := hb i hi
  rw [hN, mul_zero] at h1
  exact abs_nonpos_iff.mp h1

end

end EqMass.Q1Kit

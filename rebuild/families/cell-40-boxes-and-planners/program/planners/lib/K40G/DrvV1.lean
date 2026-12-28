import K40G.MachV1
import K40G.FoldGenV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40G.DrvV1` (hDiagLead1, 2026-12-23): squares of the unknown, a tree of squares, and the leaves, for every chart of the machine

* `Sq`: a square of the plane of the unknown: centre `16 ((A - 2^k) + (B - 2^k) i) / 2^(k + sh)`, half side `16 / 2^(k + sh)` (`sh` = scale of the chart); `Sq.root` holds `|Re u|, |Im u| <= 16 / 2^sh`;
* `Tr`: a tree given as data (a leaf carries the number of its test); `chk leaf tr n`; **`chk_ok`**;
* `sqR`: the register of the unknown on a square (disc round the square, the free variable of the evaluator);
* `Lf`: a leaf test: a list of lines, which numbers of the box it needs, with or without derivatives, a test on the registers at the end; `runLf`, **`runLf_ok`**;
* tests with their meaning: `tT1` (all four sign pairs: the relation is not 0), `tJ` (every sign pair: relation not 0 or `J` not 0), `tE` (two numbers not 0), `tG` (real part below `1/2`).
-/

namespace K40G

open K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

/-! ## 1. squares and trees -/

structure Sq where
  A : ℕ
  B : ℕ
  k : ℕ

def Sq.root : Sq := ⟨1, 1, 0⟩

/-- the unknown lies in the square -/
def Sq.mem (sh : ℕ) (n : Sq) (u : ℂ) : Prop :=
  |u.re * 2 ^ (n.k + sh) / 16 - ((n.A : ℝ) - 2 ^ n.k)| ≤ 1 ∧ |u.im * 2 ^ (n.k + sh) / 16 - ((n.B : ℝ) - 2 ^ n.k)| ≤ 1

theorem Sq.root_mem {sh : ℕ} {u : ℂ} (h1 : |u.re| ≤ 16 / 2 ^ sh) (h2 : |u.im| ≤ 16 / 2 ^ sh) : Sq.root.mem sh u := by
  have p : (0 : ℝ) < 2 ^ sh := by positivity
  have k (t : ℝ) (h : |t| ≤ 16 / 2 ^ sh) : |t * 2 ^ (0 + sh) / 16 - (((1 : ℕ) : ℝ) - 2 ^ 0)| ≤ 1 := by
    have e : t * 2 ^ (0 + sh) / 16 - (((1 : ℕ) : ℝ) - 2 ^ 0) = t * (2 ^ sh / 16) := by rw [zero_add]; push_cast; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ sh / 16)]
    calc |t| * (2 ^ sh / 16) ≤ 16 / 2 ^ sh * (2 ^ sh / 16) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := by field_simp
  exact ⟨k _ h1, k _ h2⟩

/-- a tree of squares; a leaf carries the number of its test -/
inductive Tr where
  | l (t : ℕ)
  | c (a b c d : Tr)

/-- the four quarters -/
def four (n : Sq) (a b c d : Sq → Bool) : Bool :=
  bsel (Nat.ble 1 n.A) (bsel (Nat.ble 1 n.B) (frc (Nat.sub (Nat.mul 2 n.A) 1) fun A0 => frc (Nat.add (Nat.mul 2 n.A) 1) fun A1 => frc (Nat.sub (Nat.mul 2 n.B) 1) fun B0 => frc (Nat.add (Nat.mul 2 n.B) 1) fun B1 =>
    frc (Nat.add n.k 1) fun k => bsel (a ⟨A0, B0, k⟩) (bsel (b ⟨A1, B0, k⟩) (bsel (c ⟨A0, B1, k⟩) (d ⟨A1, B1, k⟩) false) false) false) false) false

def chk (leaf : ℕ → Sq → Bool) : Tr → Sq → Bool
  | .l t, n => leaf t n
  | .c a b c d, n => four n (chk leaf a) (chk leaf b) (chk leaf c) (chk leaf d)

theorem bsel_and {c t : Bool} (h : bsel c t false = true) : c = true ∧ t = true := by
  cases c with
  | false => exact absurd h Bool.false_ne_true
  | true => exact ⟨rfl, h⟩

theorem half_c {t a : ℝ} {k sh : ℕ} {A : ℕ} (hA : 1 ≤ A) (h : |t * 2 ^ (k + sh) / 16 - ((A : ℝ) - 2 ^ k)| ≤ 1) (_ : a = t) :
    |t * 2 ^ (k + 1 + sh) / 16 - (((2 * A - 1 : ℕ) : ℝ) - 2 ^ (k + 1))| ≤ 1 ∨ |t * 2 ^ (k + 1 + sh) / 16 - (((2 * A + 1 : ℕ) : ℝ) - 2 ^ (k + 1))| ≤ 1 := by
  obtain ⟨w, hw⟩ : ∃ w, w = t * 2 ^ (k + sh) / 16 - ((A : ℝ) - 2 ^ k) := ⟨_, rfl⟩
  rw [← hw] at h
  have e : t * 2 ^ (k + 1 + sh) / 16 = 2 * (t * 2 ^ (k + sh) / 16) := by rw [show k + 1 + sh = k + sh + 1 by ring, pow_succ]; ring
  have e1 : ((2 * A - 1 : ℕ) : ℝ) = 2 * (A : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((2 * A + 1 : ℕ) : ℝ) = 2 * (A : ℝ) + 1 := by push_cast; ring
  rw [e, e1, e2, pow_succ]
  have hb := abs_le.mp h
  rcases le_total w 0 with h0 | h0
  · left; rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
  · right; rw [abs_le]; constructor <;> linarith [hb.1, hb.2]

/-- **the tree covers its square** -/
theorem chk_ok {sh : ℕ} {leaf : ℕ → Sq → Bool} {Q : ℂ → Prop} (hl : ∀ t n, leaf t n = true → ∀ u, n.mem sh u → Q u) : ∀ (tr : Tr) (n : Sq), chk leaf tr n = true → ∀ u, n.mem sh u → Q u := by
  intro tr
  induction tr with
  | l t => intro n h; exact hl t n h
  | c a b c d ia ib ic id =>
    intro n h u hu
    unfold chk four at h
    obtain ⟨h1, h⟩ := bsel_and h
    obtain ⟨h2, h⟩ := bsel_and h
    rw [frc_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
    obtain ⟨ha, h⟩ := bsel_and h
    obtain ⟨hb, h⟩ := bsel_and h
    obtain ⟨hc, hd⟩ := bsel_and h
    have g1 := half_c (Nat.le_of_ble_eq_true h1) hu.1 rfl
    have g2 := half_c (Nat.le_of_ble_eq_true h2) hu.2 rfl
    rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
    · exact ia _ ha u ⟨g1, g2⟩
    · exact ic _ hc u ⟨g1, g2⟩
    · exact ib _ hb u ⟨g1, g2⟩
    · exact id _ hd u ⟨g1, g2⟩

/-! ## 2. the register of the unknown -/

/-- the free variable of the evaluator -/
def zF : FR := plF 43

theorem zF_ok (p : Pnt) : Ho p.mu zF p.z := by
  intro _
  refine ⟨?_, by decide +kernel⟩
  have r := plF_ok (μ := p.mu) (s := 43) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : p.mu 43 = p.z := by
    show mon ET _ _ _ _ 43 = _
    have e0 : tE ET 0 43 = 0 := by decide +kernel
    have e1 : tE ET 1 43 = 0 := by decide +kernel
    have e2 : tE ET 2 43 = 0 := by decide +kernel
    have e3 : tE ET 3 43 = 1 := by decide +kernel
    unfold mon; rw [e0, e1, e2, e3]; ring
  rw [e] at r; exact r

variable {A : Type}

/-- the register of the unknown on a square -/
def sqR (sh : ℕ) (n : Sq) (K : FR → Option A) : Option A :=
  frc (Nat.shiftLeft 1 n.k) fun p => frc (Nat.add n.k sh) fun q => frc (Nat.mul 16 (Nat.sub n.A p)) fun a1 => frc (Nat.mul 16 (Nat.sub p n.A)) fun a2 => frc (Nat.mul 16 (Nat.sub n.B p)) fun b1 => frc (Nat.mul 16 (Nat.sub p n.B)) fun b2 =>
    cstF a1 a2 b1 b2 q fun c => cstF 46343 0 0 0 (Nat.add q 11) fun r => mulF r zF fun x => addG c x K

theorem sqR_ok {sh : ℕ} {n : Sq} {K : FR → Option A} {r : A} (h : sqR sh n K = some r) : ∃ z : FR, K z = some r ∧ ∀ u : ℂ, n.mem sh u → ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ ∀ p : Pnt, p.z = ζ → Ho p.mu z u := by
  unfold sqR at h
  rw [frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨c, h, H1⟩ := cstF_ok h
  obtain ⟨ρ, h, H2⟩ := cstF_ok h
  obtain ⟨x, h, H3⟩ := mulF_ok h
  obtain ⟨z, h, H4⟩ := addG_ok h
  refine ⟨z, h, fun u hu => ?_⟩
  obtain ⟨hr, hi⟩ := hu
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = cstV (Nat.mul 16 (Nat.sub n.A (Nat.shiftLeft 1 n.k))) (Nat.mul 16 (Nat.sub (Nat.shiftLeft 1 n.k) n.A)) (Nat.mul 16 (Nat.sub n.B (Nat.shiftLeft 1 n.k))) (Nat.mul 16 (Nat.sub (Nat.shiftLeft 1 n.k) n.B)) (Nat.add n.k sh) := ⟨_, rfl⟩
  obtain ⟨rr, hrr⟩ : ∃ rr : ℂ, rr = cstV 46343 0 0 0 (Nat.add (Nat.add n.k sh) 11) := ⟨_, rfl⟩
  have es : Nat.shiftLeft 1 n.k = 2 ^ n.k := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
  have si (A : ℕ) : (((16 * (A - 2 ^ n.k) : ℕ) : ℤ) - ((16 * (2 ^ n.k - A) : ℕ) : ℤ)) = 16 * ((A : ℤ) - 2 ^ n.k) := by
    rcases le_total A (2 ^ n.k) with hh | hh
    · rw [Nat.sub_eq_zero_of_le hh]; push_cast [Nat.cast_sub hh]; ring
    · rw [Nat.sub_eq_zero_of_le hh]; push_cast [Nat.cast_sub hh]; ring
  have p2 : (0 : ℝ) < 2 ^ (n.k + sh) := by positivity
  have p2c : ((2 : ℂ) ^ (n.k + sh)) = ((2 ^ (n.k + sh) : ℝ) : ℂ) := by push_cast; rfl
  have ecc : cc = ((((n.A : ℝ) - 2 ^ n.k) * 16 / 2 ^ (n.k + sh) : ℝ) : ℂ) + ((((n.B : ℝ) - 2 ^ n.k) * 16 / 2 ^ (n.k + sh) : ℝ) : ℂ) * Complex.I := by
    rw [hcc, es]
    unfold cstV
    show ((((16 * (n.A - 2 ^ n.k) : ℕ) : ℤ) - ((16 * (2 ^ n.k - n.A) : ℕ) : ℤ) : ℤ) + (((16 * (n.B - 2 ^ n.k) : ℕ) : ℤ) - ((16 * (2 ^ n.k - n.B) : ℕ) : ℤ) : ℤ) * Complex.I) / (2 : ℂ) ^ (n.k + sh) = _
    rw [si, si, p2c]
    push_cast
    have : ((2 : ℂ) ^ (n.k + sh)) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  have err : rr = ((46343 / 2 ^ (n.k + sh + 11) : ℝ) : ℂ) := by
    rw [hrr]; unfold cstV
    show ((((46343 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) + (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) * Complex.I) / (2 : ℂ) ^ (n.k + sh + 11) = _
    push_cast; ring
  have r0 : (0 : ℝ) < 46343 / 2 ^ (n.k + sh + 11) := by positivity
  have rn : rr ≠ 0 := by rw [err]; exact Complex.ofReal_ne_zero.mpr r0.ne'
  refine ⟨(u - cc) / rr, ?_, fun p hp => ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.mpr rn), err, Complex.norm_real, Real.norm_of_nonneg r0.le]
    have q1 : (u - cc).re = (u.re * 2 ^ (n.k + sh) / 16 - ((n.A : ℝ) - 2 ^ n.k)) * (16 / 2 ^ (n.k + sh)) := by
      rw [ecc, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; field_simp; ring
    have q2 : (u - cc).im = (u.im * 2 ^ (n.k + sh) / 16 - ((n.B : ℝ) - 2 ^ n.k)) * (16 / 2 ^ (n.k + sh)) := by
      rw [ecc, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; field_simp; ring
    have q3 : ‖u - cc‖ ^ 2 ≤ (46343 / 2 ^ (n.k + sh + 11)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, q1, q2]
      obtain ⟨X, hX⟩ : ∃ X, X = u.re * 2 ^ (n.k + sh) / 16 - ((n.A : ℝ) - 2 ^ n.k) := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = u.im * 2 ^ (n.k + sh) / 16 - ((n.B : ℝ) - 2 ^ n.k) := ⟨_, rfl⟩
      rw [← hX] at hr ⊢; rw [← hY] at hi ⊢
      have x1 : X * X ≤ 1 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg X]
      have y1 : Y * Y ≤ 1 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg Y]
      have e : (46343 / 2 ^ (n.k + sh + 11) : ℝ) ^ 2 = (46343 / 32768) ^ 2 * (16 / 2 ^ (n.k + sh)) ^ 2 := by rw [pow_add]; field_simp; norm_num
      rw [e]
      have w : 0 ≤ (16 / 2 ^ (n.k + sh) : ℝ) ^ 2 := by positivity
      nlinarith
    exact le_of_sq_le_sq q3 r0.le
  · have m : ∀ _ : Unit, Mo y p.mu := fun _ => p.mo
    have g1 := H1 (fun _ : Unit => p.mu) m
    have g2 := H2 (fun _ : Unit => p.mu) m
    rw [← hcc] at g1; rw [← hrr] at g2
    have g3 := H3 (fun _ : Unit => p.mu) m _ _ g2 (zF_ok p)
    refine (H4 (fun _ : Unit => p.mu) m _ _ g1 g3).congr fun _ => ?_
    rw [hp, mul_div_cancel₀ _ rn]; ring

/-! ## 3. leaves -/

/-- the values alone -/
def strip (x : TR) : TR := ⟨x.v, none, none⟩

/-- the number without its derivatives -/
noncomputable def bas (z : D2) : D2 := mk2 z.fst 0 0

theorem strip_ok {μ : ℕ → ℂ} {t : TR} {z : D2} (h : HoT μ t z) : HoT μ (strip t) (bas z) := ⟨h.v, rfl, rfl⟩

/-- the registers at the places `I`, with (`d = true`) or without derivatives -/
def pick (d : Bool) : List ℕ → List TR → (List TR → Option A) → Option A
  | [], _, K => K []
  | i :: I, L, K => getT L i fun t => pick d I L fun l => K (bsel d t (strip t) :: l)

/-- the numbers at the places `I` -/
noncomputable def pickN (d : Bool) (I : List ℕ) (v : List D2) : List D2 := I.map fun i => bsel d (v.getD i 0) (bas (v.getD i 0))

theorem pick_ok {d : Bool} : ∀ {I : List ℕ} {L : List TR} {K : List TR → Option A} {r : A}, pick d I L K = some r → ∃ m, K m = some r ∧ ∀ (μ : ℕ → ℂ) (v : List D2), HoL μ L v → HoL μ m (pickN d I v) := by
  intro I
  induction I with
  | nil => intro L K r h; exact ⟨[], h, fun _ _ _ => List.Forall₂.nil⟩
  | cons i I ih =>
    intro L K r h
    obtain ⟨t, h, H1⟩ := getT_ok (show getT L i (fun t => pick d I L fun l => K (bsel d t (strip t) :: l)) = some r from h)
    obtain ⟨l, h, H2⟩ := ih h
    refine ⟨_, h, fun μ v hv => List.Forall₂.cons ?_ (H2 μ v hv)⟩
    have k := H1 μ v hv
    cases d with
    | true => exact k
    | false => exact strip_ok k

/-- **a leaf test** -/
structure Lf where
  N : List Op
  d : Bool
  tst : List TR → Option Bool

def isT (o : Option Bool) : Bool := match o with | some b => b | none => false
theorem isT_ok {o : Option Bool} (h : isT o = true) : o = some true := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some b => exact congrArg some h

/-- the test on a square; `m` = the registers of the box that it needs -/
def runLf (sh : ℕ) (f : Lf) (m : List TR) (n : Sq) : Bool := isT (sqR sh n fun u => runM f.N (⟨u, none, bsel f.d (some oneF) none⟩ :: m) f.tst)

/-- **what a leaf that passes says**: at every point of the box, for every number of the square: numbers with the relations of the list, held by registers that pass the test -/
theorem runLf_ok {sh : ℕ} {f : Lf} {m : List TR} {n : Sq} (h : runLf sh f m n = true) {u : ℂ} (hu : n.mem sh u) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ ∀ p : Pnt, p.z = ζ → ∀ v : List D2, HoL p.mu m v → ∃ (L : List TR) (v' : List D2), f.tst L = some true ∧ Rel f.N (mk2 u 0 (bsel f.d 1 0) :: v) v' ∧ HoL p.mu L v' := by
  obtain ⟨z, h, H⟩ := sqR_ok (isT_ok h)
  obtain ⟨L, h, H'⟩ := runM_ok h
  obtain ⟨ζ, h1, h2⟩ := H u hu
  refine ⟨ζ, h1, fun p hp v hv => ?_⟩
  have ht : HoT p.mu ⟨z, none, bsel f.d (some oneF) none⟩ (mk2 u 0 (bsel f.d 1 0)) := by
    refine ⟨h2 p hp, rfl, ?_⟩
    cases f.d with
    | true => exact oneF_ok (P := Unit) (μ := fun _ => p.mu) fun _ => p.mo
    | false => rfl
  obtain ⟨v', r1, r2⟩ := H' p.mu p.mo _ (List.Forall₂.cons ht hv)
  exact ⟨L, v', h, r1, r2⟩

/-! ## 4. the tests -/

/-- the four numbers `a ± b ± c` are not 0 -/
def p4 (a b c : FR) : Option Bool :=
  addG a b fun p => addG p c fun x => onlyIf (nz x) (subG p c fun x => onlyIf (nz x) (subG a b fun m => addG m c fun x => onlyIf (nz x) (subG m c fun x => onlyIf (nz x) (some true))))

theorem p4_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {a b c : FR} {x y' z : ℂ} (h : p4 a b c = some true) (ha : Ho μ a x) (hb : Ho μ b y') (hc : Ho μ c z) (s s' : Bool) : x + sgn s * y' + sgn s' * z ≠ 0 := by
  have m : ∀ _ : Unit, Mo y μ := fun _ => hμ
  unfold p4 at h
  obtain ⟨p, h, H1⟩ := addG_ok h
  obtain ⟨x1, h, H2⟩ := addG_ok h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨x2, h, H3⟩ := subG_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  obtain ⟨q, h, H4⟩ := subG_ok h
  obtain ⟨x3, h, H5⟩ := addG_ok h
  obtain ⟨c3, h⟩ := onlyIf_ok h
  obtain ⟨x4, h, H6⟩ := subG_ok h
  obtain ⟨c4, -⟩ := onlyIf_ok h
  have g1 := H1 (fun _ : Unit => μ) m _ _ ha hb
  have g4 := H4 (fun _ : Unit => μ) m _ _ ha hb
  have k1 := nz_ok hμ (H2 (fun _ : Unit => μ) m _ _ g1 hc) c1
  have k2 := nz_ok hμ (H3 (fun _ : Unit => μ) m _ _ g1 hc) c2
  have k3 := nz_ok hμ (H5 (fun _ : Unit => μ) m _ _ g4 hc) c3
  have k4 := nz_ok hμ (H6 (fun _ : Unit => μ) m _ _ g4 hc) c4
  cases s <;> cases s' <;> simp only [sgn, Bool.cond_true, Bool.cond_false, one_mul, neg_mul]
  · exact fun h0 => k4 (by linear_combination h0)
  · exact fun h0 => k3 (by linear_combination h0)
  · exact fun h0 => k2 (by linear_combination h0)
  · exact fun h0 => k1 (by linear_combination h0)

/-- the test T1 for the three parts of the relation at the places `i, j, k` -/
def tT1 (i j k : ℕ) (L : List TR) : Option Bool := getT L i fun a => getT L j fun b => getT L k fun c => p4 a.v b.v c.v

/-- one sign pair satisfies the relation -/
def AlT (a b c : D2) : Prop := ∃ s s' : Bool, (a + sg2 s * b + sg2 s' * c).fst = 0

theorem tT1_ok {i j k : ℕ} {L : List TR} (h : tT1 i j k L = some true) {μ : ℕ → ℂ} (hμ : Mo y μ) {v : List D2} (hv : HoL μ L v) : ¬ AlT (v.getD i 0) (v.getD j 0) (v.getD k 0) := by
  unfold tT1 at h
  obtain ⟨a, h, H1⟩ := getT_ok h
  obtain ⟨b, h, H2⟩ := getT_ok h
  obtain ⟨c, h, H3⟩ := getT_ok h
  rintro ⟨s, s', h0⟩
  refine p4_ok hμ h (H1 μ v hv).v (H2 μ v hv).v (H3 μ v hv).v s s' ?_
  rw [fst_add, fst_add, fst_mul, fst_mul] at h0
  exact h0

/-- two numbers are not 0 -/
def tE (i j : ℕ) (L : List TR) : Option Bool := getT L i fun a => getT L j fun b => onlyIf (nz a.v) (onlyIf (nz b.v) (some true))
theorem tE_ok {i j : ℕ} {L : List TR} (h : tE i j L = some true) {μ : ℕ → ℂ} (hμ : Mo y μ) {v : List D2} (hv : HoL μ L v) : ¬ ((v.getD i 0).fst = 0 ∨ (v.getD j 0).fst = 0) := by
  unfold tE at h
  obtain ⟨a, h, H1⟩ := getT_ok h
  obtain ⟨b, h, H2⟩ := getT_ok h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, -⟩ := onlyIf_ok h
  rintro (h0 | h0)
  · exact nz_ok hμ (H1 μ v hv).v c1 h0
  · exact nz_ok hμ (H2 μ v hv).v c2 h0

/-- the real part is below `1/2` -/
def ltHf (x : FR) : Bool := Nat.blt (Nat.mul 2 (Nat.add (cz x.a) (ot x.m))) (Nat.add (Nat.mul 2 OF) (Nat.shiftLeft 1 x.q))
theorem ltHf_ok {μ : ℕ → ℂ} {x : FR} {z : ℂ} (hμ : Mo y μ) (h : Ho μ x z) (ht : ltHf x = true) : z.re < 1 / 2 := by
  obtain ⟨X, Y, h1, h2, h3⟩ := con hμ h
  have k : 2 * (cz x.a + ot x.m) < 2 * OF + Nat.shiftLeft 1 x.q := Nat.ble_eq.mp ht
  have e : Nat.shiftLeft 1 x.q = 2 ^ x.q := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
  rw [e] at k
  have k1 : 2 * (((cz x.a : ℕ) : ℤ) + (ot x.m : ℤ)) < 2 * ((OF : ℕ) : ℤ) + 2 ^ x.q := by exact_mod_cast k
  rw [OFe, h1] at k1
  have k2 : 2 * (X + (ot x.m : ℤ)) < 2 ^ x.q := by linarith
  have k3 : 2 * ((X : ℝ) + ((ot x.m : ℕ) : ℝ)) < 2 ^ x.q := by exact_mod_cast k2
  have k4 := (abs_le.mp (re_dist h3)).2
  have p : (0 : ℝ) < 2 ^ x.q := by positivity
  have k5 : z.re * 2 ^ x.q < 1 / 2 * 2 ^ x.q := by linarith
  exact lt_of_mul_lt_mul_right k5 p.le

def tG (i : ℕ) (L : List TR) : Option Bool := getT L i fun a => some (ltHf a.v)
theorem tG_ok {i : ℕ} {L : List TR} (h : tG i L = some true) {μ : ℕ → ℂ} (hμ : Mo y μ) {v : List D2} (hv : HoL μ L v) : ¬ 1 / 2 ≤ (v.getD i 0).fst.re := by
  unfold tG at h
  obtain ⟨a, h, H1⟩ := getT_ok h
  exact not_le.mpr (ltHf_ok hμ (H1 μ v hv).v (Option.some.inj h))

section JT

variable {r : A} {μ : ℕ → ℂ}

/-- product of two registers that may be 0 -/
def mulOO (o o' : Option FR) (K : Option FR → Option A) : Option A :=
  match o with
  | none => K none
  | some x => mulO x o' K

theorem mulOO_ok {o o' : Option FR} {K : Option FR → Option A} (h : mulOO o o' K = some r) : ∃ z, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a b : ℂ, HoO μ o a → HoO μ o' b → HoO μ z (a * b) := by
  cases o with
  | none => exact ⟨none, h, fun μ _ a b ha _ => by have e : a = 0 := ha; show a * b = 0; rw [e, zero_mul]⟩
  | some x =>
    obtain ⟨z, hz, H⟩ := mulO_ok (show mulO x o' K = some r from h)
    exact ⟨z, hz, fun μ hμ a b ha hb => H μ hμ a b ha hb⟩

/-- the number `J` -/
def jjT (R Dd N : TR) (K : Option FR → Option A) : Option A :=
  mulO N.v Dd.d2 fun a => mulO Dd.v N.d2 fun b => subO a b fun F2 => mulOO R.d1 F2 fun p => mulO N.v Dd.d1 fun a' => mulO Dd.v N.d1 fun b' => subO a' b' fun F1 => mulOO R.d2 F1 fun p' => subO p p' K

theorem jjT_ok {R Dd N : TR} {K : Option FR → Option A} (h : jjT R Dd N K = some r) : ∃ o, K o = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a d n : D2, HoT μ R a → HoT μ Dd d → HoT μ N n → HoO μ o (JJ a d n) := by
  unfold jjT at h
  obtain ⟨z1, h, H1⟩ := mulO_ok h
  obtain ⟨z2, h, H2⟩ := mulO_ok h
  obtain ⟨z3, h, H3⟩ := subO_ok h
  obtain ⟨z4, h, H4⟩ := mulOO_ok h
  obtain ⟨z5, h, H5⟩ := mulO_ok h
  obtain ⟨z6, h, H6⟩ := mulO_ok h
  obtain ⟨z7, h, H7⟩ := subO_ok h
  obtain ⟨z8, h, H8⟩ := mulOO_ok h
  obtain ⟨z9, h, H9⟩ := subO_ok h
  refine ⟨z9, h, fun μ hμ a d n ha hd hn => ?_⟩
  have g := H9 μ hμ _ _ (H4 μ hμ _ _ ha.d1 (H3 μ hμ _ _ (H1 μ hμ _ _ hn.v hd.d2) (H2 μ hμ _ _ hd.v hn.d2))) (H8 μ hμ _ _ ha.d2 (H7 μ hμ _ _ (H5 μ hμ _ _ hn.v hd.d1) (H6 μ hμ _ _ hd.v hn.d1)))
  have e : JJ a d n = a.snd.1 * (n.fst * d.snd.2 - d.fst * n.snd.2) - a.snd.2 * (n.fst * d.snd.1 - d.fst * n.snd.1) := by unfold JJ; ring
  rw [e]; exact g

/-- one sign pair is dead: the relation is not 0, or `J` is not 0 -/
def pJ (R Dd : TR) (N : (TR → Option Bool) → Option Bool) (K : Option Bool) : Option Bool :=
  bsel (nz R.v) K (N fun N => jjT R Dd N fun o => match o with | none => none | some j => onlyIf (nz j) K)

theorem pJ_ok {R Dd : TR} {N : (TR → Option Bool) → Option Bool} {K : Option Bool} (h : pJ R Dd N K = some true) {P : (ℕ → ℂ) → D2 → Prop}
    (hN : ∀ k, N k = some true → ∃ t, k t = some true ∧ ∀ μ, Mo y μ → ∀ n, P μ n → HoT μ t n) : K = some true ∧ ∀ μ, Mo y μ → ∀ a d n : D2, HoT μ R a → HoT μ Dd d → P μ n → ¬ (a.fst = 0 ∧ JJ a d n = 0) := by
  unfold pJ at h
  cases c : nz R.v with
  | true => rw [c, bsel_t] at h; exact ⟨h, fun μ hμ a d n ha _ _ h0 => nz_ok hμ ha.v c h0.1⟩
  | false =>
    rw [c, bsel_f] at h
    obtain ⟨t, h, H⟩ := hN _ h
    obtain ⟨o, h, H'⟩ := jjT_ok h
    cases o with
    | none => exact absurd h (by simp)
    | some j =>
      obtain ⟨c1, h⟩ := onlyIf_ok (show onlyIf (nz j) K = some true from h)
      exact ⟨h, fun μ hμ a d n ha hd hn h0 => nz_ok hμ (H' μ hμ a d n ha hd (H μ hμ n hn)) c1 h0.2⟩

/-- two sign pairs: `R ± T`, `N ± M` -/
def pJ2 (R T N M Dd : TR) (K : Option Bool) : Option Bool :=
  addT R T fun x => pJ x Dd (addT N M) (subT R T fun x => pJ x Dd (subT N M) K)

theorem pJ2_ok {R T N M Dd : TR} {K : Option Bool} (h : pJ2 R T N M Dd K = some true) : K = some true ∧ ∀ μ, Mo y μ → ∀ a t n m d : D2, HoT μ R a → HoT μ T t → HoT μ N n → HoT μ M m → HoT μ Dd d →
    ¬ ((a + t).fst = 0 ∧ JJ (a + t) d (n + m) = 0) ∧ ¬ ((a - t).fst = 0 ∧ JJ (a - t) d (n - m) = 0) := by
  unfold pJ2 at h
  obtain ⟨x, h, H1⟩ := addT_ok h
  obtain ⟨h, H2⟩ := pJ_ok h (P := fun μ z => ∃ n m, HoT μ N n ∧ HoT μ M m ∧ z = n + m) (fun k hk => by
    obtain ⟨t, hk, H⟩ := addT_ok hk
    exact ⟨t, hk, fun μ hμ z hz => by obtain ⟨n, m, h1, h2, rfl⟩ := hz; exact H μ hμ _ _ h1 h2⟩)
  obtain ⟨x', h, H3⟩ := subT_ok h
  obtain ⟨h, H4⟩ := pJ_ok h (P := fun μ z => ∃ n m, HoT μ N n ∧ HoT μ M m ∧ z = n - m) (fun k hk => by
    obtain ⟨t, hk, H⟩ := subT_ok hk
    exact ⟨t, hk, fun μ hμ z hz => by obtain ⟨n, m, h1, h2, rfl⟩ := hz; exact H μ hμ _ _ h1 h2⟩)
  exact ⟨h, fun μ hμ a t n m d ha ht hn hm hd => ⟨H2 μ hμ _ _ _ (H1 μ hμ _ _ ha ht) hd ⟨n, m, hn, hm, rfl⟩, H4 μ hμ _ _ _ (H3 μ hμ _ _ ha ht) hd ⟨n, m, hn, hm, rfl⟩⟩⟩

/-- **the fold test for all four sign pairs**: places of the three parts of the relation, of the three parts of `N`, and of `D` -/
def tJ (i j k n0 n1 n2 d : ℕ) (L : List TR) : Option Bool :=
  getT L i fun a => getT L j fun b => getT L k fun c => getT L n0 fun u => getT L n1 fun v => getT L n2 fun w => getT L d fun d =>
    addT a b fun p => addT u v fun q => pJ2 p c q w d (subT a b fun p' => subT u v fun q' => pJ2 p' c q' w d (some true))

/-- one sign pair satisfies the relation and `J = 0` -/
def AlJ (a b c u v w d : D2) : Prop := ∃ s s' : Bool, (a + sg2 s * b + sg2 s' * c).fst = 0 ∧ JJ (a + sg2 s * b + sg2 s' * c) d (u + sg2 s * v + sg2 s' * w) = 0

theorem sg2_t (z : D2) : sg2 true * z = z := by
  have : sg2 true = 1 := rfl
  rw [this, one_mul]
theorem sg2_f (z : D2) : sg2 false * z = -z := by
  have : sg2 false = -1 := by
    refine D2.ext rfl ?_ ?_
    · show (0 : ℂ) = -(0 : ℂ); rw [neg_zero]
    · show (0 : ℂ) = -(0 : ℂ); rw [neg_zero]
  rw [this]; ring

theorem tJ_ok {i j k n0 n1 n2 d : ℕ} {L : List TR} (h : tJ i j k n0 n1 n2 d L = some true) {μ : ℕ → ℂ} (hμ : Mo y μ) {v : List D2} (hv : HoL μ L v) :
    ¬ AlJ (v.getD i 0) (v.getD j 0) (v.getD k 0) (v.getD n0 0) (v.getD n1 0) (v.getD n2 0) (v.getD d 0) := by
  unfold tJ at h
  obtain ⟨a, h, A1⟩ := getT_ok h
  obtain ⟨b, h, A2⟩ := getT_ok h
  obtain ⟨c, h, A3⟩ := getT_ok h
  obtain ⟨u, h, A4⟩ := getT_ok h
  obtain ⟨w, h, A5⟩ := getT_ok h
  obtain ⟨z, h, A6⟩ := getT_ok h
  obtain ⟨dd, h, A7⟩ := getT_ok h
  obtain ⟨p, h, B1⟩ := addT_ok h
  obtain ⟨q, h, B2⟩ := addT_ok h
  obtain ⟨h, B3⟩ := pJ2_ok h
  obtain ⟨p', h, B4⟩ := subT_ok h
  obtain ⟨q', h, B5⟩ := subT_ok h
  obtain ⟨-, B6⟩ := pJ2_ok h
  have a1 := A1 μ v hv; have a2 := A2 μ v hv; have a3 := A3 μ v hv; have a4 := A4 μ v hv; have a5 := A5 μ v hv; have a6 := A6 μ v hv; have a7 := A7 μ v hv
  obtain ⟨g1, g2⟩ := B3 μ hμ _ _ _ _ _ (B1 μ hμ _ _ a1 a2) a3 (B2 μ hμ _ _ a4 a5) a6 a7
  obtain ⟨g3, g4⟩ := B6 μ hμ _ _ _ _ _ (B4 μ hμ _ _ a1 a2) a3 (B5 μ hμ _ _ a4 a5) a6 a7
  rintro ⟨s, s', h0⟩
  cases s <;> cases s' <;> simp only [sg2_t, sg2_f, ← sub_eq_add_neg] at h0
  · exact g4 h0
  · exact g3 h0
  · exact g2 h0
  · exact g1 h0

end JT

end K40G

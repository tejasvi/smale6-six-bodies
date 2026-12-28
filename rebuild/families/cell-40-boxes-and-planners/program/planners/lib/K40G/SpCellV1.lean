import K40G.SpBoxV1
import K40W.RootV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

/-!
# `K40G.SpCellV1` (hDiagLead1, 2026-12-23): no datum with `X1 : X2 : X3` near `± 1 : ± 1 : 1` over a box

* `row3F`: `w3` from the row `L`; `hwF`: the heavy weight; **`cls_start`**: the registers of a class at every point of the box, for any register `wf` of `w2` that is right under a condition `P` (`K40W.RgOk`);
* `spB`, **`spAt_of`**: a tree closes a class (`SpAt`); `spAt_four`: a square from its four quarters;
* `voB`, **`spSg_void`**: `1 ± h ± l` too large; **`spSg_tree`**: both charts closed;
* **`spTy_of`**: one condition `P`; **`spBox_of`**: the box, from the four conditions of `K40W.root_cover2`.
-/

namespace K40G

open K40F K40COV K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt RGC.K40B.Chart RGC.K40B.Curve

variable {A : Type}

/-! ## 1. the heavy weight -/

/-- `w3` from the row -/
def row3F (b2 b3 : Bool) (w2 s : FR) (K : FR → Option A) : Option A := runM (bsel b2 SRpm (bsel b3 SRmp SRmm)) [tv w2, tv s] fun L => getT L (bsel b2 3 2) fun w3 => K w3.v

theorem row3F_ok {b2 b3 : Bool} (hb : (b2 && b3) = false) {w2 s : FR} {K : FR → Option A} {r : A} (h : row3F b2 b3 w2 s K = some r) : ∃ z, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ (σ : ℝ) (z2 z3 : ℂ), Ho μ w2 z2 → Ho μ s (σ : ℂ) →
    RowL (kapP σ ^ 2) (Kc b2 σ) (Kc b3 σ) z2 z3 → Ho μ z z3 := by
  unfold row3F at h
  obtain ⟨L, h, F⟩ := runM_ok h
  obtain ⟨w, h, G⟩ := getT_ok h
  refine ⟨w.v, h, fun μ hμ σ z2 z3 g2 gs hL => ?_⟩
  obtain ⟨v', R, k⟩ := F μ hμ _ (List.Forall₂.cons (tv_ok g2) (List.Forall₂.cons (tv_ok gs) List.Forall₂.nil))
  have k' := (G μ v' k).v
  unfold RowL at hL
  have q1 : kapP σ ^ 2 = (1 + Complex.I * (σ : ℂ)) ^ 2 := rfl
  have q2 : Kc true σ = (1 + Complex.I * (σ : ℂ)) ^ 2 := rfl
  have q3 : Kc false σ = (1 - Complex.I * (σ : ℂ)) ^ 2 := rfl
  have cI : (cD 0 0 1 0 0).fst = Complex.I := by rw [cst_ID]; rfl
  have e : (v'.getD (bsel b2 3 2) 0).fst = z3 := by
    cases b2 with
    | true =>
      obtain rfl : b3 = false := by cases b3 <;> simp_all
      obtain ⟨r1, r2, e1, -, o1, -⟩ := SRpm_ex (show Rel SRpm _ v' from R)
      have e1 := congrArg TrivSqZeroExt.fst e1
      rw [q1, q2, q3] at hL
      show (v'.getD 3 0).fst = z3
      rw [o1]
      simp only [fst_mul, fst_add, fst_sub, fst_one, fst_zero, mk2_fst, cI] at e1 ⊢
      linear_combination (-r1.fst) * hL + z3 * e1
    | false =>
      cases b3 with
      | true =>
        obtain ⟨r1, e1, o1, -⟩ := SRmp_ex (show Rel SRmp _ v' from R)
        have e1 := congrArg TrivSqZeroExt.fst e1
        rw [q1, q2, q3] at hL
        show (v'.getD 2 0).fst = z3
        rw [o1]
        simp only [fst_mul, fst_add, fst_sub, fst_one, fst_zero, mk2_fst, cI] at e1 ⊢
        linear_combination (-r1.fst) * hL + z3 * e1
      | false =>
        obtain ⟨r1, e1, o1, -⟩ := SRmm_ex (show Rel SRmm _ v' from R)
        have e1 := congrArg TrivSqZeroExt.fst e1
        rw [q1, q3] at hL
        show (v'.getD 2 0).fst = z3
        rw [o1]
        simp only [fst_mul, fst_add, fst_sub, fst_one, fst_zero, mk2_fst, cI] at e1 ⊢
        linear_combination (-r1.fst) * hL + z3 * e1
  rw [e] at k'; exact k'

/-- the heavy weight: `w2` or `w3` -/
def hwF (c b2 b3 : Bool) (w2 s : FR) (K : FR → Option A) : Option A := bsel c (K w2) (row3F b2 b3 w2 s K)

theorem hwF_ok {c b2 b3 : Bool} (hb : (b2 && b3) = false) {w2 s : FR} {K : FR → Option A} {r : A} (h : hwF c b2 b3 w2 s K = some r) : ∃ z, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ (σ : ℝ) (z2 z3 : ℂ), Ho μ w2 z2 → Ho μ s (σ : ℂ) →
    RowL (kapP σ ^ 2) (Kc b2 σ) (Kc b3 σ) z2 z3 → Ho μ z (cond c z2 z3) := by
  unfold hwF at h
  cases c with
  | true => rw [bsel_t] at h; exact ⟨w2, h, fun _ _ _ _ _ g _ _ => g⟩
  | false => rw [bsel_f] at h; exact row3F_ok hb h

/-- a check of one class: box, weight, registers, rest -/
def clsG (wf : (FR → Option Bool) → Option Bool) (B : MBox) (b2 b3 c sg : Bool) (Z : Kst) (G : FR → SpR → Option Bool) : Bool :=
  isT (boxF B fun x e s => wf fun w2 => hwF c b2 b3 w2 s fun h => spR c sg Z x e h fun N => G h N)

/-- **the registers of a class at every point of the box** -/
theorem cls_start {wf : (FR → Option Bool) → Option Bool} {B : MBox} {b2 b3 c sg : Bool} {Z : Kst} {G : FR → SpR → Option Bool} {P : Cnd} (hb : (b2 && b3) = false) (hrg : RgOk b2 b3 P B wf) (h : clsG wf B b2 b3 c sg Z G = true) :
    ∃ (g : FR) (N : SpR), G g N = some true ∧ ∀ ξ η s : ℝ, B.Mem ξ η s → 0 < ξ → 0 < η → ∀ u2 u3 : ℂ, RowL (kapP s ^ 2) (Kc b2 s) (Kc b3 s) u2 u3 → RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) u2 u3 → P ξ η s u2 → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      ∃ (p : Pnt) (A2 A3 c1 a2 a3 w2 w3 : D2), p.z = ζ ∧ Ho p.mu g (cond c u2 u3) ∧ ClsL c sg Z ξ η (cond c u2 u3) A2 A3 c1 a2 a3 w2 w3 ∧ ∀ t : ℂ, ‖t‖ ≤ 17 / 512 → N.Ok c p.mu ξ η A2 A3 c1 a2 a3 w2 w3 t := by
  unfold clsG at h
  obtain ⟨x, e, σ, h, H1⟩ := boxF_ok (isT_ok h)
  obtain ⟨W, h, H2⟩ := hrg _ _ h
  obtain ⟨g, h, H3⟩ := hwF_ok hb h
  obtain ⟨N, h, H4⟩ := spR_ok h
  refine ⟨g, N, h, fun ξ η s hB hξ hη u2 u3 hL hC hP ζ hζ => ?_⟩
  obtain ⟨p, p0, p1, p2, p3⟩ := MBox.pnt hB hζ
  obtain ⟨k1, k2, k3⟩ := H1 p
  have gw : Ho p.mu W u2 := fun _ => H2 p u2 u3 (by rw [← p3]; exact hL) (by rw [← p1, ← p2]; exact hC) (by rw [← p1, ← p2, ← p3]; exact hP)
  have gh := H3 p.mu p.mo s u2 u3 gw (by rw [p3]; exact k3) hL
  obtain ⟨A2, A3, c1, a2, a3, w2, w3, C, O⟩ := H4 p.mu p.mo ξ η _ hξ hη (by rw [p1]; exact k1) (by rw [p2]; exact k2) gh
  exact ⟨p, A2, A3, c1, a2, a3, w2, w3, p0, gh, C, O⟩

/-! ## 2. the numbers of a datum -/

/-- the squares of the two weights are those of the rows -/
theorem ClsL.vals {c sg : Bool} {Z : Kst} {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) {u2 u3 : ℂ} {A2 A3 c1 a2 a3 w2 w3 : D2} (C : ClsL c sg Z ξ η (cond c u2 u3) A2 A3 c1 a2 a3 w2 w3) (n2 : u2 ≠ 0) (n3 : u3 ≠ 0) (hC : RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) u2 u3) :
    A2.fst = ((ξ ^ 2 : ℝ) : ℂ) ^ 2 / u2 ^ 2 ∧ A3.fst = ((η ^ 2 : ℝ) : ℂ) ^ 2 / u3 ^ 2 := by
  have x0 : ((ξ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hξ.ne')
  have y0 : ((η ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hη.ne')
  unfold RowC at hC
  have c0 := congrArg TrivSqZeroExt.fst C.M.ctr
  have c2 := congrArg TrivSqZeroExt.fst C.M.k2
  have c3 := congrArg TrivSqZeroExt.fst C.M.k3
  rw [fst_add, fst_add, fst_mul, fst_mul, fst_one, mk2_fst, mk2_fst, fst_zero] at c0
  rw [fst_mul, fst_pow, fst_pow, mk2_fst] at c2 c3
  have hh := C.heavy
  obtain ⟨X, hX⟩ : ∃ X, X = ((ξ ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((η ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hX, ← hY] at hC c0; rw [← hX] at c2 x0 ⊢; rw [← hY] at c3 y0 ⊢
  cases c with
  | true =>
    have hh : w2.fst = u2 := hh
    rw [hh] at c2
    have e2 : A2.fst = X ^ 2 / u2 ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 n2)]; exact c2
    refine ⟨e2, ?_⟩
    rw [eq_div_iff (pow_ne_zero 2 n3)]
    refine mul_left_cancel₀ (mul_ne_zero y0 (pow_ne_zero 2 n2)) ?_
    linear_combination (u2 ^ 2 * u3 ^ 2) * c0 - X * u3 ^ 2 * c2 - hC
  | false =>
    have hh : w3.fst = u3 := hh
    rw [hh] at c3
    have e3 : A3.fst = Y ^ 2 / u3 ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 n3)]; exact c3
    refine ⟨?_, e3⟩
    rw [eq_div_iff (pow_ne_zero 2 n2)]
    refine mul_left_cancel₀ (mul_ne_zero x0 (pow_ne_zero 2 n3)) ?_
    linear_combination (u2 ^ 2 * u3 ^ 2) * c0 - Y * u2 ^ 2 * c3 - hC

/-! ## 3. trees -/

/-- **no datum of the class with `R` in the square `n`**: chart `q`, light weight `± l` -/
def SpAt (B : MBox) (b2 b3 : Bool) (P : Cnd) (c sg q : Bool) (Z : Kst) (n : Sq) : Prop :=
  ∀ ξ η s : ℝ, B.Mem ξ η s → 0 < ξ → 0 < η → ∀ u2 u3 : ℂ, RowL (kapP s ^ 2) (Kc b2 s) (Kc b3 s) u2 u3 → RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) u2 u3 → P ξ η s u2 → u2 ≠ 0 → u3 ≠ 0 →
    ∀ l : ℂ, LtZ Z (cond c ((ξ : ℂ) ^ 2) ((η : ℂ) ^ 2)) (cond c ((η : ℂ) ^ 2) ((ξ : ℂ) ^ 2)) (cond c u2 u3) l → ∀ (t R : ℂ) (φ V : ℝ), 0 < φ →
      CubPt (ξ ^ 2) (η ^ 2) (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / u2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / u3 ^ 2) (cond c u2 (sgn sg * l)) (cond c (sgn sg * l) u3) 1 (1 + t * cond q 1 R) (1 + t * cond q R 1) φ V → t ≠ 0 → ‖t‖ ≤ 17 / 512 → ‖R‖ ≤ 1 → n.mem 4 R → False

/-- **the check of a class by a tree** -/
def spB (wf : (FR → Option Bool) → Option Bool) (B : MBox) (b2 b3 c sg q : Bool) (Z : Kst) (n : Sq) (tr : Tr) : Bool := clsG wf B b2 b3 c sg Z fun _ N => some (chk (leafSp c q 4 N) tr n)

theorem spAt_of {wf : (FR → Option Bool) → Option Bool} {B : MBox} {b2 b3 c sg q : Bool} {Z : Kst} {P : Cnd} {n : Sq} {tr : Tr} (hb : (b2 && b3) = false) (hrg : RgOk b2 b3 P B wf) (h : spB wf B b2 b3 c sg q Z n tr = true) : SpAt B b2 b3 P c sg q Z n := by
  obtain ⟨g, N, hN, F⟩ := cls_start hb hrg h
  have hN := Option.some.inj hN
  intro ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl t R φ V hφ D t0 ht hR hn
  refine treeSp_ok (ξ := ξ) (η := η) (φ := φ) (V := V) (t := t) hN hn hR fun ζ hζ => ?_
  obtain ⟨p, A2, A3, c1, a2, a3, w2, w3, p0, -, C, O⟩ := F ξ η s hB hξ hη u2 u3 hL hC hP ζ hζ
  refine ⟨p, A2, A3, c1, a2, a3, w2, w3, p0, O t ht, ⟨hξ, hη, hφ, C.M, ?_, t0⟩⟩
  obtain ⟨v2, v3⟩ := C.vals hξ hη n2 n3 hC
  obtain ⟨l', hl', e'⟩ := C.light
  have el := hl.unique hl'
  have hh := C.heavy
  rw [v2, v3]
  cases c with
  | true => rw [show w2.fst = u2 from hh, show w3.fst = sgn sg * l from by rw [el]; exact e']; exact D
  | false => rw [show w3.fst = u3 from hh, show w2.fst = sgn sg * l from by rw [el]; exact e']; exact D

/-- a square from its four quarters -/
theorem spAt_four {B : MBox} {b2 b3 c sg q : Bool} {Z : Kst} {P : Cnd} {A0 B0 k : ℕ} (h1 : 1 ≤ A0) (h2 : 1 ≤ B0) (a : SpAt B b2 b3 P c sg q Z ⟨2 * A0 - 1, 2 * B0 - 1, k + 1⟩) (b : SpAt B b2 b3 P c sg q Z ⟨2 * A0 + 1, 2 * B0 - 1, k + 1⟩)
    (d : SpAt B b2 b3 P c sg q Z ⟨2 * A0 - 1, 2 * B0 + 1, k + 1⟩) (e : SpAt B b2 b3 P c sg q Z ⟨2 * A0 + 1, 2 * B0 + 1, k + 1⟩) : SpAt B b2 b3 P c sg q Z ⟨A0, B0, k⟩ := by
  intro ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl t R φ V hφ D t0 ht hR hn
  have g1 := half_c h1 hn.1 rfl
  have g2 := half_c h2 hn.2 rfl
  rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
  · exact a ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl t R φ V hφ D t0 ht hR ⟨g1, g2⟩
  · exact d ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl t R φ V hφ D t0 ht hR ⟨g1, g2⟩
  · exact b ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl t R φ V hφ D t0 ht hR ⟨g1, g2⟩
  · exact e ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl t R φ V hφ D t0 ht hR ⟨g1, g2⟩

/-! ## 4. a class with its signs -/

/-- **no datum of the class at the spot**: heavy weight `± h` (`eh`), light weight `± l` (`sg`) -/
def SpSg (B : MBox) (b2 b3 : Bool) (P : Cnd) (c sg : Bool) (Z : Kst) (eh : Bool) : Prop :=
  ∀ ξ η s : ℝ, B.Mem ξ η s → 0 < ξ → 0 < η → ∀ u2 u3 : ℂ, RowL (kapP s ^ 2) (Kc b2 s) (Kc b3 s) u2 u3 → RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) u2 u3 → P ξ η s u2 → u2 ≠ 0 → u3 ≠ 0 →
    ∀ l : ℂ, LtZ Z (cond c ((ξ : ℂ) ^ 2) ((η : ℂ) ^ 2)) (cond c ((η : ℂ) ^ 2) ((ξ : ℂ) ^ 2)) (cond c u2 u3) l → ∀ (X2 X3 : ℂ) (φ V : ℝ), 0 < φ →
      CubPt (ξ ^ 2) (η ^ 2) (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / u2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / u3 ^ 2) (cond c (sgn eh * u2) (sgn sg * l)) (cond c (sgn sg * l) (sgn eh * u3)) 1 X2 X3 φ V → ‖X2 - 1‖ ≤ 17 / 512 → ‖X3 - 1‖ ≤ 17 / 512 → False

theorem sgn_true_mul (z : ℂ) : K40W.sgn true * z = z := by simp [K40W.sgn]
theorem sgn_false_mul (z : ℂ) : K40W.sgn false * z = -z := by simp [K40W.sgn]

/-- **both charts closed** -/
theorem spSg_tree {B : MBox} {b2 b3 c sg : Bool} {Z : Kst} {P : Cnd} (h2 : SpAt B b2 b3 P c sg true Z Sq.root) (h3 : SpAt B b2 b3 P c sg false Z Sq.root) : SpSg B b2 b3 P c sg Z true := by
  intro ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl X2 X3 φ V hφ D m2 m3
  have D' : CubPt (ξ ^ 2) (η ^ 2) (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / u2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / u3 ^ 2) (cond c u2 (sgn sg * l)) (cond c (sgn sg * l) u3) 1 X2 X3 φ V := by
    rw [sgn_true_mul, sgn_true_mul] at D; exact D
  have key : ∀ (q : Bool) (a b : ℂ), a ≠ 0 → ‖a‖ ≤ 17 / 512 → ‖b‖ ≤ ‖a‖ → X2 = 1 + cond q a b → X3 = 1 + cond q b a → SpAt B b2 b3 P c sg q Z Sq.root → False := by
    intro q a b a0 ha hba e2 e3 S
    have hR : ‖b / a‖ ≤ 1 := by rw [norm_div, div_le_one (norm_pos_iff.mpr a0)]; exact hba
    have hb : a * (b / a) = b := by field_simp
    refine S ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl a (b / a) φ V hφ ?_ a0 ha hR (Sq.root_mem ?_ ?_)
    · have q2 : 1 + a * cond q 1 (b / a) = X2 := by rw [e2]; cases q <;> simp only [Bool.cond_true, Bool.cond_false, mul_one, hb]
      have q3 : 1 + a * cond q (b / a) 1 = X3 := by rw [e3]; cases q <;> simp only [Bool.cond_true, Bool.cond_false, mul_one, hb]
      rw [q2, q3]; exact D'
    · refine (Complex.abs_re_le_norm _).trans (hR.trans ?_); norm_num
    · refine (Complex.abs_im_le_norm _).trans (hR.trans ?_); norm_num
  have z2 : X2 - 1 ≠ 0 := fun h => D.d3 (by have : X2 = 1 := by linear_combination h
                                            rw [this]; ring)
  have z3 : X3 - 1 ≠ 0 := fun h => D.d2 (by have : X3 = 1 := by linear_combination h
                                            rw [this]; ring)
  rcases le_total ‖X3 - 1‖ ‖X2 - 1‖ with g | g
  · exact key true (X2 - 1) (X3 - 1) z2 m2 g (by simp only [Bool.cond_true]; ring) (by simp only [Bool.cond_true]; ring) h2
  · exact key false (X3 - 1) (X2 - 1) z3 m3 g (by simp only [Bool.cond_false]; ring) (by simp only [Bool.cond_false]; ring) h3

/-- `|S| > 27/256 (|a| + |b|)` in whole numbers -/
def vdT (S a b : FR) : Bool := Nat.blt (Nat.shiftLeft (Nat.mul 27 (Nat.add (Nat.shiftLeft (tm a.m) b.q) (Nat.shiftLeft (tm b.m) a.q))) S.q) (Nat.shiftLeft (Nat.mul 256 (lo S)) (Nat.add a.q b.q))

theorem vdT_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {S a b : FR} {zS za zb : ℂ} (h : vdT S a b = true) (hS : Ho μ S zS) (ha : Ho μ a za) (hb : Ho μ b zb) : 27 / 256 * (‖za‖ + ‖zb‖) < ‖zS‖ := by
  have h1 : 27 * (tm a.m * 2 ^ b.q + tm b.m * 2 ^ a.q) * 2 ^ S.q < 256 * lo S * 2 ^ (a.q + b.q) := by
    have := Nat.ble_eq.mp (show Nat.ble _ _ = true from h)
    rw [shl, shl, shl, shl] at this; exact this
  have h2 : 27 * ((tm a.m : ℝ) * 2 ^ b.q + (tm b.m : ℝ) * 2 ^ a.q) * 2 ^ S.q < 256 * (lo S : ℝ) * 2 ^ (a.q + b.q) := by exact_mod_cast h1
  have ua := up_div hμ ha; have ub := up_div hμ hb; have lS := lo_div hμ hS
  have e1 : 27 / 256 * ((tm a.m : ℝ) / 2 ^ a.q + (tm b.m : ℝ) / 2 ^ b.q) < (lo S : ℝ) / 2 ^ S.q := by
    have : 27 / 256 * ((tm a.m : ℝ) / 2 ^ a.q + (tm b.m : ℝ) / 2 ^ b.q) = 27 * ((tm a.m : ℝ) * 2 ^ b.q + (tm b.m : ℝ) * 2 ^ a.q) / (256 * 2 ^ (a.q + b.q)) := by rw [pow_add]; field_simp
    rw [this, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc _ < 256 * (lo S : ℝ) * 2 ^ (a.q + b.q) := h2
      _ = _ := by ring
  calc 27 / 256 * (‖za‖ + ‖zb‖) ≤ 27 / 256 * ((tm a.m : ℝ) / 2 ^ a.q + (tm b.m : ℝ) / 2 ^ b.q) := by gcongr
    _ < (lo S : ℝ) / 2 ^ S.q := e1
    _ ≤ ‖zS‖ := lS

/-- near `X2 = X3 = 1` the sum of the weights is small -/
theorem sum_small {w2 w3 X2 X3 : ℂ} (h : 1 + w2 * X2 ^ 3 + w3 * X3 ^ 3 = 0) (m2 : ‖X2 - 1‖ ≤ 17 / 512) (m3 : ‖X3 - 1‖ ≤ 17 / 512) : ‖1 + w2 + w3‖ ≤ 27 / 256 * (‖w2‖ + ‖w3‖) := by
  have cube : ∀ X : ℂ, ‖X - 1‖ ≤ 17 / 512 → ‖X ^ 3 - 1‖ ≤ 27 / 256 := by
    intro X hX
    have e : X ^ 3 - 1 = (X - 1) * (3 + 3 * (X - 1) + (X - 1) ^ 2) := by ring
    rw [e, norm_mul]
    have q : ‖3 + 3 * (X - 1) + (X - 1) ^ 2‖ ≤ 3 + 3 * (17 / 512) + (17 / 512) ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · norm_num
      · rw [norm_mul]; have : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [this]; linarith
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hX 2
    calc _ ≤ 17 / 512 * (3 + 3 * (17 / 512) + (17 / 512) ^ 2) := mul_le_mul hX q (norm_nonneg _) (by norm_num)
      _ ≤ 27 / 256 := by norm_num
  have e : 1 + w2 + w3 = -(w2 * (X2 ^ 3 - 1) + w3 * (X3 ^ 3 - 1)) := by linear_combination h
  rw [e, norm_neg]
  calc _ ≤ ‖w2 * (X2 ^ 3 - 1)‖ + ‖w3 * (X3 ^ 3 - 1)‖ := norm_add_le _ _
    _ ≤ ‖w2‖ * (27 / 256) + ‖w3‖ * (27 / 256) := by rw [norm_mul, norm_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (cube X2 m2) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (cube X3 m3) (norm_nonneg _))
    _ = _ := by ring

/-- **the check that the sum of the weights is too large**: `eh` = sign of the heavy weight -/
def voB (wf : (FR → Option Bool) → Option Bool) (B : MBox) (b2 b3 c sg : Bool) (Z : Kst) (eh : Bool) : Bool :=
  clsG wf B b2 b3 c sg Z fun g N => bsel eh (some (vdT N.S N.w2 N.w3)) (negF g fun g' => addG g' (bsel c N.w3 N.w2) fun a => addG oneF a fun S => some (vdT S N.w2 N.w3))

theorem spSg_void {wf : (FR → Option Bool) → Option Bool} {B : MBox} {b2 b3 c sg : Bool} {Z : Kst} {P : Cnd} {eh : Bool} (hb : (b2 && b3) = false) (hrg : RgOk b2 b3 P B wf) (h : voB wf B b2 b3 c sg Z eh = true) : SpSg B b2 b3 P c sg Z eh := by
  obtain ⟨g, N, hN, F⟩ := cls_start hb hrg h
  intro ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl X2 X3 φ V hφ D m2 m3
  obtain ⟨p, A2, A3, c1, a2, a3, w2, w3, p0, gg, C, O⟩ := F ξ η s hB hξ hη u2 u3 hL hC hP 0 (by rw [norm_zero]; norm_num)
  have O := O 0 (by rw [norm_zero]; norm_num)
  obtain ⟨l', hl', e'⟩ := C.light
  have el := hl.unique hl'
  have hh := C.heavy
  have cub : 1 + cond c (sgn eh * u2) (sgn sg * l) * X2 ^ 3 + cond c (sgn sg * l) (sgn eh * u3) * X3 ^ 3 = 0 := by have := D.cub; rw [one_pow] at this; exact this
  have small := sum_small cub m2 m3
  have ns (e : Bool) (z : ℂ) : ‖sgn e * z‖ = ‖z‖ := by rw [norm_mul, norm_sgn, one_mul]
  have hl2 : (cond c w3 w2).fst = sgn sg * l := by rw [el]; exact e'
  have gl : Ho p.mu (bsel c N.w3 N.w2) (sgn sg * l) := by
    rw [← hl2]
    cases c with
    | true => exact O.hw3
    | false => exact O.hw2
  cases eh with
  | true =>
    rw [bsel_t] at hN
    have k := vdT_ok p.mo (Option.some.inj hN) O.hS O.hw2 O.hw3
    refine absurd small (not_le.mpr ?_)
    cases c with
    | true =>
      have a1 : w2.fst = u2 := hh
      have a2 : w3.fst = sgn sg * l := hl2
      rw [a1, a2] at k
      simp only [Bool.cond_true, sgn_true_mul]; exact k
    | false =>
      have a1 : w3.fst = u3 := hh
      have a2 : w2.fst = sgn sg * l := hl2
      rw [a1, a2] at k
      simp only [Bool.cond_false, sgn_true_mul]; exact k
  | false =>
    rw [bsel_f] at hN
    obtain ⟨g', hN, L1⟩ := neg1 hN
    obtain ⟨a, hN, L2⟩ := add1 hN
    obtain ⟨S, hN, L3⟩ := add1 hN
    have gS := L3 p.mu p.mo _ _ (one1 p.mo) (L2 p.mu p.mo _ _ (L1 p.mu p.mo _ gg) gl)
    have k := vdT_ok p.mo (Option.some.inj hN) gS O.hw2 O.hw3
    refine absurd small (not_le.mpr ?_)
    cases c with
    | true =>
      have a1 : w2.fst = u2 := hh
      have a2 : w3.fst = sgn sg * l := hl2
      rw [a1, a2] at k
      simp only [Bool.cond_true, sgn_false_mul, norm_neg]
      rw [add_assoc]; exact k
    | false =>
      have a1 : w3.fst = u3 := hh
      have a2 : w2.fst = sgn sg * l := hl2
      rw [a1, a2] at k
      simp only [Bool.cond_false, sgn_false_mul, norm_neg]
      rw [add_assoc, add_comm (sgn sg * l) (-u3)]; exact k

/-! ## 5. one condition on `w2`, and the box -/

/-- **no datum near `± 1 : ± 1 : 1` under the condition `P`** -/
def SpTy (B : MBox) (b2 b3 : Bool) (P : Cnd) : Prop :=
  ∀ ξ η s : ℝ, B.Mem ξ η s → 0 < ξ → 0 < η → ∀ u2 u3 : ℂ, RowL (kapP s ^ 2) (Kc b2 s) (Kc b3 s) u2 u3 → RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) u2 u3 → P ξ η s u2 → u2 ≠ 0 → u3 ≠ 0 →
    ∀ (e2 e3 : Bool) (X2 X3 : ℂ) (φ V : ℝ), 0 < φ → CubPt (ξ ^ 2) (η ^ 2) (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / u2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / u3 ^ 2) (sgn e2 * u2) (sgn e3 * u3) 1 X2 X3 φ V → ‖X2 - 1‖ ≤ 17 / 512 → ‖X3 - 1‖ ≤ 17 / 512 → False

/-- **one condition closed**: the four sign cases; `hG` = any check of the class (it shows that `l` exists) -/
theorem spTy_of {wf : (FR → Option Bool) → Option Bool} {B : MBox} {b2 b3 c sg0 : Bool} {Z : Kst} {P : Cnd} {G : FR → SpR → Option Bool} (hb : (b2 && b3) = false) (hrg : RgOk b2 b3 P B wf) (hG : clsG wf B b2 b3 c sg0 Z G = true)
    (h : ∀ sg eh : Bool, SpSg B b2 b3 P c sg Z eh) : SpTy B b2 b3 P := by
  obtain ⟨g, N, _, F⟩ := cls_start hb hrg hG
  intro ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 e2 e3 X2 X3 φ V hφ D m2 m3
  obtain ⟨p, A2, A3, c1, a2, a3, w2, w3, p0, -, C, -⟩ := F ξ η s hB hξ hη u2 u3 hL hC hP 0 (by rw [norm_zero]; norm_num)
  obtain ⟨v2, v3⟩ := C.vals hξ hη n2 n3 hC
  obtain ⟨l, hl, e'⟩ := C.light
  have k2 := congrArg TrivSqZeroExt.fst C.M.k2
  have k3 := congrArg TrivSqZeroExt.fst C.M.k3
  rw [fst_mul, fst_pow, fst_pow, mk2_fst] at k2 k3
  have x0 : ((ξ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hξ.ne')
  have y0 : ((η ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hη.ne')
  have s1 : sgn sg0 ^ 2 = 1 := sgn_sq sg0
  cases c with
  | true =>
    have e' : w3.fst = sgn sg0 * l := e'
    obtain ⟨e0, h0⟩ : ∃ e0 : Bool, u3 = sgn e0 * l := by
      refine eq_sgn_of_sq (mul_left_cancel₀ (a := ((η ^ 2 : ℝ) : ℂ) ^ 2 / u3 ^ 2) (div_ne_zero (pow_ne_zero 2 y0) (pow_ne_zero 2 n3)) ?_)
      rw [v3, e'] at k3
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 n3)]
      linear_combination -k3 + (((η ^ 2 : ℝ) : ℂ) ^ 2 / u3 ^ 2) * l ^ 2 * s1
    refine h (e3 == e0) e2 ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl X2 X3 φ V hφ ?_ m2 m3
    have q : sgn (e3 == e0) * l = sgn e3 * u3 := by rw [sgn_beq, mul_assoc, ← h0]
    simp only [Bool.cond_true]; rw [q]; exact D
  | false =>
    have e' : w2.fst = sgn sg0 * l := e'
    obtain ⟨e0, h0⟩ : ∃ e0 : Bool, u2 = sgn e0 * l := by
      refine eq_sgn_of_sq (mul_left_cancel₀ (a := ((ξ ^ 2 : ℝ) : ℂ) ^ 2 / u2 ^ 2) (div_ne_zero (pow_ne_zero 2 x0) (pow_ne_zero 2 n2)) ?_)
      rw [v2, e'] at k2
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 n2)]
      linear_combination -k2 + (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / u2 ^ 2) * l ^ 2 * s1
    refine h (e2 == e0) e3 ξ η s hB hξ hη u2 u3 hL hC hP n2 n3 l hl X2 X3 φ V hφ ?_ m2 m3
    have q : sgn (e2 == e0) * l = sgn e2 * u2 := by rw [sgn_beq, mul_assoc, ← h0]
    simp only [Bool.cond_false]; rw [q]; exact D

/-- **the box** from the four conditions of `K40W.root_cover2` -/
def SpBox (B : MBox) (b2 b3 : Bool) : Prop := SpTy B b2 b3 fun _ _ _ _ => True

theorem spBox_of {B : MBox} {b2 b3 : Bool} (h : ∀ q : Fin 4, SpTy B b2 b3 (rtQ b2 b3 q)) : SpBox B b2 b3 := by
  intro ξ η s hB hξ hη u2 u3 hL hC _ n2 n3
  obtain ⟨q, hq⟩ := root_cover2 hξ hη n2 n3 hL hC
  exact h q ξ η s hB hξ hη u2 u3 hL hC hq n2 n3

end K40G

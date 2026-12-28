import Mathlib
import KE
import PTMDigitFacts_v1
import PTMKillSound_v1

set_option autoImplicit false

/-!
# KES1.lean: soundness of the real models, part 1

`Hd z X x`: the model `X` holds the real number `x` at the point `z` of the unit cube: `X.P` packs whole coefficients `c`, `sum |c| ≤ X.L`,
`|x - (sum c a z^a) / 2^40| ≤ X.e / 2^40`. All operations without roots, from the digit lemmas of the engine `PTM`.
-/

namespace KS

open PTM PT Finset

/-! ## The layout -/

theorem LY_ok : layOK LY = true := by decide +kernel

/-- the layout for the semantics: slots of 112 bits, scale 40, exponents of total degree at most 4 -/
def LL : SL 3 := ⟨112, 40, fun _ => 9, Kset 3 4⟩

theorem LY_facts : DigitFacts LY LL (dataRange (fun _ : Fin 3 => 9) LY.NKpos) :=
  digitFacts_of_layOK LY LY_ok (by decide) (by decide)

theorem part0_P : (part LY 0).P = 0 := by decide +kernel
theorem part0_ks : (part LY 0).ks = 0 := by decide +kernel
theorem part0_drop : (part LY 0).drop = 0 := by decide +kernel
theorem l1N0 : l1N LY 0 = 0 := by decide +kernel
theorem LY_HALF : LY.HALF = 2 ^ 111 := by decide +kernel
theorem LY_ONE : LY.ONE = 2 ^ 40 := by decide +kernel

/-! ## The meaning of a model -/

/-- value of the packed polynomial at `z` -/
noncomputable def rv (c : (Fin 3 → ℕ) → ℤ) (z : Fin 3 → ℝ) : ℝ := (∑ a ∈ LL.K, (c a : ℝ) * ∏ i, z i ^ a i) / 2 ^ 40

/-- the model `X` holds the number `x` at the point `z` -/
def Hd (z : Fin 3 → ℝ) (X : RM) (x : ℝ) : Prop :=
  ∃ c : (Fin 3 → ℕ) → ℤ, X.P = kron LL.s LL.Dv LL.K c ∧ ∑ a ∈ LL.K, (c a).natAbs ≤ X.L ∧ |x - rv c z| ≤ (X.e : ℝ) / 2 ^ 40

/-- the complex model with imaginary part 0 -/
def toCM (X : RM) : CM := ⟨X.P, 0, X.L, X.e⟩
/-- the base point of the engine -/
noncomputable def bp (z : Fin 3 → ℝ) : ℕ → ℂ := fun i => if h : i < 3 then ((z ⟨i, h⟩ : ℝ) : ℂ) else 0

theorem bp_im (z : Fin 3 → ℝ) : ∀ i < 3, (bp z i).im = 0 := by
  intro i hi; simp [bp, hi]

theorem bp_re (z : Fin 3 → ℝ) (i : Fin 3) : (bp z i).re = z i := by
  simp [bp, i.isLt]

theorem bp_PD {z : Fin 3 → ℝ} (hz : ∀ i, |z i| ≤ 1) : ({bp z} : Set (ℕ → ℂ)) ⊆ PD 3 := by
  rintro b rfl i hi
  have e : bp z i = ((z ⟨i, hi⟩ : ℝ) : ℂ) := dif_pos hi
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact hz _

theorem monoV_bp (a : Fin 3 → ℕ) (z : Fin 3 → ℝ) : monoV a (bp z) = ((∏ i, z i ^ a i : ℝ) : ℂ) := by
  rw [Kill.monoV_real a (bp_im z)]
  exact congrArg Complex.ofReal (Finset.prod_congr rfl (fun i _ => by rw [bp_re]))

theorem pval_re (cr ci : (Fin 3 → ℕ) → ℤ) (z : Fin 3 → ℝ) : (pval LL.SC LL.K cr ci (bp z)).re = rv cr z := by
  have e : pval LL.SC LL.K cr ci (bp z) = ((rv cr z : ℝ) : ℂ) + ((rv ci z : ℝ) : ℂ) * Complex.I := by
    unfold pval rv
    push_cast
    rw [div_mul_eq_mul_div, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    show _ / (2 : ℂ) ^ 40 = _
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [monoV_bp]
    unfold cz
    push_cast
    ring
  rw [e]
  simp

theorem pval_real (cr : (Fin 3 → ℕ) → ℤ) (z : Fin 3 → ℝ) : pval LL.SC LL.K cr (fun _ => 0) (bp z) = ((rv cr z : ℝ) : ℂ) := by
  unfold pval rv
  push_cast
  show _ / (2 : ℂ) ^ 40 = _
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [monoV_bp]
  unfold cz
  push_cast
  ring

theorem Hd_iff (z : Fin 3 → ℝ) (X : RM) (x : ℝ) : Hd z X x ↔ Holds LL {bp z} (toCM X) (fun _ => (x : ℂ)) := by
  constructor
  · rintro ⟨c, h1, h2, h3⟩
    refine ⟨c, fun _ => 0, h1, ?_, ?_, ?_⟩
    · simp [toCM, kron]
    · simpa [l1G, toCM] using h2
    · rintro b rfl
      rw [pval_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact h3
  · rintro ⟨cr, ci, h1, -, h3, h4⟩
    refine ⟨cr, h1, ?_, ?_⟩
    · refine le_trans (Finset.sum_le_sum fun a _ => ?_) h3
      exact Nat.le_add_right _ _
    · have h5 := h4 (bp z) rfl
      have h6 : x - rv cr z = ((x : ℂ) - pval LL.SC LL.K cr ci (bp z)).re := by rw [Complex.sub_re, pval_re, Complex.ofReal_re]
      rw [h6]
      exact le_trans (Complex.abs_re_le_norm _) h5

/-! ## Linear operations -/

theorem Hd.congr {z : Fin 3 → ℝ} {X : RM} {x y : ℝ} (h : Hd z X x) (e : x = y) : Hd z X y := e ▸ h

/-- only the packed polynomial and the bound of the norm matter -/
theorem Hd.widen {z : Fin 3 → ℝ} {X Y : RM} {x y : ℝ} (h : Hd z X x) (hP : Y.P = X.P) (hL : X.L ≤ Y.L)
    (he : |y - x| + (X.e : ℝ) / 2 ^ 40 ≤ (Y.e : ℝ) / 2 ^ 40) : Hd z Y y := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨c, hP.trans h1, h2.trans hL, ?_⟩
  calc |y - rv c z| = |(y - x) + (x - rv c z)| := by ring_nf
    _ ≤ |y - x| + |x - rv c z| := abs_add_le _ _
    _ ≤ |y - x| + (X.e : ℝ) / 2 ^ 40 := by linarith
    _ ≤ _ := he

theorem Hd.flag {z : Fin 3 → ℝ} {X : RM} {x : ℝ} (h : Hd z X x) (b : Bool) : Hd z ⟨X.P, X.L, X.e, b⟩ x := h

/-- a model without its remainder holds the value of its polynomial -/
theorem Hd.drop {z : Fin 3 → ℝ} {X : RM} {x : ℝ} (h : Hd z X x) : ∃ y, Hd z (RM.drop X) y := by
  obtain ⟨c, h1, h2, -⟩ := h
  exact ⟨rv c z, c, h1, h2, by simp [RM.drop]⟩

theorem Hd.abs_le {z : Fin 3 → ℝ} (hz : ∀ i, |z i| ≤ 1) {X : RM} {x : ℝ} (h : Hd z X x) : |x| ≤ ((X.L : ℝ) + X.e) / 2 ^ 40 := by
  have h1 := hi_spec ((Hd_iff z X x).mp h) (bp_PD hz) (bp z) rfl
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  simp [hi, toCM, LL]

theorem Hd.add {z : Fin 3 → ℝ} {A B : RM} {x y : ℝ} (ha : Hd z A x) (hb : Hd z B y) : Hd z (RM.add A B) (x + y) := by
  rw [Hd_iff] at ha hb ⊢
  have h := holds_add ha hb
  have e : PTM.add (toCM A) (toCM B) = toCM (RM.add A B) := rfl
  rw [e] at h
  simpa using h

theorem Hd.neg {z : Fin 3 → ℝ} {A : RM} {x : ℝ} (ha : Hd z A x) : Hd z (RM.neg A) (-x) := by
  rw [Hd_iff] at ha ⊢
  have h := holds_neg ha
  have e : PTM.neg (toCM A) = toCM (RM.neg A) := rfl
  rw [e] at h
  simpa using h

theorem Hd.sub {z : Fin 3 → ℝ} {A B : RM} {x y : ℝ} (ha : Hd z A x) (hb : Hd z B y) : Hd z (RM.sub A B) (x - y) := by
  rw [Hd_iff] at ha hb ⊢
  have h := holds_sub ha hb
  have e : PTM.sub (toCM A) (toCM B) = toCM (RM.sub A B) := rfl
  rw [e] at h
  simpa using h

theorem Hd.smul {z : Fin 3 → ℝ} {A : RM} {x : ℝ} (n : ℤ) (ha : Hd z A x) : Hd z (RM.smul n A) ((n : ℝ) * x) := by
  rw [Hd_iff] at ha ⊢
  have h := holds_smul n ha
  have e : PTM.smul n (toCM A) = toCM (RM.smul n A) := by
    simp only [PTM.smul, toCM, RM.smul, imul_eq, mul_zero]
  rw [e] at h
  simpa using h

theorem Hd.cst (z : Fin 3 → ℝ) (c : ℤ) : Hd z (RM.cst c) ((c : ℝ) / 2 ^ 40) := by
  rw [Hd_iff]
  have h := holds_cst LY_facts {bp z} c 0
  have e : PTM.cst c 0 = toCM (RM.cst c) := rfl
  rw [e] at h
  simpa [LL] using h

theorem Hd.one (z : Fin 3 → ℝ) : Hd z RM.one 1 := by
  have h := Hd.cst z (Int.ofNat LY.ONE)
  refine (Hd.congr h ?_ : Hd z (RM.cst (Int.ofNat LY.ONE)) 1)
  rw [LY_ONE]
  norm_num

theorem Hd.num {z : Fin 3 → ℝ} (n : ℤ) (k : ℕ) (hok : (RM.num n k).ok = true) : Hd z (RM.num n k) ((n : ℝ) / 2 ^ k) := by
  have hk : k ≤ 40 := Nat.le_of_ble_eq_true hok
  have h := Hd.cst z (imul n (Int.ofNat (Nat.shiftLeft 1 (Nat.sub 40 k))))
  have e : ((imul n (Int.ofNat (Nat.shiftLeft 1 (Nat.sub 40 k))) : ℤ) : ℝ) / 2 ^ 40 = (n : ℝ) / 2 ^ k := by
    rw [imul_eq]
    have e1 : (Int.ofNat (Nat.shiftLeft 1 (Nat.sub 40 k)) : ℤ) = 2 ^ (40 - k) := by
      rw [Int.ofNat_eq_natCast, show Nat.shiftLeft 1 (Nat.sub 40 k) = 1 <<< (40 - k) from rfl, Nat.one_shiftLeft]
      push_cast
      rfl
    rw [e1]
    push_cast
    have e2 : (2 : ℝ) ^ 40 = 2 ^ (40 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    rw [e2]
    have h1 : (2 : ℝ) ^ (40 - k) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  exact (h.congr e)

/-- the coordinate `(c + h z_i) / 2^40` of a box -/
theorem Hd.var (z : Fin 3 → ℝ) (i : Fin 3) (c : ℤ) (h : ℕ) : Hd z (RM.var i c h) (((c : ℝ) + h * z i) / 2 ^ 40) := by
  have h1 := (Hd_iff z _ _).mp (Hd.cst z c)
  obtain ⟨k1, k2, k3, k4⟩ := single_ghost (L := LL) (LY_facts.hE i) (h : ℤ) 0
  have h2 : Holds LL {bp z} ⟨Int.ofNat (Nat.shiftLeft h (LY.VSH.getD i 0)), 0, h, 0⟩ (fun _ => (((h : ℝ) * z i / 2 ^ 40 : ℝ) : ℂ)) := by
    refine ⟨fun g => if g = Pi.single i 1 then (h : ℤ) else 0, fun g => if g = Pi.single i 1 then 0 else 0, ?_, ?_, ?_, ?_⟩
    · show Int.ofNat (Nat.shiftLeft h (LY.VSH.getD i 0)) = _
      rw [k1, LY_facts.hVSH i, Int.ofNat_eq_natCast, show Nat.shiftLeft h (LL.s * idx LL.Dv (Pi.single i 1)) =
        h * 2 ^ (LL.s * idx LL.Dv (Pi.single i 1)) from Nat.shiftLeft_eq _ _]
      push_cast
      rfl
    · show (0 : ℤ) = _
      rw [k2, zero_mul]
    · show _ ≤ h
      rw [k3]
      simp
    · rintro b rfl
      rw [k4, monoV_single]
      have e : cz (h : ℤ) 0 * bp z i / 2 ^ LL.SC - (((h : ℝ) * z i / 2 ^ 40 : ℝ) : ℂ) = 0 := by
        have e3 : bp z i = ((z i : ℝ) : ℂ) := by simp [bp, i.isLt]
        rw [e3]
        simp [cz, LL]
      rw [← norm_neg, neg_sub, e, norm_zero]
      positivity
  have h3 := holds_add h1 h2
  rw [Hd_iff]
  have e : PTM.add (toCM (RM.cst c)) ⟨Int.ofNat (Nat.shiftLeft h (LY.VSH.getD i 0)), 0, h, 0⟩ = toCM (RM.var i c h) := rfl
  rw [e] at h3
  convert h3 using 2
  push_cast
  ring

/-! ## Products and norms -/

theorem toCM_mul (a b : RM) : (PTM.mul LY (toCM a) (toCM b)).1 = toCM (RM.mul a b) := by
  have e1 : isub (imul b.P (iadd a.P 0)) (imul 0 (iadd b.P 0)) = imul a.P b.P := by
    simp only [isub_eq, imul_eq, iadd_eq]; ring
  have e2 : iadd (imul b.P (iadd a.P 0)) (imul a.P (isub 0 b.P)) = 0 := by
    simp only [isub_eq, imul_eq, iadd_eq]; ring
  simp only [PTM.mul, toCM, e1, e2, RM.mul, RM.mulR, part0_P, part0_ks, part0_drop]
  rfl

theorem Hd.mul {z : Fin 3 → ℝ} (hz : ∀ i, |z i| ≤ 1) {A B : RM} {x y : ℝ} (ha : Hd z A x) (hb : Hd z B y)
    (hok : (RM.mul A B).ok = true) : Hd z (RM.mul A B) (x * y) := by
  have hg : Nat.blt (Nat.mul (Nat.succ A.L) (Nat.succ B.L)) LY.HALF = true := by
    have h : (and (and A.ok B.ok) (Nat.blt (Nat.mul (Nat.succ A.L) (Nat.succ B.L)) LY.HALF)) = true := hok
    exact (Bool.and_eq_true _ _ ▸ h).2
  rw [Hd_iff] at ha hb ⊢
  have h := holds_mul LY_facts (bp_PD hz) ha hb hg
  rw [toCM_mul] at h
  simpa using h

theorem Hd.nrm {z : Fin 3 → ℝ} {A : RM} {x : ℝ} (ha : Hd z A x) (hok : (RM.nrm A).ok = true) : Hd z (RM.nrm A) x := by
  have hg : Nat.blt A.L LY.HALF = true := by
    have h : (and A.ok (Nat.blt A.L LY.HALF)) = true := hok
    exact (Bool.and_eq_true _ _ ▸ h).2
  rw [Hd_iff] at ha ⊢
  have h := holds_norm LY_facts ha (show (norm LY (toCM A)).2 = true from hg)
  have e : (norm LY (toCM A)).1 = toCM (RM.nrm A) := by
    simp only [PTM.norm, toCM, RM.nrm, l1N0]
    rfl
  rw [e] at h
  exact h

/-! ## The constant coefficient -/

/-- the value is within the rest of the norm of the constant coefficient -/
theorem Hd.near {z : Fin 3 → ℝ} (hz : ∀ i, |z i| ≤ 1) {A : RM} {x : ℝ} (ha : Hd z A x) (hL : A.L < LY.HALF) :
    |x * 2 ^ 40 - (dig0 LY A.P : ℝ)| + |(dig0 LY A.P : ℝ)| ≤ (A.L : ℝ) + A.e := by
  obtain ⟨c, h1, h2, h3⟩ := ha
  rw [LY_HALF] at hL
  have h4 : dig0 LY A.P = c 0 := Kill.dig0_ghost LY_facts h1 (by show _ < 2 ^ 111; omega)
  rw [h4]
  have h0 : (0 : Fin 3 → ℕ) ∈ LL.K := LY_facts.h0
  have h5 : rv c z * 2 ^ 40 = (c 0 : ℝ) + ∑ a ∈ LL.K.erase 0, (c a : ℝ) * ∏ i, z i ^ a i := by
    unfold rv
    rw [div_mul_cancel₀ _ (by positivity), ← Finset.add_sum_erase _ _ h0]
    simp
  have h6 : |∑ a ∈ LL.K.erase 0, (c a : ℝ) * ∏ i, z i ^ a i| ≤ ∑ a ∈ LL.K.erase 0, ((c a).natAbs : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, Finset.abs_prod]
    have h7 : ∏ i, |z i ^ a i| ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hz i)
    have h8 : |(c a : ℝ)| = ((c a).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h8]
    nlinarith [Nat.cast_nonneg (α := ℝ) (c a).natAbs]
  have h9 : ((c 0).natAbs : ℝ) + ∑ a ∈ LL.K.erase 0, ((c a).natAbs : ℝ) ≤ A.L := by
    have h10 := Finset.add_sum_erase LL.K (fun a => (c a).natAbs) h0
    have h11 : (((c 0).natAbs + ∑ a ∈ LL.K.erase 0, (c a).natAbs : ℕ) : ℝ) ≤ (A.L : ℝ) := by
      exact_mod_cast (le_of_eq h10).trans h2
    push_cast at h11
    simpa using h11
  have h12 : |(c 0 : ℝ)| = ((c 0).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h13 : |x * 2 ^ 40 - rv c z * 2 ^ 40| ≤ (A.e : ℝ) := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 ^ 40)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have h14 : |x * 2 ^ 40 - (c 0 : ℝ)| ≤ (A.e : ℝ) + ∑ a ∈ LL.K.erase 0, ((c a).natAbs : ℝ) := by
    calc |x * 2 ^ 40 - (c 0 : ℝ)| = |(x * 2 ^ 40 - rv c z * 2 ^ 40) + (rv c z * 2 ^ 40 - c 0)| := by ring_nf
      _ ≤ |x * 2 ^ 40 - rv c z * 2 ^ 40| + |rv c z * 2 ^ 40 - c 0| := abs_add_le _ _
      _ ≤ _ := by
        have h15 : rv c z * 2 ^ 40 - c 0 = ∑ a ∈ LL.K.erase 0, (c a : ℝ) * ∏ i, z i ^ a i := by rw [h5]; ring
        rw [h15]
        exact add_le_add h13 h6
  rw [h12]
  linarith

theorem pos_sound {z : Fin 3 → ℝ} (hz : ∀ i, |z i| ≤ 1) {A : RM} {x : ℝ} (ha : A.ok = true → Hd z A x) (h : RM.pos A = true) : 0 < x := by
  have h' : (and A.ok (and (Nat.blt A.L LY.HALF) (Nat.blt (Nat.add A.L A.e) (toN (imul 2 (dig0 LY A.P)))))) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  have h4 := (ha h1).near hz (by simpa using h2)
  have h5 : A.L + A.e < (2 * dig0 LY A.P).toNat := by simpa [toN_eq, imul_eq] using h3
  have h6 : ((A.L + A.e : ℕ) : ℤ) < 2 * dig0 LY A.P := by omega
  have h7 : ((A.L : ℝ) + A.e) < 2 * (dig0 LY A.P : ℝ) := by exact_mod_cast h6
  have h8 := neg_abs_le (x * 2 ^ 40 - (dig0 LY A.P : ℝ))
  have h9 := le_abs_self (dig0 LY A.P : ℝ)
  have h10 : 0 < x * 2 ^ 40 := by linarith
  exact (mul_pos_iff_of_pos_right (by positivity)).mp h10

theorem ng_sound {z : Fin 3 → ℝ} (hz : ∀ i, |z i| ≤ 1) {A : RM} {x : ℝ} (ha : A.ok = true → Hd z A x) (h : RM.ng A = true) : x < 0 := by
  have := pos_sound hz (A := RM.neg A) (x := -x) (fun ho => (ha ho).neg) h
  linarith

end KS

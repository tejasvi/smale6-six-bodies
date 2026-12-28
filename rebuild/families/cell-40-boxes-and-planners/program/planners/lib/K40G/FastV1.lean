import K40G.KstV1

set_option autoImplicit false

/-! # `K40G.FastV1` (hDiagLead1, 2026-12-23): for unrolled programs: the relations over the complex numbers in `D2`, and the tests with their meaning on numbers -/

namespace K40G

open K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

/-- a complex number in `D2` -/
noncomputable def cC (z : ℂ) : D2 := mk2 z 0 0
noncomputable def cCH : ℂ →+* D2 := TrivSqZeroExt.inlHom ℂ (ℂ × ℂ)
theorem cCH_eq (z : ℂ) : cCH z = cC z := rfl

theorem getD_map_cC (v : List ℂ) (i : ℕ) : (v.map cC).getD i 0 = cC (v.getD i 0) := by
  induction v generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

/-- **relations over the complex numbers are relations in `D2`** -/
theorem RelC.inl {P : List Op} : ∀ {v v' : List ℂ}, RelC P v v' → Rel P (v.map cC) (v'.map cC) := by
  induction P with
  | nil => intro v v' h; exact congrArg _ (h : v' = v)
  | cons o P ih =>
    intro v v' h
    obtain ⟨z, h1, h2⟩ := h
    refine ⟨cC z, ?_, ih h2⟩
    have g (i : ℕ) := getD_map_cC v i
    have k {a b : ℂ} (e : a = b) : cCH a = cCH b := congrArg cCH e
    cases o with
    | cst a1 a2 b1 b2 q => exact k h1
    | add i j => show cC z = _ + _; rw [g, g, ← cCH_eq, ← cCH_eq, ← cCH_eq, ← map_add]; exact k h1
    | sub i j => show cC z = _ - _; rw [g, g, ← cCH_eq, ← cCH_eq, ← cCH_eq, ← map_sub]; exact k h1
    | mul i j => show cC z = _ * _; rw [g, g, ← cCH_eq, ← cCH_eq, ← cCH_eq, ← map_mul]; exact k h1
    | hlf i e => show cC z * (2 : D2) ^ e = _; rw [g, ← cCH_eq, ← cCH_eq]; have := k h1; rw [map_mul, map_pow, map_ofNat] at this; exact this
    | inv i => show cC z * _ = 1; rw [g, ← cCH_eq, ← cCH_eq, ← map_mul]; exact (k h1).trans (map_one _)
    | isq i => show cC z ^ 2 * _ = 1; rw [g, ← cCH_eq, ← cCH_eq, ← map_pow, ← map_mul]; exact (k h1).trans (map_one _)
    | isp i => refine ⟨?_, h1.2⟩; rw [g, ← cCH_eq, ← cCH_eq, ← map_pow, ← map_mul]; exact (k h1.1).trans (map_one _)
    | cbr i => show cC z ^ 3 = _; rw [g, ← cCH_eq, ← cCH_eq, ← map_pow]; exact k h1
    | cbp i => refine ⟨?_, h1.2⟩; rw [g, ← cCH_eq, ← cCH_eq, ← map_pow]; exact k h1.1

/-- the test on four sums -/
theorem p4_al {μ : ℕ → ℂ} (hμ : Mo y μ) {a b c : FR} {x y' z : ℂ} (h : p4 a b c = some true) (ha : Ho μ a x) (hb : Ho μ b y') (hc : Ho μ c z) : ¬ AlT (cC x) (cC y') (cC z) := by
  rintro ⟨s, s', h0⟩
  refine p4_ok hμ h ha hb hc s s' ?_
  rw [fst_add, fst_add, fst_mul, fst_mul] at h0
  exact h0

/-- the fold test on seven registers -/
def j7 (a b c u v w d : TR) : Option Bool := addT a b fun p => addT u v fun q => pJ2 p c q w d (subT a b fun p' => subT u v fun q' => pJ2 p' c q' w d (some true))

theorem j7_ok {a b c u v w d : TR} (h : j7 a b c u v w d = some true) {μ : ℕ → ℂ} (hμ : Mo y μ) {za zb zc zu zv zw zd : D2} (ha : HoT μ a za) (hb : HoT μ b zb) (hc : HoT μ c zc) (hu : HoT μ u zu) (hv : HoT μ v zv) (hw : HoT μ w zw)
    (hd : HoT μ d zd) : ¬ AlJ za zb zc zu zv zw zd :=
  tJ_ok (i := 0) (j := 1) (k := 2) (n0 := 3) (n1 := 4) (n2 := 5) (d := 6) (L := [a, b, c, u, v, w, d]) h hμ (v := [za, zb, zc, zu, zv, zw, zd])
    (List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc (List.Forall₂.cons hu (List.Forall₂.cons hv (List.Forall₂.cons hw (List.Forall₂.cons hd List.Forall₂.nil)))))))

/-- two numbers are not 0 -/
theorem e2_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {a b : FR} {x x' : ℂ} (h : onlyIf (nz a) (onlyIf (nz b) (some true)) = some true) (ha : Ho μ a x) (hb : Ho μ b x') : ¬ ((cC x).fst = 0 ∨ (cC x').fst = 0) := by
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, -⟩ := onlyIf_ok h
  rintro (h0 | h0)
  · exact nz_ok hμ ha c1 h0
  · exact nz_ok hμ hb c2 h0

theorem g1_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {a : FR} {x : ℂ} (h : some (ltHf a) = some true) (ha : Ho μ a x) : ¬ 1 / 2 ≤ (cC x).fst.re := not_le.mpr (ltHf_ok hμ ha (Option.some.inj h))

/-- a program on the register of the unknown: what it says on a square -/
theorem runF_ok {sh : ℕ} {F : FR → Option Bool} {n : Sq} (h : isT (sqR sh n F) = true) {u : ℂ} (hu : n.mem sh u) : ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ ∃ z : FR, F z = some true ∧ ∀ p : Pnt, p.z = ζ → Ho p.mu z u := by
  obtain ⟨z, h, H⟩ := sqR_ok (isT_ok h)
  obtain ⟨ζ, h1, h2⟩ := H u hu
  exact ⟨ζ, h1, z, h, h2⟩

end K40G

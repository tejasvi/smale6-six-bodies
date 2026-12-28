import SPS13LO.CornerSysK

set_option autoImplicit false

/-!
# SPS13LO.CornerCert0K (sps13lo, 2026-12-11): KILL-FREE scaled a2-chart records (existence + uniqueness only)

For roots whose kill comes from an external region lemma (the ESCAPER: rgC1h1inf's analytic T_W; t85b's generic kill trees need leaves of
2^-13 .. 2^-14 there), a record carries only the packed Krawczyk check:
* `rgOKK0 k W1 W2 S P = divK && kcheckK` on `rgDK k W1 W2 S P` (SPS13LO.CornerSysK; the code fields are ignored);
* **`CertAOK0 c`**: for every admissible `q`, a unique root of the seven chart rows `FA` in the box (CertAOK without its kill clause);
* **`rgOKK0_sound`**: `rgOKK0 k W1 W2 S P = true → CertAOK0 (rgCertK k W1 W2 S P)` (true a2 coordinates, as CornerSysK).
-/

namespace SPS13LO.CornerK

open HA1.GK HA1.GK.TM2 L8B.F1.Iv TM2GK.RGC TM2GK.RGL TM2GK.RGB SPS13LO.CornerA

/-- the consumed Prop of a kill-free record: existence and uniqueness of the chart root in the box -/
def CertAOK0 (c : CertA) : Prop :=
  ∀ q : Nat → ℝ, c.qOK q →
    ∃ w : Nat → ℂ, c.inBox q w ∧ c.rows q w ∧ ∀ w' : Nat → ℂ, c.inBox q w' → c.rows q w' → ∀ j < 7, w' j = w j

/-- the production check of a kill-free scaled record -/
noncomputable def rgOKK0 (k W1 W2 S P : Nat) : Bool := divK k (rgDK k W1 W2 S P) && (rgDK k W1 W2 S P).kcheckK

/-- the kill clause is the only difference -/
theorem CertAOK.toCertAOK0 {c : CertA} (h : CertAOK c) : CertAOK0 c := fun q hq => (h q hq).1

theorem rgOKK0_sound (k W1 W2 S P : Nat) (hk : k ≤ 80) (hc : rgOKK0 k W1 W2 S P = true) :
    CertAOK0 (rgCertK k W1 W2 S P) := by
  unfold rgOKK0 at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hdiv, hcert⟩ := hc
  unfold divK at hdiv
  simp only [Bool.and_eq_true, beq_iff_eq] at hdiv
  obtain ⟨⟨⟨hp0, hp1⟩, hh0⟩, hh1⟩ := hdiv
  have hL : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  -- the true-coordinate parameter values
  have hpar : ∀ (q' : Nat → ℝ) (t : Nat), t < 2 →
      (rgCertK k W1 W2 S P).par q' t =
        ((WXY t : Int) : ℝ) / (2 : ℝ) ^ 80 +
          ((((rgDK k W1 W2 S P).pc t : Int) : ℝ) / (2 : ℝ) ^ 80 + (2 : ℝ) ^ k * q' t) / (2 : ℝ) ^ k := by
    intro q' t ht
    have hpt : (rgDK k W1 W2 S P).pc t % (2 : Int) ^ k = 0 := by
      rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst h
      · exact hp0
      · exact hp1
    unfold CertA.par
    simp only [rgCertK]
    rw [SCr_80]
    push_cast
    rw [cast_div_pow k _ hpt]
    field_simp
    ring
  intro q' hq'
  set q : Nat → ℝ := fun t => (2 : ℝ) ^ k * q' t with hqdef
  have hq : qOK (rgDK k W1 W2 S P).k (rgDK k W1 W2 S P).h q := by
    intro t ht
    rw [rgDK_k] at ht
    have hht : (rgDK k W1 W2 S P).h t % (2 : Int) ^ k = 0 := by
      rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst h
      · exact hh0
      · exact hh1
    have h1 := hq' t ht
    simp only [rgCertK] at h1
    rw [cast_div_pow k _ hht, SCr_80] at h1
    rw [SCi_80]
    simp only [hqdef]
    rw [abs_mul, abs_of_pos hL]
    calc (2 : ℝ) ^ k * |q' t| ≤ (2 : ℝ) ^ k * ((((rgDK k W1 W2 S P).h t : Int) : ℝ) / (2 : ℝ) ^ k / (2 : ℝ) ^ 80) :=
          mul_le_mul_of_nonneg_left h1 hL.le
      _ = (((rgDK k W1 W2 S P).h t : Int) : ℝ) / (2 : ℝ) ^ 80 := by field_simp
  -- boxes
  have hbox : ∀ w : Nat → ℂ, (rgCertK k W1 W2 S P).inBox q' w ↔
      ∀ j < (rgDK k W1 W2 S P).n, (rgDK k W1 W2 S P).toKDataA.inX q j (w j) := by
    intro w
    unfold CertA.inBox KDataA.inX memA
    rw [rgDK_n, rgDK_k]
    simp only [lin_two, rgCertK, SCr_80, SCi_80, hqdef]
    push_cast
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨le_of_eq_of_le ?_ h1, le_of_eq_of_le ?_ h2⟩
      · congr 1
        field_simp
        ring
      · congr 1
        field_simp
        ring
    · rintro ⟨h1, h2⟩
      refine ⟨le_of_eq_of_le ?_ h1, le_of_eq_of_le ?_ h2⟩
      · congr 1
        field_simp
        ring
      · congr 1
        field_simp
        ring
  -- environments agree from index 2 on
  have henv2 : ∀ w : Nat → ℂ, ∀ t, 2 ≤ t → (rgCertK k W1 W2 S P).env q' w t = (rgDK k W1 W2 S P).toKDataA.envR q w t := by
    intro w t ht
    unfold CertA.env KDataA.envR
    rw [rgDK_k, rgDK_n]
    split_ifs <;> first | rfl | (exfalso; omega)
  -- the a2 slots
  have hslot : ∀ w : Nat → ℂ, cA2.eval ((rgCertK k W1 W2 S P).env q' w) = (cK k).eval ((rgDK k W1 W2 S P).toKDataA.envR q w) := by
    intro w
    have e0 : (rgCertK k W1 W2 S P).env q' w 0 = (((rgCertK k W1 W2 S P).par q' 0 : ℝ) : ℂ) := by
      unfold CertA.env; rw [if_pos (by norm_num)]
    have e1 : (rgCertK k W1 W2 S P).env q' w 1 = (((rgCertK k W1 W2 S P).par q' 1 : ℝ) : ℂ) := by
      unfold CertA.env; rw [if_pos (by norm_num)]
    have f0 : (rgDK k W1 W2 S P).toKDataA.envR q w 0 =
        (((((rgDK k W1 W2 S P).pc 0 : Int) : ℝ) / ((SC : Int) : ℝ) + q 0 : ℝ) : ℂ) := by
      unfold KDataA.envR; rw [rgDK_k, if_pos (by norm_num)]
    have f1 : (rgDK k W1 W2 S P).toKDataA.envR q w 1 =
        (((((rgDK k W1 W2 S P).pc 1 : Int) : ℝ) / ((SC : Int) : ℝ) + q 1 : ℝ) : ℂ) := by
      unfold KDataA.envR; rw [rgDK_k, if_pos (by norm_num)]
    rw [cA2_eval_real _ _ _ e0 e1, cK_eval_real k hk _ _ _ f0 f1, hpar q' 0 (by norm_num), hpar q' 1 (by norm_num)]
    simp only [WXY, if_pos rfl, if_neg one_ne_zero, SCi_80, hqdef]
    apply Complex.ext <;> simp <;> ring
  have hslotb : ∀ w : Nat → ℂ, cA2b.eval ((rgCertK k W1 W2 S P).env q' w) = (cKb k).eval ((rgDK k W1 W2 S P).toKDataA.envR q w) := by
    intro w
    have e0 : (rgCertK k W1 W2 S P).env q' w 0 = (((rgCertK k W1 W2 S P).par q' 0 : ℝ) : ℂ) := by
      unfold CertA.env; rw [if_pos (by norm_num)]
    have e1 : (rgCertK k W1 W2 S P).env q' w 1 = (((rgCertK k W1 W2 S P).par q' 1 : ℝ) : ℂ) := by
      unfold CertA.env; rw [if_pos (by norm_num)]
    have f0 : (rgDK k W1 W2 S P).toKDataA.envR q w 0 =
        (((((rgDK k W1 W2 S P).pc 0 : Int) : ℝ) / ((SC : Int) : ℝ) + q 0 : ℝ) : ℂ) := by
      unfold KDataA.envR; rw [rgDK_k, if_pos (by norm_num)]
    have f1 : (rgDK k W1 W2 S P).toKDataA.envR q w 1 =
        (((((rgDK k W1 W2 S P).pc 1 : Int) : ℝ) / ((SC : Int) : ℝ) + q 1 : ℝ) : ℂ) := by
      unfold KDataA.envR; rw [rgDK_k, if_pos (by norm_num)]
    rw [cA2b_eval_real _ _ _ e0 e1, cKb_eval_real k hk _ _ _ f0 f1, hpar q' 0 (by norm_num), hpar q' 1 (by norm_num)]
    simp only [WXY, if_pos rfl, if_neg one_ne_zero, SCi_80, hqdef]
    apply Complex.ext <;> simp <;> ring
  -- rows
  have hrow : ∀ w : Nat → ℂ, ∀ i < 7, (FA i).eval ((rgCertK k W1 W2 S P).env q' w) =
      (FK k i).eval ((rgDK k W1 W2 S P).toKDataA.envR q w) := by
    intro w i _
    unfold FA FK
    split_ifs
    · exact subst_sig_congr _ _ _ _ (henv2 w) (hslot w) _
    · exact subst_sig_congr _ _ _ _ (henv2 w) (hslotb w) _
    · exact subst_sig_congr _ _ _ _ (henv2 w) (hslot w) _
  have hrows : ∀ w : Nat → ℂ, (rgCertK k W1 W2 S P).rows q' w ↔
      ∀ i < (rgDK k W1 W2 S P).n, ((rgDK k W1 W2 S P).F i).eval ((rgDK k W1 W2 S P).toKDataA.envR q w) = 0 := by
    intro w
    unfold CertA.rows
    rw [rgDK_n, rgDK_F]
    exact forall_congr' fun i => imp_congr_right fun hi => by rw [hrow w i hi]
  obtain ⟨w, hw, hF, hu⟩ := (rgDK k W1 W2 S P).kcheckK_exists_unique hcert q hq
  exact ⟨w, (hbox w).mpr hw, (hrows w).mpr hF, fun w' hw' hr' => hu w' ((hbox w').mp hw') ((hrows w').mp hr')⟩

/-- module statement: `N` passing kill-free scaled records -/
theorem rgK0_all_sound (N k W1 W2 S : Nat) (hk : k ≤ 80) (Ds : List Nat)
    (hall : ∀ i, 0 ≤ i → i < N → rgOKK0 k W1 W2 S (Ds.getD i 0) = true) :
    ∀ i < N, CertAOK0 (rgCertK k W1 W2 S (Ds.getD i 0)) :=
  fun i hi => rgOKK0_sound k W1 W2 S (Ds.getD i 0) hk (hall i (Nat.zero_le i) hi)

end SPS13LO.CornerK

#print axioms SPS13LO.CornerK.rgOKK0_sound
#print axioms SPS13LO.CornerK.rgK0_all_sound

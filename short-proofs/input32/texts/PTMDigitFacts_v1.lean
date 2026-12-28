import Mathlib
import PTMSemIface_v1
import PTMDigits_v1
noncomputable section

set_option autoImplicit false

/-!
# Digit facts of a checked layout (`PTMDigitFacts_v1.lean`)

`digitFacts_of_layOK`: a layout with `layOK ly = true`, `ly.NK ≤ 2 ^ 10` and `1 ≤ ly.d` satisfies `DigitFacts` for
the uniform radix `2 d + 1`, the kept set `Kset n d` (total degree at most `d`) and the data range
`dataRange _ ly.NKpos`. Route: `layOK` gives `MaskFacts` (`maskFacts_of_layOK`), and `digitFacts_of_mask` turns
`MaskFacts` into the fields with the D2-D5 lemmas of `PTMDigits_v1`.
-/

namespace PTM

open Finset PTMDigits

/-! ## `dig0` -/

theorem dig0_eq (ly : Lay) (P : ℤ) :
    dig0 ly P = (P + (ly.HALF : ℤ)) % (2 : ℤ) ^ ly.s - (ly.HALF : ℤ) := by
  have h1 : Nat.shiftLeft 1 ly.s = 2 ^ ly.s := Nat.one_shiftLeft ly.s
  show PT.isub (PT.imodN (PT.iadd P (ly.HALF : ℤ)) (Nat.shiftLeft 1 ly.s)) (ly.HALF : ℤ) = _
  rw [isub_eq, iadd_eq, h1, imodN_eq _ _ (Nat.two_pow_pos _), Nat.cast_pow, Nat.cast_ofNat]

/-! ## From mask facts -/

/-- the digit facts of a layout from its mask facts (`PTMDigits_v1`) -/
theorem digitFacts_of_mask (ly : Lay) {n : ℕ} (Dv : Fin n → ℕ) (K : Finset (Fin n → ℕ))
    (hm : MaskFacts ly n Dv K) (hK10 : K.card ≤ 2 ^ 10) (h0 : (0 : Fin n → ℕ) ∈ K)
    (hE : ∀ i : Fin n, (Pi.single i 1 : Fin n → ℕ) ∈ K) (hONE : ly.ONE = 2 ^ ly.SC)
    (hVSH : ∀ i : Fin n, ly.VSH.getD (i : ℕ) 0 = ly.s * idx Dv (Pi.single i 1)) :
    DigitFacts ly ⟨ly.s, ly.SC, Dv, K⟩ (dataRange Dv ly.NKpos) where
  hSC := rfl
  hSCs := hm.hSC
  hONE := hONE
  hHALF := hm.hHALF
  hNK := hm.hNK
  hK := hm.hK
  hKR := hm.K_sub_R
  h0 := h0
  hE := hE
  hVSH := hVSH
  part_spec := part_spec ly Dv K hm
  l1N_spec := l1N_spec ly Dv K hm
  mkOk1_spec := fun P h => by
    obtain ⟨c, h1, _, h3⟩ := mkOk1_spec ly Dv K hm hK10 P h
    exact ⟨c, h1, h3⟩
  dig0_spec := fun c hc => by
    have h0R : (0 : Fin n → ℕ) ∈ dataRange Dv ly.NKpos := hm.K_sub_R h0
    have hs : 1 ≤ ly.s := by have := hm.hSC; omega
    rw [dig0_eq, hm.hHALF, Nat.cast_pow, Nat.cast_ofNat]
    exact digit0_spec ly.s hs Dv _ (dataRange_sub Dv _) h0R c (hc 0 h0R)

/-! ## `slots` as a mask -/

theorem testBit_shl_slot (s : ℕ) (hs : 0 < s) (v : ℕ) (hv : v < 2 ^ s) (j i : ℕ) :
    (Nat.shiftLeft v (s * j)).testBit i = (decide (i / s = j) && v.testBit (i % s)) := by
  have hi : i = s * (i / s) + i % s := (Nat.div_add_mod i s).symm
  have hr : i % s < s := Nat.mod_lt i hs
  generalize i / s = q at hi ⊢
  generalize i % s = r at hi hr ⊢
  subst hi
  show (v <<< (s * j)).testBit (s * q + r) = _
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy q j with hqj | rfl | hqj
  · have h1 : ¬(s * q + r ≥ s * j) := by
      have : s * (q + 1) ≤ s * j := Nat.mul_le_mul_left s hqj
      rw [Nat.mul_succ] at this
      omega
    rw [decide_eq_false h1, Bool.false_and, decide_eq_false (Nat.ne_of_lt hqj), Bool.false_and]
  · rw [decide_eq_true (Nat.le_add_right (s * q) r), Bool.true_and, Nat.add_sub_cancel_left,
      decide_eq_true rfl, Bool.true_and]
  · have h1 : s * q + r ≥ s * j := by
      have : s * j ≤ s * q := Nat.mul_le_mul_left s hqj.le
      omega
    have h2 : v.testBit (s * q + r - s * j) = false := by
      apply Nat.testBit_lt_two_pow
      refine lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) ?_)
      have : s * (j + 1) ≤ s * q := Nat.mul_le_mul_left s hqj
      rw [Nat.mul_succ] at this
      omega
    rw [decide_eq_true h1, Bool.true_and, h2, decide_eq_false (Nat.ne_of_lt hqj).symm, Bool.false_and]

theorem testBit_foldl_slots (s : ℕ) (hs : 0 < s) (v : ℕ) (hv : v < 2 ^ s) (i : ℕ) :
    ∀ (js : List ℕ) (acc : ℕ),
      (js.foldl (fun acc j => Nat.lor acc (Nat.shiftLeft v (s * j))) acc).testBit i =
        (acc.testBit i || (decide (i / s ∈ js) && v.testBit (i % s))) := by
  intro js
  induction js with
  | nil => intro acc; simp
  | cons j js ih =>
    intro acc
    have e : (Nat.lor acc (Nat.shiftLeft v (s * j))).testBit i =
        (acc.testBit i || (decide (i / s = j) && v.testBit (i % s))) :=
      (Nat.testBit_or acc (Nat.shiftLeft v (s * j)) i).trans
        (congrArg (fun b => acc.testBit i || b) (testBit_shl_slot s hs v hv j i))
    have hm : decide (i / s ∈ j :: js) = (decide (i / s = j) || decide (i / s ∈ js)) := by
      simp [List.mem_cons]
    rw [List.foldl_cons, ih, e, hm]
    cases acc.testBit i <;> cases decide (i / s = j) <;> cases decide (i / s ∈ js) <;>
      cases v.testBit (i % s) <;> rfl

theorem testBit_slots (s : ℕ) (hs : 0 < s) (js : List ℕ) (v : ℕ) (hv : v < 2 ^ s) (i : ℕ) :
    (slots s js v).testBit i = (decide (i / s ∈ js) && v.testBit (i % s)) := by
  have h := testBit_foldl_slots s hs v hv i js 0
  rw [Nat.zero_testBit, Bool.false_or] at h
  exact h

/-- `slots` over any list of the slot indices of `S` is the mask of `S` (duplicates allowed) -/
theorem slots_eq_maskOf (s : ℕ) (hs : 0 < s) {n : ℕ} (Dv : Fin n → ℕ) {S : Finset (Fin n → ℕ)}
    (hS : S ⊆ Gbox Dv) (js : List ℕ) (hjs : ∀ j, j ∈ js ↔ j ∈ S.image (idx Dv)) (v : ℕ) (hv : v < 2 ^ s) :
    slots s js v = maskOf s Dv S v := by
  rw [mask_eq_pkN s Dv hS v]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_slots s hs js v hv i,
    testBit_pkN s hs (Mbox Dv) _ (fun j _ => ind_lt (S.image (idx Dv)) v (2 ^ s) j hv) i]
  by_cases hj : i / s ∈ S.image (idx Dv)
  · have hlt : i / s < Mbox Dv := by
      obtain ⟨g, hg, he⟩ := Finset.mem_image.mp hj
      rw [← he]
      exact idx_lt_Mbox Dv (hS hg)
    simp [hj, (hjs _).mpr hj, hlt]
  · have hnj : i / s ∉ js := fun h => hj ((hjs _).mp h)
    simp [hj, hnj]

/-! ## Index facts -/

theorem idx_lt_prod : ∀ {n : ℕ} (Dv g : Fin n → ℕ), (∀ i, g i < Dv i) → idx Dv g < ∏ i, Dv i := by
  intro n
  induction n with
  | zero => intro Dv g _; simp [idx]
  | succ n ih =>
    intro Dv g hg
    rw [idx_succ, Fin.prod_univ_succ]
    have h1 := ih (fun i => Dv i.succ) (fun i => g i.succ) (fun i => hg i.succ)
    have h0 := hg 0
    calc g 0 + Dv 0 * idx (fun i => Dv i.succ) (fun i => g i.succ)
        < Dv 0 + Dv 0 * idx (fun i => Dv i.succ) (fun i => g i.succ) := by omega
      _ = Dv 0 * (idx (fun i => Dv i.succ) (fun i => g i.succ) + 1) := by ring
      _ ≤ Dv 0 * ∏ i : Fin n, Dv i.succ := Nat.mul_le_mul_left _ h1

/-- the slot indices of a data range below the grid size -/
theorem image_dataRange {n : ℕ} (Dv : Fin n → ℕ) (N : ℕ) (hN : N ≤ ∏ i, Dv i) (j : ℕ) :
    j ∈ (dataRange Dv N).image (idx Dv) ↔ j < N := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
    exact ((mem_dataRange Dv N g).mp hg).2
  · intro h
    obtain ⟨g, hg, rfl⟩ := idx_surj Dv j (lt_of_lt_of_le h hN)
    exact Finset.mem_image.mpr ⟨g, (mem_dataRange Dv N g).mpr ⟨hg, h⟩, rfl⟩

theorem image_Gbox {n : ℕ} (Dv : Fin n → ℕ) (j : ℕ) : j ∈ (Gbox Dv).image (idx Dv) ↔ j < ∏ i, Dv i := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
    exact idx_lt_prod Dv g ((mem_Gbox Dv g).mp hg)
  · intro h
    obtain ⟨g, hg, rfl⟩ := idx_surj Dv j h
    exact Finset.mem_image.mpr ⟨g, hg, rfl⟩

theorem idx_const (D : ℕ) : ∀ {n : ℕ} (a : Fin n → ℕ), idx (fun _ => D) a = ∑ i : Fin n, a i * D ^ (i : ℕ) := by
  intro n
  induction n with
  | zero => intro a; simp [idx]
  | succ n ih =>
    intro a
    rw [idx_succ, Fin.sum_univ_succ, ih (fun i => a i.succ), Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem idx_single (D : ℕ) {n : ℕ} (i : Fin n) : idx (fun _ => D) (Pi.single i 1) = D ^ (i : ℕ) := by
  rw [idx_const, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-! ## `List.foldl max` -/

theorem le_foldl_max : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons y l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (max acc y)
    refine ⟨le_trans (le_max_left acc y) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right acc x) h1
    · exact h2 x hx

theorem foldl_max_lt (B : ℕ) :
    ∀ (l : List ℕ) (acc : ℕ), acc < B → (∀ x ∈ l, x < B) → l.foldl max acc < B := by
  intro l
  induction l with
  | nil => intro acc h _; exact h
  | cons y l ih =>
    intro acc h hl
    exact ih (max acc y) (max_lt h (hl y (List.mem_cons.mpr (Or.inl rfl))))
      (fun x hx => hl x (List.mem_cons_of_mem y hx))

/-! ## The kept slots of `layOK` -/

/-- the kept exponents: total degree at most `d` -/
def Kset (n d : ℕ) : Finset (Fin n → ℕ) := (Gbox (fun _ : Fin n => 2 * d + 1)).filter (fun a => ∑ i, a i ≤ d)

theorem mem_Kset {n d : ℕ} (g : Fin n → ℕ) : g ∈ Kset n d ↔ ∑ i, g i ≤ d := by
  unfold Kset
  rw [Finset.mem_filter, mem_Gbox]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have := Finset.single_le_sum (f := g) (fun j _ => Nat.zero_le (g j)) (Finset.mem_univ i)
    omega

theorem mem_keptIdx (D : ℕ) : ∀ (k b Dp j : ℕ), j ∈ keptIdx D k b Dp ↔
    ∃ e : Fin k → ℕ, ∑ i, e i ≤ b ∧ j = Dp * idx (fun _ => D) e := by
  intro k
  induction k with
  | zero =>
    intro b Dp j
    simp only [keptIdx, List.mem_singleton]
    constructor
    · intro h
      exact ⟨fun i => i.elim0, by simp, by simp [h, idx]⟩
    · rintro ⟨e, _, rfl⟩
      simp [idx]
  | succ k ih =>
    intro b Dp j
    simp only [keptIdx, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨a, ha, j', ⟨e', he', rfl⟩, rfl⟩
      refine ⟨Fin.cons a e', ?_, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · rw [idx_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
    · rintro ⟨e, he, rfl⟩
      rw [Fin.sum_univ_succ] at he
      refine ⟨e 0, by omega, _, ⟨fun i => e i.succ, ?_, rfl⟩, ?_⟩
      · show ∑ i : Fin k, e i.succ ≤ b - e 0
        omega
      · rw [idx_succ]
        ring

theorem nodup_keptIdx (D : ℕ) : ∀ (k b Dp : ℕ), 0 < Dp → b < D → (keptIdx D k b Dp).Nodup := by
  intro k
  induction k with
  | zero => intro b Dp _ _; simp [keptIdx]
  | succ k ih =>
    intro b Dp hDp hb
    simp only [keptIdx]
    rw [List.nodup_flatMap]
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [List.mem_range] at ha
      exact (ih (b - a) (Dp * D) (Nat.mul_pos hDp (by omega)) (by omega)).map
        (fun x y h => by simpa using h)
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro a a' ha ha' hne x hx hx'
      rw [List.mem_range] at ha ha'
      simp only [List.mem_map] at hx hx'
      obtain ⟨j, hj, rfl⟩ := hx
      obtain ⟨j', hj', hjj⟩ := hx'
      obtain ⟨e, _, rfl⟩ := (mem_keptIdx D k (b - a) (Dp * D) j).mp hj
      obtain ⟨e', _, rfl⟩ := (mem_keptIdx D k (b - a') (Dp * D) j').mp hj'
      apply hne
      have h1 : D * idx (fun _ => D) e' + a' = D * idx (fun _ => D) e + a := by
        apply Nat.eq_of_mul_eq_mul_left hDp
        calc Dp * (D * idx (fun _ => D) e' + a') = Dp * D * idx (fun _ => D) e' + a' * Dp := by ring
          _ = Dp * D * idx (fun _ => D) e + a * Dp := hjj
          _ = Dp * (D * idx (fun _ => D) e + a) := by ring
      have h2 := congrArg (· % D) h1
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (show a < D by omega),
        Nat.mod_eq_of_lt (show a' < D by omega)] at h2
      exact h2.symm

theorem pow_sub_one_lt (t s : ℕ) (h : t ≤ s) : 2 ^ t - 1 < 2 ^ s :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos t) Nat.one_pos) (Nat.pow_le_pow_right (by norm_num) h)

/-! ## `layOK` gives the mask facts -/

/-- `layOK` gives `MaskFacts` for the uniform radix `2 d + 1` and the kept set `Kset n d` -/
theorem maskFacts_of_layOK (ly : Lay) (h : layOK ly = true) :
    MaskFacts ly ly.n (fun _ => 2 * ly.d + 1) (Kset ly.n ly.d) := by
  simp only [layOK, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    Nat.blt_eq] at h
  obtain ⟨hSC, hNK, hNKpos, hNF, -, -, hHALF, hMS, hTOPK, hONESF, hBIASF, hONESK, hBIASKF, hKEEPF, hBIASK,
    hKEEPALL, hHIGH, hBAD⟩ := h
  rw [← hNKpos] at hTOPK hONESK hBIASKF hBAD
  have hs : 0 < ly.s := by omega
  have hKG : Kset ly.n ly.d ⊆ Gbox (fun _ : Fin ly.n => 2 * ly.d + 1) := Finset.filter_subset _ _
  have hprod : ∏ _i : Fin ly.n, (2 * ly.d + 1) = (2 * ly.d + 1) ^ ly.n := Fin.prod_const _ _
  have hkept : ∀ j, j ∈ keptIdx (2 * ly.d + 1) ly.n ly.d 1 ↔
      j ∈ (Kset ly.n ly.d).image (idx (fun _ : Fin ly.n => 2 * ly.d + 1)) := by
    intro j
    rw [mem_keptIdx, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, (mem_Kset e).mpr he, (Nat.one_mul _).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, (mem_Kset g).mp hg, (Nat.one_mul _).symm⟩
  have hkb : ∀ j ∈ keptIdx (2 * ly.d + 1) ly.n ly.d 1, j < (2 * ly.d + 1) ^ ly.n := by
    intro j hj
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ((hkept j).mp hj)
    rw [← hprod]
    exact idx_lt_prod _ g ((mem_Gbox _ g).mp (hKG hg))
  have hNKle : ly.NKpos ≤ (2 * ly.d + 1) ^ ly.n := by
    rw [hNKpos]
    exact foldl_max_lt _ _ 0 (Nat.pow_pos (by omega)) hkb
  have hNKle' : ly.NKpos ≤ ∏ _i : Fin ly.n, (2 * ly.d + 1) := by rw [hprod]; exact hNKle
  have hRmem : ∀ j, j ∈ List.range ly.NKpos ↔
      j ∈ (dataRange (fun _ : Fin ly.n => 2 * ly.d + 1) ly.NKpos).image (idx (fun _ => 2 * ly.d + 1)) := by
    intro j
    rw [List.mem_range, image_dataRange _ _ hNKle']
  have hGmem : ∀ j, j ∈ List.range ly.NFpos ↔
      j ∈ (Gbox (fun _ : Fin ly.n => 2 * ly.d + 1)).image (idx (fun _ => 2 * ly.d + 1)) := by
    intro j
    rw [List.mem_range, image_Gbox, hprod, hNF]
  have hc_iff : ∀ j, (!(keptIdx (2 * ly.d + 1) ly.n ly.d 1).contains j) = true ↔
      j ∉ keptIdx (2 * ly.d + 1) ly.n ly.d 1 := fun j => by simp
  have hHmem : ∀ j, j ∈ (List.range ly.NFpos).filter (fun j => !(keptIdx (2 * ly.d + 1) ly.n ly.d 1).contains j) ↔
      j ∈ (Gbox (fun _ : Fin ly.n => 2 * ly.d + 1) \ Kset ly.n ly.d).image (idx (fun _ => 2 * ly.d + 1)) := by
    intro j
    rw [List.mem_filter, hc_iff, hGmem, hkept]
    constructor
    · rintro ⟨hj, hnk⟩
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image.mpr ⟨g, Finset.mem_sdiff.mpr ⟨hg, fun hgK => hnk (Finset.mem_image_of_mem _ hgK)⟩, rfl⟩
    · intro hj
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hgG, hgK⟩ := Finset.mem_sdiff.mp hg
      exact ⟨Finset.mem_image_of_mem _ hgG, fun hk => hgK ((mem_image_idx _ hKG hgG).mp hk)⟩
  have hms : 2 ^ ly.s - 1 < 2 ^ ly.s := pow_sub_one_lt _ _ le_rfl
  have hhalf : 2 ^ (ly.s - 1) < 2 ^ ly.s := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hxor : (2 ^ ly.s - 1).xor (2 ^ (ly.s - 10) - 1) = 2 ^ ly.s - 1 - (2 ^ (ly.s - 10) - 1) := by
    have := xor_mask ly.s (2 ^ (ly.s - 10) - 1) (pow_sub_one_lt _ _ (Nat.sub_le _ _))
    rw [Nat.xor_comm] at this
    exact this
  have hbadv : 2 ^ ly.s - 1 - (2 ^ ly.s - 1).xor (2 ^ (ly.s - 10) - 1) = 2 ^ (ly.s - 10) - 1 := by
    rw [hxor]
    have h1 : 1 ≤ 2 ^ (ly.s - 10) := Nat.one_le_two_pow
    have h2 : 2 ^ (ly.s - 10) ≤ 2 ^ ly.s := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    omega
  refine
    { hK := ?hK, hn := rfl, hSC := hSC, hMS := hMS, hHALF := hHALF, hNK := ?hNK, hONESF := ?hONESF,
      hBIASF := ?hBIASF, hKEEPF := ?hKEEPF, hBIASK := ?hBIASK, hKEEPALL := ?hKEEPALL, hHIGH := ?hHIGH,
      hKR := ?hKR, hNKpos := hNKle', hONESK := ?hONESK, hBIASKF := ?hBIASKF, hTOPK := hTOPK, hBAD := ?hBAD }
  case hK =>
    intro a ha i
    have h1 := (mem_Kset a).mp ha
    have h2 := Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    show 2 * a i < 2 * ly.d + 1
    omega
  case hNK =>
    rw [hNK]
    have hnd : (keptIdx (2 * ly.d + 1) ly.n ly.d 1).Nodup := nodup_keptIdx _ _ _ _ Nat.one_pos (by omega)
    have hfin : (keptIdx (2 * ly.d + 1) ly.n ly.d 1).toFinset =
        (Kset ly.n ly.d).image (idx (fun _ : Fin ly.n => 2 * ly.d + 1)) := by
      ext j
      rw [List.mem_toFinset]
      exact hkept j
    rw [← List.toFinset_card_of_nodup hnd, hfin, Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact idx_inj_box _ (hKG ha) (hKG hb) hab
  case hONESF =>
    rw [hONESF]
    exact slots_eq_maskOf ly.s hs _ (Finset.Subset.refl _) _ hGmem 1 (Nat.one_lt_two_pow (by omega))
  case hBIASF =>
    rw [hBIASF]
    exact slots_eq_maskOf ly.s hs _ (Finset.Subset.refl _) _ hGmem _ hhalf
  case hKEEPF =>
    rw [hKEEPF]
    exact slots_eq_maskOf ly.s hs _ hKG _ hkept _ (pow_sub_one_lt _ _ (Nat.sub_le _ _))
  case hBIASK =>
    rw [hBIASK]
    exact slots_eq_maskOf ly.s hs _ hKG _ hkept _ (Nat.pow_lt_pow_right (by norm_num) (by omega))
  case hKEEPALL =>
    rw [hKEEPALL, hMS]
    exact slots_eq_maskOf ly.s hs _ hKG _ hkept _ hms
  case hHIGH =>
    rw [hHIGH, hMS]
    exact slots_eq_maskOf ly.s hs _ Finset.sdiff_subset _ hHmem _ hms
  case hKR =>
    intro g hg
    have := (le_foldl_max (keptIdx (2 * ly.d + 1) ly.n ly.d 1) 0).2 _ ((hkept _).mpr (Finset.mem_image_of_mem _ hg))
    rw [hNKpos]
    omega
  case hONESK =>
    rw [hONESK]
    exact slots_eq_maskOf ly.s hs _ (dataRange_sub _ _) _ hRmem 1 (Nat.one_lt_two_pow (by omega))
  case hBIASKF =>
    rw [hBIASKF]
    exact slots_eq_maskOf ly.s hs _ (dataRange_sub _ _) _ hRmem _ hhalf
  case hBAD =>
    rw [hBAD, hbadv, hMS, slots_eq_maskOf ly.s hs _ (dataRange_sub _ _) _ hRmem _ hms,
      slots_eq_maskOf ly.s hs _ hKG _ hkept _ (pow_sub_one_lt _ _ (Nat.sub_le _ _))]

/-- `DigitFacts` of a layout that passes `layOK`, with at most `2 ^ 10` kept monomials and degree at least `1` -/
theorem digitFacts_of_layOK (ly : Lay) (h : layOK ly = true) (hK10 : ly.NK ≤ 2 ^ 10) (hd : 1 ≤ ly.d) :
    DigitFacts ly ⟨ly.s, ly.SC, fun _ => 2 * ly.d + 1, Kset ly.n ly.d⟩
      (dataRange (fun _ : Fin ly.n => 2 * ly.d + 1) ly.NKpos) := by
  have hm := maskFacts_of_layOK ly h
  have h' := h
  simp only [layOK, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    Nat.blt_eq] at h'
  obtain ⟨-, -, -, -, hVSH, hONE, -⟩ := h'
  refine digitFacts_of_mask ly _ _ hm (by rw [← hm.hNK]; exact hK10) ((mem_Kset 0).mpr (by simp)) ?_ hONE ?_
  · intro i
    have hsum : ∑ j, (Pi.single i 1 : Fin ly.n → ℕ) j = 1 := by
      rw [Finset.sum_eq_single i (fun k _ hk => Pi.single_eq_of_ne hk 1) (fun h => absurd (Finset.mem_univ i) h)]
      exact Pi.single_eq_same i 1
    exact (mem_Kset _).mpr (by omega)
  · intro i
    simp [hVSH, List.getD_eq_getElem?_getD, idx_single]

end PTM

import C31R.RealKillV1
import FWSG.PairC

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # C31R.RealPairV1 (c31Lead2, 2026-12-24; input 33b, region A1): A BOX WITH TWO REAL ZEROS NEEDS NO KILL (pair boxes of famsWrapB1, unknowns `P`)

A pair box holds the zeros `m ± δ h`, `h_J = 1`, `δ ^ 2 = D`, and the vector `(m, h, D)` is unique over every mass.  If its centre is symmetric under conjugation (with a sign on `d` when `d` is imaginary),
`(m, h, D)` is its own image, so `D` is real; if `D` has the sign of two real zeros over the whole box (`D ≥ 0`, or `D ≤ 0` when `J` is one of the imaginary `d`), both zeros are real.
* `symF T (nb2 im J)`, `dsgB T b`: the light tests, `decide +kernel`;  * **`kr_real2`**: the kill `KR` at every zero of the pair box.  Standard axioms only. -/

namespace C31R

open ComplexConjugate MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG FWSG.Z FWSG.K FWSG.K.N2

noncomputable section

/-! ### 1. conjugation with signs maps a tube with a symmetric centre to itself -/

def sn (b : Bool) : ℂ := if b = true then -1 else 1
theorem sn_t : sn true = -1 := by unfold sn; simp
theorem sn_f : sn false = 1 := by unfold sn; simp
theorem sn_sq (b : Bool) : sn b * sn b = 1 := by cases b <;> simp [sn]
theorem sn_xor (a b : Bool) : sn (xor a b) = sn a * sn b := by cases a <;> cases b <;> simp [sn]

/-- conjugation with signs -/
def cj (f : ℕ → Bool) (y : ℕ → ℂ) : ℕ → ℂ := fun j => sn (f j) * conj (y j)

/-- the light test: the chunks that should vanish are zero -/
def symF (T : PTube1) (f : ℕ → Bool) : Bool := (List.range T.N).all fun j => (T.digJ (if f j = true then j else T.N + j)).all fun e => decide (e.2 = 0)

variable {C : CD} {T : PTube1} {c h : ℤ × ℤ × ℤ}

theorem cen_zeroF (hoc : OKC T c h) {f : ℕ → Bool} (hs : symF T f = true) (q : ℕ → ℝ) {j : ℕ} (hj : j < T.N) :
    (f j = true → (T.cen q j).re = 0) ∧ (f j = false → (T.cen q j).im = 0) := by
  have hl := List.all_eq_true.mp hs j (List.mem_range.mpr hj)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [hc, ite_true] at hl
    have z := T.zrN_cen hoc.hcen1 hoc.hsgd q j (by omega)
    rw [pvL_zero hl, zero_div, (zrn (n := T.N) (x := T.cen q) hj).1] at z
    exact z
  · simp only [hc, Bool.false_eq_true, ite_false] at hl
    have z := T.zrN_cen hoc.hcen1 hoc.hsgd q (T.N + j) (by omega)
    rw [pvL_zero hl, zero_div, (zrn (n := T.N) (x := T.cen q) hj).2] at z
    exact z

theorem box_cj (hoc : OKC T c h) {f : ℕ → Bool} (hs : symF T f = true) {q : ℕ → ℝ} {y : ℕ → ℂ} (hb : T.box q y) : T.box q (cj f y) := by
  intro j hj
  have z := cen_zeroF hoc hs q hj
  obtain ⟨a, b⟩ := hb j hj
  cases hc : f j
  · have z := z.2 hc
    have e : cj f y j = conj (y j) := by unfold cj; rw [hc, sn_f, one_mul]
    rw [e, Complex.conj_re, Complex.conj_im]
    rw [z] at b ⊢
    refine ⟨a, ?_⟩
    rw [sub_zero] at b ⊢; rw [abs_neg]; exact b
  · have z := z.1 hc
    have e : cj f y j = -conj (y j) := by unfold cj; rw [hc, sn_t]; ring
    rw [e, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
    rw [z] at a ⊢
    refine ⟨?_, b⟩
    rw [sub_zero] at a ⊢; rw [abs_neg]; exact a

theorem tc_cj (hoc : OKC T c h) {f : ℕ → Bool} (hs : symF T f = true) {p x : ℕ → ℂ} (hTc : (p, x) ∈ T.Tc) : (p, cj f x) ∈ T.Tc := by
  have h3 : T.pcs.length = 3 := (shape_facts hoc.ok.shape).1
  obtain ⟨⟨q, y⟩, ⟨hq, hg, hbox⟩, e⟩ := hTc
  refine ⟨(q, cj f y), ⟨hq, hg, box_cj hoc hs hbox⟩, ?_⟩
  have e1 : (T.cpt (q, y)).1 = p := congrArg Prod.fst e
  have e2 : (T.cpt (q, y)).2 = x := congrArg Prod.snd e
  refine Prod.ext ?_ (funext fun j => ?_)
  · change (T.cpt (q, cj f y)).1 = p
    rw [← e1, T.cpt_fst h3, T.cpt_fst h3]
  · change (T.cpt (q, cj f y)).2 j = cj f x j
    by_cases hj' : j < T.N
    · have a := T.cpt_snd_lt (q, cj f y) j hj'
      have b := T.cpt_snd_lt (q, y) j hj'
      rw [T.xv1_eq h3 hoc.ok.hpar q _ j hj', bF0 (hoc.hB j hj'), zero_add] at a b
      rw [a]
      have : x j = y j := by rw [← e2]; exact b
      unfold cj; rw [this]
    · have a : x j = 0 := by rw [← e2]; exact T.cpt_snd_ge _ j (by omega)
      rw [T.cpt_snd_ge _ j (by omega)]
      unfold cj; rw [a]; simp

/-! ### 2. the signs of the twenty unknowns and the rows -/

def nb (im : Bool) (j : ℕ) : Bool := im && decide (j < 4)
def nb2 (im : Bool) (J a : ℕ) : Bool := if a < 10 then nb im a else if a < 19 then xor (nb im J) (nb im (if a < 10 + J then a - 10 else a - 9)) else false

theorem nb_hi (im : Bool) {j : ℕ} (h : 4 ≤ j) : nb im j = false := by unfold nb; rw [decide_eq_false (by omega), Bool.and_false]

theorem mOf_cj (im : Bool) (J : ℕ) (y : ℕ → ℂ) (j : ℕ) : mOf (cj (nb2 im J) y) j = sn (nb im j) * conj (mOf y j) := by
  unfold mOf
  by_cases hj : j < 10
  · simp only [hj, ite_true]; unfold cj nb2; simp only [hj, ite_true]
  · simp only [hj, ite_false, map_zero, mul_zero]

theorem hOf_cj (im : Bool) {J : ℕ} (hJ : J < 10) (y : ℕ → ℂ) (j : ℕ) : hOf J (cj (nb2 im J) y) j = sn (nb im J) * sn (nb im j) * conj (hOf J y j) := by
  unfold hOf
  by_cases hj : j < 10
  · simp only [hj, ite_true]
    rcases lt_trichotomy j J with h | h | h
    · simp only [h, ite_true]
      unfold cj nb2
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
      unfold cj nb2
      have h1 : ¬ 9 + j < 10 := by omega
      have h2 : 9 + j < 19 := by omega
      have h3 : ¬ 9 + j < 10 + J := by omega
      have h4 : 9 + j - 9 = j := by omega
      simp only [h1, h2, h3, h4, ite_true, ite_false, sn_xor]
  · simp only [hj, ite_false, map_zero, mul_zero]

theorem cj_19 (im : Bool) (J : ℕ) (y : ℕ → ℂ) : cj (nb2 im J) y 19 = conj (y 19) := by
  unfold cj nb2; simp [sn]

theorem rowPN_cj (im : Bool) (s : ℂ) (hs : s = 1 ∨ s = -1) (M : Fin 4 → ℂ) (hM : ∀ i, conj (M i) = M i) (D : ℂ) (m h : ℕ → ℂ) : ∀ i < 10,
    (rowPN (conj D) M (qx (fun j => sn (nb im j) * conj (m j)) (fun j => s * sn (nb im j) * conj (h j))) i).e = sn (nb im i) * conj ((rowPN D M (qx m h) i).e) ∧
    (rowPN (conj D) M (qx (fun j => sn (nb im j) * conj (m j)) (fun j => s * sn (nb im j) * conj (h j))) i).o = s * sn (nb im i) * conj ((rowPN D M (qx m h) i).o) := by
  have h0 := hM 0; have h1 := hM 1; have h2 := hM 2; have h3 := hM 3
  intro i hi
  rcases hs with rfl | rfl <;> cases im <;> interval_cases i <;> constructor <;>
    simp only [rowPN, cub, ad, sb, ml, sc, ct, qx, sn, nb, map_add, map_sub, map_mul, map_one, map_zero, h0, h1, h2, h3] <;> norm_num <;> ring

theorem zero_cj {J : ℕ} (hJ : J < 10) (hc : BoxK2 k2P J C T) (im : Bool) {ρ : Fin 3 → ℝ} (hM : MOK ρ) {y : ℕ → ℂ} (hp : ∀ j, 20 ≤ j → y j = 0) (hz : T.zero (C.psi ρ, y)) :
    T.zero (C.psi ρ, cj (nb2 im J) y) := by
  have hzr := (hc.zr_iff hM hp).mp hz
  have hs : sn (nb im J) = 1 ∨ sn (nb im J) = -1 := by cases nb im J <;> simp [sn]
  refine (hc.zr_iff hM (fun j hj => ?_)).mpr ⟨fun j hj => ?_, fun i hi => ?_⟩
  · unfold cj; rw [hp j hj]; simp
  · unfold cj; rw [hp j hj]; simp
  · have e1 : mOf (cj (nb2 im J) y) = fun j => sn (nb im j) * conj (mOf y j) := funext fun j => mOf_cj im J y j
    have e2 : hOf J (cj (nb2 im J) y) = fun j => sn (nb im J) * sn (nb im j) * conj (hOf J y j) := funext fun j => hOf_cj im hJ y j
    rw [e1, e2, cj_19]
    have k := rowPN_cj im (sn (nb im J)) hs (FWSG.Z.mU ρ) (fun i => conj_mU ρ i) (y 19) (mOf y) (hOf J y) i hi
    have z : (rowPN (y 19) (FWSG.Z.mU ρ) (qx (mOf y) (hOf J y)) i).e = 0 ∧ (rowPN (y 19) (FWSG.Z.mU ρ) (qx (mOf y) (hOf J y)) i).o = 0 := hzr.2 i hi
    rw [z.1, z.2, map_zero, mul_zero, mul_zero] at k
    exact k

/-! ### 3. the sign of `D` -/

/-- `D ≤ 0` (`b = true`) or `D ≥ 0` over the whole box, from the numbers of the centre and the radius -/
def dsgB (T : PTube1) (b : Bool) : Bool :=
  match T.digJ 19 with
  | [] => false
  | e :: r => decide (e.1 = (0, 0, 0)) && if b = true then decide (e.2 + (l1L r : ℤ) + (T.radN.getD 19 0 : ℤ) ≤ 0) else decide ((l1L r : ℤ) + (T.radN.getD 19 0 : ℤ) ≤ e.2)

theorem dsg_sound (hoc : OKC T c h) (hN : T.N = 20) {b : Bool} (hd : dsgB T b = true) {p x : ℕ → ℂ} (hTc : (p, x) ∈ T.Tc) :
    (b = true → (x 19).re ≤ 0) ∧ (b = false → 0 ≤ (x 19).re) := by
  have h3 : T.pcs.length = 3 := (shape_facts hoc.ok.shape).1
  obtain ⟨⟨q, y⟩, ⟨hq, hg, hbox⟩, e⟩ := hTc
  have e2 : (T.cpt (q, y)).2 = x := congrArg Prod.snd e
  have h19 : 19 < T.N := by omega
  have hx : x 19 = y 19 := by
    have b := T.cpt_snd_lt (q, y) 19 h19
    rw [T.xv1_eq h3 hoc.ok.hpar q _ 19 h19, bF0 (hoc.hB 19 h19), zero_add] at b
    rw [← e2]; exact b
  have z := T.zrN_cen hoc.hcen1 hoc.hsgd q 19 (by omega)
  rw [(zrn (n := T.N) (x := T.cen q) h19).1] at z
  have hb := (hbox 19 h19).1
  have hS : (0 : ℝ) < 2 ^ T.K.S := by positivity
  unfold radR at hb
  rw [z] at hb
  -- the polynomial against its constant term
  unfold dsgB at hd
  cases hl : T.digJ 19 with
  | nil => rw [hl] at hd; simp at hd
  | cons e r =>
    rw [hl] at hd hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨he, hd⟩ := hd
    have hp : pvL (e :: r) (MixTMS.clamp q) = (e.2 : ℝ) + pvL r (MixTMS.clamp q) := by
      rw [pvL_cons, he]; unfold MixTMS.mono; simp
    have hr := abs_pvL_le r (MixTMS.clamp q) (MixTMS.clamp_inBox q)
    rw [hp] at hb
    have hb' : |(y 19).re * 2 ^ T.K.S - ((e.2 : ℝ) + pvL r (MixTMS.clamp q))| ≤ (T.radN.getD 19 0 : ℝ) := by
      have k : (y 19).re * 2 ^ T.K.S - ((e.2 : ℝ) + pvL r (MixTMS.clamp q)) = ((y 19).re - ((e.2 : ℝ) + pvL r (MixTMS.clamp q)) / 2 ^ T.K.S) * 2 ^ T.K.S := by
        rw [sub_mul, div_mul_cancel₀ _ hS.ne']
      rw [k, abs_mul, abs_of_pos hS]
      calc _ ≤ (T.radN.getD 19 0 : ℝ) / 2 ^ T.K.S * 2 ^ T.K.S := by gcongr
        _ = _ := div_mul_cancel₀ _ hS.ne'
    rw [abs_le] at hb' hr
    rw [hx]
    refine ⟨fun hb1 => ?_, fun hb1 => ?_⟩
    · rw [hb1] at hd
      simp only [ite_true, decide_eq_true_eq] at hd
      have hd' : (e.2 : ℝ) + (l1L r : ℝ) + (T.radN.getD 19 0 : ℝ) ≤ 0 := by exact_mod_cast hd
      have : (y 19).re * 2 ^ T.K.S ≤ 0 := by linarith [hb'.2, hr.2]
      by_contra hn
      push_neg at hn
      nlinarith [mul_pos hn hS]
    · rw [hb1] at hd
      simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at hd
      have hd' : (l1L r : ℝ) + (T.radN.getD 19 0 : ℝ) ≤ (e.2 : ℝ) := by exact_mod_cast hd
      have : 0 ≤ (y 19).re * 2 ^ T.K.S := by linarith [hb'.1, hr.1]
      by_contra hn
      push_neg at hn
      nlinarith [mul_neg_of_neg_of_pos hn hS]

/-- the root of a real number with a sign -/
theorem root_cj {δ D : ℂ} (e : δ ^ 2 = D) (hD : conj D = D) (b : Bool) (h : (b = true → D.re ≤ 0) ∧ (b = false → 0 ≤ D.re)) : conj δ = sn b * δ := by
  have i1 : D.im = 0 := Complex.conj_eq_iff_im.mp hD
  have r2 : D.re = δ.re * δ.re - δ.im * δ.im := by rw [← e, pow_two, Complex.mul_re]
  have i2 : δ.re * δ.im + δ.im * δ.re = 0 := by rw [← i1, ← e, pow_two, Complex.mul_im]
  have hp : δ.re * δ.im = 0 := by linarith
  cases b
  · have h := h.2 rfl
    have hi : δ.im = 0 := by
      rcases mul_eq_zero.mp hp with a | a
      · rw [a] at r2
        have : δ.im * δ.im ≤ 0 := by linarith
        exact mul_self_eq_zero.mp (le_antisymm this (mul_self_nonneg _))
      · exact a
    rw [sn_f, one_mul]
    exact Complex.conj_eq_iff_im.mpr hi
  · have h := h.1 rfl
    have hi : δ.re = 0 := by
      rcases mul_eq_zero.mp hp with a | a
      · exact a
      · rw [a] at r2
        have : δ.re * δ.re ≤ 0 := by linarith
        exact mul_self_eq_zero.mp (le_antisymm this (mul_self_nonneg _))
    rw [sn_t]
    refine Complex.ext ?_ ?_
    · rw [Complex.conj_re, neg_one_mul, Complex.neg_re, hi, neg_zero]
    · rw [Complex.conj_im, neg_one_mul, Complex.neg_im]

/-! ### 4. the kill -/

/-- **a pair box with two real zeros** -/
theorem kl_real2 {J : ℕ} (hJ : J < 10) (hoc : OKC T c h) (hc : BoxK2 k2P J C T) (im : Bool) (hs : symF T (nb2 im J) = true) (hd : dsgB T (nb im J) = true) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z2 J (ZK C T) → kP.Rel x u → Z10 ρ u → RealQ (ρ, u) := by
  intro ρ u x hT hu _
  have hu : u = uX x := hu
  obtain ⟨y, δ, ⟨hM, hTc, hz⟩, hδ, hx⟩ := hT
  have hx : x = fun j => mOf y j + δ * hOf J y j := hx
  have hTc : (C.psi ρ, y) ∈ T.Tc := hTc
  have hy0 : ∀ j, 20 ≤ j → y j = 0 := hc.pad hTc
  have hz' := zero_cj hJ hc im hM.1 hy0 hz
  have hfix := hc.hu _ hTc _ (tc_cj hoc hs hTc) rfl hz hz'
  have hy : y = cj (nb2 im J) y := congrArg Prod.snd hfix
  have hD : conj (y 19) = y 19 := by
    have := congrFun hy 19
    rw [cj_19] at this
    exact this.symm
  have hr := root_cj hδ hD (nb im J) (dsg_sound hoc hc.hN hd hTc)
  refine ⟨1, one_pow 3, fun j hj => ⟨(x j).re, ?_⟩⟩
  rw [one_mul, hu]
  change x j = _
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  have m1 : conj (mOf y j) = mOf y j := by
    have := mOf_cj im J y j
    rw [← hy, nb_hi im hj, sn_f, one_mul] at this
    exact this.symm
  have h1 : conj (hOf J y j) = sn (nb im J) * hOf J y j := by
    have := hOf_cj im hJ y j
    rw [← hy, nb_hi im hj, sn_f, mul_one] at this
    calc conj (hOf J y j) = sn (nb im J) * sn (nb im J) * conj (hOf J y j) := by rw [sn_sq, one_mul]
      _ = sn (nb im J) * (sn (nb im J) * conj (hOf J y j)) := by ring
      _ = _ := by rw [← this]
  rw [hx]
  change conj (mOf y j + δ * hOf J y j) = mOf y j + δ * hOf J y j
  rw [map_add, map_mul, m1, h1, hr]
  linear_combination (δ * hOf J y j) * sn_sq (nb im J)

/-- the kill parameter of a pair box with two real zeros -/
theorem kr_real2 {J : ℕ} (hJ : J < 10) (hoc : OKC T c h) (hc : BoxK2 k2P J C T) (im : Bool) (hs : symF T (nb2 im J) = true) (hd : dsgB T (nb im J) = true) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z2 J (ZK C T) → kP.Rel x u → Z10 ρ u → KR (ρ, u) := fun ρ u x a b c => Or.inr (kl_real2 hJ hoc hc im hs hd ρ u x a b c)

end

end C31R

#print axioms C31R.kr_real2

import K40W.FltV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FltV2` (k40Leaf1, 2026-12-23): floating registers, second part: constants, variables, inverse, inverse square root

* `cstF a1 a2 b1 b2 q`: the number `((a1 - a2) + (b1 - b2) i) / 2 ^ q`; `tF1, tF2, tF3`: the variables `t1, t2, t3`; `natF n e`: the number `n`;
* `shF x e`: the value divided by `2 ^ e` (same digits); `slkF x t`: the rest larger by `t`;
* `invF x`: `1 / v` (the check gives `v ≠ 0`); `isqF x`: some `w` with `w ^ 2 v = 1`, from ONE approximation `lam` that the kernel makes from the constant digits (no proof about `lam`).
-/

namespace K40W.Flt

open PT PT.L35 Finset

/-! ## 1. constants and variables -/

/-- the number `((a1 - a2) + (b1 - b2) i) / 2 ^ q`, EXACT: the digits are scaled up first, the rest is 0 -/
def cstF {A : Type} (a1 a2 b1 b2 q : ℕ) (k : FR → Option A) : Option A :=
  frc (Nat.add (Nat.add a1 a2) (Nat.add b1 b2)) fun n => onlyIf (Nat.ble n (nat_lit 0xffffffff)) (frc (upE n) fun e => onlyIf (Nat.ble e (nat_lit 31)) <| frc (Nat.shiftLeft n e) fun M =>
    onlyIf (Nat.beq (Nat.land M WM) (nat_lit 0)) (frc (Nat.sub (Nat.add (Nat.shiftLeft a1 e) (Nat.pow 2 10400)) (Nat.shiftLeft a2 e)) fun a =>
      frc (Nat.sub (Nat.add (Nat.shiftLeft b1 e) (Nat.pow 2 10400)) (Nat.shiftLeft b2 e)) fun b => frc (Nat.add q e) fun q' => k ⟨a, b, M, q'⟩))

/-- its value -/
noncomputable def cstV (a1 a2 b1 b2 q : ℕ) : ℂ := ((((a1 : ℤ) - a2 : ℤ) : ℂ) + (((b1 : ℤ) - b2 : ℤ) : ℂ) * Complex.I) / 2 ^ q

theorem pNN0 : Nat.pow 2 10400 = NN0 := rfl

theorem cst_reg {μ : ℕ → ℂ} (h : Mo y μ) {a1 a2 b1 b2 q : ℕ} (hs : a1 + a2 + (b1 + b2) ≤ 0x7fffffffffffffff) :
    Rg y μ 1 q (Nat.sub (Nat.add a1 (Nat.pow 2 10400)) a2) (Nat.sub (Nat.add b1 (Nat.pow 2 10400)) b2) (Nat.add (Nat.add a1 a2) (Nat.add b1 b2)) (cstV a1 a2 b1 b2 q) := by
  have hN : 0x7fffffffffffffff < NN0 := by decide +kernel
  rw [pNN0]
  have sub1 : ∀ {u v : ℕ}, u + v < NN0 → Nat.sub (Nat.add u NN0) v < 2 * y.N ∧ ((Nat.sub (Nat.add u NN0) v : ℕ) : ℤ) ≡ (u : ℤ) - v [ZMOD (y.N : ℤ)] := by
    intro u v huv
    have e : Nat.sub (Nat.add u NN0) v = u + NN0 - v := rfl
    rw [e, yN]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    have : ((u : ℤ) + (NN0 : ℤ) - v) - (u - v) = (NN0 : ℤ) := by ring
    exact Int.modEq_iff_dvd.mpr ⟨-1, by linarith⟩
  obtain ⟨p1, p2⟩ := sub1 (u := a1) (v := a2) (by omega)
  obtain ⟨p3, p4⟩ := sub1 (u := b1) (v := b2) (by omega)
  refine Rg.cst h _ _ p1 p3 p2 p4 ?_ (lt_of_le_of_lt hs (by rw [yu]; norm_num))
  show ((a1 : ℤ) - a2) ^ 2 + ((b1 : ℤ) - b2) ^ 2 ≤ ((a1 + a2 + (b1 + b2) : ℕ) : ℤ) ^ 2
  push_cast
  have q1 : (0 : ℤ) ≤ a1 := Int.natCast_nonneg _
  have q2 : (0 : ℤ) ≤ a2 := Int.natCast_nonneg _
  have q3 : (0 : ℤ) ≤ b1 := Int.natCast_nonneg _
  have q4 : (0 : ℤ) ≤ b2 := Int.natCast_nonneg _
  nlinarith [mul_nonneg q1 q2, mul_nonneg q3 q4, mul_nonneg q1 q3, mul_nonneg q1 q4, mul_nonneg q2 q3, mul_nonneg q2 q4]

theorem cstV_up (a1 a2 b1 b2 q e : ℕ) : cstV (Nat.shiftLeft a1 e) (Nat.shiftLeft a2 e) (Nat.shiftLeft b1 e) (Nat.shiftLeft b2 e) (Nat.add q e) = cstV a1 a2 b1 b2 q := by
  have sh (u : ℕ) : Nat.shiftLeft u e = u * 2 ^ e := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  have h2 : (2 : ℂ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : (2 : ℂ) ^ q ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold cstV
  rw [sh, sh, sh, sh]
  show _ / 2 ^ (q + e) = _
  push_cast
  rw [pow_add]
  field_simp

theorem cstF_ok {A : Type} {a1 a2 b1 b2 q : ℕ} {k : FR → Option A} {r : A} (h : cstF a1 a2 b1 b2 q k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → HolF μ z (fun _ => cstV a1 a2 b1 b2 q) := by
  unfold cstF at h
  rw [frc_eq] at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨e, he⟩ : ∃ e, e = upE (Nat.add (Nat.add a1 a2) (Nat.add b1 b2)) := ⟨_, rfl⟩
  rw [← he, frc_eq] at h
  clear he
  obtain ⟨c3, h⟩ := onlyIf_ok h
  have he' : e ≤ 31 := Nat.le_of_ble_eq_true c3
  rw [frc_eq] at h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  rw [frc_eq, frc_eq, frc_eq] at h
  refine ⟨_, h, fun μ hμ p => ⟨?_, Nat.eq_of_beq_eq_true c2⟩⟩
  have hn : a1 + a2 + (b1 + b2) ≤ 0xffffffff := Nat.le_of_ble_eq_true c1
  have sh (u : ℕ) : Nat.shiftLeft u e = u * 2 ^ e := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  have eM : Nat.add (Nat.add (Nat.shiftLeft a1 e) (Nat.shiftLeft a2 e)) (Nat.add (Nat.shiftLeft b1 e) (Nat.shiftLeft b2 e)) = Nat.shiftLeft (Nat.add (Nat.add a1 a2) (Nat.add b1 b2)) e := by
    rw [sh, sh, sh, sh, sh]
    show a1 * 2 ^ e + a2 * 2 ^ e + (b1 * 2 ^ e + b2 * 2 ^ e) = (a1 + a2 + (b1 + b2)) * 2 ^ e
    ring
  have hs : Nat.shiftLeft a1 e + Nat.shiftLeft a2 e + (Nat.shiftLeft b1 e + Nat.shiftLeft b2 e) ≤ 0x7fffffffffffffff := by
    have e1 : Nat.shiftLeft a1 e + Nat.shiftLeft a2 e + (Nat.shiftLeft b1 e + Nat.shiftLeft b2 e) = (a1 + a2 + (b1 + b2)) * 2 ^ e := by rw [sh, sh, sh, sh]; ring
    rw [e1]
    calc (a1 + a2 + (b1 + b2)) * 2 ^ e ≤ 0xffffffff * 2 ^ 31 := Nat.mul_le_mul hn (Nat.pow_le_pow_right (by norm_num) he')
      _ ≤ 0x7fffffffffffffff := by norm_num
  have r1 := cst_reg (hμ p) (q := Nat.add q e) hs
  rw [eM, cstV_up] at r1
  exact r1

/-- the number `n` at the scale `e` -/
def natF (n e : ℕ) : FR := ⟨Nat.shiftLeft n e, 0, Nat.shiftLeft n e, e⟩

theorem natF_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo y (μ p)) {n e : ℕ} (h : Nat.ble (Nat.shiftLeft n e) (nat_lit 0x7fffffff_ffffffff) = true) (w : Nat.beq (Nat.land (Nat.shiftLeft n e) WM) 0 = true) :
    HolF μ (natF n e) (fun _ => (n : ℂ)) := by
  intro p
  refine ⟨?_, Nat.eq_of_beq_eq_true w⟩
  have hs : Nat.shiftLeft n e = n * 2 ^ e := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  have hle : Nat.shiftLeft n e ≤ 0x7fffffffffffffff := Nat.le_of_ble_eq_true h
  have hN : 0x7fffffffffffffff < NN0 := by decide +kernel
  have r := Rg.cst (hμ p) (q := e) (Nat.shiftLeft n e : ℤ) 0 (a := Nat.shiftLeft n e) (b := 0) (n := Nat.shiftLeft n e) (by rw [yN]; omega) (by rw [yN]; omega) (Int.ModEq.refl _) (Int.ModEq.refl _) (by simp)
    (lt_of_le_of_lt hle (by rw [yu]; norm_num))
  have e2 : (((Nat.shiftLeft n e : ℕ) : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I = (n : ℂ) * 2 ^ e := by rw [hs]; push_cast; ring
  rw [e2, mul_div_assoc, div_self (pow_ne_zero _ two_ne_zero), mul_one] at r
  exact r

/-- the register of the monomial at the place `s` (class 1) -/
def plF (s : ℕ) : FR := ⟨Nat.shiftLeft 1 (Nat.add (Nat.mul 80 s) 31), 0, Nat.shiftLeft 1 111, 31⟩

theorem plF_ok {μ : ℕ → ℂ} {s : ℕ} (hs : s < y.L) (hK : y.K s = true) (hc : y.cl s = 1) (hz : Nat.shiftLeft 1 (Nat.add (Nat.mul 80 s) 31) < NN0) : Rg y μ 1 (plF s).q (plF s).a (plF s).b (plF s).m (μ s) := by
  have ea : Nat.shiftLeft 1 (Nat.add (Nat.mul 80 s) 31) = 2 ^ 31 * (2 ^ 80) ^ s := by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul, ← pow_mul, ← pow_add]
    show 2 ^ (80 * s + 31) = _
    rw [Nat.add_comm]
  have cx1 (r : ℕ) : cx (fun r => if r = s then (2 : ℤ) ^ 31 else 0) (fun _ => 0) r = if r = s then (2 : ℂ) ^ 31 else 0 := by
    by_cases h : r = s
    · simp only [cx, h, ite_true]; push_cast; ring
    · simp [cx, h]
  refine ⟨⟨fun r => if r = s then (2 : ℤ) ^ 31 else 0, fun _ => 0, fun d => if d = 1 then 2 ^ 31 else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r _ h
    have hne : r ≠ s := by rintro rfl; rw [hK] at h; exact Bool.noConfusion h
    rw [cx1]; simp [hne]
  · have : PT.ev (2 ^ y.W) y.L (fun r => if r = s then (2 : ℤ) ^ 31 else 0) = 2 ^ 31 * (2 ^ y.W) ^ s := by
      unfold PT.ev
      rw [sum_eq_single s (fun r _ h => by simp [h]) (fun h => absurd (mem_range.mpr hs) h)]
      simp
    rw [this]
    show ((Nat.shiftLeft 1 (Nat.add (Nat.mul 80 s) 31) : ℕ) : ℤ) ≡ _ [ZMOD _]
    rw [ea]; push_cast; exact Int.ModEq.refl _
  · have : PT.ev (2 ^ y.W) y.L (fun _ => (0 : ℤ)) = 0 := by unfold PT.ev; simp
    rw [this]; exact Int.ModEq.refl _
  · show Nat.shiftLeft 1 111 = _
    rw [ndr_eq]; decide +kernel
  · intro d _
    show (if d = 1 then 2 ^ 31 else 0) < 1 * 2 ^ y.u
    rw [yu]; split_ifs <;> norm_num
  · intro d _
    unfold cn
    rw [sum_congr rfl fun r _ => by rw [cx1], sum_eq_single s (fun r _ h => by simp [h]) (fun h => absurd (mem_range.mpr hs) h), hc]
    by_cases hd : d = 1
    · subst hd; simp only [hK, true_and, ite_true]; rw [norm_pow, Complex.norm_ofNat]; norm_num
    · have hd' : ¬ (1 = d) := fun h => hd h.symm
      simp [hd, hd']
  · have e : PT.val y μ (cx (fun r => if r = s then (2 : ℤ) ^ 31 else 0) (fun _ => 0)) = 2 ^ 31 * μ s := by
      unfold PT.val
      rw [sum_congr rfl fun r _ => by rw [cx1], sum_eq_single s (fun r _ h => by simp [h]) (fun h => absurd (mem_range.mpr hs) h)]
      simp [hK]
    rw [e]
    show ‖μ s * 2 ^ 31 - 2 ^ 31 * μ s‖ ≤ _
    rw [mul_comm, sub_self, norm_zero]; positivity
  · show Nat.shiftLeft 1 (Nat.add (Nat.mul 80 s) 31) < 1 * (2 * y.N)
    rw [yN]; omega
  · show 0 < 1 * (2 * y.N)
    rw [yN]; have := NN0_pos; omega

/-- the point of the parameters with the free complex variable `ζ` of the evaluator -/
structure Pnt where
  t1 : ℝ
  t2 : ℝ
  t3 : ℝ
  z : ℂ
  h1 : |t1| ≤ 1
  h2 : |t2| ≤ 1
  h3 : |t3| ≤ 1
  hz : ‖z‖ ≤ 1

/-- the monomials at a point -/
noncomputable def Pnt.mu (p : Pnt) : ℕ → ℂ := L35.mu p.t1 p.t2 p.t3 p.z
theorem Pnt.mo (p : Pnt) : Mo y p.mu := L35.mo p.h1 p.h2 p.h3 p.hz

/-- `t1` -/
def tF1 : FR := plF 30
/-- `t2` -/
def tF2 : FR := plF 35
/-- `t3` -/
def tF3 : FR := plF 37

section Vars

variable {P : Type} (π : P → Pnt)

theorem tF1_ok : HolF (fun p => (π p).mu) tF1 (fun p => ((π p).t1 : ℂ)) := fun p => by
  refine ⟨?_, by decide +kernel⟩
  have r := plF_ok (μ := (π p).mu) (s := 30) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : (π p).mu 30 = ((π p).t1 : ℂ) := by
    show mon ET _ _ _ _ 30 = _
    have e0 : tE ET 0 30 = 1 := by decide +kernel
    have e1 : tE ET 1 30 = 0 := by decide +kernel
    have e2 : tE ET 2 30 = 0 := by decide +kernel
    have e3 : tE ET 3 30 = 0 := by decide +kernel
    unfold mon; rw [e0, e1, e2, e3]; ring
  rw [e] at r; exact r

theorem tF2_ok : HolF (fun p => (π p).mu) tF2 (fun p => ((π p).t2 : ℂ)) := fun p => by
  refine ⟨?_, by decide +kernel⟩
  have r := plF_ok (μ := (π p).mu) (s := 35) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : (π p).mu 35 = ((π p).t2 : ℂ) := by
    show mon ET _ _ _ _ 35 = _
    have e0 : tE ET 0 35 = 0 := by decide +kernel
    have e1 : tE ET 1 35 = 1 := by decide +kernel
    have e2 : tE ET 2 35 = 0 := by decide +kernel
    have e3 : tE ET 3 35 = 0 := by decide +kernel
    unfold mon; rw [e0, e1, e2, e3]; ring
  rw [e] at r; exact r

theorem tF3_ok : HolF (fun p => (π p).mu) tF3 (fun p => ((π p).t3 : ℂ)) := fun p => by
  refine ⟨?_, by decide +kernel⟩
  have r := plF_ok (μ := (π p).mu) (s := 37) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : (π p).mu 37 = ((π p).t3 : ℂ) := by
    show mon ET _ _ _ _ 37 = _
    have e0 : tE ET 0 37 = 0 := by decide +kernel
    have e1 : tE ET 1 37 = 0 := by decide +kernel
    have e2 : tE ET 2 37 = 1 := by decide +kernel
    have e3 : tE ET 3 37 = 0 := by decide +kernel
    unfold mon; rw [e0, e1, e2, e3]; ring
  rw [e] at r; exact r

end Vars

end K40W.Flt

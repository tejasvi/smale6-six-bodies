import K40W.MassV1
import K40W.AutoShapeV1
import K40W.SizeV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40J.ShRegV1` (hDiagLead1, 2026-12-23): tests and letters on the floating registers (`K40W.FltV1 .. V3`), for the evaluator of the shape chart

* `Ho μ x z`: at ONE point the register `x` holds the number `z`; `con`: its constant digits and the rest `ot`; `up_le`, `lo`, `lo_le`: bounds of the modulus; tests `nz` (not 0), `posRe` (real part positive);
* `lamN`, `letL`: a root letter: numbers `l` with `|l ^ 2 X - 1| <= 1 / 4` made by the kernel, and the register of the root letter `ρ` (`RootOf l X ρ`);
* `big2`, `sizeB`: the size test in whole numbers; `sizeB_ok`: `Sized`.
-/

namespace K40J.Sh

open K40W K40W.Flt PT PT.L35

/-! ## 1. one register at one point -/

/-- at the point `μ` the register `x` holds the number `z` -/
abbrev Ho (μ : ℕ → ℂ) (x : FR) (z : ℂ) : Prop := HolF (fun _ : Unit => μ) x (fun _ => z)

theorem hz0 : ∀ s < y.L, y.K s = true → y.cl s = 0 → s = 0 := by
  have h : allN 130 (fun s => imp (tK KT s) (imp (Nat.beq (tC CT s) 0) (Nat.beq s 0))) = true := by decide +kernel
  intro s hs hK hc
  have := allN_spec h s hs
  beta_reduce at this
  have hK' : tK KT s = true := hK
  have hc' : Nat.beq (tC CT s) 0 = true := by have : tC CT s = 0 := hc; rw [this]; rfl
  rw [hK', hc'] at this
  exact Nat.eq_of_beq_eq_true this

/-- the class sums from 1 on and the rest -/
def ot (m : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (nat_lit 80)) (nat_lit 0xffffffffffffffffffff)

variable {μ : ℕ → ℂ} {x : FR} {z : ℂ}

theorem con (hμ : Mo y μ) (h : Ho μ x z) :
    ∃ X Y : ℤ, ((cz x.a : ℕ) : ℤ) = 2 ^ 39 + X ∧ ((cz x.b : ℕ) : ℤ) = 2 ^ 39 + Y ∧ ‖z * 2 ^ x.q - ((X : ℂ) + (Y : ℂ) * Complex.I)‖ ≤ (ot x.m : ℝ) := by
  obtain ⟨r, w⟩ := h ()
  exact r.con0 hμ lc.hWM lc.hk (by decide +kernel) (by decide +kernel) (juW (by norm_num)) w (by decide +kernel) hz0 (X1 := X1) rfl

/-- upper bound of the modulus -/
theorem up_le (hμ : Mo y μ) (h : Ho μ x z) : ‖z‖ * 2 ^ x.q ≤ (tm x.m : ℝ) := L35.tot hμ (h ()).1 (by norm_num)

theorem OFe : ((OF : ℕ) : ℤ) = 2 ^ 39 := by decide +kernel

/-- square of the modulus of the constant digits -/
def cs (x : FR) : ℕ := Nat.add (Nat.mul (adf (cz x.a) OF) (adf (cz x.a) OF)) (Nat.mul (adf (cz x.b) OF) (adf (cz x.b) OF))

theorem cs_eq {X Y : ℤ} (h1 : ((cz x.a : ℕ) : ℤ) = 2 ^ 39 + X) (h2 : ((cz x.b : ℕ) : ℤ) = 2 ^ 39 + Y) : ((cs x : ℕ) : ℝ) = (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 := by
  have e1 : adf (cz x.a) OF = X.natAbs := adf_eq (by rw [h1, OFe])
  have e2 : adf (cz x.b) OF = Y.natAbs := adf_eq (by rw [h2, OFe])
  have e : ((cs x : ℕ) : ℤ) = X ^ 2 + Y ^ 2 := by
    show ((adf (cz x.a) OF * adf (cz x.a) OF + adf (cz x.b) OF * adf (cz x.b) OF : ℕ) : ℤ) = _
    rw [e1, e2, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.natAbs_mul_self', Int.natAbs_mul_self']; ring
  exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) e

theorem norm_XY (X Y : ℤ) : ‖((X : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 2 = (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  ring

/-- lower bound of the modulus, in the units of the register (0 if there is none) -/
def lo (x : FR) : ℕ := frc (cs x) fun D => frc (Nat.sub (sqt D) 1) fun R => bsel (Nat.ble (Nat.mul R R) D) (Nat.sub R (ot x.m)) 0

theorem lo_le (hμ : Mo y μ) (h : Ho μ x z) : (lo x : ℝ) ≤ ‖z‖ * 2 ^ x.q := by
  obtain ⟨X, Y, h1, h2, h3⟩ := con hμ h
  unfold lo
  rw [frc_eq, frc_eq]
  obtain ⟨R, hR⟩ : ∃ R, R = Nat.sub (sqt (cs x)) 1 := ⟨_, rfl⟩
  rw [← hR]
  have nn : ‖z * 2 ^ x.q‖ = ‖z‖ * 2 ^ x.q := by rw [norm_mul, norm_pow, Complex.norm_ofNat]
  cases c : Nat.ble (Nat.mul R R) (cs x) with
  | false => rw [bsel_f]; simp only [Nat.cast_zero]; positivity
  | true =>
    rw [bsel_t]
    have k : R * R ≤ cs x := Nat.le_of_ble_eq_true c
    have k' : (R : ℝ) ^ 2 ≤ ‖((X : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 2 := by
      rw [norm_XY, ← cs_eq h1 h2, pow_two]; exact_mod_cast k
    have k2 := le_of_sq_le_sq k' (norm_nonneg _)
    have k3 : ‖((X : ℂ) + (Y : ℂ) * Complex.I)‖ ≤ ‖z‖ * 2 ^ x.q + ot x.m := by
      rw [← nn]
      calc ‖((X : ℂ) + (Y : ℂ) * Complex.I)‖ = ‖z * 2 ^ x.q - (z * 2 ^ x.q - ((X : ℂ) + (Y : ℂ) * Complex.I))‖ := by congr 1; ring
        _ ≤ ‖z * 2 ^ x.q‖ + ‖z * 2 ^ x.q - ((X : ℂ) + (Y : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have k4 : ((R - ot x.m : ℕ) : ℝ) ≤ max ((R : ℝ) - ot x.m) 0 := by
      rcases le_total (ot x.m) R with hh | hh
      · rw [Nat.cast_sub hh]; exact le_max_left _ _
      · rw [Nat.sub_eq_zero_of_le hh, Nat.cast_zero]; exact le_max_right _ _
    refine k4.trans (max_le (by linarith) (by positivity))

/-- the number in the register is not 0 -/
def nz (x : FR) : Bool := frc (ot x.m) fun o => Nat.blt (Nat.mul o o) (cs x)

theorem nz_ok (hμ : Mo y μ) (h : Ho μ x z) (ht : nz x = true) : z ≠ 0 := by
  obtain ⟨X, Y, h1, h2, h3⟩ := con hμ h
  intro h0
  unfold nz at ht
  rw [frc_eq] at ht
  have k : ot x.m * ot x.m < cs x := Nat.ble_eq.mp ht
  rw [h0, zero_mul, zero_sub, norm_neg] at h3
  have k2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [norm_XY, ← cs_eq h1 h2] at k2
  have k3 : ((ot x.m : ℕ) : ℝ) ^ 2 < (cs x : ℝ) := by rw [pow_two]; exact_mod_cast k
  linarith

/-- the real part is positive -/
def posRe (x : FR) : Bool := Nat.blt (Nat.add OF (ot x.m)) (cz x.a)

theorem re_dist {z : ℂ} {q : ℕ} {X Y : ℤ} {o : ℝ} (h : ‖z * 2 ^ q - ((X : ℂ) + (Y : ℂ) * Complex.I)‖ ≤ o) : |z.re * 2 ^ q - X| ≤ o := by
  have e : (z * 2 ^ q - ((X : ℂ) + (Y : ℂ) * Complex.I)).re = z.re * 2 ^ q - X := by
    have : (2 : ℂ) ^ q = ((2 ^ q : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.sub_re, Complex.re_mul_ofReal, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    ring
  rw [← e]
  exact (Complex.abs_re_le_norm _).trans h

theorem posRe_ok (hμ : Mo y μ) (h : Ho μ x z) (ht : posRe x = true) : 0 < z.re := by
  obtain ⟨X, Y, h1, h2, h3⟩ := con hμ h
  have k : OF + ot x.m < cz x.a := Nat.ble_eq.mp ht
  have k1 : ((OF : ℕ) : ℤ) + (ot x.m : ℤ) < ((cz x.a : ℕ) : ℤ) := by exact_mod_cast k
  rw [OFe, h1] at k1
  have k2 : (ot x.m : ℤ) < X := by linarith
  have k3 : ((ot x.m : ℕ) : ℝ) < (X : ℝ) := by exact_mod_cast k2
  have k4 := (abs_le.mp (re_dist h3)).1
  by_contra hn
  have : z.re * 2 ^ x.q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) (by positivity)
  linarith

/-- the modulus is above 1 -/
def gt1 (x : FR) : Bool := frc (Nat.add (Nat.shiftLeft 1 x.q) (ot x.m)) fun o => Nat.blt (Nat.mul o o) (cs x)

theorem gt1_ok (hμ : Mo y μ) (h : Ho μ x z) (ht : gt1 x = true) : 1 < ‖z‖ := by
  obtain ⟨X, Y, h1, h2, h3⟩ := con hμ h
  unfold gt1 at ht
  rw [frc_eq] at ht
  have k : (Nat.shiftLeft 1 x.q + ot x.m) * (Nat.shiftLeft 1 x.q + ot x.m) < cs x := Nat.ble_eq.mp ht
  have e : Nat.shiftLeft 1 x.q = 2 ^ x.q := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
  rw [e] at k
  have k1 : ((2 : ℝ) ^ x.q + ot x.m) ^ 2 < ‖((X : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_XY, ← cs_eq h1 h2, pow_two]; exact_mod_cast k
  have k2 := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) k1
  have k3 : ‖((X : ℂ) + (Y : ℂ) * Complex.I)‖ ≤ ‖z * 2 ^ x.q‖ + ot x.m := by
    calc ‖((X : ℂ) + (Y : ℂ) * Complex.I)‖ = ‖z * 2 ^ x.q - (z * 2 ^ x.q - ((X : ℂ) + (Y : ℂ) * Complex.I))‖ := by congr 1; ring
      _ ≤ ‖z * 2 ^ x.q‖ + ‖z * 2 ^ x.q - ((X : ℂ) + (Y : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at k3
  have p : (0 : ℝ) < 2 ^ x.q := by positivity
  have k4 : 1 * (2 : ℝ) ^ x.q < ‖z‖ * 2 ^ x.q := by linarith
  exact lt_of_mul_lt_mul_right k4 p.le

/-- the real part is below `-1/2` -/
def ltHalf (x : FR) : Bool := Nat.blt (Nat.add (Nat.mul 2 (Nat.add (cz x.a) (ot x.m))) (Nat.shiftLeft 1 x.q)) (Nat.mul 2 OF)

theorem ltHalf_ok (hμ : Mo y μ) (h : Ho μ x z) (ht : ltHalf x = true) : z.re < -(1 / 2) := by
  obtain ⟨X, Y, h1, h2, h3⟩ := con hμ h
  have k : 2 * (cz x.a + ot x.m) + Nat.shiftLeft 1 x.q < 2 * OF := Nat.ble_eq.mp ht
  have e : Nat.shiftLeft 1 x.q = 2 ^ x.q := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
  rw [e] at k
  have k1 : 2 * (((cz x.a : ℕ) : ℤ) + (ot x.m : ℤ)) + 2 ^ x.q < 2 * ((OF : ℕ) : ℤ) := by exact_mod_cast k
  rw [OFe, h1] at k1
  have k2 : 2 * (X + (ot x.m : ℤ)) + 2 ^ x.q < 0 := by linarith
  have k3 : 2 * ((X : ℝ) + ((ot x.m : ℕ) : ℝ)) + 2 ^ x.q < 0 := by exact_mod_cast k2
  have k4 := (abs_le.mp (re_dist h3)).2
  have p : (0 : ℝ) < 2 ^ x.q := by positivity
  have k5 : z.re * 2 ^ x.q < -(1 / 2) * 2 ^ x.q := by linarith
  exact lt_of_mul_lt_mul_right k5 p.le

/-! ## 2. a root letter -/

/-- the constant of a letter, as numbers -/
structure Lt where
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
  q : ℕ

/-- its value -/
noncomputable def Lt.val (l : Lt) : ℂ := cstV l.a1 l.a2 l.b1 l.b2 l.q

/-- the two cases of the sign of the imaginary part -/
def lamE {A : Type} (L1 L2 q : ℕ) (c : Bool) (k : Lt → FR → Option A) : Option A :=
  bsel c (cstF L1 0 0 L2 q (k ⟨L1, 0, 0, L2, q⟩)) (cstF L1 0 L2 0 q (k ⟨L1, 0, L2, 0, q⟩))

theorem lamE_ok {A : Type} {L1 L2 q : ℕ} {c : Bool} {k : Lt → FR → Option A} {r : A} (h : lamE L1 L2 q c k = some r) : ∃ (l : Lt) (v : FR), k l v = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → Ho μ v l.val := by
  cases c with
  | true => obtain ⟨z, hz, H⟩ := cstF_ok (h : cstF L1 0 0 L2 q (k ⟨L1, 0, 0, L2, q⟩) = some r); exact ⟨⟨L1, 0, 0, L2, q⟩, z, hz, fun μ hμ => H _ fun _ => hμ⟩
  | false => obtain ⟨z, hz, H⟩ := cstF_ok (h : cstF L1 0 L2 0 q (k ⟨L1, 0, L2, 0, q⟩) = some r); exact ⟨⟨L1, 0, L2, 0, q⟩, z, hz, fun μ hμ => H _ fun _ => hμ⟩

/-- numbers and register of an approximation of `v^(-1/2)` (as `K40W.Flt.lamS`) -/
def lamN {A : Type} (x : FR) (k : Lt → FR → Option A) : Option A :=
  frc (Nat.add 32 (Nat.mod x.q 2)) fun s => frc (cz x.a) fun ca => frc (cz x.b) fun cb =>
    frc (sqt (Nat.shiftLeft (Nat.add (Nat.mul (adf ca OF) (adf ca OF)) (Nat.mul (adf cb OF) (adf cb OF))) (Nat.mul 2 s))) fun R =>
      frc (sqt (Nat.shiftRight (Nat.sub (Nat.add R (Nat.shiftLeft (Nat.sub ca OF) s)) (Nat.shiftLeft (Nat.sub OF ca) s)) 1)) fun U =>
        frc (sqt (Nat.shiftRight (Nat.sub (Nat.add R (Nat.shiftLeft (Nat.sub OF ca) s)) (Nat.shiftLeft (Nat.sub ca OF) s)) 1)) fun V =>
          frc (Nat.div (Nat.shiftLeft U 62) R) fun L1 => frc (Nat.div (Nat.shiftLeft V 62) R) fun L2 => frc (Nat.shiftRight (Nat.add x.q 1) 1) fun h =>
            onlyIf (Nat.ble h (nat_lit 46)) (frc (Nat.sub (nat_lit 46) h) fun q => lamE L1 L2 q (Nat.ble OF cb) k)

theorem lamN_ok {A : Type} {x : FR} {k : Lt → FR → Option A} {r : A} (h : lamN x k = some r) : ∃ (l : Lt) (v : FR), k l v = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → Ho μ v l.val := by
  unfold lamN at h
  rw [frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨-, h⟩ := onlyIf_ok h
  rw [frc_eq] at h
  exact lamE_ok h

/-- **a root letter**: numbers `l`, register of `ρ` -/
def letL {A : Type} (x : FR) (k : Lt → FR → Option A) : Option A :=
  lamN x fun l v => mulF v v fun v2 => mulF v2 x fun g => subF g oneF fun e =>
    onlyIf (Nat.ble (Nat.mul 4 (tm e.m)) (Nat.shiftLeft 1 e.q)) (pisqF e fun u => mulF v u fun w => mulF w w fun w2 => mulF w2 w fun p => k l p)

theorem letL_ok {A : Type} {x : FR} {k : Lt → FR → Option A} {r : A} (h : letL x k = some r) : ∃ (l : Lt) (p : FR), k l p = some r ∧
    ∀ μ : ℕ → ℂ, Mo y μ → ∀ X : ℂ, Ho μ x X → near l.val X ∧ ∃ ρ : ℂ, Ho μ p ρ ∧ RootOf l.val X ρ := by
  unfold letL at h
  obtain ⟨l, v, h, H0⟩ := lamN_ok h
  obtain ⟨v2, h, H1⟩ := mulF_ok h
  obtain ⟨g, h, H2⟩ := mulF_ok h
  obtain ⟨e, h, H3⟩ := subF_ok h
  obtain ⟨c, h⟩ := onlyIf_ok h
  obtain ⟨u, h, H4⟩ := pisqF_ok h
  obtain ⟨w, h, H5⟩ := mulF_ok h
  obtain ⟨w2, h, H6⟩ := mulF_ok h
  obtain ⟨p, h, H7⟩ := mulF_ok h
  refine ⟨l, p, h, fun μ hμ X hX => ?_⟩
  have m : ∀ _ : Unit, Mo y μ := fun _ => hμ
  have g0 := H0 μ hμ
  have g1 := H1 (fun _ : Unit => μ) m _ _ g0 g0
  have g2 := H2 (fun _ : Unit => μ) m _ _ g1 hX
  have g3 := H3 (fun _ : Unit => μ) m _ _ g2 (oneF_ok m)
  obtain ⟨ne, g4⟩ := H4 (fun _ : Unit => μ) m _ g3
  have g5 := H5 (fun _ : Unit => μ) m _ _ g0 g4
  have g6 := H6 (fun _ : Unit => μ) m _ _ g5 g5
  have g7 := H7 (fun _ : Unit => μ) m _ _ g6 g5
  have hc : 4 * tm e.m ≤ 2 ^ e.q := by
    have := Nat.le_of_ble_eq_true c
    rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at this
  obtain ⟨b1, b2⟩ := tot_le hμ (g3 ()).1 rfl hc
  obtain ⟨η, hη⟩ : ∃ η, η = l.val * l.val * X - 1 := ⟨_, rfl⟩
  have bη : ‖η‖ ≤ 3 / 4 := by rw [hη]; exact (b1.trans b2).trans (by norm_num)
  have e1 : l.val ^ 2 * X = 1 + η := by rw [hη]; ring
  have n1 : 1 + η ≠ 0 := by rw [hη]; exact ne ()
  refine ⟨near_of e1 bη, l.val ^ 3 * ih η ^ 3, g7.congr fun _ => by rw [hη]; ring, rootOf_of e1 bη ?_ (ih3_re_pos bη)⟩
  calc (1 + η) ^ 3 * (ih η ^ 3) ^ 2 = (ih η ^ 2 * (1 + η)) ^ 3 := by ring
    _ = 1 := by rw [ih_sq n1, one_pow]

/-! ## 3. the size test -/

/-- `4 |κ2|^2 |X1|^3 < |κ1|^2 |X2|^3` from whole numbers: `cL <= |κ1| 2^r1`, `|X1| 2^q1 <= U`, `|κ2| 2^r2 <= cU`, `L <= |X2| 2^q2` -/
def big2 (cL r1 U q1 cU r2 L q2 : ℕ) : Bool :=
  Nat.blt (Nat.mul (Nat.mul (nat_lit 4) (Nat.mul (Nat.mul cU cU) (Nat.mul (Nat.mul U U) U))) (Nat.pow 2 (Nat.add (Nat.mul 2 r1) (Nat.mul 3 q2))))
    (Nat.mul (Nat.mul (Nat.mul cL cL) (Nat.mul (Nat.mul L L) L)) (Nat.pow 2 (Nat.add (Nat.mul 2 r2) (Nat.mul 3 q1))))

theorem big2_ok {cL r1 U q1 cU r2 L q2 : ℕ} {k1 X1 k2 X2 : ℝ} (hk1 : (cL : ℝ) ≤ k1 * 2 ^ r1) (hX1 : X1 * 2 ^ q1 ≤ U) (hk2 : k2 * 2 ^ r2 ≤ cU) (hX2 : (L : ℝ) ≤ X2 * 2 ^ q2)
    (p1 : 0 ≤ X1) (p2 : 0 ≤ k2) (h : big2 cL r1 U q1 cU r2 L q2 = true) : 4 * k2 ^ 2 * X1 ^ 3 < k1 ^ 2 * X2 ^ 3 := by
  have k : 4 * (cU * cU * (U * U * U)) * 2 ^ (2 * r1 + 3 * q2) < cL * cL * (L * L * L) * 2 ^ (2 * r2 + 3 * q1) := Nat.ble_eq.mp h
  have k' : 4 * ((cU : ℝ) ^ 2 * (U : ℝ) ^ 3) * 2 ^ (2 * r1 + 3 * q2) < (cL : ℝ) ^ 2 * (L : ℝ) ^ 3 * 2 ^ (2 * r2 + 3 * q1) := by
    have : ((4 * (cU * cU * (U * U * U)) * 2 ^ (2 * r1 + 3 * q2) : ℕ) : ℝ) < ((cL * cL * (L * L * L) * 2 ^ (2 * r2 + 3 * q1) : ℕ) : ℝ) := by exact_mod_cast k
    push_cast at this
    calc _ = 4 * ((cU : ℝ) * cU * (U * U * U)) * 2 ^ (2 * r1 + 3 * q2) := by ring
      _ < _ := this
      _ = _ := by ring
  have a1 : (k2 * 2 ^ r2) ^ 2 ≤ (cU : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk2 2
  have a2 : (X1 * 2 ^ q1) ^ 3 ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hX1 3
  have a3 : (cL : ℝ) ^ 2 ≤ (k1 * 2 ^ r1) ^ 2 := pow_le_pow_left₀ (by positivity) hk1 2
  have a4 : (L : ℝ) ^ 3 ≤ (X2 * 2 ^ q2) ^ 3 := pow_le_pow_left₀ (by positivity) hX2 3
  have b1 := mul_le_mul a1 a2 (by positivity) (by positivity)
  have b2 := mul_le_mul a3 a4 (by positivity) (by positivity)
  have t : (0 : ℝ) < 2 ^ (2 * r1 + 3 * q2) * 2 ^ (2 * r2 + 3 * q1) := by positivity
  refine lt_of_mul_lt_mul_right ?_ t.le
  have p2r : (2 : ℝ) ^ (2 * r1 + 3 * q2) = (2 ^ r1) ^ 2 * (2 ^ q2) ^ 3 := by rw [pow_add, mul_comm 2 r1, mul_comm 3 q2, pow_mul, pow_mul]
  have p3r : (2 : ℝ) ^ (2 * r2 + 3 * q1) = (2 ^ r2) ^ 2 * (2 ^ q1) ^ 3 := by rw [pow_add, mul_comm 2 r2, mul_comm 3 q1, pow_mul, pow_mul]
  have c1 : 4 * k2 ^ 2 * X1 ^ 3 * (2 ^ (2 * r1 + 3 * q2) * 2 ^ (2 * r2 + 3 * q1)) = 4 * ((k2 * 2 ^ r2) ^ 2 * (X1 * 2 ^ q1) ^ 3) * 2 ^ (2 * r1 + 3 * q2) := by
    rw [p2r, p3r]; ring
  have c2 : k1 ^ 2 * X2 ^ 3 * (2 ^ (2 * r1 + 3 * q2) * 2 ^ (2 * r2 + 3 * q1)) = (k1 * 2 ^ r1) ^ 2 * (X2 * 2 ^ q2) ^ 3 * 2 ^ (2 * r2 + 3 * q1) := by
    rw [p2r, p3r]; ring
  rw [c1, c2]
  have d1 : 4 * ((k2 * 2 ^ r2) ^ 2 * (X1 * 2 ^ q1) ^ 3) * 2 ^ (2 * r1 + 3 * q2) ≤ 4 * ((cU : ℝ) ^ 2 * (U : ℝ) ^ 3) * 2 ^ (2 * r1 + 3 * q2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b1 (by norm_num)) (by positivity)
  have d2 : (cL : ℝ) ^ 2 * (L : ℝ) ^ 3 * 2 ^ (2 * r2 + 3 * q1) ≤ (k1 * 2 ^ r1) ^ 2 * (X2 * 2 ^ q2) ^ 3 * 2 ^ (2 * r2 + 3 * q1) := mul_le_mul_of_nonneg_right b2 (by positivity)
  linarith

/-- the first term is larger than the two others together -/
theorem big_of {κ1 κ2 κ3 X1 X2 X3 : ℂ} (h2 : 4 * ‖κ2‖ ^ 2 * ‖X1‖ ^ 3 < ‖κ1‖ ^ 2 * ‖X2‖ ^ 3) (h3 : 4 * ‖κ3‖ ^ 2 * ‖X1‖ ^ 3 < ‖κ1‖ ^ 2 * ‖X3‖ ^ 3) : Big κ1 κ2 κ3 X1 X2 X3 := by
  have pos {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {w : ℝ} (hw : 0 ≤ w) (h : 4 * t ^ 2 * w ^ 3 < u ^ 2 * ‖X2‖ ^ 3) : True := trivial
  have n2 : 0 < ‖X2‖ ^ 3 := by
    by_contra hn
    have e : ‖X2‖ ^ 3 = 0 := le_antisymm (not_lt.mp hn) (by positivity)
    rw [e, mul_zero] at h2
    exact absurd h2 (not_lt.mpr (by positivity))
  have n3 : 0 < ‖X3‖ ^ 3 := by
    by_contra hn
    have e : ‖X3‖ ^ 3 = 0 := le_antisymm (not_lt.mp hn) (by positivity)
    rw [e, mul_zero] at h3
    exact absurd h3 (not_lt.mpr (by positivity))
  obtain ⟨s2, hs2, e2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = ‖X2‖ ^ 3 := ⟨√(‖X2‖ ^ 3), Real.sqrt_pos.mpr n2, Real.sq_sqrt n2.le⟩
  obtain ⟨s3, hs3, e3⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = ‖X3‖ ^ 3 := ⟨√(‖X3‖ ^ 3), Real.sqrt_pos.mpr n3, Real.sq_sqrt n3.le⟩
  have b2 : ‖κ2‖ ^ 2 ≤ (‖κ2‖ / s2) ^ 2 * ‖X2‖ ^ 3 := by rw [← e2, div_pow, div_mul_cancel₀ _ (by positivity)]
  have b3 : ‖κ3‖ ^ 2 ≤ (‖κ3‖ / s3) ^ 2 * ‖X3‖ ^ 3 := by rw [← e3, div_pow, div_mul_cancel₀ _ (by positivity)]
  rcases (by positivity : 0 ≤ ‖X1‖ ^ 3).eq_or_lt with h0 | n1
  · refine ⟨‖κ2‖ / s2 + ‖κ3‖ / s3 + 1, ‖κ2‖ / s2, ‖κ3‖ / s3, by positivity, by positivity, by positivity, ?_, b2, b3, by linarith⟩
    rw [← h0, mul_zero]; positivity
  · obtain ⟨s1, hs1, e1⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = ‖X1‖ ^ 3 := ⟨√(‖X1‖ ^ 3), Real.sqrt_pos.mpr n1, Real.sq_sqrt n1.le⟩
    have key {κ : ℂ} {X : ℂ} {t : ℝ} (ht : 0 < t) (et : t ^ 2 = ‖X‖ ^ 3) (hh : 4 * ‖κ‖ ^ 2 * ‖X1‖ ^ 3 < ‖κ1‖ ^ 2 * ‖X‖ ^ 3) : 2 * (‖κ‖ / t) < ‖κ1‖ / s1 := by
      rw [← mul_div_assoc, div_lt_div_iff₀ ht hs1]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      calc (2 * ‖κ‖ * s1) ^ 2 = 4 * ‖κ‖ ^ 2 * ‖X1‖ ^ 3 := by rw [← e1]; ring
        _ < _ := hh
        _ = (‖κ1‖ * t) ^ 2 := by rw [← et]; ring
    have c2 := key hs2 e2 h2
    have c3 := key hs3 e3 h3
    exact ⟨‖κ1‖ / s1, ‖κ2‖ / s2, ‖κ3‖ / s3, by positivity, by positivity, by positivity, by rw [← e1, div_pow, div_mul_cancel₀ _ (by positivity)], b2, b3, by linarith⟩

/-- a register with its bounds as numbers -/
structure Bd where
  l : ℕ
  u : ℕ
  q : ℕ

def bdF (x : FR) (k : Bd → Bool) : Bool := frc (lo x) fun l => frc (tm x.m) fun u => k ⟨l, u, x.q⟩
theorem bdF_eq (x : FR) (k : Bd → Bool) : bdF x k = k ⟨lo x, tm x.m, x.q⟩ := by unfold bdF; rw [frc_eq, frc_eq]

/-- the first of three terms is the larger one -/
def big3 (c1 c2 c3 X1 X2 X3 : Bd) : Bool := bsel (big2 c1.l c1.q X1.u X1.q c2.u c2.q X2.l X2.q) (big2 c1.l c1.q X1.u X1.q c3.u c3.q X3.l X3.q) false

/-- **the size test** -/
def sizeB (c1 c2 c3 X1 X2 X3 : FR) : Bool :=
  bdF c1 fun c1 => bdF c2 fun c2 => bdF c3 fun c3 => bdF X1 fun X1 => bdF X2 fun X2 => bdF X3 fun X3 =>
    bsel (big3 c1 c2 c3 X1 X2 X3) true (bsel (big3 c2 c3 c1 X2 X3 X1) true (big3 c3 c1 c2 X3 X1 X2))

theorem big3_ok (hμ : Mo y μ) {c1 c2 c3 X1 X2 X3 : FR} {k1 k2 k3 x1 x2 x3 : ℂ} (g1 : Ho μ c1 k1) (g2 : Ho μ c2 k2) (g3 : Ho μ c3 k3) (h1 : Ho μ X1 x1) (h2 : Ho μ X2 x2) (h3 : Ho μ X3 x3)
    (h : big3 ⟨lo c1, tm c1.m, c1.q⟩ ⟨lo c2, tm c2.m, c2.q⟩ ⟨lo c3, tm c3.m, c3.q⟩ ⟨lo X1, tm X1.m, X1.q⟩ ⟨lo X2, tm X2.m, X2.q⟩ ⟨lo X3, tm X3.m, X3.q⟩ = true) : Big k1 k2 k3 x1 x2 x3 := by
  unfold big3 at h
  dsimp only at h
  cases c : big2 (lo c1) c1.q (tm X1.m) X1.q (tm c2.m) c2.q (lo X2) X2.q with
  | false => rw [c, bsel_f] at h; exact absurd h Bool.false_ne_true
  | true =>
    rw [c, bsel_t] at h
    exact big_of (big2_ok (lo_le hμ g1) (up_le hμ h1) (up_le hμ g2) (lo_le hμ h2) (norm_nonneg _) (norm_nonneg _) c) (big2_ok (lo_le hμ g1) (up_le hμ h1) (up_le hμ g3) (lo_le hμ h3) (norm_nonneg _) (norm_nonneg _) h)

theorem sizeB_ok (hμ : Mo y μ) {c1 c2 c3 X1 X2 X3 : FR} {k1 k2 k3 x1 x2 x3 : ℂ} (g1 : Ho μ c1 k1) (g2 : Ho μ c2 k2) (g3 : Ho μ c3 k3) (h1 : Ho μ X1 x1) (h2 : Ho μ X2 x2) (h3 : Ho μ X3 x3)
    (h : sizeB c1 c2 c3 X1 X2 X3 = true) : Sized k1 k2 k3 x1 x2 x3 := by
  unfold sizeB at h
  rw [bdF_eq, bdF_eq, bdF_eq, bdF_eq, bdF_eq, bdF_eq] at h
  revert h
  cases c : big3 ⟨lo c1, tm c1.m, c1.q⟩ ⟨lo c2, tm c2.m, c2.q⟩ ⟨lo c3, tm c3.m, c3.q⟩ ⟨lo X1, tm X1.m, X1.q⟩ ⟨lo X2, tm X2.m, X2.q⟩ ⟨lo X3, tm X3.m, X3.q⟩ with
  | true => exact fun _ => Or.inl (big3_ok hμ g1 g2 g3 h1 h2 h3 c)
  | false =>
    rw [bsel_f]
    cases c' : big3 ⟨lo c2, tm c2.m, c2.q⟩ ⟨lo c3, tm c3.m, c3.q⟩ ⟨lo c1, tm c1.m, c1.q⟩ ⟨lo X2, tm X2.m, X2.q⟩ ⟨lo X3, tm X3.m, X3.q⟩ ⟨lo X1, tm X1.m, X1.q⟩ with
    | true => exact fun _ => Or.inr (Or.inl (big3_ok hμ g2 g3 g1 h2 h3 h1 c'))
    | false => rw [bsel_f]; exact fun h => Or.inr (Or.inr (big3_ok hμ g3 g1 g2 h3 h1 h2 h))

end K40J.Sh

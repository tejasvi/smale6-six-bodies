import FPK.FSS
import Q2SM.SetV1
import Q2SM.SetT

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3200000

/-!
# Q2SM.SetT1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0, `d25 / sigma` small): **THE LEAF BODY OF CHART SML, CLASS 2, WITH THE FINER SET `Q2SM.GSetT`**

The letters `t` with `t^3 = d25 / sigma` and `d12 t / d25` are no functions of the Taylor models of a certificate. With `T` = the affine function of the line and one Newton step `S = T - (T^3 - Z1) / (3 T^2)`: `S^3 - Z1` is small, so there is a cube root `t` of `Z1` near `S`.
* **`cube_near`**: `|S| >= m`, `|S^3 - z| <= d <= m^3 / 8` give a cube root of `z` within `3 d / (8 m^2)` of `S`;
* `HT` (numbers of the check), `numT` (they fit together), `lettersT`, **`lineT`**, **`lettersT_spec`**, **`lineT_sound`**, `mem_T`, **`bodyT_sml2`** (as `Q2SM.bodyG_sml2`).
Standard axioms only. -/

namespace Q2SM

open MIXC K03HG.Count T85BP1 C143L1 GBQ1E1C RCLOC MixTM5 MixTMS A2FL2.KT A2FL2.KR A2FL2.MB A2FL2.K2C A2FL2.K2H A2FL2.K2H2 A2FL2.K2H5 EDGETRH1.TileRect EDGETRH1.TileLeaf A2FL2.T0S MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG HugeL1.Side HD45.PHD HDP1 HDP1.KL2 FPK.K1 FPK.FS

/-! ## a cube root near a number -/

theorem cube_one {w : ℂ} (h : ‖w - 1‖ ≤ 1 / 8) : ∃ u : ℂ, u ^ 3 = w ∧ ‖u - 1‖ ≤ 3 / 8 * ‖w - 1‖ := by
  obtain ⟨u0, hu0⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 3) (by norm_num)
  obtain ⟨o, ho⟩ : ∃ o : ℂ, o ^ 2 + o + 1 = 0 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by norm_num)
    exact ⟨(-1 + r) / 2, by linear_combination hr / 4⟩
  have o3 : o ^ 3 = 1 := by linear_combination (o - 1) * ho
  have key : ∃ u : ℂ, u ^ 3 = w ∧ ‖u - 1‖ ≤ 1 / 2 := by
    by_contra hc
    have a (u : ℂ) (hu : u ^ 3 = w) : 1 / 2 < ‖u - 1‖ := by
      by_contra h1; exact hc ⟨u, hu, not_lt.mp h1⟩
    have a0 := a u0 hu0
    have a1 := a (o * u0) (by rw [mul_pow, o3, one_mul]; exact hu0)
    have a2 := a (o ^ 2 * u0) (by rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, o3, one_pow, one_mul]; exact hu0)
    have e : (u0 - 1) * ((o * u0 - 1) * (o ^ 2 * u0 - 1)) = w - 1 := by
      rw [← hu0]; linear_combination (u0 ^ 3 - u0 ^ 2) * o3 + (u0 - u0 ^ 2) * ho
    have n := congrArg norm e
    rw [norm_mul, norm_mul] at n
    have b1 : (1 / 2 : ℝ) * (1 / 2) < ‖o * u0 - 1‖ * ‖o ^ 2 * u0 - 1‖ := mul_lt_mul'' a1 a2 (by norm_num) (by norm_num)
    have b2 : (1 / 2 : ℝ) * (1 / 2 * (1 / 2)) < ‖u0 - 1‖ * (‖o * u0 - 1‖ * ‖o ^ 2 * u0 - 1‖) := mul_lt_mul'' a0 b1 (by norm_num) (by norm_num)
    rw [n] at b2
    linarith
  obtain ⟨u, hu, h1⟩ := key
  refine ⟨u, hu, ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = u - 1 := ⟨_, rfl⟩
  have e : v * (3 + 3 * v + v * v) = w - 1 := by rw [hv, ← hu]; ring
  rw [← hv] at h1 ⊢
  have n := congrArg norm e
  rw [norm_mul] at n
  have lo : 3 - 3 * ‖v‖ - ‖v‖ * ‖v‖ ≤ ‖3 + 3 * v + v * v‖ := by
    have k : ‖(3 : ℂ)‖ ≤ ‖3 + 3 * v + v * v‖ + ‖3 * v + v * v‖ := by
      have : (3 : ℂ) = (3 + 3 * v + v * v) - (3 * v + v * v) := by ring
      calc ‖(3 : ℂ)‖ = ‖(3 + 3 * v + v * v) - (3 * v + v * v)‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    have k2 : ‖3 * v + v * v‖ ≤ 3 * ‖v‖ + ‖v‖ * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]; norm_num
    have k3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    linarith
  have v0 := norm_nonneg v
  have s1 : ‖v‖ ≤ 1 / 10 := by nlinarith
  nlinarith

theorem cube_near {S z : ℂ} {m d e : ℝ} (hm : 0 < m) (hS : m ≤ ‖S‖) (hd : ‖S ^ 3 - z‖ ≤ d) (h8 : 8 * d ≤ m ^ 3) (he : 3 * d ≤ 8 * e * m ^ 2) : ∃ t : ℂ, t ^ 3 = z ∧ ‖t - S‖ ≤ e := by
  have S0 : 0 < ‖S‖ := lt_of_lt_of_le hm hS
  have hS0 : S ≠ 0 := norm_pos_iff.mp S0
  have m3 : m ^ 3 ≤ ‖S‖ ^ 3 := pow_le_pow_left₀ hm.le hS 3
  have e1 : z / S ^ 3 - 1 = -(S ^ 3 - z) / S ^ 3 := by field_simp; ring
  have n1 : ‖z / S ^ 3 - 1‖ = ‖S ^ 3 - z‖ / ‖S‖ ^ 3 := by rw [e1, norm_div, norm_neg, norm_pow]
  have h1 : ‖z / S ^ 3 - 1‖ ≤ 1 / 8 := by rw [n1, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨u, hu, h2⟩ := cube_one h1
  refine ⟨S * u, by rw [mul_pow, hu]; field_simp, ?_⟩
  have e2 : S * u - S = S * (u - 1) := by ring
  rw [e2, norm_mul]
  have h3 : ‖S‖ * ‖u - 1‖ ≤ 3 / 8 * (‖S ^ 3 - z‖ / ‖S‖ ^ 2) := by
    calc ‖S‖ * ‖u - 1‖ ≤ ‖S‖ * (3 / 8 * ‖z / S ^ 3 - 1‖) := mul_le_mul_of_nonneg_left h2 S0.le
      _ = 3 / 8 * (‖S ^ 3 - z‖ / ‖S‖ ^ 2) := by rw [n1]; field_simp
  refine h3.trans ?_
  have m2 : m ^ 2 ≤ ‖S‖ ^ 2 := pow_le_pow_left₀ hm.le hS 2
  have h4 : ‖S ^ 3 - z‖ / ‖S‖ ^ 2 ≤ d / m ^ 2 := div_le_div₀ ((norm_nonneg _).trans hd) hd (by positivity) m2
  have h5 : d / m ^ 2 ≤ 8 / 3 * e := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-! ## the check -/

noncomputable section

/-- the numbers of the check, times `2^64`: sizes of the coefficients of `T` (constant from below, slopes from above), size of the constant of `K`, bounds of `S - T`, `S^3 - Z1`, `Z3 - K S^2`, `Z5 - Q Z1`, `t - S` -/
structure HT where
  n0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  k0 : ℕ
  d0 : ℕ
  d1 : ℕ
  d3 : ℕ
  d5 : ℕ
  e : ℕ

/-- lower bound of `|S|`, upper bound of `|S|`, upper bound of `|K|` -/
def HT.m (w : HT) : ℕ := w.n0 - (w.c1 + w.c2 + w.c3 + w.d0)
def HT.M (w : HT) : ℕ := w.n0 + 1 + (w.c1 + w.c2 + w.c3 + w.d0)
def HT.kM (w : HT) (l : Lt) : ℕ := w.k0 + (l.a1.natAbs + l.a2.natAbs + l.a3.natAbs + l.b1.natAbs + l.b2.natAbs + l.b3.natAbs)

def numT (L : Ln) (w : HT) : Bool :=
  decide ((w.n0 : ℤ) ^ 2 ≤ L.l1.a0 ^ 2 + L.l1.b0 ^ 2 ∧ L.l1.a0 ^ 2 + L.l1.b0 ^ 2 ≤ ((w.n0 : ℤ) + 1) ^ 2 ∧ L.l1.a1 ^ 2 + L.l1.b1 ^ 2 ≤ (w.c1 : ℤ) ^ 2 ∧ L.l1.a2 ^ 2 + L.l1.b2 ^ 2 ≤ (w.c2 : ℤ) ^ 2 ∧ L.l1.a3 ^ 2 + L.l1.b3 ^ 2 ≤ (w.c3 : ℤ) ^ 2 ∧
    L.l3.a0 ^ 2 + L.l3.b0 ^ 2 ≤ (w.k0 : ℤ) ^ 2) &&
  decide (w.c1 + w.c2 + w.c3 + w.d0 < w.n0 ∧ 8 * w.d1 * 2 ^ 128 ≤ w.m ^ 3 ∧ 3 * w.d1 * 2 ^ 128 ≤ 8 * w.e * w.m ^ 2 ∧ w.d0 + w.e ≤ L.l1.rr ∧ w.d0 + w.e ≤ L.l1.ri ∧ w.e < w.m) &&
  decide (w.d3 * 2 ^ 128 + w.kM L.l3 * w.e * (2 * w.M + w.e) ≤ L.l3.rr * (w.m - w.e) ^ 2 ∧ w.d3 * 2 ^ 128 + w.kM L.l3 * w.e * (2 * w.M + w.e) ≤ L.l3.ri * (w.m - w.e) ^ 2) &&
  decide (w.d5 * 2 ^ 192 ≤ L.l4.rr * (w.m ^ 3 - w.d1 * 2 ^ 128) ∧ w.d5 * 2 ^ 192 ≤ L.l4.ri * (w.m ^ 3 - w.d1 * 2 ^ 128) ∧ w.d1 * 2 ^ 128 < w.m ^ 3)

/-- an affine function as a Taylor model -/
def afT (K : PK) (Ms : List CT) (l : Lt) (k : CT → Bool) : Bool := sumT K Ms (cpOf l).re (cpOf l).im czero fun S => fCT (cmulC K S (ccstD K 1 0 64)) k
def mg1 (K : PK) (D : CT) (d : ℕ) : Bool := Nat.ble (mag1 K D.1 + mag1 K D.2) d

/-- the six letters against the line -/
def lettersT (K : PK) (Z0 Z1 Z2 Z3 Z4 Z5 : CT) (Ms : List CT) (L : Ln) (w : HT) : Bool :=
  (invT K Z0 fun A => chkP K Ms (cpOf L.l0) A) && (chkP K Ms (cpOf L.l2) Z2 && ((invT K Z2 fun I => fCT (cmulC K Z4 I) fun r => chkP K Ms (cpOf L.l5) r) &&
  afT K Ms L.l1 fun T => fCT (cmulC K T T) fun TT => invT K (ckmul K TT 3 0) fun J => fCT (csub K T (cmulC K (csub K (cmulC K TT T) Z1) J)) fun S => fCT (cmulC K S S) fun SS =>
    (fCT (csub K (cmulC K SS S) Z1) fun D => mg1 K D w.d1) && ((fCT (csub K S T) fun D => mg1 K D w.d0) && ((afT K Ms L.l3 fun Kf => fCT (csub K Z3 (cmulC K Kf SS)) fun D => mg1 K D w.d3) &&
      (afT K Ms L.l4 fun Qf => fCT (csub K Z5 (cmulC K Qf Z1)) fun D => mg1 K D w.d5)))))

/-- **the check of one line on one SML leaf certificate, letters with the cube root** -/
def lineT (KR KC : PK) (pc h : List ℤ) (rR rI : List ℕ) (Xc : List CT) (L : Ln) (w : HT) : Bool :=
  numT L w && fL (envMof KR KR 6 pc h rR rI (xR KR KC Xc)) fun E =>
  parQ KR (E.getD 0 czero) L.p0 L.h0 (2 ^ 128 / L.h0) 64 fun Q0 => parQ KR (E.getD 1 czero) L.p1 L.h1 (2 ^ 128 / L.h1) 64 fun Q1 => parQ KR (E.getD 2 czero) L.p2 L.h2 (2 ^ 128 / L.h2) 64 fun Q2 =>
  bC KR Q0 Q1 Q2 plan1 0 [ccstD KR 1 0 0] fun Ms => lettersT KR (E.getD 3 czero) (E.getD 4 czero) (E.getD 5 czero) (E.getD 6 czero) (E.getD 7 czero) (E.getD 8 czero) Ms L w

end

/-- the value of the affine function of a letter -/
noncomputable def valL (l : Lt) (y : ℕ → ℝ) : ℂ := ⟨((l.a0 : ℝ) + (l.a1 : ℝ) * y 0 + (l.a2 : ℝ) * y 1 + (l.a3 : ℝ) * y 2) / 2 ^ 64, ((l.b0 : ℝ) + (l.b1 : ℝ) * y 0 + (l.b2 : ℝ) * y 1 + (l.b3 : ℝ) * y 2) / 2 ^ 64⟩

theorem near_of {l : Lt} {y : ℕ → ℝ} {u : ℂ} {e : ℝ} (h : ‖u - valL l y‖ ≤ e / 2 ^ 64) (h1 : e ≤ (l.rr : ℝ)) (h2 : e ≤ (l.ri : ℝ)) : Near l y u := by
  have p : (0 : ℝ) < 2 ^ 64 := by positivity
  have a1 := (Complex.abs_re_le_norm (u - valL l y)).trans h
  have a2 := (Complex.abs_im_le_norm (u - valL l y)).trans h
  rw [le_div_iff₀ p] at a1 a2
  constructor
  · have e1 : 2 ^ 64 * u.re - ((l.a0 : ℝ) + (l.a1 : ℝ) * y 0 + (l.a2 : ℝ) * y 1 + (l.a3 : ℝ) * y 2) = (u - valL l y).re * 2 ^ 64 := by simp only [valL, Complex.sub_re]; field_simp
    rw [e1, abs_mul, abs_of_pos p]; exact a1.trans h1
  · have e1 : 2 ^ 64 * u.im - ((l.b0 : ℝ) + (l.b1 : ℝ) * y 0 + (l.b2 : ℝ) * y 1 + (l.b3 : ℝ) * y 2) = (u - valL l y).im * 2 ^ 64 := by simp only [valL, Complex.sub_im]; field_simp
    rw [e1, abs_mul, abs_of_pos p]; exact a2.trans h2

theorem norm_two {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) : ‖(⟨a, b⟩ : ℂ)‖ ≤ c := by
  rw [Complex.norm_def, Real.sqrt_le_left hc, Complex.normSq_mk]; nlinarith
theorem norm_two' {a b c : ℝ} (hc : 0 ≤ c) (h : c ^ 2 ≤ a ^ 2 + b ^ 2) : c ≤ ‖(⟨a, b⟩ : ℂ)‖ := by
  rw [Complex.norm_def]; exact Real.le_sqrt_of_sq_le (by rw [Complex.normSq_mk]; nlinarith)

/-- sizes of the affine function of a letter over the box -/
theorem valL_size {l : Lt} {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ 1) {c1 c2 c3 : ℝ} (p1 : 0 ≤ c1) (p2 : 0 ≤ c2) (p3 : 0 ≤ c3) (h1 : (l.a1 : ℝ) ^ 2 + (l.b1 : ℝ) ^ 2 ≤ c1 ^ 2) (h2 : (l.a2 : ℝ) ^ 2 + (l.b2 : ℝ) ^ 2 ≤ c2 ^ 2) (h3 : (l.a3 : ℝ) ^ 2 + (l.b3 : ℝ) ^ 2 ≤ c3 ^ 2) :
    ‖(2 ^ 64 : ℂ) * valL l y - (⟨(l.a0 : ℝ), (l.b0 : ℝ)⟩ : ℂ)‖ ≤ c1 + c2 + c3 := by
  have e : (2 ^ 64 : ℂ) * valL l y - (⟨(l.a0 : ℝ), (l.b0 : ℝ)⟩ : ℂ) = ((y 0 : ℝ) : ℂ) * ⟨(l.a1 : ℝ), (l.b1 : ℝ)⟩ + ((y 1 : ℝ) : ℂ) * ⟨(l.a2 : ℝ), (l.b2 : ℝ)⟩ + ((y 2 : ℝ) : ℂ) * ⟨(l.a3 : ℝ), (l.b3 : ℝ)⟩ := by
    have : (2 ^ 64 : ℂ) = (((2 : ℝ) ^ 64 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    apply Complex.ext
    · simp only [valL, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]; field_simp; ring
    · simp only [valL, Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul]; field_simp; ring
  have b (i : ℕ) (z : ℂ) (c : ℝ) (hz : ‖z‖ ≤ c) : ‖((y i : ℝ) : ℂ) * z‖ ≤ c := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |y i| * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (hy i) (norm_nonneg _)
      _ ≤ c := by rw [one_mul]; exact hz
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (b 0 _ _ (norm_two p1 h1)) (b 1 _ _ (norm_two p2 h2)))) (b 2 _ _ (norm_two p3 h3)))

section
variable {K : PK} (hK : LOK K) (hS : K.S = 64) {x : ℕ → ℝ}

include hK in
theorem afT_spec {y : ℕ → ℝ} {Ms : List CT} (hMs : List.Forall₂ (fun f t => CMem K f x ((mono y t : ℝ) : ℂ)) Ms E1) {l : Lt} {k : CT → Bool} (hb : afT K Ms l k = true) : ∃ T, CMem K T x (valL l y) ∧ k T = true := by
  unfold afT at hb
  obtain ⟨S, hS1, b3⟩ := sumT_spec hK hMs (cpOf l).re (cpOf l).im czero 0 _ rfl (mZero hK) hb
  rw [fCT_eq] at b3
  rw [zero_add] at hS1
  refine ⟨_, ?_, b3⟩
  have h := mMul hK hS1 (mCst hK 1 0 64)
  have k1 : pvLr y E1 (cpOf l).re = (l.a0 : ℝ) + (l.a1 : ℝ) * y 0 + (l.a2 : ℝ) * y 1 + (l.a3 : ℝ) * y 2 := by simp [pvLr, E1, cpOf, mono]; ring
  have k2 : pvLr y E1 (cpOf l).im = (l.b0 : ℝ) + (l.b1 : ℝ) * y 0 + (l.b2 : ℝ) * y 1 + (l.b3 : ℝ) * y 2 := by simp [pvLr, E1, cpOf, mono]; ring
  have e : (⟨pvLr y E1 (cpOf l).re, pvLr y E1 (cpOf l).im⟩ : ℂ) * MixHoTM.Sem.dyC 1 0 64 = valL l y := by
    rw [dyC_real, k1, k2]
    apply Complex.ext
    · rw [Complex.re_mul_ofReal]; simp only [valL]; push_cast; ring
    · rw [Complex.im_mul_ofReal]; simp only [valL]; push_cast; ring
  rwa [e] at h

include hK hS in
theorem mg1_spec {D : CT} {u : ℂ} (h : CMem K D x u) {d : ℕ} (hb : mg1 K D d = true) : ‖u‖ ≤ (d : ℝ) / 2 ^ 64 := by
  have a1 := magRe hK h
  have a2 := magIm hK h
  rw [hS] at a1 a2
  have p : (0 : ℝ) < 2 ^ 64 := by positivity
  have b : ((mag1 K D.1 : ℕ) : ℝ) + ((mag1 K D.2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hb
  refine (Complex.norm_le_abs_re_add_abs_im u).trans ((add_le_add a1 a2).trans ?_)
  rw [← add_div]; exact div_le_div_of_nonneg_right b p.le

end

/-- the numbers of the check for the constant and the slopes of `T` and `K` -/
theorem numT_sizes {L : Ln} {w : HT} (hw : numT L w = true) {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    ((w.m : ℝ) + w.d0) / 2 ^ 64 ≤ ‖valL L.l1 y‖ ∧ ‖valL L.l1 y‖ ≤ ((w.M : ℝ) - w.d0) / 2 ^ 64 ∧ ‖valL L.l3 y‖ ≤ (w.kM L.l3 : ℝ) / 2 ^ 64 := by
  unfold numT at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨g1, -⟩⟩, -⟩, -⟩ := hw
  have p : (0 : ℝ) < 2 ^ 64 := by positivity
  have n64 : ‖(2 ^ 64 : ℂ)‖ = 2 ^ 64 := by rw [norm_pow]; norm_num
  have r1 : (w.n0 : ℝ) ^ 2 ≤ (L.l1.a0 : ℝ) ^ 2 + (L.l1.b0 : ℝ) ^ 2 := by exact_mod_cast h1
  have r2 : (L.l1.a0 : ℝ) ^ 2 + (L.l1.b0 : ℝ) ^ 2 ≤ ((w.n0 : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  have r3 : (L.l1.a1 : ℝ) ^ 2 + (L.l1.b1 : ℝ) ^ 2 ≤ (w.c1 : ℝ) ^ 2 := by exact_mod_cast h3
  have r4 : (L.l1.a2 : ℝ) ^ 2 + (L.l1.b2 : ℝ) ^ 2 ≤ (w.c2 : ℝ) ^ 2 := by exact_mod_cast h4
  have r5 : (L.l1.a3 : ℝ) ^ 2 + (L.l1.b3 : ℝ) ^ 2 ≤ (w.c3 : ℝ) ^ 2 := by exact_mod_cast h5
  have r6 : (L.l3.a0 : ℝ) ^ 2 + (L.l3.b0 : ℝ) ^ 2 ≤ (w.k0 : ℝ) ^ 2 := by exact_mod_cast h6
  have s := valL_size hy (Nat.cast_nonneg w.c1) (Nat.cast_nonneg w.c2) (Nat.cast_nonneg w.c3) r3 r4 r5
  have t1 := norm_two' (Nat.cast_nonneg w.n0) r1
  have t2 := norm_two (by positivity : (0 : ℝ) ≤ (w.n0 : ℝ) + 1) r2
  have em : (w.m : ℝ) + w.d0 = (w.n0 : ℝ) - (w.c1 + w.c2 + w.c3) := by unfold HT.m; rw [Nat.cast_sub g1.le]; push_cast; ring
  have eM : (w.M : ℝ) - w.d0 = (w.n0 : ℝ) + 1 + (w.c1 + w.c2 + w.c3) := by unfold HT.M; push_cast; ring
  have nT : ‖(2 ^ 64 : ℂ) * valL L.l1 y‖ = 2 ^ 64 * ‖valL L.l1 y‖ := by rw [norm_mul, n64]
  have q1 : ‖(⟨(L.l1.a0 : ℝ), (L.l1.b0 : ℝ)⟩ : ℂ)‖ ≤ ‖(2 ^ 64 : ℂ) * valL L.l1 y‖ + ‖(2 ^ 64 : ℂ) * valL L.l1 y - (⟨(L.l1.a0 : ℝ), (L.l1.b0 : ℝ)⟩ : ℂ)‖ := by
    have := norm_sub_le ((2 ^ 64 : ℂ) * valL L.l1 y) ((2 ^ 64 : ℂ) * valL L.l1 y - (⟨(L.l1.a0 : ℝ), (L.l1.b0 : ℝ)⟩ : ℂ)); rwa [sub_sub_cancel] at this
  have q2 : ‖(2 ^ 64 : ℂ) * valL L.l1 y‖ ≤ ‖(⟨(L.l1.a0 : ℝ), (L.l1.b0 : ℝ)⟩ : ℂ)‖ + ‖(2 ^ 64 : ℂ) * valL L.l1 y - (⟨(L.l1.a0 : ℝ), (L.l1.b0 : ℝ)⟩ : ℂ)‖ := by
    have := norm_add_le (⟨(L.l1.a0 : ℝ), (L.l1.b0 : ℝ)⟩ : ℂ) ((2 ^ 64 : ℂ) * valL L.l1 y - (⟨(L.l1.a0 : ℝ), (L.l1.b0 : ℝ)⟩ : ℂ)); rwa [add_sub_cancel] at this
  rw [nT] at q1 q2
  refine ⟨?_, ?_, ?_⟩
  · rw [em, div_le_iff₀ p]; linarith
  · rw [eM, le_div_iff₀ p]; linarith
  · have ab (a b : ℤ) : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ ((a.natAbs : ℝ) + (b.natAbs : ℝ)) ^ 2 := by
      have e1 : (a : ℝ) ^ 2 = (a.natAbs : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      have e2 : (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [e1, e2]; have := Nat.cast_nonneg (α := ℝ) a.natAbs; have := Nat.cast_nonneg (α := ℝ) b.natAbs; nlinarith
    have s3 := valL_size (l := L.l3) hy (by positivity : (0 : ℝ) ≤ (L.l3.a1.natAbs : ℝ) + (L.l3.b1.natAbs : ℝ)) (by positivity : (0 : ℝ) ≤ (L.l3.a2.natAbs : ℝ) + (L.l3.b2.natAbs : ℝ)) (by positivity : (0 : ℝ) ≤ (L.l3.a3.natAbs : ℝ) + (L.l3.b3.natAbs : ℝ)) (ab _ _) (ab _ _) (ab _ _)
    have t3 := norm_two (Nat.cast_nonneg w.k0) r6
    have q3 : ‖(2 ^ 64 : ℂ) * valL L.l3 y‖ ≤ ‖(⟨(L.l3.a0 : ℝ), (L.l3.b0 : ℝ)⟩ : ℂ)‖ + ‖(2 ^ 64 : ℂ) * valL L.l3 y - (⟨(L.l3.a0 : ℝ), (L.l3.b0 : ℝ)⟩ : ℂ)‖ := by
      have := norm_add_le (⟨(L.l3.a0 : ℝ), (L.l3.b0 : ℝ)⟩ : ℂ) ((2 ^ 64 : ℂ) * valL L.l3 y - (⟨(L.l3.a0 : ℝ), (L.l3.b0 : ℝ)⟩ : ℂ)); rwa [add_sub_cancel] at this
    rw [norm_mul, n64] at q3
    have ek : (w.kM L.l3 : ℝ) = w.k0 + (L.l3.a1.natAbs + L.l3.a2.natAbs + L.l3.a3.natAbs + L.l3.b1.natAbs + L.l3.b2.natAbs + L.l3.b3.natAbs) := by unfold HT.kM; push_cast; ring
    rw [ek, le_div_iff₀ p]; linarith

section
variable {K : PK} (hK : LOK K) (hS : K.S = 64) {x : ℕ → ℝ}

include hK hS in
/-- **the letters of the zero of a certificate**: there is a cube root of `Z 1` with which all six letters lie within the radii of the line -/
theorem lettersT_spec {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ 1) {Ms : List CT} (hMs : List.Forall₂ (fun f t => CMem K f x ((mono y t : ℝ) : ℂ)) Ms E1) {Z0 Z1 Z2 Z3 Z4 Z5 : CT} {Z : ℕ → ℂ}
    (m0 : CMem K Z0 x (Z 0)) (m1 : CMem K Z1 x (Z 1)) (m2 : CMem K Z2 x (Z 2)) (m3 : CMem K Z3 x (Z 3)) (m4 : CMem K Z4 x (Z 4)) (m5 : CMem K Z5 x (Z 5)) {L : Ln} {w : HT}
    (hw : numT L w = true) (hb : lettersT K Z0 Z1 Z2 Z3 Z4 Z5 Ms L w = true) :
    ∃ t : ℂ, t ^ 3 = Z 1 ∧ Near L.l0 y (Z 0)⁻¹ ∧ Near L.l1 y t ∧ Near L.l2 y (Z 2) ∧ Near L.l3 y (Z 3 * (Z 1)⁻¹ * t) ∧ Near L.l4 y (Z 5 * (Z 1)⁻¹) ∧ Near L.l5 y (Z 4 * (Z 2)⁻¹) := by
  have p : (0 : ℝ) < 2 ^ 64 := by positivity
  obtain ⟨s1, s2, s3⟩ := numT_sizes hw hy
  unfold numT at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨-, ⟨g1, g2, g3, g4, g5, g6⟩⟩, ⟨g7, g8⟩⟩, ⟨g9, g10, g11⟩⟩ := hw
  unfold lettersT at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨b0, b2, b5, hb⟩ := hb
  unfold invT at b0 b5
  simp only [fCT_eq, Bool.and_eq_true] at b0 b5
  obtain ⟨T, mT, hb⟩ := afT_spec hK hMs hb
  unfold invT at hb
  simp only [fCT_eq, Bool.and_eq_true] at hb
  obtain ⟨i1, c1, c0, c3, c5⟩ := hb
  have mTT := mMul hK mT mT
  have mJ := mInv hK i1 (mKmul hK 3 0 mTT)
  have mSS := mSub hK mT (mMul hK (mSub hK (mMul hK mTT mT) m1) mJ)
  obtain ⟨S, eS⟩ : ∃ S : ℂ, S = valL L.l1 y - (valL L.l1 y * valL L.l1 y * valL L.l1 y - Z 1) * ((⟨((3 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) * (valL L.l1 y * valL L.l1 y))⁻¹ := ⟨_, rfl⟩
  rw [← eS] at mSS
  have e1 := mg1_spec hK hS (mSub hK (mMul hK (mMul hK mSS mSS) mSS) m1) c1
  have e0 := mg1_spec hK hS (mSub hK mSS mT) c0
  obtain ⟨Kf, mKf, c3⟩ := afT_spec hK hMs c3
  obtain ⟨Qf, mQf, c5⟩ := afT_spec hK hMs c5
  have e3 := mg1_spec hK hS (mSub hK m3 (mMul hK mKf (mMul hK mSS mSS))) c3
  have e5 := mg1_spec hK hS (mSub hK m5 (mMul hK mQf m1)) c5
  -- sizes
  have sL : (w.m : ℝ) / 2 ^ 64 ≤ ‖S‖ := by
    have := norm_sub_norm_le (valL L.l1 y) S
    rw [norm_sub_rev] at this
    have h1 : (w.m : ℝ) / 2 ^ 64 = ((w.m : ℝ) + w.d0) / 2 ^ 64 - (w.d0 : ℝ) / 2 ^ 64 := by ring
    rw [h1]; linarith
  have sU : ‖S‖ ≤ (w.M : ℝ) / 2 ^ 64 := by
    have := norm_sub_norm_le S (valL L.l1 y)
    have h1 : (w.M : ℝ) / 2 ^ 64 = ((w.M : ℝ) - w.d0) / 2 ^ 64 + (w.d0 : ℝ) / 2 ^ 64 := by ring
    rw [h1]; linarith
  have m0' : (0 : ℝ) < w.m := by have : 0 < w.m := by unfold HT.m; omega
                                 exact_mod_cast this
  have G2 : 8 * (w.d1 : ℝ) * 2 ^ 128 ≤ (w.m : ℝ) ^ 3 := by exact_mod_cast g2
  have G3 : 3 * (w.d1 : ℝ) * 2 ^ 128 ≤ 8 * (w.e : ℝ) * (w.m : ℝ) ^ 2 := by exact_mod_cast g3
  have hS3 : ‖S ^ 3 - Z 1‖ ≤ (w.d1 : ℝ) / 2 ^ 64 := by have e : S ^ 3 = S * S * S := by ring
                                                       rw [e]; exact e1
  obtain ⟨t, ht, hte⟩ := cube_near (m := (w.m : ℝ) / 2 ^ 64) (d := (w.d1 : ℝ) / 2 ^ 64) (e := (w.e : ℝ) / 2 ^ 64) (by positivity) sL hS3
    (by have e : ((w.m : ℝ) / 2 ^ 64) ^ 3 - 8 * ((w.d1 : ℝ) / 2 ^ 64) = ((w.m : ℝ) ^ 3 - 8 * (w.d1 : ℝ) * 2 ^ 128) / 2 ^ 192 := by ring
        have : 0 ≤ ((w.m : ℝ) / 2 ^ 64) ^ 3 - 8 * ((w.d1 : ℝ) / 2 ^ 64) := by rw [e]; exact div_nonneg (by linarith) (by positivity)
        linarith)
    (by have e : 8 * ((w.e : ℝ) / 2 ^ 64) * ((w.m : ℝ) / 2 ^ 64) ^ 2 - 3 * ((w.d1 : ℝ) / 2 ^ 64) = (8 * (w.e : ℝ) * (w.m : ℝ) ^ 2 - 3 * (w.d1 : ℝ) * 2 ^ 128) / 2 ^ 192 := by ring
        have : 0 ≤ 8 * ((w.e : ℝ) / 2 ^ 64) * ((w.m : ℝ) / 2 ^ 64) ^ 2 - 3 * ((w.d1 : ℝ) / 2 ^ 64) := by rw [e]; exact div_nonneg (by linarith) (by positivity)
        linarith)
  have G6 : (w.e : ℝ) < (w.m : ℝ) := by exact_mod_cast g6
  have tL : ((w.m : ℝ) - w.e) / 2 ^ 64 ≤ ‖t‖ := by
    have := norm_sub_norm_le S t
    rw [norm_sub_rev] at this
    rw [sub_div]; linarith
  have tP : 0 < ‖t‖ := lt_of_lt_of_le (div_pos (by linarith) p) tL
  have t0 : t ≠ 0 := norm_pos_iff.mp tP
  have me : ((w.m - w.e : ℕ) : ℝ) = (w.m : ℝ) - w.e := Nat.cast_sub g6.le
  refine ⟨t, ht, chkA_spec hK hS hMs (mInv hK b0.1 m0) b0.2, ?_, chkA_spec hK hS hMs m2 b2, ?_, ?_, chkA_spec hK hS hMs (mMul hK m4 (mInv hK b5.1 m2)) b5.2⟩
  · refine near_of (e := (w.d0 : ℝ) + w.e) ?_ (by exact_mod_cast g4) (by exact_mod_cast g5)
    have : t - valL L.l1 y = (t - S) + (S - valL L.l1 y) := by ring
    rw [this, add_div]; exact (norm_add_le _ _).trans (by linarith)
  · -- `d12 t / d25`
    have Q : ‖Z 3 * (Z 1)⁻¹ * t - valL L.l3 y‖ * ‖t‖ ^ 2 ≤ (w.d3 : ℝ) / 2 ^ 64 + (w.kM L.l3 : ℝ) / 2 ^ 64 * ((w.e : ℝ) / 2 ^ 64 * (2 * ((w.M : ℝ) / 2 ^ 64) + (w.e : ℝ) / 2 ^ 64)) := by
      have e : (Z 3 * (Z 1)⁻¹ * t - valL L.l3 y) * t ^ 2 = (Z 3 - valL L.l3 y * (S * S)) - valL L.l3 y * ((t - S) * (S + t)) := by
        rw [← ht]; field_simp; ring
      rw [← norm_pow, ← norm_mul, e]
      refine (norm_sub_le _ _).trans (add_le_add e3 ?_)
      rw [norm_mul, norm_mul]
      have tU : ‖S + t‖ ≤ 2 * ((w.M : ℝ) / 2 ^ 64) + (w.e : ℝ) / 2 ^ 64 := by
        have : S + t = S + S + (t - S) := by ring
        rw [this]; exact (norm_add_le _ _).trans (by have := norm_add_le S S; linarith)
      exact mul_le_mul s3 (mul_le_mul hte tU (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    have fin (r : ℕ) (h : w.d3 * 2 ^ 128 + w.kM L.l3 * w.e * (2 * w.M + w.e) ≤ r * (w.m - w.e) ^ 2) : ‖Z 3 * (Z 1)⁻¹ * t - valL L.l3 y‖ ≤ (r : ℝ) / 2 ^ 64 := by
      have H : (w.d3 : ℝ) * 2 ^ 128 + (w.kM L.l3 : ℝ) * w.e * (2 * w.M + w.e) ≤ (r : ℝ) * ((w.m : ℝ) - w.e) ^ 2 := by rw [← me]; exact_mod_cast h
      have t2 : (((w.m : ℝ) - w.e) / 2 ^ 64) ^ 2 ≤ ‖t‖ ^ 2 := pow_le_pow_left₀ (div_nonneg (by linarith) p.le) tL 2
      have H' : (w.d3 : ℝ) / 2 ^ 64 + (w.kM L.l3 : ℝ) / 2 ^ 64 * ((w.e : ℝ) / 2 ^ 64 * (2 * ((w.M : ℝ) / 2 ^ 64) + (w.e : ℝ) / 2 ^ 64)) ≤ (r : ℝ) / 2 ^ 64 * ‖t‖ ^ 2 := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left t2 (by positivity))
        have e : (r : ℝ) / 2 ^ 64 * (((w.m : ℝ) - w.e) / 2 ^ 64) ^ 2 - ((w.d3 : ℝ) / 2 ^ 64 + (w.kM L.l3 : ℝ) / 2 ^ 64 * ((w.e : ℝ) / 2 ^ 64 * (2 * ((w.M : ℝ) / 2 ^ 64) + (w.e : ℝ) / 2 ^ 64))) =
            ((r : ℝ) * ((w.m : ℝ) - w.e) ^ 2 - ((w.d3 : ℝ) * 2 ^ 128 + (w.kM L.l3 : ℝ) * w.e * (2 * w.M + w.e))) / 2 ^ 192 := by ring
        have : 0 ≤ (r : ℝ) / 2 ^ 64 * (((w.m : ℝ) - w.e) / 2 ^ 64) ^ 2 - ((w.d3 : ℝ) / 2 ^ 64 + (w.kM L.l3 : ℝ) / 2 ^ 64 * ((w.e : ℝ) / 2 ^ 64 * (2 * ((w.M : ℝ) / 2 ^ 64) + (w.e : ℝ) / 2 ^ 64))) := by rw [e]; exact div_nonneg (by linarith) (by positivity)
        linarith
      exact le_of_mul_le_mul_right (Q.trans H') (by positivity)
    have k1 := fin _ g7
    have k2 := fin _ g8
    rcases le_total (L.l3.rr : ℝ) (L.l3.ri : ℝ) with h | h
    · exact near_of k1 le_rfl h
    · exact near_of k2 h le_rfl
  · -- `d23 / d25`
    have z1L : ((w.m : ℝ) ^ 3 - w.d1 * 2 ^ 128) / 2 ^ 192 ≤ ‖Z 1‖ := by
      have a := norm_sub_norm_le (S ^ 3) (Z 1)
      rw [norm_pow] at a
      have b := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (w.m : ℝ) / 2 ^ 64) sL 3
      have e : ((w.m : ℝ) ^ 3 - w.d1 * 2 ^ 128) / 2 ^ 192 = ((w.m : ℝ) / 2 ^ 64) ^ 3 - (w.d1 : ℝ) / 2 ^ 64 := by ring
      rw [e]; linarith
    have G11 : (w.d1 : ℝ) * 2 ^ 128 < (w.m : ℝ) ^ 3 := by exact_mod_cast g11
    have z1P : 0 < ‖Z 1‖ := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) z1L
    have z10 : Z 1 ≠ 0 := norm_pos_iff.mp z1P
    have md : ((w.m ^ 3 - w.d1 * 2 ^ 128 : ℕ) : ℝ) = (w.m : ℝ) ^ 3 - w.d1 * 2 ^ 128 := by rw [Nat.cast_sub g11.le]; push_cast; ring
    have fin (r : ℕ) (h : w.d5 * 2 ^ 192 ≤ r * (w.m ^ 3 - w.d1 * 2 ^ 128)) : ‖Z 5 * (Z 1)⁻¹ - valL L.l4 y‖ ≤ (r : ℝ) / 2 ^ 64 := by
      have H : (w.d5 : ℝ) * 2 ^ 192 ≤ (r : ℝ) * ((w.m : ℝ) ^ 3 - w.d1 * 2 ^ 128) := by rw [← md]; exact_mod_cast h
      have e : (Z 5 * (Z 1)⁻¹ - valL L.l4 y) * Z 1 = Z 5 - valL L.l4 y * Z 1 := by field_simp
      have Q : ‖Z 5 * (Z 1)⁻¹ - valL L.l4 y‖ * ‖Z 1‖ ≤ (r : ℝ) / 2 ^ 64 * ‖Z 1‖ := by
        rw [← norm_mul, e]
        refine e5.trans (le_trans ?_ (mul_le_mul_of_nonneg_left z1L (by positivity)))
        have e' : (r : ℝ) / 2 ^ 64 * (((w.m : ℝ) ^ 3 - w.d1 * 2 ^ 128) / 2 ^ 192) - (w.d5 : ℝ) / 2 ^ 64 = ((r : ℝ) * ((w.m : ℝ) ^ 3 - w.d1 * 2 ^ 128) - (w.d5 : ℝ) * 2 ^ 192) / 2 ^ 256 := by ring
        have : 0 ≤ (r : ℝ) / 2 ^ 64 * (((w.m : ℝ) ^ 3 - w.d1 * 2 ^ 128) / 2 ^ 192) - (w.d5 : ℝ) / 2 ^ 64 := by rw [e']; exact div_nonneg (by linarith) (by positivity)
        linarith
      exact le_of_mul_le_mul_right Q z1P
    have k1 := fin _ g9
    have k2 := fin _ g10
    rcases le_total (L.l4.rr : ℝ) (L.l4.ri : ℝ) with h | h
    · exact near_of k1 le_rfl h
    · exact near_of k2 h le_rfl

end

/-- **the check of a line on an SML leaf certificate** -/
theorem lineT_sound {KR KC : PK} (hR : LOK KR) (hS : KR.S = 64) {pc h : List ℤ} {rR rI : List ℕ} {Xc : List CT} {L : Ln} {w : HT} (hb : lineT KR KC pc h rR rI Xc L w = true) {x : ℕ → ℝ} {par Z : ℕ → ℂ}
    (henv : ∀ i, CMem KR ((envMof KR KR 6 pc h rR rI (xR KR KC Xc)).getD i czero) x (envOf 3 6 par Z i)) {σ μ v : ℝ} (p0 : par 0 = (σ : ℂ)) (p1 : par 1 = (μ : ℂ)) (p2 : par 2 = (v : ℂ))
    (a0 : (L.p0 : ℝ) - (L.h0 : ℝ) ≤ 2 ^ 64 * σ) (a0' : 2 ^ 64 * σ ≤ (L.p0 : ℝ) + (L.h0 : ℝ)) (a1 : (L.p1 : ℝ) - (L.h1 : ℝ) ≤ 2 ^ 64 * μ) (a1' : 2 ^ 64 * μ ≤ (L.p1 : ℝ) + (L.h1 : ℝ))
    (a2 : (L.p2 : ℝ) - (L.h2 : ℝ) ≤ 2 ^ 64 * v) (a2' : 2 ^ 64 * v ≤ (L.p2 : ℝ) + (L.h2 : ℝ)) :
    ∃ q : ℕ → ℝ, (∀ i, |q i| ≤ 1) ∧ (2 ^ 64 * σ = (L.p0 : ℝ) + (L.h0 : ℝ) * q 0 ∧ 2 ^ 64 * μ = (L.p1 : ℝ) + (L.h1 : ℝ) * q 1 ∧ 2 ^ 64 * v = (L.p2 : ℝ) + (L.h2 : ℝ) * q 2) ∧
      ∃ t : ℂ, t ^ 3 = Z 1 ∧ Near L.l0 q (Z 0)⁻¹ ∧ Near L.l1 q t ∧ Near L.l2 q (Z 2) ∧ Near L.l3 q (Z 3 * (Z 1)⁻¹ * t) ∧ Near L.l4 q (Z 5 * (Z 1)⁻¹) ∧ Near L.l5 q (Z 4 * (Z 2)⁻¹) := by
  unfold lineT at hb
  rw [Bool.and_eq_true] at hb
  obtain ⟨hw, hb⟩ := hb
  rw [fL_eq] at hb
  have hE : ∀ i, i < 3 → envOf 3 6 par Z i = par i := fun i hi => by simp [envOf, hi]
  have ms := henv 0
  have mm := henv 1
  have ml := henv 2
  rw [hE 0 (by norm_num), p0] at ms
  rw [hE 1 (by norm_num), p1] at mm
  rw [hE 2 (by norm_num), p2] at ml
  obtain ⟨q0, Q0, e0, H0, c0, -, hb⟩ := parQ_spec hR hS ms hb
  obtain ⟨q1, Q1, e1, H1, c1, -, hb⟩ := parQ_spec hR hS mm hb
  obtain ⟨q2, Q2, e2, H2, c2, -, hb⟩ := parQ_spec hR hS ml hb
  have u0 := unit_of e0 H0 a0 a0'
  have u1 := unit_of e1 H1 a1 a1'
  have u2 := unit_of e2 H2 a2 a2'
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, q = fun i => if i = 0 then q0 else if i = 1 then q1 else if i = 2 then q2 else 0 := ⟨_, rfl⟩
  have k0 : q 0 = q0 := by rw [hq]; rfl
  have k1 : q 1 = q1 := by rw [hq]; rfl
  have k2 : q 2 = q2 := by rw [hq]; rfl
  have mQ0 := c0 u0
  have mQ1 := c1 u1
  have mQ2 := c2 u2
  rw [← k0] at mQ0 e0
  rw [← k1] at mQ1 e1
  rw [← k2] at mQ2 e2
  obtain ⟨Ms, hMs, hl⟩ := bC_spec hR mQ0 mQ1 mQ2 plan1 (by decide) 0 [ccstD KR 1 0 0] [(0, 0, 0)] _
    (.cons (by
      have e : ((mono q (0, 0, 0) : ℝ) : ℂ) = MixHoTM.Sem.dyC 1 0 0 := by rw [mono_zero, dyC_real]; push_cast; norm_num
      rw [e]; exact mCst hR 1 0 0) .nil) hb
  rw [expR_plan1] at hMs
  have hy : ∀ i, |q i| ≤ 1 := ?_
  · exact ⟨q, hy, ⟨e0, e1, e2⟩, lettersT_spec hR hS hy hMs (henv 3) (henv 4) (henv 5) (henv 6) (henv 7) (henv 8) hw hl⟩
  intro i
  rw [hq]
  beta_reduce
  split_ifs
  · exact u0
  · exact u1
  · exact u2
  · simp

/-- the block of the certified zero lies in the set of the line -/
theorem mem_T (mx1 : Bool) {L : Ln} {ρ2 ρ3 τ : ℝ} (h2 : 0 < ρ2) (h3 : 0 < ρ3) {Pv : ℂ} {Z : ℕ → ℂ} {q : ℕ → ℝ} (hq : ∀ i, |q i| ≤ 1)
    (hp : 2 ^ 64 * sig3 ρ2 = (L.p0 : ℝ) + (L.h0 : ℝ) * q 0 ∧ 2 ^ 64 * (ρ2 - ρ3) = (L.p1 : ℝ) + (L.h1 : ℝ) * q 1 ∧ 2 ^ 64 * (ρ2 * (1 - τ)) = (L.p2 : ℝ) + (L.h2 : ℝ) * q 2)
    (hL : ∃ t : ℂ, t ^ 3 = Z 1 ∧ Near L.l0 q (Z 0)⁻¹ ∧ Near L.l1 q t ∧ Near L.l2 q (Z 2) ∧ Near L.l3 q (Z 3 * (Z 1)⁻¹ * t) ∧ Near L.l4 q (Z 5 * (Z 1)⁻¹) ∧ Near L.l5 q (Z 4 * (Z 2)⁻¹))
    (hM : MixRows ρ2 ρ3 (Z 0) Pv ((sig3 ρ2 : ℂ) * Z 1) ((sig3 ρ2 : ℂ) * Z 2) ((sig3 ρ2 : ℂ) * Z 3) ((sig3 ρ2 : ℂ) * Z 4) ((sig3 ρ2 : ℂ) * Z 5))
    (law : (wt (clsOf mx1) τ).2.2 * Pv = (wt (clsOf mx1) τ).1 + (wt (clsOf mx1) τ).2.1 * (ρ2 : ℂ) * Z 0) (n1 : Z 1 ≠ 0) (n2 : Z 2 ≠ 0) :
    bkOf ρ2 (Z 0) (-Pv / (ρ3 : ℂ)) ((sig3 ρ2 : ℂ) * Z 1) ((sig3 ρ2 : ℂ) * Z 2) ((sig3 ρ2 : ℂ) * Z 3) ((sig3 ρ2 : ℂ) * Z 4) ((sig3 ρ2 : ℂ) * Z 5) ∈ GSetT (clsOf mx1) L := by
  have s0 := sig3_pos h2
  have hσ : (sig3 ρ2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s0.ne'
  obtain ⟨t, ht, g0, g1, g2, g3, g4, g5⟩ := hL
  have hd : ∀ w : ℂ, (sig3 ρ2 : ℂ) * w / ((sig3 ρ2 : ℂ) * Z 1) = w * (Z 1)⁻¹ := by intro w; field_simp
  have hd2 : ∀ w : ℂ, (sig3 ρ2 : ℂ) * w / ((sig3 ρ2 : ℂ) * Z 2) = w * (Z 2)⁻¹ := by intro w; field_simp
  refine ⟨sig3 ρ2, ρ2, ρ3, τ, q, Z 0, Pv, _, _, _, _, _, t, s0, ?_, h3, hq, hp, hM, law, ⟨a2_ne mx1 h2 hM law, mul_ne_zero hσ n1, mul_ne_zero hσ n2⟩, ?_, ⟨g0, g1, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [sig3_cube h2]; field_simp
  · rw [mul_div_cancel_left₀ _ hσ]; exact ht
  · rw [mul_div_cancel_left₀ _ hσ]; exact g2
  · rw [hd]; exact g3
  · rw [hd]; exact g4
  · rw [hd2]; exact g5

/-- **sml2 body with the finer set in the letters with the cube root, also from `sigma = 0`** -/
theorem bodyT_sml2 (KR KM KC KY : PK) (hR : LOK KR) (hM : LOK KM) (hw : KR.L.w = KM.L.w) (hS : KR.S = KM.S) (hS64 : KR.S = 64)
    (pc h : List ℤ) (rR rI : List ℕ) (X : List CT) (Y : List (List CT)) (r0 r1 r2 r3 r4 r5 : A2FL2.RS.RB) (E : ℕ)
    (hb : A2FL2.T0L.leafSml2 KR KM KC KY hR hM pc h rR rI X Y r0 r1 r2 r3 r4 r5 E = true)
    (B : WT1L.BrFam) (b : Fin 4) (S : Set RG.BK) (L : List T0Dat) (Bx : QB) (hbox : boxIn64 Bx pc h = true)
    (h0 : (0 : ℚ) ≤ Bx.tl) (he : rNe0 r1 = true) (hs : rNe0 r2 = true)
    (hbr : ∀ ρ2 ρ3 τ : ℝ, ∀ a2 : ℂ, A2FL2.RS.InR r0 E a2 → B b ρ2 ρ3 τ a2)
    (N : Ln) (w : HT) (hk : lineT KR KC pc h rR rI X N w = true) (hN : InL Bx N) (hOK : GSetT 2 N ⊆ S)
    (hmem : ⟨T0K.sml, Bx.tl ^ 3, Bx.th ^ 3, Bx.wl, Bx.wh, A2FL2.SS.box5 r1 r2 r3 r4 r5 E,
      box5Ps Bx.tl Bx.th r1 r2 r3 r4 r5 E, 0⟩ ∈ L) :
    ∀ ρ2 ρ3 τ : ℝ, 0 < ρ2 → 0 < ρ3 → Bx.mem (sig3 ρ2) (ρ2 - ρ3) (ρ2 * (1 - τ)) →
      Body 2 B b S (SepT0 L) ρ2 ρ3 τ := by
  intro ρ2 ρ3 τ h2 h3 hm
  have hp : A2FL1.BoxPt.PtIn KR.S pc h (sig3 ρ2) (ρ2 - ρ3) (ρ2 * (1 - τ)) := by
    rw [hS64]; exact ptIn_of_boxIn Bx pc h hbox _ _ _ hm
  have hb' := hb
  unfold A2FL2.T0L.leafSml2 at hb'
  rw [Bool.and_eq_true] at hb'
  obtain ⟨x, hx, hx0, hx1, q, Z, henv, ⟨hq0, hq1, hq2⟩, hF, ⟨i0, i1, i2, i3, i4, i5⟩, henvR⟩ :=
    leaf_tube2 A2FL2.T0L.prog_ok_sml2 KR KM KC KY hR hM hw hS hS64 pc h rR rI X Y r0 r1 r2 r3 r4 r5 E hb'.1 hb'.2 _ _ _ hp
  have hcan := A2FC1.T0Map.canon_of_sml_C2 q Z hF
  have hspos : 0 < sig3 ρ2 := sig3_pos h2
  have hs0 : (sig3 ρ2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
  have hqS0 : A2FC1.T0Map.qS q 0 = ((1 / ρ2 : ℝ) : ℂ) := by
    rw [A2FC1.T0Map.qS_0, hq0, ← sig3_cube h2]; push_cast; rfl
  have hqS1 : A2FC1.T0Map.qS q 1 = ((ρ2 - ρ3 : ℝ) : ℂ) := by rw [A2FC1.T0Map.qS_1, hq1]
  have hqS2 : A2FC1.T0Map.qS q 2 = ((ρ2 * (1 - τ) : ℝ) : ℂ) := by rw [A2FC1.T0Map.qS_2, hq2]
  obtain ⟨hp0, hp1, hp2⟩ := pTml_plain ρ2 ρ3 τ h2 _ hqS0 hqS1 hqS2
  have hmr := A2FL2.K1G.rows2 ρ2 ρ3 τ h2 _ _ hp0 hp1 hp2 hcan
  have hlaw := A2FL2.K1G.law2 ρ2 τ (A2FC1.T0Map.zS q Z 0)
  have h0r : (0 : ℝ) ≤ (Bx.tl : ℝ) := by exact_mod_cast h0
  have ht1 : ((Bx.tl ^ 3 : ℚ) : ℝ) ≤ 1 / ρ2 := by
    rw [← sig3_cube h2, Rat.cast_pow]; exact pow_le_pow_left₀ h0r hm.1 3
  have ht2 : 1 / ρ2 ≤ ((Bx.th ^ 3 : ℚ) : ℝ) := by
    rw [← sig3_cube h2, Rat.cast_pow]; exact pow_le_pow_left₀ hspos.le hm.2.1 3
  have hdiv : ∀ w : ℂ, ((sig3 ρ2 : ℂ) * w) / (sig3 ρ2 : ℂ) = w := fun w => mul_div_cancel_left₀ w hs0
  have hraw : InBox5 (A2FL2.SS.box5 r1 r2 r3 r4 r5 E)
      (unscale0 T0K.sml ρ2 (A2FC1.T0Map.zS q Z 1, (A2FC1.T0Map.zS q Z 2, A2FC1.T0Map.zS q Z 3,
        A2FC1.T0Map.zS q Z 4, A2FC1.T0Map.zS q Z 5))) := by
    simp only [unscale0, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0, hdiv]
    exact A2FL2.SS.inBox5_of r1 r2 r3 r4 r5 E (Z 1) (Z 2) (Z 3) (Z 4) (Z 5) i1 i2 i3 i4 i5
  have hcan5 : InBox5 (box5Ps Bx.tl Bx.th r1 r2 r3 r4 r5 E)
      (A2FC1.T0Map.zS q Z 1, (A2FC1.T0Map.zS q Z 2, A2FC1.T0Map.zS q Z 3, A2FC1.T0Map.zS q Z 4, A2FC1.T0Map.zS q Z 5)) := by
    simp only [InBox5, box5Ps, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0]
    exact ⟨inRect_srect _ _ h0 r1 E _ hm.1 hm.2.1 _ i1, inRect_srect _ _ h0 r2 E _ hm.1 hm.2.1 _ i2,
      inRect_srect _ _ h0 r3 E _ hm.1 hm.2.1 _ i3, inRect_srect _ _ h0 r4 E _ hm.1 hm.2.1 _ i4,
      inRect_srect _ _ h0 r5 E _ hm.1 hm.2.1 _ i5⟩
  have hne : A2FC1.T0Map.zS q Z 1 ≠ 0 := by rw [A2FC1.T0Map.zS_1, hq0]; exact mul_ne_zero hs0 (ne_of_rNe0 r1 E (Z 1) i1 he)
  have hns : A2FC1.T0Map.zS q Z 2 ≠ 0 := by rw [A2FC1.T0Map.zS_2, hq0]; exact mul_ne_zero hs0 (ne_of_rNe0 r2 E (Z 2) i2 hs)
  have ha2 : A2FC1.T0Map.zS q Z 0 = Z 0 := A2FC1.T0Map.zS_0 q Z
  refine ⟨_, A2FL2.K1G.Pv2 ρ2 τ _, _, _, _, _, _, hmr, hlaw, by rw [ha2]; exact hbr ρ2 ρ3 τ (Z 0) i0, hne, hns, ?_, ?_⟩
  · obtain ⟨⟨b0, b0'⟩, ⟨b1, b1'⟩, ⟨b2, b2'⟩⟩ := inL_spec hN hm
    obtain ⟨y, hy, hpy, hLs⟩ := lineT_sound hR hS64 hk henvR hq0 hq1 hq2 b0 b0' b1 b1' b2 b2'
    have hmr' := hmr
    have hlaw' := hlaw
    simp only [A2FC1.T0Map.zS_0, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0] at hmr' hlaw'
    have := hOK (mem_T false h2 h3 hy hpy hLs hmr' hlaw' (ne_of_rNe0 r1 E (Z 1) i1 he) (ne_of_rNe0 r2 E (Z 2) i2 hs))
    simpa only [A2FC1.T0Map.zS_0, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0] using this
  · exact ⟨_, hmem, ⟨ht1, ht2, hm.2.2.1, hm.2.2.2.1⟩, hraw, fun _ => hcan5, fun h => T0K.noConfusion h⟩

end Q2SM

#print axioms Q2SM.cube_near
#print axioms Q2SM.lettersT_spec
#print axioms Q2SM.lineT_sound
#print axioms Q2SM.bodyT_sml2

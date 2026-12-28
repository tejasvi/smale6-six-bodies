import K40W.CovV1
import PT.T2es

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.MissV1` (k40Leaf1, 2026-12-23): size test for a letter that can not be made (cubic chart)

Next to a point with `v^2 = u^2` (or `v^2 = 1`, `u^2 = 1`) one letter is infinite and the relation can not be evaluated. But the relation `c_p r_p + t_q + t_j = 0` with `r_p^2 d_p^3 = 1` gives
`|c_p|^2 <= |d_p|^3 (|t_q| + |t_j|)^2`: a letter that is too large is excluded by SIZE, on the whole mass box at once.
* `lo`: a lower bound of the modulus of a register, `big C D U`: the comparison `D^3 U^2 < C^2`;
* `mp`, `mq`, `mj`: the test for a missing letter `p`, `q`, `j` on the registers of `PT.T1b`; `sz`: exactly one letter is missing and its test is true;
* **`mp_ok`**, `mq_ok`, `mj_ok`: no letters satisfy the relation; `ev3`: `PT.T2c.ev2` with this test in front; **`ev3_sound`**.
-/

namespace K40W.Miss

open PT PT.L35 PT.T1b K40W.Flt

/-! ## numbers -/

/-- a lower bound of `|z| 2^q`: `(59 max + 24 min) / 64` of the constant digits minus the rest -/
def loN (A B o : ℕ) : ℕ := Nat.sub (Nat.shiftRight (Nat.add (Nat.mul 24 (Nat.add A B)) (Nat.mul 35 (Nat.add A (Nat.sub B A)))) 6) o
def lo (a b m : ℕ) : ℕ := loN (adf (cz a) (nat_lit 549755813888)) (adf (cz b) (nat_lit 549755813888)) (oth 80 X1 m)
/-- `D^3 U^2 < C^2` for the scales `C 2^-30`, `D 2^-30`, `U 2^-50` -/
def big (C D U : ℕ) : Bool := Nat.blt (Nat.mul (Nat.mul (Nat.mul D D) D) (Nat.mul U U)) (Nat.shiftLeft (Nat.mul C C) 130)

theorem loN_le (X Y : ℤ) (o : ℕ) : ((loN X.natAbs Y.natAbs o : ℕ) : ℝ) ≤ max 0 (‖(X : ℂ) + (Y : ℂ) * Complex.I‖ - o) := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = X.natAbs := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = Y.natAbs := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have e : ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ ^ 2 = (A : ℝ) ^ 2 + (B : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]
    rw [hA, hB, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, sq_abs, sq_abs]; ring
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 24 * (A + B) + 35 * (A + (B - A)) := ⟨_, rfl⟩
  have h1 : loN A B o = T / 64 - o := by
    rw [hT]; show (Nat.shiftRight (24 * (A + B) + 35 * (A + (B - A))) 6) - o = _
    rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
  have h2 : (T : ℝ) ≤ 64 * ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, e]
    rcases le_total A B with c | c
    · have t : (T : ℝ) = 24 * (A + B) + 35 * B := by
        have : T = 24 * (A + B) + 35 * B := by omega
        rw [this]; push_cast; ring
      rw [t]; nlinarith [sq_nonneg ((B : ℝ) - 2.3 * A), sq_nonneg (A : ℝ), sq_nonneg (B : ℝ)]
    · have t : (T : ℝ) = 24 * (A + B) + 35 * A := by
        have : T = 24 * (A + B) + 35 * A := by omega
        rw [this]; push_cast; ring
      rw [t]; nlinarith [sq_nonneg ((A : ℝ) - 2.3 * B), sq_nonneg (A : ℝ), sq_nonneg (B : ℝ)]
  rw [h1]
  have h3 : ((T / 64 : ℕ) : ℝ) ≤ ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ := by
    have : ((T / 64 : ℕ) : ℝ) ≤ (T : ℝ) / 64 := by exact_mod_cast (Nat.cast_div_le : ((T / 64 : ℕ) : ℝ) ≤ (T : ℝ) / ((64 : ℕ) : ℝ))
    linarith
  rcases le_total o (T / 64) with c | c
  · rw [Nat.cast_sub c]; exact le_max_of_le_right (by linarith)
  · rw [Nat.sub_eq_zero_of_le c]; push_cast; exact le_max_left _ _

/-- **the lower bound of a register** -/
theorem lo_le {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) (hj : j ≤ 2 ^ 16) (w : Nat.land M WM = 0) : ((lo a b M : ℕ) : ℝ) ≤ ‖z‖ * 2 ^ q := by
  obtain ⟨X, Y, e1, e2, e3⟩ := Rg.con0 h lc.hWM lc.hk (by decide) (by decide) r (juW hj) w (by decide +kernel) K40W.Flt.hz0 rfl
  have eX1 : 2 ^ L35.y.W - 1 = X1 := by decide +kernel
  rw [eX1] at e3
  obtain ⟨o, ho⟩ : ∃ o, o = oth 80 X1 M := ⟨_, rfl⟩
  have eo : oth L35.y.W X1 M = o := by rw [ho]; rfl
  rw [eo] at e3
  have aX : adf (cz a) (nat_lit 549755813888) = X.natAbs := adf_eq (by rw [e1]; rfl)
  have aY : adf (cz b) (nat_lit 549755813888) = Y.natAbs := adf_eq (by rw [e2]; rfl)
  unfold lo
  rw [aX, aY, ← ho]
  refine (loN_le X Y o).trans (max_le (by positivity) ?_)
  have : ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ ≤ ‖z * 2 ^ q‖ + ‖z * 2 ^ q - ((X : ℂ) + (Y : ℂ) * Complex.I)‖ := by
    calc ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ = ‖z * 2 ^ q - (z * 2 ^ q - ((X : ℂ) + (Y : ℂ) * Complex.I))‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at this
  linarith

/-- the comparison in real numbers -/
theorem big_ok {C D U : ℕ} (h : big C D U = true) {c d T : ℝ} (hc : (C : ℝ) ≤ c * 2 ^ 30) (hd : d * 2 ^ 30 ≤ D) (hT : T * 2 ^ 50 ≤ U) (d0 : 0 ≤ d) (T0 : 0 ≤ T) : d ^ 3 * T ^ 2 < c ^ 2 := by
  have h1 : D * D * D * (U * U) < C * C * 2 ^ 130 := by
    have : Nat.blt (D * D * D * (U * U)) (Nat.shiftLeft (C * C) 130) = true := h
    rw [Nat.blt_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this
    exact this
  have h2 : (D : ℝ) ^ 3 * (U : ℝ) ^ 2 < (C : ℝ) ^ 2 * 2 ^ 130 := by
    have : ((D * D * D * (U * U) : ℕ) : ℝ) < ((C * C * 2 ^ 130 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    calc (D : ℝ) ^ 3 * (U : ℝ) ^ 2 = D * D * D * (U * U) := by ring
      _ < _ := this
      _ = _ := by ring
  have h3 : (d * 2 ^ 30) ^ 3 * (T * 2 ^ 50) ^ 2 ≤ (D : ℝ) ^ 3 * (U : ℝ) ^ 2 := by gcongr
  have h4 : (C : ℝ) ^ 2 ≤ (c * 2 ^ 30) ^ 2 := by gcongr
  have h5 : d ^ 3 * T ^ 2 * 2 ^ 190 < c ^ 2 * 2 ^ 190 := by
    calc d ^ 3 * T ^ 2 * 2 ^ 190 = (d * 2 ^ 30) ^ 3 * (T * 2 ^ 50) ^ 2 := by ring
      _ ≤ _ := h3
      _ < _ := h2
      _ ≤ (c * 2 ^ 30) ^ 2 * 2 ^ 130 := by gcongr
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right h5 (by positivity)

/-- **a letter that is too large does not satisfy the relation** -/
theorem size_ne {c t1 t2 d ρ : ℂ} (hρ : ρ ^ 2 * d ^ 3 = 1) (h : ‖d‖ ^ 3 * (‖t1‖ + ‖t2‖) ^ 2 < ‖c‖ ^ 2) : c * ρ + t1 + t2 ≠ 0 := by
  intro h0
  have e : c * ρ = -(t1 + t2) := by linear_combination h0
  have h1 : ‖c‖ * ‖ρ‖ ≤ ‖t1‖ + ‖t2‖ := by rw [← norm_mul, e, norm_neg]; exact norm_add_le _ _
  have h2 : ‖ρ‖ ^ 2 * ‖d‖ ^ 3 = 1 := by rw [← norm_pow, ← norm_pow, ← norm_mul, hρ, norm_one]
  have h3 : (‖c‖ * ‖ρ‖) ^ 2 ≤ (‖t1‖ + ‖t2‖) ^ 2 := by gcongr
  have h4 : ‖c‖ ^ 2 ≤ ‖d‖ ^ 3 * (‖t1‖ + ‖t2‖) ^ 2 := by
    calc ‖c‖ ^ 2 = ‖d‖ ^ 3 * (‖c‖ * ‖ρ‖) ^ 2 := by linear_combination (-(‖c‖ ^ 2)) * h2
      _ ≤ _ := by gcongr
  linarith

/-! ## the registers -/

/-- the coefficient of the letter `p` with its bounds read once -/
def CpR (x : T1I) : ℕ := rs (wd (Cpa x) (Cpb x)) (Cpm x)
/-- bounds of `|v^2 - u^2|`, `|1 - v^2|`, `|u^2 - 1|` -/
def dpR (x : T1I) : ℕ := tm (rs (wd (dpa x) (dpb x)) (dpm x))
def dqR (x : T1I) : ℕ := tm (rs (wd (dqa x) (dqb x)) (dqm x))
def djR (x : T1I) : ℕ := tm (rs (wd (dja x) (djb x)) (djm x))
/-- bounds of coefficient times letter -/
def ypR (x : T1I) : ℕ := tm (rs (wd (Ypa x) (Ypb x)) (Ypm x))
def yqR (x : T1I) : ℕ := tm (rs (wd (Yqa x) (Yqb x)) (Yqm x))
def yjR (x : T1I) : ℕ := tm (rs (wd (Yja x) (Yjb x)) (Yjm x))
/-- all coefficients lie in the window -/
def wC (x : T1I) : Bool := Nat.beq (Nat.land (Nat.lor (E1rm x) (Nat.lor (uvm x) (Nat.lor (Cpm x) (Nat.lor (CpR x) (Nat.lor (Cqrm x) (Cjrm x)))))) WM) 0
def w2 (a b : ℕ) : Bool := Nat.beq (Nat.land (Nat.lor a b) WM) 0

/-- the letter `p` is missing: excluded by size -/
def mp (x : T1I) : Bool := an (wC x) (an (w2 (rqm x) (rjm x)) (big (lo (Cpa x) (Cpb x) (CpR x)) (dpR x) (Nat.add (Nat.mul (cqn x) (yqR x)) (Nat.mul (cjn x) (yjR x)))))
def mq (x : T1I) : Bool := an (wC x) (an (w2 (rpm x) (rjm x)) (big (lo (Cqa x) (Cqb x) (Cqrm x)) (dqR x) (Nat.add (Nat.mul (cpn x) (ypR x)) (Nat.mul (cjn x) (yjR x)))))
def mj (x : T1I) : Bool := an (wC x) (an (w2 (rpm x) (rqm x)) (big (lo (Cja x) (Cjb x) (Cjrm x)) (djR x) (Nat.add (Nat.mul (cpn x) (ypR x)) (Nat.mul (cqn x) (yqR x)))))

section Reg

variable {x : T1I} {μ : ℕ → ℂ} {G0 G1 Q1 Q2 Q3 Q4 Q5 Q6 u vG v : ℂ}

theorem w2_ok {a b : ℕ} (h : w2 a b = true) : Nat.land a WM = 0 ∧ Nat.land b WM = 0 := lor_win (Nat.eq_of_beq_eq_true h)

theorem r_dp (HP : Pre x μ u vG v) : Rg y μ 2 30 (dpa x) (dpb x) (dpm x) (v ^ 2 - u ^ 2) := HP.hv2.sub HP.hu2 (i := 1) (by decide +kernel) (by norm_num)
theorem r_dq (h : Mo y μ) (HP : Pre x μ u vG v) : Rg y μ 2 30 (dqa x) (dqb x) (dqm x) (1 - v ^ 2) := by
  have : Rg y μ 2 30 (dqa x) (dqb x) (dqm x) ((((nat_lit 0x40000000) : ℕ) : ℂ) / 2 ^ 30 - v ^ 2) := HP.hv2.csub1 h (c := (nat_lit 0x40000000)) (i := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)
  have e : (((nat_lit 0x40000000) : ℕ) : ℂ) / 2 ^ 30 - v ^ 2 = 1 - v ^ 2 := by push_cast; norm_num
  rw [e] at this
  exact this
theorem r_dj (h : Mo y μ) (HP : Pre x μ u vG v) : Rg y μ 2 30 (dja x) (djb x) (djm x) (u ^ 2 - 1) := by
  have : Rg y μ 2 30 (dja x) (djb x) (djm x) (u ^ 2 - (((nat_lit 0x40000000) : ℕ) : ℂ) / 2 ^ 30) := HP.hu2.subc h (c := (nat_lit 0x40000000)) (by decide +kernel) (by decide +kernel)
  have e : u ^ 2 - (((nat_lit 0x40000000) : ℕ) : ℂ) / 2 ^ 30 = u ^ 2 - 1 := by push_cast; norm_num
  rw [e] at this
  exact this

/-- the bound of a register after reading -/
theorem rd_tot (h : Mo y μ) {j q a b m : ℕ} {z : ℂ} (r : Rg y μ j q a b m z) (hj1 : 1 ≤ j) (hj : j ≤ 512) : ‖z‖ * 2 ^ q ≤ ((tm (rs (wd a b) m) : ℕ) : ℝ) := L35.tot h (rea h r hj1 (by omega)) (by omega)

/-- the coefficients -/
theorem coefs (hw : wC x = true) (h : Mo y μ) (HB : InB x.B μ G0 G1 Q1 Q2 Q3 Q4 Q5 Q6) (HP : Pre x μ u vG v) :
    (Rg y μ 1 30 (Cpa x) (Cpb x) (Cpm x) ((Q1 * v ^ 2 - Q2 * u ^ 2) * (u * v)) ∧ Nat.land (Cpm x) WM = 0) ∧ (Rg y μ 2 30 (Cpa x) (Cpb x) (CpR x) ((Q1 * v ^ 2 - Q2 * u ^ 2) * (u * v)) ∧ Nat.land (CpR x) WM = 0) ∧
      (Rg y μ 2 30 (Cqa x) (Cqb x) (Cqrm x) (Q3 * v - Q4 * vG) ∧ Nat.land (Cqrm x) WM = 0) ∧ Rg y μ 2 30 (Cja x) (Cjb x) (Cjrm x) (Q5 * u ^ 3 - Q6 * u) ∧ Nat.land (Cjrm x) WM = 0 := by
  have ww : Nat.land (Nat.lor (E1rm x) (Nat.lor (uvm x) (Nat.lor (Cpm x) (Nat.lor (CpR x) (Nat.lor (Cqrm x) (Cjrm x)))))) WM = 0 := Nat.eq_of_beq_eq_true hw
  obtain ⟨w1, ww⟩ := lor_win ww
  obtain ⟨w2, ww⟩ := lor_win ww
  obtain ⟨w3, ww⟩ := lor_win ww
  obtain ⟨w4, ww⟩ := lor_win ww
  obtain ⟨w5, w6⟩ := lor_win ww
  have h_E1 : Rg y μ 1 30 (E1a x) (E1b x) (E1m x) (Q1 * v ^ 2 - Q2 * u ^ 2) := pair30 h HB.hQ1 HP.hv2 HB.hQ2 HP.hu2 HB.wQ1 HP.wv2 HB.wQ2 HP.wu2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
  have h_E1r : Rg y μ 2 30 (E1a x) (E1b x) (E1rm x) (Q1 * v ^ 2 - Q2 * u ^ 2) := rea h h_E1 (by norm_num) (by norm_num)
  have h_uv : Rg y μ 1 30 (uva x) (uvb x) (uvm x) (u * v) := mul30 h HP.hu HP.hv HP.wu HP.wv (by norm_num) (by norm_num) (by norm_num) rfl
  have h_Cp : Rg y μ 1 30 (Cpa x) (Cpb x) (Cpm x) ((Q1 * v ^ 2 - Q2 * u ^ 2) * (u * v)) := mul30 h h_E1r h_uv w1 w2 (by norm_num) (by norm_num) (by norm_num) rfl
  have h_Cq : Rg y μ 1 30 (Cqa x) (Cqb x) (Cqm x) (Q3 * v - Q4 * vG) := pair30 h HB.hQ3 HP.hv HB.hQ4 HP.hG HB.wQ3 HP.wv HB.wQ4 HP.wG (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
  have h_Cj : Rg y μ 1 30 (Cja x) (Cjb x) (Cjm x) (Q5 * u ^ 3 - Q6 * u) := pair30 h HB.hQ5 HP.hu3 HB.hQ6 HP.hu HB.wQ5 HP.wu3 HB.wQ6 HP.wu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
  exact ⟨⟨h_Cp, w3⟩, ⟨rea h h_Cp (by norm_num) (by norm_num), w4⟩, ⟨rea h h_Cq (by norm_num) (by norm_num), w5⟩, rea h h_Cj (by norm_num) (by norm_num), w6⟩

/-- the cube of the constant of a letter -/
theorem cb_norm {l1 l2 c1 c2 : ℕ} {lam : ℂ} (h1 : l1 ≤ 2 * 8192) (h2 : l2 ≤ 2 * 8192)
    (e1 : c1 = s3r (nat_lit 0x20000000000) (Nat.add l1 (nat_lit 0xffffffffffffe000)) (Nat.mul (Nat.add l1 (nat_lit 0xffffffffffffe000)) (Nat.add l1 (nat_lit 0xffffffffffffe000))) (Nat.mul (Nat.add l2 (nat_lit 0xffffffffffffe000)) (Nat.add l2 (nat_lit 0xffffffffffffe000))))
    (e2 : c2 = s3i (nat_lit 0x20000000000) (Nat.add l2 (nat_lit 0xffffffffffffe000)) (Nat.mul (Nat.add l1 (nat_lit 0xffffffffffffe000)) (Nat.add l1 (nat_lit 0xffffffffffffe000))) (Nat.mul (Nat.add l2 (nat_lit 0xffffffffffffe000)) (Nat.add l2 (nat_lit 0xffffffffffffe000))))
    (hl : lam * 2 ^ 8 = (((l1 : ℤ) - (8192 : ℕ) : ℤ) : ℂ) + (((l2 : ℤ) - (8192 : ℕ) : ℤ) : ℂ) * Complex.I) :
    ‖lam ^ 3‖ * 2 ^ 24 ≤ ((mdl (adf c1 (nat_lit 0x20000000000)) (adf c2 (nat_lit 0x20000000000)) : ℕ) : ℝ) := by
  obtain ⟨X, Y, Za, Zb, Zc, Zd, Ze, Zf, Zg⟩ := cb_sc (l1 := l1) (l2 := l2) (H := 8192) (Hm := (nat_lit 0xffffffffffffe000)) (H3 := (nat_lit 0x20000000000)) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) e1 e2
  obtain ⟨Ze, Zf⟩ := mdl_sc Za Zb Ze
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = mdl (adf c1 (nat_lit 0x20000000000)) (adf c2 (nat_lit 0x20000000000)) := ⟨_, rfl⟩
  rw [← hN] at Zf ⊢
  have e : (X : ℂ) + (Y : ℂ) * Complex.I = lam ^ 3 * 2 ^ 24 := by rw [Zg, ← hl]; ring
  have n1 : ‖lam ^ 3‖ * 2 ^ 24 = ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ := by rw [e, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
  rw [n1]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  have : (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by exact_mod_cast Zf
  linarith

theorem cq_n : ‖lamq x ^ 3‖ * 2 ^ 24 ≤ ((cqn x : ℕ) : ℝ) := cb_norm (l1 := lq1 x) (l2 := lq2 x) (land_le _) (land_le _) rfl rfl (by unfold lamq; push_cast; ring)
theorem cp_n : ‖lamp x ^ 3‖ * 2 ^ 24 ≤ ((cpn x : ℕ) : ℝ) := cb_norm (l1 := lp1 x) (l2 := lp2 x) (land_le _) (land_le _) rfl rfl (by unfold lamp; push_cast; ring)
theorem cj_n : ‖lamj x ^ 3‖ * 2 ^ 24 ≤ ((cjn x : ℕ) : ℝ) := cb_norm (l1 := lj1 x) (l2 := lj2 x) (land_le _) (land_le _) rfl rfl (by unfold lamj; push_cast; ring)

/-- coefficient times letter: `t = c rho`, `rho = lam^3 r` -/
theorem term_le (h : Mo y μ) {a b m a' b' m' A' B' M' n : ℕ} {c r lam : ℂ} (hc : Rg y μ 2 30 a b m c) (wc : Nat.land m WM = 0) (hr : Rg y μ 51 32 a' b' m' (r ^ 3)) (wr : Nat.land m' WM = 0)
    (e1 : A' = rd36 (Nat.mul a a') (Nat.mul b b')) (e2 : B' = rd36 (Nat.mul (Nat.add a b) (Nat.add a' b')) (Nat.add (Nat.mul a a') (Nat.mul b b'))) (e3 : M' = rm36 (mm m m')) (hn : ‖lam ^ 3‖ * 2 ^ 24 ≤ (n : ℝ)) :
    ‖c * (lam * r) ^ 3‖ * 2 ^ 50 ≤ ((Nat.mul n (tm (rs (wd A' B') M')) : ℕ) : ℝ) := by
  have k : Rg y μ 1 26 A' B' M' (c * r ^ 3) := by rw [e1, e2, e3]; exact mul36 h hc hr wc wr (by norm_num) (by norm_num) (by norm_num) rfl
  have t := rd_tot h k (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = tm (rs (wd A' B') M') := ⟨_, rfl⟩
  rw [← hT] at t ⊢
  have e : ‖c * (lam * r) ^ 3‖ * 2 ^ 50 = (‖lam ^ 3‖ * 2 ^ 24) * (‖c * r ^ 3‖ * 2 ^ 26) := by
    rw [show c * (lam * r) ^ 3 = lam ^ 3 * (c * r ^ 3) by ring, norm_mul]; ring
  rw [e]
  have : ((Nat.mul n T : ℕ) : ℝ) = (n : ℝ) * T := by show ((n * T : ℕ) : ℝ) = _; push_cast; ring
  rw [this]
  exact mul_le_mul hn t (by positivity) (by positivity)

/-- **letter `p` missing** -/
theorem mp_ok (hm : mp x = true) (h : Mo y μ) (HB : InB x.B μ G0 G1 Q1 Q2 Q3 Q4 Q5 Q6) (HP : Pre x μ u vG v) (cq : ckq x = true) (cj : ckj x = true) {ρ a b : ℂ} (hρ : ρ ^ 2 * (v ^ 2 - u ^ 2) ^ 3 = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (Q1 * v ^ 2 - Q2 * u ^ 2) * (u * v) * ρ + a * ((Q3 * v - Q4 * vG) * rho (lamq x) (1 - v ^ 2)) + b * ((Q5 * u ^ 3 - Q6 * u) * rho (lamj x) (u ^ 2 - 1)) ≠ 0 := by
  obtain ⟨hw, hm⟩ := an_t hm
  obtain ⟨hw2, hb'⟩ := an_t hm
  obtain ⟨-, ⟨C, wCC⟩, ⟨Cq, wq⟩, Cj, wj⟩ := coefs hw h HB HP
  obtain ⟨w1, w2⟩ := w2_ok hw2
  have k1 := term_le (lam := lamq x) h Cq wq (let_q cq h HP).2 w1 rfl rfl rfl cq_n
  have k2 := term_le (lam := lamj x) h Cj wj (let_j cj h HP).2 w2 rfl rfl rfl cj_n
  refine size_ne hρ ?_
  rw [norm_mul a, norm_mul b, ha, hb, one_mul, one_mul]
  refine big_ok hb' (lo_le h C (by norm_num) wCC) (rd_tot h (r_dp HP) (by norm_num) (by norm_num)) ?_ (norm_nonneg _) (by positivity)
  have e : ((Nat.add (Nat.mul (cqn x) (yqR x)) (Nat.mul (cjn x) (yjR x)) : ℕ) : ℝ) = ((Nat.mul (cqn x) (yqR x) : ℕ) : ℝ) + ((Nat.mul (cjn x) (yjR x) : ℕ) : ℝ) := by
    show ((Nat.mul (cqn x) (yqR x) + Nat.mul (cjn x) (yjR x) : ℕ) : ℝ) = _; push_cast; ring
  rw [e, add_mul]
  exact add_le_add k1 k2

/-- **letter `q` missing** -/
theorem mq_ok (hm : mq x = true) (h : Mo y μ) (HB : InB x.B μ G0 G1 Q1 Q2 Q3 Q4 Q5 Q6) (HP : Pre x μ u vG v) (cp : ckp x = true) (cj : ckj x = true) {ρ a b : ℂ} (hρ : ρ ^ 2 * (1 - v ^ 2) ^ 3 = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (Q3 * v - Q4 * vG) * ρ + a * ((Q1 * v ^ 2 - Q2 * u ^ 2) * (u * v) * rho (lamp x) (v ^ 2 - u ^ 2)) + b * ((Q5 * u ^ 3 - Q6 * u) * rho (lamj x) (u ^ 2 - 1)) ≠ 0 := by
  obtain ⟨hw, hm⟩ := an_t hm
  obtain ⟨hw2, hb'⟩ := an_t hm
  obtain ⟨⟨C1, w0⟩, -, ⟨Cq, wq⟩, Cj, wj⟩ := coefs hw h HB HP
  obtain ⟨w1, w2⟩ := w2_ok hw2
  have k1 := term_le (lam := lamp x) h (C1.mono (by norm_num)) w0 (let_p cp h HP).2 w1 rfl rfl rfl cp_n
  have k2 := term_le (lam := lamj x) h Cj wj (let_j cj h HP).2 w2 rfl rfl rfl cj_n
  refine size_ne hρ ?_
  rw [norm_mul a, norm_mul b, ha, hb, one_mul, one_mul]
  refine big_ok hb' (lo_le h Cq (by norm_num) wq) (rd_tot h (r_dq h HP) (by norm_num) (by norm_num)) ?_ (norm_nonneg _) (by positivity)
  have e : ((Nat.add (Nat.mul (cpn x) (ypR x)) (Nat.mul (cjn x) (yjR x)) : ℕ) : ℝ) = ((Nat.mul (cpn x) (ypR x) : ℕ) : ℝ) + ((Nat.mul (cjn x) (yjR x) : ℕ) : ℝ) := by
    show ((Nat.mul (cpn x) (ypR x) + Nat.mul (cjn x) (yjR x) : ℕ) : ℝ) = _; push_cast; ring
  rw [e, add_mul]
  exact add_le_add k1 k2

/-- **letter `j` missing** -/
theorem mj_ok (hm : mj x = true) (h : Mo y μ) (HB : InB x.B μ G0 G1 Q1 Q2 Q3 Q4 Q5 Q6) (HP : Pre x μ u vG v) (cp : ckp x = true) (cq : ckq x = true) {ρ a b : ℂ} (hρ : ρ ^ 2 * (u ^ 2 - 1) ^ 3 = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (Q5 * u ^ 3 - Q6 * u) * ρ + a * ((Q1 * v ^ 2 - Q2 * u ^ 2) * (u * v) * rho (lamp x) (v ^ 2 - u ^ 2)) + b * ((Q3 * v - Q4 * vG) * rho (lamq x) (1 - v ^ 2)) ≠ 0 := by
  obtain ⟨hw, hm⟩ := an_t hm
  obtain ⟨hw2, hb'⟩ := an_t hm
  obtain ⟨⟨C1, w0⟩, -, ⟨Cq, wq⟩, Cj, wj⟩ := coefs hw h HB HP
  obtain ⟨w1, w2⟩ := w2_ok hw2
  have k1 := term_le (lam := lamp x) h (C1.mono (by norm_num)) w0 (let_p cp h HP).2 w1 rfl rfl rfl cp_n
  have k2 := term_le (lam := lamq x) h Cq wq (let_q cq h HP).2 w2 rfl rfl rfl cq_n
  refine size_ne hρ ?_
  rw [norm_mul a, norm_mul b, ha, hb, one_mul, one_mul]
  refine big_ok hb' (lo_le h Cj (by norm_num) wj) (rd_tot h (r_dj h HP) (by norm_num) (by norm_num)) ?_ (norm_nonneg _) (by positivity)
  have e : ((Nat.add (Nat.mul (cpn x) (ypR x)) (Nat.mul (cqn x) (yqR x)) : ℕ) : ℝ) = ((Nat.mul (cpn x) (ypR x) : ℕ) : ℝ) + ((Nat.mul (cqn x) (yqR x) : ℕ) : ℝ) := by
    show ((Nat.mul (cpn x) (ypR x) + Nat.mul (cqn x) (yqR x) : ℕ) : ℝ) = _; push_cast; ring
  rw [e, add_mul]
  exact add_le_add k1 k2

end Reg

end K40W.Miss

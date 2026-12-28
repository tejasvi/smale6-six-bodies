import PT.T2cs
import K40W.ClsDefV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-! # PT.T2G (k40Tm4, 2026-12-23): test T2 of the cubic chart: meaning of the mass registers and the statement for the driver

* `InB2`: what the 23 registers and the numbers of the record `MB2` must be, with eight free positive factors (powers of two): this is the list for the program that makes them;
* `NoP_ok`, `NoQ_ok`, `NoJ_ok`: a true test excludes all data without the letter of `p`, `q`, `j` (`C.NoP`, `C.NoQ`, `C.NoJ` of `K40W.ClsDefV1`) for the signs of its class. -/

namespace PT.T2c

open Finset PT.L35 PT.T1b K40W

/-- positive factors of the registers -/
structure Scl where
  P : ℝ
  D : ℝ
  a : ℝ
  l : ℝ
  n : ℝ
  tp : ℝ
  tq : ℝ
  tj : ℝ

/-- **the mass registers of T2 at one point of the box**: `C` constants in the order of the chart, `αp, αq, αj` with the factor `i` in the anticyclic charts, `S = x + y + x y`, `M = 1 + x + y`, `g` a lower bound of `t + 1 / t` -/
structure InB2 (c : MB2) (μ : ℕ → ℂ) (C : CC) (αp αq αj : ℂ) (κ : Scl) (S M g : ℝ) : Prop where
  pos : (0 < κ.P ∧ 0 < κ.D ∧ 0 < κ.a ∧ 0 < κ.l) ∧ (0 < κ.n ∧ 0 < κ.tp ∧ 0 < κ.tq ∧ 0 < κ.tj)
  nz : C.M ≠ 0 ∧ C.Ap ≠ 0 ∧ C.Aq ≠ 0 ∧ C.Aj ≠ 0
  /-- in this order: `P1 P2 P3`, `D0 D1`, `ap aq aj`, `lp lq lj`, `np nq nj`, `Cp Ep Wp`, `Cq Eq Wq`, `Cj Ej Wj` -/
  reg : InR c μ (κ.P * (C.Ap * C.Aj)) (κ.P * (C.Ap * C.Aq)) (κ.P * (C.Aq * C.Aj)) (-(κ.D * (C.mq * C.Aq * C.wp / (C.M * (C.Ap * C.Aq * C.Aj))))) (-(κ.D * (C.mp * C.Ap * C.wq / (C.M * (C.Ap * C.Aq * C.Aj)))))
    (κ.a * (C.Aq - C.Aj)) (κ.a * (C.Aj - C.Ap)) (κ.a * (C.Ap - C.Aq)) (κ.l * αp) (κ.l * αq) (κ.l * αj) (κ.n * (C.mp * C.Ap)) (κ.n * (C.mq * C.Aq)) (κ.n * (C.mj * C.Aj))
    (κ.tp * (C.mq * (C.Ap - C.Aq) / C.Ap)) (κ.tp * (C.mj * (C.Aj - C.Ap) / C.Ap)) (κ.tp * (κ.P * κ.D / κ.a) * (C.zp / C.Ap))
    (κ.tq * (C.mj * (C.Aq - C.Aj) / C.Aq)) (κ.tq * (C.mp * (C.Ap - C.Aq) / C.Aq)) (κ.tq * (κ.P * κ.D / κ.a) * (C.zq / C.Aq))
    (κ.tj * (C.mp * (C.Aj - C.Ap) / C.Aj)) (κ.tj * (C.mq * (C.Aq - C.Aj) / C.Aj)) (κ.tj * (κ.P * κ.D / κ.a) * (C.zj / C.Aj))
  S0 : (c.S0 : ℝ) ≤ S * 2 ^ 20
  K0 : (c.K0 : ℝ) ≤ (1 + g ^ 3) * 2 ^ 20
  K1 : (1 + g ^ 3) * 2 ^ 20 ≤ c.K1
  M0 : (c.M0 : ℝ) ≤ M * 2 ^ 20
  M1 : M * 2 ^ 20 ≤ c.M1
  P0 : (c.P0 : ℝ) ≤ (g ^ 4 + g ^ 3) * 2 ^ 20
  b1 : κ.P * κ.D * 2 ^ 40 = κ.a * κ.l * 2 ^ c.b1
  b2p : (2 : ℝ) ^ 100 = κ.tp ^ 2 * κ.l ^ 2 * κ.n ^ 3 * 2 ^ c.b2p
  b2q : (2 : ℝ) ^ 100 = κ.tq ^ 2 * κ.l ^ 2 * κ.n ^ 3 * 2 ^ c.b2q
  b2j : (2 : ℝ) ^ 100 = κ.tj ^ 2 * κ.l ^ 2 * κ.n ^ 3 * 2 ^ c.b2j

theorem InB2.hb2 {t l n : ℝ} {b : ℕ} (h : (2 : ℝ) ^ 100 = t ^ 2 * l ^ 2 * n ^ 3 * 2 ^ b) (V : ℝ) : V * (t ^ 2 * l ^ 2 * n ^ 3) * 2 ^ b / 2 ^ 100 = V := by
  have h0 : (2 : ℝ) ^ 100 ≠ 0 := by positivity
  rw [div_eq_iff h0]; linear_combination (-V) * h

theorem InB2.hb1 {P D a l : ℝ} {b : ℕ} (hP : 0 < P) (hD : 0 < D) (ha : 0 < a) (hl : 0 < l) (h : P * D * 2 ^ 40 = a * l * 2 ^ b) (f : ℝ) : |f * (a * l / (P * D))| * 2 ^ b / 2 ^ 40 = |f| := by
  have e : |f * (a * l / (P * D))| = |f| * (a * l / (P * D)) := by rw [abs_mul, abs_of_pos (by positivity : 0 < a * l / (P * D))]
  have h0 : (2 : ℝ) ^ 40 ≠ 0 := by positivity
  have h1 : P * D ≠ 0 := by positivity
  rw [e, div_eq_iff h0, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff h1]; linear_combination (-|f|) * h

section Use

variable {x : T2I} {μ : ℕ → ℂ} {vu vv : ℂ} {C : CC} {αp αq αj : ℂ} {κ : Scl} {S M g : ℝ}

/-- **the variant without the letter `p`**: `kP` excludes equal signs of the letters `q, j`, `kM` different signs -/
theorem NoP_ok (hc : cvp x = true) (hD : T2v.ckD (inpp x) = true) (h : Mo y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (HP : Pre x.t μ vu (vv ^ 3) vv) (HB : InB2 x.c μ C αp αq αj κ S M g) (hu : vu ≠ 0) (hv : vv ≠ 0)
    (Hj : Rg y μ 51 32 (T1b.rj0a x.t) (T1b.rj0b x.t) (T1b.rjm x.t) (ih (lamj x.t ^ 2 * (vu ^ 2 - 1) - 1) ^ 3)) (Hq : Rg y μ 51 32 (T1b.rq0a x.t) (T1b.rq0b x.t) (T1b.rqm x.t) (ih (lamq x.t ^ 2 * (1 - vv ^ 2) - 1) ^ 3))
    {eq ej : ℂ} (hq : eq = 1 ∨ eq = -1) (hj : ej = 1 ∨ ej = -1) :
    (T2v.kP (inpp x) = true → ej = eq → C.NoP S M g vu vv (αq * (eq * rho (lamq x.t) (1 - vv ^ 2))) (αj * (ej * rho (lamj x.t) (vu ^ 2 - 1)))) ∧ (T2v.kM (inpp x) = true → ej ≠ eq → C.NoP S M g vu vv (αq * (eq * rho (lamq x.t) (1 - vv ^ 2))) (αj * (ej * rho (lamj x.t) (vu ^ 2 - 1)))) := by
  have key : ∀ (f V : ℝ) (th : ℂ), NumF S M g f V → C.KP vu vv (αq * (eq * rho (lamq x.t) (1 - vv ^ 2))) (αj * (ej * rho (lamj x.t) (vu ^ 2 - 1))) f V th → (T2v.kP (inpp x) = true → ej ≠ eq) ∧ (T2v.kM (inpp x) = true → ej = eq) := by
    intro f V th hN hK
    obtain ⟨⟨pP, pD, pa, pl⟩, pn, ptp, ptq, ptj⟩ := HB.pos
    obtain ⟨n0, n1, n2, n3⟩ := HB.nz
    have qP : (κ.P : ℂ) ≠ 0 := by exact_mod_cast pP.ne'
    have qD : (κ.D : ℂ) ≠ 0 := by exact_mod_cast pD.ne'
    have qa : (κ.a : ℂ) ≠ 0 := by exact_mod_cast pa.ne'
    have hV : 0 < V * (κ.tp ^ 2 * κ.l ^ 2 * κ.n ^ 3) := mul_pos hN.pos (by positivity)
    have hH : HoelB S (1 + g ^ 3) M (g ^ 4 + g ^ 3) (|f * (κ.a * κ.l / (κ.P * κ.D))| * 2 ^ x.c.b1 / 2 ^ 40) (V * (κ.tp ^ 2 * κ.l ^ 2 * κ.n ^ 3) * 2 ^ x.c.b2p / 2 ^ 100) := by
      rw [InB2.hb1 pP pD pa pl HB.b1, InB2.hb2 HB.b2p]; exact hN.hoel
    have HF := front_p hc h HP HB.reg Hj Hq
    have F1 := hK.e1 _ (Or.inr (Or.inr rfl))
    have F2 := hK.e2
    have F3 := hK.en (1 / vu ^ 2) (1 / vv ^ 2) (mul_one_div_cancel (pow_ne_zero 2 hu)) (mul_one_div_cancel (pow_ne_zero 2 hv))
    refine T2v.var_use (m := f * (κ.a * κ.l / (κ.P * κ.D))) (V := V * (κ.tp ^ 2 * κ.l ^ 2 * κ.n ^ 3)) (E := Sp x) (b1 := x.c.b1) (b2 := x.c.b2p) (S := S) (K := 1 + g ^ 3) (M := M) (P := g ^ 4 + g ^ 3) hD h hpr
      HF ⟨HB.S0, HB.K0, HB.K1, HB.M0, HB.M1, HB.P0⟩ rfl rfl hV hH hj hq ?_ ?_
    · -- the fifth mass
      have G1 : (f : ℂ) * ((C.Aj * vv ^ 2 - C.Aq * vu ^ 2) * C.Dj vu vv) / (C.M * (C.Aq * C.Aj)) = C.L0 vu vv * (1 * (ej * (αj * vu ^ 3 * rho (lamj x.t) (vu ^ 2 - 1)) - eq * (αq * vv ^ 3 * rho (lamq x.t) (1 - vv ^ 2)))) := by
        rw [F1]; field_simp; try ring
      have G2 : κ.a * (C.Aq - C.Aj) * (vu ^ 2 * vv ^ 2) + κ.a * (C.Aj - C.Ap) * vv ^ 2 + κ.a * (C.Ap - C.Aq) * vu ^ 2 = -(κ.a * C.L0 vu vv) := by unfold CC.L0; ring
      rw [G2]
      have G3 : (((f * (κ.a * κ.l / (κ.P * κ.D)) : ℝ)) : ℂ) * ((κ.P * (C.Ap * C.Aj) * vv ^ 2 - κ.P * (C.Ap * C.Aq) * vu ^ 2) * (-(κ.D * (C.mq * C.Aq * C.wp / (C.M * (C.Ap * C.Aq * C.Aj)))) - -(κ.D * (C.mp * C.Ap * C.wq / (C.M * (C.Ap * C.Aq * C.Aj)))) * vu ^ 3)) =
          -(κ.a * κ.l) * ((f : ℂ) * ((C.Aj * vv ^ 2 - C.Aq * vu ^ 2) * C.Dj vu vv) / (C.M * (C.Aq * C.Aj))) := by
        unfold CC.Dj; push_cast; field_simp; try ring
      rw [G3, G1]; ring
    · -- the energy
      have Q0 : κ.n * (C.mp * C.Ap) * (vu ^ 2 * vv ^ 2) + κ.n * (C.mq * C.Aq) * vv ^ 2 + κ.n * (C.mj * C.Aj) * vu ^ 2 = κ.n * (vu ^ 2 * vv ^ 2) * C.Q (1 / vu ^ 2) (1 / vv ^ 2) := by unfold CC.Q; field_simp
      have T0 : (κ.tp * (C.mq * (C.Ap - C.Aq) / C.Ap) * (ej * (κ.l * αj * vu ^ 3 * rho (lamj x.t) (vu ^ 2 - 1))) - κ.tp * (C.mj * (C.Aj - C.Ap) / C.Ap) * (eq * (κ.l * αq * vv ^ 3 * rho (lamq x.t) (1 - vv ^ 2))) + (((f * (κ.a * κ.l / (κ.P * κ.D)) : ℝ)) : ℂ) * (κ.tp * (κ.P * κ.D / κ.a) * (C.zp / C.Ap))) = κ.tp * κ.l * th := by
        have : th = (th * C.Ap) / C.Ap := by field_simp
        rw [this, F2]; push_cast; field_simp; try ring
      rw [Q0]; push_cast; rw [F3]
      push_cast at T0
      rw [T0]; ring
  constructor
  · intro hk he f V th hN hK; exact (key f V th hN hK).1 hk he
  · intro hk he f V th hN hK; exact he ((key f V th hN hK).2 hk)

/-- **the variant without the letter `q`**: `kP` excludes equal signs of the letters `j, p`, `kM` different signs -/
theorem NoQ_ok (hc : cvq x = true) (hD : T2v.ckD (inpq x) = true) (h : Mo y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (HP : Pre x.t μ vu (vv ^ 3) vv) (HB : InB2 x.c μ C αp αq αj κ S M g) (hu : vu ≠ 0) (hv : vv ≠ 0)
    (Hp : Rg y μ 51 32 (T1b.rp0a x.t) (T1b.rp0b x.t) (T1b.rpm x.t) (ih (lamp x.t ^ 2 * (vv ^ 2 - vu ^ 2) - 1) ^ 3)) (Hj : Rg y μ 51 32 (T1b.rj0a x.t) (T1b.rj0b x.t) (T1b.rjm x.t) (ih (lamj x.t ^ 2 * (vu ^ 2 - 1) - 1) ^ 3))
    {ej ep : ℂ} (hj : ej = 1 ∨ ej = -1) (hp : ep = 1 ∨ ep = -1) :
    (T2v.kP (inpq x) = true → ep = ej → C.NoQ S M g vu vv (αj * (ej * rho (lamj x.t) (vu ^ 2 - 1))) (αp * (ep * rho (lamp x.t) (vv ^ 2 - vu ^ 2)))) ∧ (T2v.kM (inpq x) = true → ep ≠ ej → C.NoQ S M g vu vv (αj * (ej * rho (lamj x.t) (vu ^ 2 - 1))) (αp * (ep * rho (lamp x.t) (vv ^ 2 - vu ^ 2)))) := by
  have key : ∀ (f V : ℝ) (th : ℂ), NumF S M g f V → C.KQ vu vv (αj * (ej * rho (lamj x.t) (vu ^ 2 - 1))) (αp * (ep * rho (lamp x.t) (vv ^ 2 - vu ^ 2))) f V th → (T2v.kP (inpq x) = true → ep ≠ ej) ∧ (T2v.kM (inpq x) = true → ep = ej) := by
    intro f V th hN hK
    obtain ⟨⟨pP, pD, pa, pl⟩, pn, ptp, ptq, ptj⟩ := HB.pos
    obtain ⟨n0, n1, n2, n3⟩ := HB.nz
    have qP : (κ.P : ℂ) ≠ 0 := by exact_mod_cast pP.ne'
    have qD : (κ.D : ℂ) ≠ 0 := by exact_mod_cast pD.ne'
    have qa : (κ.a : ℂ) ≠ 0 := by exact_mod_cast pa.ne'
    have hV : 0 < V * (κ.tq ^ 2 * κ.l ^ 2 * κ.n ^ 3) := mul_pos hN.pos (by positivity)
    have hH : HoelB S (1 + g ^ 3) M (g ^ 4 + g ^ 3) (|f * (κ.a * κ.l / (κ.P * κ.D))| * 2 ^ x.c.b1 / 2 ^ 40) (V * (κ.tq ^ 2 * κ.l ^ 2 * κ.n ^ 3) * 2 ^ x.c.b2q / 2 ^ 100) := by
      rw [InB2.hb1 pP pD pa pl HB.b1, InB2.hb2 HB.b2q]; exact hN.hoel
    have HF := front_q hc h HP HB.reg Hp Hj
    have F1 := hK.e1 _ (Or.inr (Or.inr rfl))
    have F2 := hK.e2
    have F3 := hK.en (1 / vu ^ 2) (1 / vv ^ 2) (mul_one_div_cancel (pow_ne_zero 2 hu)) (mul_one_div_cancel (pow_ne_zero 2 hv))
    refine T2v.var_use (m := f * (κ.a * κ.l / (κ.P * κ.D))) (V := V * (κ.tq ^ 2 * κ.l ^ 2 * κ.n ^ 3)) (E := Sq x) (b1 := x.c.b1) (b2 := x.c.b2q) (S := S) (K := 1 + g ^ 3) (M := M) (P := g ^ 4 + g ^ 3) hD h hpr
      HF ⟨HB.S0, HB.K0, HB.K1, HB.M0, HB.M1, HB.P0⟩ rfl rfl hV hH hp hj ?_ ?_
    · -- the fifth mass
      have G1 : (f : ℂ) * ((C.Ap - C.Aj * vv ^ 2) * C.Dj vu vv) / (C.M * (C.Aj * C.Ap)) = C.L0 vu vv * (vu * (ep * (αp * vv ^ 3 * rho (lamp x.t) (vv ^ 2 - vu ^ 2)) - ej * (αj * rho (lamj x.t) (vu ^ 2 - 1)))) := by
        rw [F1]; field_simp; try ring
      have G2 : κ.a * (C.Aq - C.Aj) * (vu ^ 2 * vv ^ 2) + κ.a * (C.Aj - C.Ap) * vv ^ 2 + κ.a * (C.Ap - C.Aq) * vu ^ 2 = -(κ.a * C.L0 vu vv) := by unfold CC.L0; ring
      rw [G2]
      have G3 : (((f * (κ.a * κ.l / (κ.P * κ.D)) : ℝ)) : ℂ) * ((κ.P * (C.Ap * C.Aq) - κ.P * (C.Aq * C.Aj) * vv ^ 2) * (-(κ.D * (C.mq * C.Aq * C.wp / (C.M * (C.Ap * C.Aq * C.Aj)))) - -(κ.D * (C.mp * C.Ap * C.wq / (C.M * (C.Ap * C.Aq * C.Aj)))) * vu ^ 3)) =
          -(κ.a * κ.l) * ((f : ℂ) * ((C.Ap - C.Aj * vv ^ 2) * C.Dj vu vv) / (C.M * (C.Aj * C.Ap))) := by
        unfold CC.Dj; push_cast; field_simp; try ring
      rw [G3, G1]; ring
    · -- the energy
      have Q0 : κ.n * (C.mp * C.Ap) * (vu ^ 2 * vv ^ 2) + κ.n * (C.mq * C.Aq) * vv ^ 2 + κ.n * (C.mj * C.Aj) * vu ^ 2 = κ.n * (vu ^ 2 * vv ^ 2) * C.Q (1 / vu ^ 2) (1 / vv ^ 2) := by unfold CC.Q; field_simp
      have T0 : vu ^ 3 * (κ.tq * (C.mj * (C.Aq - C.Aj) / C.Aq) * (ep * (κ.l * αp * vv ^ 3 * rho (lamp x.t) (vv ^ 2 - vu ^ 2))) - κ.tq * (C.mp * (C.Ap - C.Aq) / C.Aq) * (ej * (κ.l * αj * rho (lamj x.t) (vu ^ 2 - 1))) + (((f * (κ.a * κ.l / (κ.P * κ.D)) : ℝ)) : ℂ) * (κ.tq * (κ.P * κ.D / κ.a) * (C.zq / C.Aq))) = κ.tq * κ.l * th := by
        have : th = (th * C.Aq) / C.Aq := by field_simp
        rw [this, F2]; push_cast; field_simp; try ring
      rw [Q0]; push_cast; rw [F3]
      have T1 := congrArg (fun z => z ^ 2) T0
      beta_reduce at T1
      have hu6 : vu ^ 6 ≠ 0 := pow_ne_zero 6 hu
      refine mul_left_cancel₀ hu6 ?_
      push_cast at T1 ⊢
      linear_combination (-(κ.n * (vu ^ 2 * vv ^ 2) * C.Q (1 / vu ^ 2) (1 / vv ^ 2)) ^ 3) * T1
  constructor
  · intro hk he f V th hN hK; exact (key f V th hN hK).1 hk he
  · intro hk he f V th hN hK; exact he ((key f V th hN hK).2 hk)

/-- **the variant without the letter `j`**: `kP` excludes equal signs of the letters `p, q`, `kM` different signs -/
theorem NoJ_ok (hc : cvj x = true) (hD : T2v.ckD (inpj x) = true) (h : Mo y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (HP : Pre x.t μ vu (vv ^ 3) vv) (HB : InB2 x.c μ C αp αq αj κ S M g) (hu : vu ≠ 0) (hv : vv ≠ 0)
    (Hq : Rg y μ 51 32 (T1b.rq0a x.t) (T1b.rq0b x.t) (T1b.rqm x.t) (ih (lamq x.t ^ 2 * (1 - vv ^ 2) - 1) ^ 3)) (Hp : Rg y μ 51 32 (T1b.rp0a x.t) (T1b.rp0b x.t) (T1b.rpm x.t) (ih (lamp x.t ^ 2 * (vv ^ 2 - vu ^ 2) - 1) ^ 3))
    {ep eq : ℂ} (hp : ep = 1 ∨ ep = -1) (hq : eq = 1 ∨ eq = -1) :
    (T2v.kP (inpj x) = true → eq = ep → C.NoJ S M g vu vv (αp * (ep * rho (lamp x.t) (vv ^ 2 - vu ^ 2))) (αq * (eq * rho (lamq x.t) (1 - vv ^ 2)))) ∧ (T2v.kM (inpj x) = true → eq ≠ ep → C.NoJ S M g vu vv (αp * (ep * rho (lamp x.t) (vv ^ 2 - vu ^ 2))) (αq * (eq * rho (lamq x.t) (1 - vv ^ 2)))) := by
  have key : ∀ (f V : ℝ) (th : ℂ), NumF S M g f V → C.KJ vu vv (αp * (ep * rho (lamp x.t) (vv ^ 2 - vu ^ 2))) (αq * (eq * rho (lamq x.t) (1 - vv ^ 2))) f V th → (T2v.kP (inpj x) = true → eq ≠ ep) ∧ (T2v.kM (inpj x) = true → eq = ep) := by
    intro f V th hN hK
    obtain ⟨⟨pP, pD, pa, pl⟩, pn, ptp, ptq, ptj⟩ := HB.pos
    obtain ⟨n0, n1, n2, n3⟩ := HB.nz
    have qP : (κ.P : ℂ) ≠ 0 := by exact_mod_cast pP.ne'
    have qD : (κ.D : ℂ) ≠ 0 := by exact_mod_cast pD.ne'
    have qa : (κ.a : ℂ) ≠ 0 := by exact_mod_cast pa.ne'
    have hV : 0 < V * (κ.tj ^ 2 * κ.l ^ 2 * κ.n ^ 3) := mul_pos hN.pos (by positivity)
    have hH : HoelB S (1 + g ^ 3) M (g ^ 4 + g ^ 3) (|f * (κ.a * κ.l / (κ.P * κ.D))| * 2 ^ x.c.b1 / 2 ^ 40) (V * (κ.tj ^ 2 * κ.l ^ 2 * κ.n ^ 3) * 2 ^ x.c.b2j / 2 ^ 100) := by
      rw [InB2.hb1 pP pD pa pl HB.b1, InB2.hb2 HB.b2j]; exact hN.hoel
    have HF := front_j hc h HP HB.reg Hq Hp
    have F1 := hK.e1 _ (Or.inr (Or.inr rfl))
    have F2 := hK.e2
    have F3 := hK.en (1 / vu ^ 2) (1 / vv ^ 2) (mul_one_div_cancel (pow_ne_zero 2 hu)) (mul_one_div_cancel (pow_ne_zero 2 hv))
    refine T2v.var_use (m := f * (κ.a * κ.l / (κ.P * κ.D))) (V := V * (κ.tj ^ 2 * κ.l ^ 2 * κ.n ^ 3)) (E := Sj x) (b1 := x.c.b1) (b2 := x.c.b2j) (S := S) (K := 1 + g ^ 3) (M := M) (P := g ^ 4 + g ^ 3) hD h hpr
      HF ⟨HB.S0, HB.K0, HB.K1, HB.M0, HB.M1, HB.P0⟩ rfl rfl hV hH hq hp ?_ ?_
    · -- the fifth mass
      have G1 : (f : ℂ) * ((C.Aq * vu ^ 2 - C.Ap) * C.Dj vu vv) / (C.M * (C.Ap * C.Aq)) = C.L0 vu vv * (vv * (eq * (αq * rho (lamq x.t) (1 - vv ^ 2)) - ep * (αp * vu ^ 3 * rho (lamp x.t) (vv ^ 2 - vu ^ 2)))) := by
        rw [F1]; field_simp; try ring
      have G2 : κ.a * (C.Aq - C.Aj) * (vu ^ 2 * vv ^ 2) + κ.a * (C.Aj - C.Ap) * vv ^ 2 + κ.a * (C.Ap - C.Aq) * vu ^ 2 = -(κ.a * C.L0 vu vv) := by unfold CC.L0; ring
      rw [G2]
      have G3 : (((f * (κ.a * κ.l / (κ.P * κ.D)) : ℝ)) : ℂ) * ((κ.P * (C.Aq * C.Aj) * vu ^ 2 - κ.P * (C.Ap * C.Aj)) * (-(κ.D * (C.mq * C.Aq * C.wp / (C.M * (C.Ap * C.Aq * C.Aj)))) - -(κ.D * (C.mp * C.Ap * C.wq / (C.M * (C.Ap * C.Aq * C.Aj)))) * vu ^ 3)) =
          -(κ.a * κ.l) * ((f : ℂ) * ((C.Aq * vu ^ 2 - C.Ap) * C.Dj vu vv) / (C.M * (C.Ap * C.Aq))) := by
        unfold CC.Dj; push_cast; field_simp; try ring
      rw [G3, G1]; ring
    · -- the energy
      have Q0 : κ.n * (C.mp * C.Ap) * (vu ^ 2 * vv ^ 2) + κ.n * (C.mq * C.Aq) * vv ^ 2 + κ.n * (C.mj * C.Aj) * vu ^ 2 = κ.n * (vu ^ 2 * vv ^ 2) * C.Q (1 / vu ^ 2) (1 / vv ^ 2) := by unfold CC.Q; field_simp
      have T0 : vv ^ 3 * (κ.tj * (C.mp * (C.Aj - C.Ap) / C.Aj) * (eq * (κ.l * αq * rho (lamq x.t) (1 - vv ^ 2))) - κ.tj * (C.mq * (C.Aq - C.Aj) / C.Aj) * (ep * (κ.l * αp * vu ^ 3 * rho (lamp x.t) (vv ^ 2 - vu ^ 2))) + (((f * (κ.a * κ.l / (κ.P * κ.D)) : ℝ)) : ℂ) * (κ.tj * (κ.P * κ.D / κ.a) * (C.zj / C.Aj))) = κ.tj * κ.l * th := by
        have : th = (th * C.Aj) / C.Aj := by field_simp
        rw [this, F2]; push_cast; field_simp; try ring
      rw [Q0]; push_cast; rw [F3]
      have T1 := congrArg (fun z => z ^ 2) T0
      beta_reduce at T1
      have hv6 : vv ^ 6 ≠ 0 := pow_ne_zero 6 hv
      refine mul_left_cancel₀ hv6 ?_
      push_cast at T1 ⊢
      linear_combination (-(κ.n * (vu ^ 2 * vv ^ 2) * C.Q (1 / vu ^ 2) (1 / vv ^ 2)) ^ 3) * T1
  constructor
  · intro hk he f V th hN hK; exact (key f V th hN hK).1 hk he
  · intro hk he f V th hN hK; exact he ((key f V th hN hK).2 hk)

end Use

end PT.T2c
#print axioms PT.T2c.NoP_ok
#print axioms PT.T2c.NoQ_ok
#print axioms PT.T2c.NoJ_ok

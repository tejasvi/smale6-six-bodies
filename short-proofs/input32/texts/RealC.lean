import RealB

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # RealC (INPUT 32): from `CoreLinkF` to `RealOrd`

`rc_of_link`: in a real class `mu = 1`, `n5 = n0`, `P05` is real, and the facts `RC` hold.  `real_of_link`: `RealOrd` over `ℝ`.
`orders_of_main`: all 16 classes in one theorem. -/

namespace P32L
open Complex Smale6AllMasses.Class127Dziobek

/-! ## casts of the real letters -/
section
variable (p : Pt ℝ)
theorem toC_Mp : p.toC.Mp = (p.Mp : ℂ) := by unfold Pt.Mp; rw [toC_l2, toC_l3, toC_R]; push_cast; ring
theorem toC_nb (i : Fin 4) : p.toC.nb i = (p.nb i : ℂ) := by
  fin_cases i
  · show -(1 + p.toC.l2*(1+p.toC.b2) + p.toC.l3*(1+p.toC.b3)) = ((-(1 + p.l2*(1+p.b2) + p.l3*(1+p.b3)) : ℝ) : ℂ)
    rw [toC_l2, toC_l3, toC_b2, toC_b3]; push_cast; ring
  · show p.toC.R - p.toC.l2*p.toC.b2 - p.toC.l3*p.toC.b3 = ((p.R - p.l2*p.b2 - p.l3*p.b3 : ℝ) : ℂ)
    rw [toC_l2, toC_l3, toC_b2, toC_b3, toC_R]; push_cast; ring
  · show (p.toC.R - p.toC.l2*p.toC.b2 - p.toC.l3*p.toC.b3) + p.toC.Mp*p.toC.b2 = (((p.R - p.l2*p.b2 - p.l3*p.b3) + p.Mp*p.b2 : ℝ) : ℂ)
    rw [toC_l2, toC_l3, toC_b2, toC_b3, toC_R, toC_Mp]; push_cast; ring
  · show (p.toC.R - p.toC.l2*p.toC.b2 - p.toC.l3*p.toC.b3) + p.toC.Mp*p.toC.b3 = (((p.R - p.l2*p.b2 - p.l3*p.b3) + p.Mp*p.b3 : ℝ) : ℂ)
    rw [toC_l2, toC_l3, toC_b2, toC_b3, toC_R, toC_Mp]; push_cast; ring

theorem sm_cast {F : Fin 4 → ℂ} {f : Fin 4 → ℝ} (h : ∀ i, F i = (f i : ℂ)) : sm p.toC F = ((sm p f : ℝ) : ℂ) := by
  unfold sm; rw [toC_l2, toC_l3, toC_R, h 0, h 1, h 2, h 3]; push_cast; ring
theorem smp_cast {F : Fin 4 → Fin 4 → ℂ} {f : Fin 4 → Fin 4 → ℝ} (h : ∀ i j, F i j = (f i j : ℂ)) : smp p.toC F = ((smp p f : ℝ) : ℂ) := by
  unfold smp; rw [toC_l2, toC_l3, toC_R, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]; push_cast; ring
theorem sumj_cast {F : Fin 4 → ℂ} {f : Fin 4 → ℝ} (h : ∀ i, F i = (f i : ℂ)) : ∑ j, p.toC.mm j * F j = ((∑ j, p.mm j * f j : ℝ) : ℂ) := by
  rw [ofReal_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [toC_mm, h j, ofReal_mul]

variable (y0 y1 y2 y3 s2 s3 : ℝ)
theorem w1_cast (i : Fin 4) : w1 (y0 : ℂ) y1 y2 y3 s2 s3 i = ((w1 y0 y1 y2 y3 s2 s3 i : ℝ) : ℂ) := by fin_cases i <;> simp [w1]
theorem w3_cast (i : Fin 4) : w3 (y0 : ℂ) y1 y2 y3 s2 s3 i = ((w3 y0 y1 y2 y3 s2 s3 i : ℝ) : ℂ) := by fin_cases i <;> simp [w3]
theorem e3_cast (i : Fin 4) : e3 (y0 : ℂ) y1 y2 y3 s2 s3 i = ((e3 y0 y1 y2 y3 s2 s3 i : ℝ) : ℂ) := by fin_cases i <;> simp [e3]
theorem w5_cast (i : Fin 4) : w5 (y0 : ℂ) y1 y2 y3 s2 s3 i = ((w5 y0 y1 y2 y3 s2 s3 i : ℝ) : ℂ) := by fin_cases i <;> simp [w5]
theorem e5_cast (i : Fin 4) : e5 (y0 : ℂ) y1 y2 y3 s2 s3 i = ((e5 y0 y1 y2 y3 s2 s3 i : ℝ) : ℂ) := by fin_cases i <;> simp [e5]
theorem w7_cast (i : Fin 4) : w7 (y0 : ℂ) y1 y2 y3 s2 s3 i = ((w7 y0 y1 y2 y3 s2 s3 i : ℝ) : ℂ) := by fin_cases i <;> simp [w7]

variable (al be al2 be2 : Fin 4 → ℝ)
theorem uu_cast (i j : Fin 4) : uu p.toC i j (fun k => (al k : ℂ)) = ((uu p i j al : ℝ) : ℂ) := by unfold uu; rw [toC_bb, toC_bb, toC_xx]; push_cast; ring
theorem ww_cast (i j : Fin 4) : ww p.toC i j (fun k => (be k : ℂ)) = ((ww p i j be : ℝ) : ℂ) := by unfold ww; rw [toC_aa, toC_aa, toC_xx]; push_cast; ring
theorem k4_cast (i j : Fin 4) : k4 p.toC (fun k => (al k : ℂ)) (fun k => (be k : ℂ)) (fun k => (al2 k : ℂ)) (fun k => (be2 k : ℂ)) i j = ((k4 p al be al2 be2 i j : ℝ) : ℂ) := by
  unfold k4; rw [uu_cast, uu_cast, ww_cast, ww_cast, toC_xx]; push_cast; ring
theorem qz_cast (i j : Fin 4) : qz p.toC (fun k => (al k : ℂ)) (fun k => (be k : ℂ)) i j = ((qz p al be i j : ℝ) : ℂ) := by
  unfold qz; rw [uu_cast, ww_cast, toC_xx, toC_aa, toC_aa]; push_cast; ring
theorem qw_cast (i j : Fin 4) : qw p.toC (fun k => (al k : ℂ)) (fun k => (be k : ℂ)) i j = ((qw p al be i j : ℝ) : ℂ) := by
  unfold qw; rw [uu_cast, ww_cast, toC_xx, toC_bb, toC_bb]; push_cast; ring

theorem T4L_cast (k : ℝ) : T4L p.toC (y0 : ℂ) y1 y2 y3 s2 s3 k (fun k => (al k : ℂ)) (fun k => (be k : ℂ)) (fun k => (al2 k : ℂ)) (fun k => (be2 k : ℂ))
    = ((T4L p y0 y1 y2 y3 s2 s3 k al be al2 be2 : ℝ) : ℂ) := by
  unfold T4L
  rw [sm_cast p (w3_cast y0 y1 y2 y3 s2 s3),
    sm_cast p (f := fun i => w1 y0 y1 y2 y3 s2 s3 i * be i) (fun i => by rw [w1_cast, ofReal_mul]),
    sm_cast p (f := fun i => e3 y0 y1 y2 y3 s2 s3 i * al i * p.nb i) (fun i => by rw [e3_cast, toC_nb, ofReal_mul, ofReal_mul]),
    sm_cast p (f := fun i => w5 y0 y1 y2 y3 s2 s3 i * al i) (fun i => by rw [w5_cast, ofReal_mul]),
    sm_cast p (f := fun i => e5 y0 y1 y2 y3 s2 s3 i * al i * al2 i) (fun i => by rw [e5_cast, ofReal_mul, ofReal_mul]),
    sm_cast p (f := fun i => w7 y0 y1 y2 y3 s2 s3 i * al i ^ 3) (fun i => by rw [w7_cast, ofReal_mul, ofReal_pow]),
    smp_cast p (k4_cast p al be al2 be2), toC_Mp, toC_R, toC_L]
  push_cast; ring

theorem r2A_cast (i : Fin 4) : r2A p.toC (fun k => (al k : ℂ)) (fun k => (be k : ℂ)) i = ((r2A p al be i : ℝ) : ℂ) := by
  unfold r2A; rw [sumj_cast p (qz_cast p al be i), ofReal_neg]
theorem r2B_cast (i : Fin 4) : r2B p.toC (y0 : ℂ) y1 y2 y3 s2 s3 (fun k => (al k : ℂ)) (fun k => (be k : ℂ)) i = ((r2B p y0 y1 y2 y3 s2 s3 al be i : ℝ) : ℂ) := by
  unfold r2B
  rw [sumj_cast p (qw_cast p al be i), sm_cast p (f := fun i => e5 y0 y1 y2 y3 s2 s3 i * al i) (fun i => by rw [e5_cast, ofReal_mul]), toC_Mp, e5_cast]
  push_cast; ring
end

/-! ## the facts of a real class -/

theorem rc_of_link {p : Pt ℝ} {m : Fin 4 → ℝ} {P0 mu y0 y1 y2 y3 s2 s3 n0 n5 nu e La en : ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ}
    {W0 W5 a g h c kap Z0 Z5 P05 : ℂ} {D0 D5 : Fin 4 → ℂ} {ph : ℂ →+* ℂ}
    (K : LinkD p m P0 mu y0 y1 y2 y3 s2 s3 s2 s3 n0 n5 nu e La en Z W Pc W0 W5 a g h c kap Z0 Z5 P05 D0 D5 ph) (hR : 0 < p.R) (hM : 0 < p.Mp) :
    mu = 1 ∧ n5 = n0 ∧ W5 = -W0 ∧ Z5 = -Z0 ∧ ∃ k : ℝ, 0 < k ∧ RC p.toC (y0 : ℂ) y1 y2 y3 s2 s3 k n0 m Z W Pc W0 Z0 D0 D5 P0 g h c (a / La) e := by
  have hmu := mu_one K.cls hR
  have hnu : nu = 1 := by
    have h1 := K.hmu; rw [hmu] at h1
    exact (pow_eq_one_iff_of_nonneg K.nu0.le (by norm_num)).mp h1.symm
  obtain ⟨hG, hp05, hd05, hcm05, -, -, hen, -, -⟩ := K.germ
  obtain ⟨hn0, hn5, hcore, -, hcmW, hsq0, -, -, -⟩ := hG
  obtain ⟨hmp, -, hdist, -, -⟩ := hcore
  have h5 : n5 = n0 := by
    have h1 := K.hnu; rw [hnu, one_pow] at h1
    have h2 := (div_eq_one_iff_eq hn0.ne').mp h1.symm
    exact h2
  have n0C : (n0 : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hW5 : W5 = -W0 := by
    rw [h5] at hcmW; apply mul_left_cancel₀ n0C; linear_combination hcmW
  have hZ5 : Z5 = -Z0 := by
    rw [h5] at hcm05; apply mul_left_cancel₀ n0C; linear_combination hcm05
  have W0ne : W0 ≠ 0 := by
    intro h; have := hsq0 1; rw [h, mul_zero, mul_zero] at this; exact zero_ne_one this
  have LaC : (La : ℂ) ≠ 0 := by exact_mod_cast K.La0.ne'
  -- `P05` is real
  have hPr : ∀ i j, i ≠ j → Pc i j = ((P0 * p.xx i j : ℝ) : ℂ) := fun i j hij => by rw [K.units.hP i j hij, toC_xx, ofReal_mul]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, k4CoreEnergy m Pc = (E : ℂ) := by
    refine ⟨m 0 * m 1 * (P0 * p.xx 0 1) + m 0 * m 2 * (P0 * p.xx 0 2) + m 0 * m 3 * (P0 * p.xx 0 3) + m 1 * m 2 * (P0 * p.xx 1 2) + m 1 * m 3 * (P0 * p.xx 1 3)
      + m 2 * m 3 * (P0 * p.xx 2 3), ?_⟩
    unfold k4CoreEnergy
    rw [hPr 0 1 (by decide), hPr 0 2 (by decide), hPr 0 3 (by decide), hPr 1 2 (by decide), hPr 1 3 (by decide), hPr 2 3 (by decide)]
    simp only [ofReal_add, ofReal_mul]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, P05 = (q : ℂ) := by
    refine ⟨(en - E) / (n0 * n5), ?_⟩
    have h1 : ((n0 * n5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hn0 hn5).ne'
    rw [hE] at hen
    rw [ofReal_div, eq_div_iff h1, ofReal_sub]; linear_combination hen
  rw [hq, h5] at hp05
  rw [hq, hW5, hZ5] at hd05
  have q3 : (n0 + n0) * q ^ 3 = 1 := by exact_mod_cast hp05
  have q0 : 0 < q := by
    by_contra hcon
    push Not at hcon
    have h1 : q ^ 3 ≤ 0 := by
      have h2 : q ^ 3 = q * q ^ 2 := by ring
      rw [h2]; exact mul_nonpos_of_nonpos_of_nonneg hcon (sq_nonneg q)
    have h3 : (n0 + n0) * q ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
    linarith
  have qC : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  have hk3 : (P0 / q) ^ 3 = 2 * n0 * P0 ^ 3 := by rw [div_pow, div_eq_iff (pow_pos q0 3).ne']; linear_combination (-(P0 ^ 3)) * q3
  -- inverse of `Z k`
  have inv : ∀ (k : Fin 4) (t : ℝ), t * NN p.R p.l2 p.l3 p.a2 p.a3 k = 1 → (Z k)⁻¹ = (t : ℂ) * (a / La) := by
    intro k t ht
    apply inv_eq_of_mul_eq_one_right
    have h1 := K.hZ k
    have h2 : (t : ℂ) * ((NN p.R p.l2 p.l3 p.a2 p.a3 k : ℝ) : ℂ) = 1 := by exact_mod_cast ht
    have h3 : Z k * ((t : ℂ) * (a / La)) = (a * Z k) * t / La := by ring
    rw [h3, h1, ofReal_mul, div_eq_iff LaC]; linear_combination (La : ℂ) * h2
  have c := K.cls
  have sq1 : ∀ {s : ℝ}, s = 1 ∨ s = -1 → (s : ℂ) ^ 2 = 1 := by
    intro s hs; rcases hs with h | h <;> rw [h] <;> push_cast <;> ring
  refine ⟨hmu, h5, hW5, hZ5, P0 / q, div_pos K.P0p q0, ?_⟩
  exact
    { U := K.units
      dist := fun i j hij => hdist i j hij
      e2 := sq1 K.he
      W0ne := W0ne
      n0ne := n0C
      c0 := K.c0
      M0 := by rw [toC_Mp]; exact_mod_cast hM.ne'
      gr := by
        have h1 := K.gE
        rw [toC_Mp, ← mul_div_assoc, h1, mul_div_cancel_left₀ _ LaC]; rfl
      csq := by
        have h1 := K.csq
        rw [← neg_div, ← h1]; field_simp
      hk3 := by exact_mod_cast hk3
      hk2 := by
        rw [ofReal_div, div_pow, div_eq_iff (pow_ne_zero 2 qC)]; linear_combination (-(P0 ^ 2 : ℂ)) * hd05
      iZ0 := by
        rw [inv 0 (-y0 ^ 2) (by show -y0 ^ 2 * -(1 + p.l2*(1+p.a2) + p.l3*(1+p.a3)) = 1; linear_combination c.e0)]; push_cast; ring
      iZ1 := by rw [inv 1 (y1 ^ 2) c.e1]; push_cast; ring
      iZ2 := by rw [inv 2 (y2 ^ 2) c.e2]; push_cast; ring
      iZ3 := by rw [inv 3 (y3 ^ 2) c.e3]; push_cast; ring
      hs2 := sq1 c.hs2
      hs3 := sq1 c.hs3
      hW := fun i => by rw [toC_Mp, toC_nb]; exact K.hWk i
      D00 := K.root.D00
      D50 := by rw [K.root.D50, hnu]; push_cast; ring
      D01 := K.root.D01
      D51 := by rw [K.root.D51, hnu]; push_cast; ring
      D02 := K.root.D02
      D52 := by rw [K.root.D52, hnu]; push_cast; ring
      D03 := K.root.D03
      D53 := by rw [K.root.D53, hnu]; push_cast; ring
      T1 := by
        have h1 := c.E1; rw [hmu, one_mul] at h1
        rw [toC_R, toC_l2, toC_l3]; exact_mod_cast h1 }

/-! ## the theorem for the real classes -/

theorem real_of_link {p : Pt ℝ} {m : Fin 4 → ℝ} {P0 mu y0 y1 y2 y3 s2 s3 n0 n5 nu e La en : ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ}
    {W0 W5 a g h c kap Z0 Z5 P05 : ℂ} {D0 D5 : Fin 4 → ℂ} {ph : ℂ →+* ℂ}
    (K : LinkD p m P0 mu y0 y1 y2 y3 s2 s3 s2 s3 n0 n5 nu e La en Z W Pc W0 W5 a g h c kap Z0 Z5 P05 D0 D5 ph) (hR : 0 < p.R) (hM : 0 < p.Mp)
    (hu : ∀ z : Un ℂ, Lin p.toC ⟨0, 0, 0, 0, 0⟩ z → z = ⟨0, 0, 0, 0, 0⟩) :
    mu = 1 ∧ ∃ (k : ℝ) (al be al2 be2 : Fin 4 → ℝ), 0 < k ∧ RealOrd p y0 y1 y2 y3 s2 s3 k al be al2 be2 := by
  obtain ⟨hmu, h5, hW5, hZ5, k, hk, H⟩ := rc_of_link K hR hM
  refine ⟨hmu, k, ?_⟩
  subst h5 hW5 hZ5
  obtain ⟨hN, hM'⟩ := cls_ne K.cls hM
  have U := K.units
  have L0 := U.L0
  have g0 := U.g0
  have h0 := U.h0
  have m1 := U.m1
  have haug := aug_of_unique U hN hM' hu (C127Asm.bBr n5 n5 m Z D0 D5)
  have hcore : Complex4BodyCore m Z W Pc := by obtain ⟨⟨-, -, h, -⟩, -⟩ := K.germ; exact h
  obtain ⟨-, -, -, -, -, -, -, -, hT4⟩ := K.germ
  obtain ⟨dz, dw, dz2, dw2, ⟨hd0, hrZ, hrW, hH, -⟩, hd2, hord, hT⟩ := hT4 haug 0
  -- the scale
  obtain ⟨ch, hc⟩ : ∃ ch : ℂ, ch = p.toC.L * n5 * c * (a / La) * (1 + e * I) / h := ⟨_, rfl⟩
  have hch : ch * h = p.toC.L * n5 * c * (a / La) * (1 + e * I) := by rw [hc, div_mul_cancel₀ _ h0]
  have ch0 := H.ch0 hch
  obtain ⟨al, hal⟩ : ∃ al : Fin 4 → ℂ, ∀ i, al i = dz i / (ch * g) := ⟨_, fun _ => rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be : Fin 4 → ℂ, ∀ i, be i = dw i / (ch * h) := ⟨_, fun _ => rfl⟩
  obtain ⟨al2, hal2⟩ : ∃ al2 : Fin 4 → ℂ, ∀ i, al2 i = dz2 i / (ch ^ 2 * g) := ⟨_, fun _ => rfl⟩
  obtain ⟨be2, hbe2⟩ : ∃ be2 : Fin 4 → ℂ, ∀ i, be2 i = dw2 i / (ch ^ 2 * h) := ⟨_, fun _ => rfl⟩
  have cg : ch * g ≠ 0 := mul_ne_zero ch0 g0
  have ch' : ch * h ≠ 0 := mul_ne_zero ch0 h0
  have cg2 : ch ^ 2 * g ≠ 0 := mul_ne_zero (pow_ne_zero 2 ch0) g0
  have ch2 : ch ^ 2 * h ≠ 0 := mul_ne_zero (pow_ne_zero 2 ch0) h0
  have hz : ∀ i, dz i = ch * g * al i := fun i => by rw [hal, mul_div_cancel₀ _ cg]
  have hw : ∀ i, dw i = ch * h * be i := fun i => by rw [hbe, mul_div_cancel₀ _ ch']
  have hz2 : ∀ i, dz2 i = ch ^ 2 * g * al2 i := fun i => by rw [hal2, mul_div_cancel₀ _ cg2]
  have hw2 : ∀ i, dw2 i = ch ^ 2 * h * be2 i := fun i => by rw [hbe2, mul_div_cancel₀ _ ch2]
  -- first order
  have kwE : ch * h * (m 1 : ℂ) = p.toC.L * ((m 1 : ℂ) * n5 * c * (a / La) * (1 + e * I)) := by linear_combination (m 1 : ℂ) * hch
  have kw0 : (m 1 : ℂ) * n5 * c * (a / La) * (1 + e * I) ≠ 0 := by
    intro h1; rw [h1, mul_zero] at kwE; exact mul_ne_zero ch' m1 kwE
  obtain ⟨A, B, sa, sb⟩ := U.rows (dz := dz) (dw := dw) (al := al) (be := be) (F := fun _ => 0) (F' := w3 (y0 : ℂ) y1 y2 y3 s2 s3) (ga := ch)
    (kz := ch * g * m 1 / p.toC.L) (kw := (m 1 : ℂ) * n5 * c * (a / La) * (1 + e * I)) (div_ne_zero (mul_ne_zero cg m1) L0) kw0 hz hw (by field_simp) kwE
    (fun i => by rw [hrZ i, mul_zero]) (fun i => by rw [hrW i, H.bB i])
  simp only [sub_zero, mul_zero, Finset.sum_const_zero, neg_zero, add_zero] at A sa
  have sa' := (mul_eq_zero.mp sa).resolve_left L0
  have B' : ∀ i, rowB p.toC al be i = ((-∑ j, p.mm j * (w3 y0 y1 y2 y3 s2 s3 i - w3 y0 y1 y2 y3 s2 s3 j) : ℝ) : ℂ) := by
    intro i; rw [B i, ofReal_neg, sumj_cast p (f := fun j => w3 y0 y1 y2 y3 s2 s3 i - w3 y0 y1 y2 y3 s2 s3 j) (fun j => by rw [w3_cast, w3_cast, ofReal_sub])]
  have LR : (p.L : ℂ) ≠ 0 := L0
  have LR' : p.L ≠ 0 := by exact_mod_cast LR
  have sbS : p.toC.L * sm p.toC be = ((sm p (w3 y0 y1 y2 y3 s2 s3) : ℝ) : ℂ) := by
    rw [← sm_cast p (w3_cast y0 y1 y2 y3 s2 s3)]; exact sb
  have h00 : al 0 = 0 := by rw [hal, hd0, zero_div]
  obtain ⟨ar, br, har, hbr⟩ := real_of_unique U.good hN hM' hu (ra := fun _ => 0) (ca := 0) (cb := sm p (w3 y0 y1 y2 y3 s2 s3) / p.L)
    (fun i => by rw [A i, ofReal_zero]) B' h00 (by rw [sa', ofReal_zero]) (by
      rw [ofReal_div, eq_div_iff LR]; have h1 := sbS; unfold sm at h1; rw [toC_L] at h1; unfold sm; linear_combination h1)
  -- second order
  obtain ⟨A2, B2, a2, b2⟩ := H.second_rows hz hw hz2 hw2 hch hcore hord
  have eal : al = fun i => (ar i : ℂ) := funext har
  have ebe : be = fun i => (br i : ℂ) := funext hbr
  have h02 : al2 0 = 0 := by rw [hal2, hd2, zero_div]
  have hT' : T4L p.toC (y0 : ℂ) y1 y2 y3 s2 s3 k al be al2 be2 = 0 := by
    have h1 := H.T4_units hz hw hz2 hw2 hch
    rw [hT, mul_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ch0 H.omb0) K.c0) m1) h0) (inv_ne_zero H.W0ne))
  have hH' : sm p.toC (fun i => w3 (y0 : ℂ) y1 y2 y3 s2 s3 i * al i) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero kw0 cg)
    rw [H.bB 0, H.bB 1, H.bB 2, H.bB 3, hz 0, hz 1, hz 2, hz 3] at hH
    unfold sm; simp only [Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3] at hH
    linear_combination hH
  have R1 : sm p ar = 0 := by have h1 : sm p.toC al = 0 := sa'; rw [sm_cast p har] at h1; exact_mod_cast h1
  have R2 : p.L * sm p br = sm p (w3 y0 y1 y2 y3 s2 s3) := by have h1 := sbS; rw [sm_cast p hbr, toC_L] at h1; exact_mod_cast h1
  have RH : sm p (fun i => w3 y0 y1 y2 y3 s2 s3 i * ar i) = 0 := by
    rw [sm_cast p (F := fun i => w3 (y0 : ℂ) y1 y2 y3 s2 s3 i * al i) (f := fun i => w3 y0 y1 y2 y3 s2 s3 i * ar i) (fun i => by rw [w3_cast, har i, ofReal_mul])] at hH'
    exact_mod_cast hH'
  have b2' : p.toC.L * sm p.toC be2 = ((-(3/2) * p.Mp * sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * ar i) : ℝ) : ℂ) := by
    rw [b2, toC_Mp, sm_cast p (F := fun i => e5 (y0 : ℂ) y1 y2 y3 s2 s3 i * al i) (f := fun i => e5 y0 y1 y2 y3 s2 s3 i * ar i)
      (fun i => by rw [e5_cast, har i, ofReal_mul])]
    push_cast; ring
  obtain ⟨ar2, br2, har2, hbr2⟩ := real_of_unique U.good hN hM' hu (ra := r2A p ar br) (rb := r2B p y0 y1 y2 y3 s2 s3 ar br) (ca := 0)
    (cb := -(3/2) * p.Mp * sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * ar i) / p.L)
    (fun i => by rw [A2 i, eal, ebe, r2A_cast]) (fun i => by rw [B2 i, eal, ebe, r2B_cast]) h02 (by unfold sm at a2; rw [a2, ofReal_zero]) (by
      rw [ofReal_div, eq_div_iff LR, mul_comm]; exact b2')
  have eal2 : al2 = fun i => (ar2 i : ℂ) := funext har2
  have ebe2 : be2 = fun i => (br2 i : ℂ) := funext hbr2
  have R3 : sm p ar2 = 0 := by have h1 := a2; rw [sm_cast p har2] at h1; exact_mod_cast h1
  have R4 : p.L * sm p br2 = -(3/2) * p.Mp * sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * ar i) := by
    have h1 := b2'; rw [sm_cast p hbr2, toC_L, ← ofReal_mul] at h1; exact ofReal_injective h1
  rw [eal, ebe, eal2, ebe2, T4L_cast] at hT'
  refine ⟨ar, br, ar2, br2, hk, ?_⟩
  exact
    { g1 := by have h1 := har 0; rw [h00] at h1; exact_mod_cast h1.symm
      a1 := R1
      b1 := R2
      A1 := fun i => by have h1 := A i; rw [eal, ebe, rowA_cast] at h1; exact_mod_cast h1
      B1 := fun i => by have h1 := B' i; rw [eal, ebe, rowB_cast] at h1; exact ofReal_injective h1
      H1 := RH
      g2 := by have h1 := har2 0; rw [h02] at h1; exact_mod_cast h1.symm
      a2 := R3
      b2 := R4
      A2 := fun i => by have h1 := A2 i; rw [eal2, ebe2, eal, ebe, rowA_cast, r2A_cast] at h1; exact ofReal_injective h1
      B2 := fun i => by have h1 := B2 i; rw [eal2, ebe2, eal, ebe, rowB_cast, r2B_cast] at h1; exact ofReal_injective h1
      T4 := by exact_mod_cast hT' }

section
variable {T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ}

/-- **N1**: the full proof's data in the letters, all 16 classes: the first order, and in a real class first and second order with T4 -/
theorem orders_of_main {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 : ℝ}
    (hs : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) (hr : P32S.Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03)
    (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hD : C127Asm.MinkChainData C127Asm.epsMT_pmmppp A B m P lam c0) (hC : MinkK2.Vx.CoreLinkF A B m P c0)
    (hA1 : C127Asm.mBarA m A < A 1) :
    ∃ mu y0 y1 y2 y3 s2 s3 t2 t3 : ℝ, Cls R l2 l3 (t - u*(1+S)) (t + v*(1+S)) mu y0 y1 y2 y3 s2 s3 t2 t3 ∧
      ((∀ z : Un ℂ, Lin (ptR S c v L R t u x12 x13 x02 x03 J).toC ⟨0, 0, 0, 0, 0⟩ z → z = ⟨0, 0, 0, 0, 0⟩) →
        (∃ z : Un ℂ,
          Lin (ptR S c v L R t u x12 x13 x02 x03 J).toC (rhs1 (ptR S c v L R t u x12 x13 x02 x03 J).toC.om (Q0 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3))
            (Q2 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) (Q3 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3))) z ∧
          HH (ptR S c v L R t u x12 x13 x02 x03 J).toC z (Q0 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) (Q2 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3))
            (Q3 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) = 0) ∧
        (s2 = t2 → s3 = t3 → mu = 1 ∧ ∃ (k : ℝ) (al be al2 be2 : Fin 4 → ℝ), 0 < k ∧
          RealOrd (ptR S c v L R t u x12 x13 x02 x03 J) y0 y1 y2 y3 s2 s3 k al be al2 be2)) := by
  obtain ⟨mu, y0, y1, y2, y3, s2, s3, t2, t3, hCls, n0, n5, nu, e, La, en, Z, W, Pc, W0, W5, a, g, h, cc, kap, Z0, Z5, P05, D0, D5, ph, K⟩ :=
    link_of_main hs hr hlam hD hC hA1
  have e2 := strip_l2 hs
  have e3 := strip_l3 hs
  have M0 : 0 < (ptR S c v L R t u x12 x13 x02 x03 J).Mp := by
    unfold Pt.Mp; rw [e2, e3]; show 0 < R + 1 + l2 + l3; have := hs.R0; have := hs.l2p; have := hs.l3p; linarith
  refine ⟨mu, y0, y1, y2, y3, s2, s3, t2, t3, hCls, fun hu => ⟨?_, fun h2 h3 => ?_⟩⟩
  · obtain ⟨hN, hM⟩ := cls_ne K.cls M0
    obtain ⟨⟨-, -, -, -, -, -, -, -, hHc⟩, -⟩ := K.germ
    obtain ⟨dz, dw, -, hrZ, hrW, hH⟩ := hHc (aug_of_unique K.units hN hM hu _)
    obtain ⟨z, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlin, hhh⟩ := first_of_rows K.units K.cj K.kap0 K.bB (T1_link K.cls) hrZ hrW hH
    rw [toC_l2, toC_l3, e2, e3] at hlin hhh
    exact ⟨z, hlin, hhh⟩
  · subst h2 h3
    exact real_of_link K (show 0 < R by linarith [hs.R0]) M0 hu
end

end P32L

#print axioms P32L.rc_of_link
#print axioms P32L.real_of_link
#print axioms P32L.orders_of_main

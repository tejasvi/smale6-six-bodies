import SCLeaf1.K40Q.TMV1
import SCLeaf1.K40Q.NearProdV1

set_option autoImplicit false

/-!
# `SCLeaf1.K40Q.BoxV1` (scLeaf1, 2026-12-23): cell 40 (inputs 30 / 31), the check of one box of masses

Page, sections 1 to 3. Exact python mirror: k40q_tm_v2.py

A box `B : BoxD`: pattern `(b2, b3)`, masses `x = (X0 + HX t1) / 2 ^ QX`, `y = (Y0 + HY t2) / 2 ^ QY`, parameter `s = (S0 + HS t3) / 2 ^ QS`
(`t ∈ [-1, 1] ^ 3`), four polynomials `a_j(t) = lv A_j / 2 ^ QA` (term lists), lower bounds `s_ij / 2 ^ QA` of their separations and radii
`e_j / 2 ^ QE`. `B.check` computes with the Taylor models of `SCLeaf1.K40Q.TMV1` the coefficients `d_k` of `P - c ∏ (w - a_j)`
(`P` = the quartic of the two rows, `c = K2 ^ 2`), their bounds, and checks `8 del ≤ e_j * (three separations of j)`.

**`box_sound`**: if `B.check = true`, then for every `t ∈ [-1, 1] ^ 3` every root `w` of `quartE (x t1) (y t2) (s t3) b2 b3` lies
within `e_j / 2 ^ QE` of some `a_j(t)`. Per box only `B.check = true` by `decide +kernel`.
-/

namespace SCLeaf1.K40Q

/-! ## the quartic of the two rows (`RGC.K40B.Curve.quart_eval` with `kapP`, `Kc`) -/

noncomputable def kP (s : ℝ) : ℂ := 1 + Complex.I * (s : ℂ)
noncomputable def kM (s : ℝ) : ℂ := 1 - Complex.I * (s : ℂ)
noncomputable def KK (b : Bool) (s : ℝ) : ℂ := cond b (kP s ^ 2) (kM s ^ 2)

noncomputable def quartE (x y s : ℝ) (b2 b3 : Bool) (w : ℂ) : ℂ :=
  w ^ 2 * (kP s ^ 2 + w * KK b2 s) ^ 2 + (x : ℂ) ^ 3 * (kP s ^ 2 + w * KK b2 s) ^ 2 + (y : ℂ) ^ 3 * KK b3 s ^ 2 * w ^ 2

theorem norm_kP_sq (s : ℝ) : ‖kP s‖ ^ 2 = 1 + s ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, kP]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.add_im, Complex.one_im, Complex.mul_im]
  ring

theorem norm_kM_sq (s : ℝ) : ‖kM s‖ ^ 2 = 1 + s ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, kM]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

theorem norm_KK (b : Bool) (s : ℝ) : ‖KK b s‖ = 1 + s ^ 2 := by
  cases b
  · show ‖kM s ^ 2‖ = _; rw [norm_pow]; exact norm_kM_sq s
  · show ‖kP s ^ 2‖ = _; rw [norm_pow]; exact norm_kP_sq s

theorem norm_kP2 (s : ℝ) : ‖kP s ^ 2‖ = 1 + s ^ 2 := by rw [norm_pow]; exact norm_kP_sq s

theorem KK_ne (b : Bool) (s : ℝ) : KK b s ≠ 0 := by
  intro h
  have e := norm_KK b s
  rw [h, norm_zero] at e
  have := sq_nonneg s
  linarith

/-! ## boxes -/

structure BoxD where
  b2 : Bool
  b3 : Bool
  X0 : ℤ
  HX : ℤ
  QX : ℕ
  Y0 : ℤ
  HY : ℤ
  QY : ℕ
  S0 : ℤ
  HS : ℤ
  QS : ℕ
  DT : ℕ
  QA : ℕ
  A1 : List Term
  A2 : List Term
  A3 : List Term
  A4 : List Term
  s12 : ℕ
  s13 : ℕ
  s14 : ℕ
  s23 : ℕ
  s24 : ℕ
  s34 : ℕ
  QE : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ

namespace BoxD

variable (B : BoxD)

noncomputable def xv (t1 : ℝ) : ℝ := ((B.X0 : ℝ) + (B.HX : ℝ) * t1) / 2 ^ B.QX
noncomputable def yv (t2 : ℝ) : ℝ := ((B.Y0 : ℝ) + (B.HY : ℝ) * t2) / 2 ^ B.QY
noncomputable def sv (t3 : ℝ) : ℝ := ((B.S0 : ℝ) + (B.HS : ℝ) * t3) / 2 ^ B.QS
/-- the value of a polynomial of the box -/
noncomputable def av (L : List Term) (t1 t2 t3 : ℝ) : ℂ := lv t1 t2 t3 L / 2 ^ B.QA

def tX : TM := ⟨[((0, 0, 0), B.X0, 0), ((1, 0, 0), B.HX, 0)], 0, B.QX⟩
def tY : TM := ⟨[((0, 0, 0), B.Y0, 0), ((0, 1, 0), B.HY, 0)], 0, B.QY⟩
def tS : TM := ⟨[((0, 0, 0), B.S0, 0), ((0, 0, 1), B.HS, 0)], 0, B.QS⟩
def tiS : TM := tmul B.DT (tconst 0 1 0) B.tS
def tkp : TM := tadd (tconst 1 0 0) B.tiS
def tkm : TM := tsub (tconst 1 0 0) B.tiS
def tkp2 : TM := tmul B.DT B.tkp B.tkp
def tkm2 : TM := tmul B.DT B.tkm B.tkm
def tK2 : TM := cond B.b2 B.tkp2 B.tkm2
def tK3 : TM := cond B.b3 B.tkp2 B.tkm2
def tX3 : TM := tmul B.DT (tmul B.DT B.tX B.tX) B.tX
def tY3 : TM := tmul B.DT (tmul B.DT B.tY B.tY) B.tY
def tc : TM := tmul B.DT B.tK2 B.tK2
def tk0K2 : TM := tmul B.DT B.tkp2 B.tK2
def tk0k0 : TM := tmul B.DT B.tkp2 B.tkp2
def tp3 : TM := tmul B.DT (tconst 2 0 0) B.tk0K2
def tp2 : TM := tadd (tadd B.tk0k0 (tmul B.DT B.tX3 B.tc)) (tmul B.DT B.tY3 (tmul B.DT B.tK3 B.tK3))
def tp1 : TM := tmul B.DT (tconst 2 0 0) (tmul B.DT B.tX3 B.tk0K2)
def tp0 : TM := tmul B.DT B.tX3 B.tk0k0
def ta (L : List Term) : TM := ⟨L, 0, B.QA⟩
def tS12 : TM := tadd (B.ta B.A1) (B.ta B.A2)
def tS34 : TM := tadd (B.ta B.A3) (B.ta B.A4)
def tP12 : TM := tmul B.DT (B.ta B.A1) (B.ta B.A2)
def tP34 : TM := tmul B.DT (B.ta B.A3) (B.ta B.A4)
def te1 : TM := tadd B.tS12 B.tS34
def te2 : TM := tadd (tadd B.tP12 B.tP34) (tmul B.DT B.tS12 B.tS34)
def te3 : TM := tadd (tmul B.DT B.tP12 B.tS34) (tmul B.DT B.tS12 B.tP34)
def te4 : TM := tmul B.DT B.tP12 B.tP34
def td3 : TM := tadd B.tp3 (tmul B.DT B.tc B.te1)
def td2 : TM := tsub B.tp2 (tmul B.DT B.tc B.te2)
def td1 : TM := tadd B.tp1 (tmul B.DT B.tc B.te3)
def td0 : TM := tsub B.tp0 (tmul B.DT B.tc B.te4)

/-- numerator of the bound of a model -/
def Dn (T : TM) : ℕ := lnb T.L + T.r

def Qm : ℕ := max (max B.td0.q B.td1.q) (max B.td2.q B.td3.q)

/-- `del = D0 + 3 D1 + 9 D2 + 27 D3 = Delta / 2 ^ Qm` -/
def Delta : ℕ :=
  Dn B.td0 * 2 ^ (B.Qm - B.td0.q) + Dn B.td1 * 3 * 2 ^ (B.Qm - B.td1.q) + Dn B.td2 * 9 * 2 ^ (B.Qm - B.td2.q) +
    Dn B.td3 * 27 * 2 ^ (B.Qm - B.td3.q)

end BoxD

def sumre (L : List Term) : ℤ := (L.map (fun e => e.2.1)).sum
def sumim (L : List Term) : ℤ := (L.map (fun e => e.2.2)).sum

/-- separation check of two polynomials: the constant part of `Ai - Aj` is at least `s` plus the size of the rest -/
def sepOK (Ai Aj : List Term) (s : ℕ) : Bool :=
  match split 0 (clean (collect (Ai ++ Aj.map nterm))) with
  | (k, d) => decide ((((s + lnb d : ℕ) : ℤ)) ^ 2 ≤ sumre k ^ 2 + sumim k ^ 2)

def BoxD.rootOK (B : BoxD) (D Q : ℕ) (e sa sb sc : ℕ) : Bool :=
  decide (8 * D * 2 ^ (B.QE + 3 * B.QA) ≤ e * (sa * sb * sc) * 2 ^ Q)

def BoxD.check (B : BoxD) : Bool :=
  decide (0 < B.s12) && (decide (0 < B.s13) && (decide (0 < B.s14) && (decide (0 < B.s23) && (decide (0 < B.s24) && (decide (0 < B.s34) &&
  (sepOK B.A1 B.A2 B.s12 && (sepOK B.A1 B.A3 B.s13 && (sepOK B.A1 B.A4 B.s14 && (sepOK B.A2 B.A3 B.s23 && (sepOK B.A2 B.A4 B.s24 &&
  (sepOK B.A3 B.A4 B.s34 && (decide (B.X0.natAbs + B.HX.natAbs ≤ 2 ^ B.QX) && (decide (B.Y0.natAbs + B.HY.natAbs ≤ 2 ^ B.QY) &&
  (B.rootOK B.Delta B.Qm B.e1 B.s12 B.s13 B.s14 && (B.rootOK B.Delta B.Qm B.e2 B.s12 B.s23 B.s24 &&
  (B.rootOK B.Delta B.Qm B.e3 B.s13 B.s23 B.s34 && B.rootOK B.Delta B.Qm B.e4 B.s14 B.s24 B.s34))))))))))))))))

/-! ## soundness of the pieces -/

theorem Rep_congr {T : TM} {t1 t2 t3 : ℝ} {z z' : ℂ} (h : T.Rep t1 t2 t3 z) (e : z = z') : T.Rep t1 t2 t3 z' := e ▸ h

theorem split_fst_deg (DT : ℕ) : ∀ (L : List Term), ∀ e ∈ (split DT L).1, mdeg e.1 ≤ DT
  | [] => by simp [split]
  | f :: L => by
      intro e he
      have ih := split_fst_deg DT L
      rcases hs : split DT L with ⟨k, d⟩
      rw [hs] at ih
      simp only [split, hs] at he
      split_ifs at he with h
      · rcases List.mem_cons.mp he with rfl | h'
        · exact h
        · exact ih e h'
      · exact ih e he

theorem mval_zero_deg (t1 t2 t3 : ℝ) {m : Mon} (h : mdeg m ≤ 0) : mval t1 t2 t3 m = 1 := by
  unfold mdeg at h
  have a : m.1 = 0 := by omega
  have b : m.2.1 = 0 := by omega
  have c : m.2.2 = 0 := by omega
  simp [mval, a, b, c]

theorem lv_const (t1 t2 t3 : ℝ) : ∀ L : List Term, (∀ e ∈ L, mdeg e.1 ≤ 0) →
    lv t1 t2 t3 L = (sumre L : ℂ) + (sumim L : ℂ) * Complex.I
  | [] => by simp [lv, sumre, sumim]
  | e :: L => by
      intro h
      have ih := lv_const t1 t2 t3 L (fun f hf => h f (List.mem_cons.mpr (Or.inr hf)))
      rw [lv_cons, ih]
      have he : mval t1 t2 t3 e.1 = 1 := mval_zero_deg t1 t2 t3 (h e (List.mem_cons.mpr (Or.inl rfl)))
      simp only [tv, cv, he, mul_one, sumre, sumim, List.map_cons, List.sum_cons]
      push_cast
      ring

/-- **separations** -/
theorem sep_sound {Ai Aj : List Term} {s : ℕ} (hs : sepOK Ai Aj s = true) {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1)
    (h3 : |t3| ≤ 1) : (s : ℝ) ≤ ‖lv t1 t2 t3 Ai - lv t1 t2 t3 Aj‖ := by
  unfold sepOK at hs
  rcases hsp : split 0 (clean (collect (Ai ++ Aj.map nterm))) with ⟨k, d⟩
  rw [hsp] at hs
  simp only [decide_eq_true_eq] at hs
  have hl := lv_split t1 t2 t3 0 (clean (collect (Ai ++ Aj.map nterm)))
  rw [hsp, lv_clean, lv_collect, lv_append, lv_nterm] at hl
  simp only at hl
  have hk : lv t1 t2 t3 k = (sumre k : ℂ) + (sumim k : ℂ) * Complex.I := by
    apply lv_const
    intro e he
    have := split_fst_deg 0 (clean (collect (Ai ++ Aj.map nterm))) e
    rw [hsp] at this
    exact this he
  have nk2 : ‖lv t1 t2 t3 k‖ ^ 2 = (sumre k : ℝ) ^ 2 + (sumim k : ℝ) ^ 2 := by
    rw [hk, Complex.sq_norm, ← Complex.ofReal_intCast, ← Complex.ofReal_intCast, Complex.normSq_add_mul_I]
  have hsq : ((s : ℝ) + lnb d) ^ 2 ≤ ‖lv t1 t2 t3 k‖ ^ 2 := by
    rw [nk2]
    have : (((s + lnb d : ℕ) : ℤ) : ℝ) ^ 2 ≤ ((sumre k ^ 2 + sumim k ^ 2 : ℤ) : ℝ) := by exact_mod_cast hs
    push_cast at this
    linarith
  have hk' : (s : ℝ) + lnb d ≤ ‖lv t1 t2 t3 k‖ := by
    have p : (0 : ℝ) ≤ (s : ℝ) + lnb d := by positivity
    exact (sq_le_sq₀ p (norm_nonneg _)).mp hsq
  have nd := norm_lv_le h1 h2 h3 d
  have t := norm_sub_le (lv t1 t2 t3 k + lv t1 t2 t3 d) (lv t1 t2 t3 d)
  rw [add_sub_cancel_right, hl, ← sub_eq_add_neg] at t
  linarith

/-! ## the models represent the right numbers -/

section reps

variable (B : BoxD) {t1 t2 t3 : ℝ}

theorem Rep_tX : B.tX.Rep t1 t2 t3 ((B.xv t1 : ℝ) : ℂ) := by
  have e1 : lv t1 t2 t3 B.tX.L = (B.X0 : ℂ) + (B.HX : ℂ) * (t1 : ℂ) := by simp [BoxD.tX, lv, tv, cv, mval]
  have e2 : ((B.xv t1 : ℝ) : ℂ) * 2 ^ B.tX.q = (B.X0 : ℂ) + (B.HX : ℂ) * (t1 : ℂ) := by
    simp only [BoxD.tX, BoxD.xv]
    push_cast
    rw [div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
  unfold TM.Rep
  rw [e1, e2, sub_self, norm_zero]
  exact Nat.cast_nonneg _

theorem Rep_tY : B.tY.Rep t1 t2 t3 ((B.yv t2 : ℝ) : ℂ) := by
  have e1 : lv t1 t2 t3 B.tY.L = (B.Y0 : ℂ) + (B.HY : ℂ) * (t2 : ℂ) := by simp [BoxD.tY, lv, tv, cv, mval]
  have e2 : ((B.yv t2 : ℝ) : ℂ) * 2 ^ B.tY.q = (B.Y0 : ℂ) + (B.HY : ℂ) * (t2 : ℂ) := by
    simp only [BoxD.tY, BoxD.yv]
    push_cast
    rw [div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
  unfold TM.Rep
  rw [e1, e2, sub_self, norm_zero]
  exact Nat.cast_nonneg _

theorem Rep_tS : B.tS.Rep t1 t2 t3 ((B.sv t3 : ℝ) : ℂ) := by
  have e1 : lv t1 t2 t3 B.tS.L = (B.S0 : ℂ) + (B.HS : ℂ) * (t3 : ℂ) := by simp [BoxD.tS, lv, tv, cv, mval]
  have e2 : ((B.sv t3 : ℝ) : ℂ) * 2 ^ B.tS.q = (B.S0 : ℂ) + (B.HS : ℂ) * (t3 : ℂ) := by
    simp only [BoxD.tS, BoxD.sv]
    push_cast
    rw [div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
  unfold TM.Rep
  rw [e1, e2, sub_self, norm_zero]
  exact Nat.cast_nonneg _

theorem Rep_one : (tconst 1 0 0).Rep t1 t2 t3 1 := Rep_tconst 1 0 0 (by simp)
theorem Rep_I : (tconst 0 1 0).Rep t1 t2 t3 Complex.I := Rep_tconst 0 1 0 (by simp)
theorem Rep_two : (tconst 2 0 0).Rep t1 t2 t3 2 := Rep_tconst 2 0 0 (by simp)

variable (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1)
include h1 h2 h3

theorem Rep_tkp : B.tkp.Rep t1 t2 t3 (kP (B.sv t3)) :=
  Rep_tadd Rep_one (Rep_tmul B.DT h1 h2 h3 Rep_I (Rep_tS B))

theorem Rep_tkm : B.tkm.Rep t1 t2 t3 (kM (B.sv t3)) :=
  Rep_tsub Rep_one (Rep_tmul B.DT h1 h2 h3 Rep_I (Rep_tS B))

theorem Rep_tkp2 : B.tkp2.Rep t1 t2 t3 (kP (B.sv t3) ^ 2) :=
  Rep_congr (Rep_tmul B.DT h1 h2 h3 (Rep_tkp B h1 h2 h3) (Rep_tkp B h1 h2 h3)) (sq _).symm

theorem Rep_tkm2 : B.tkm2.Rep t1 t2 t3 (kM (B.sv t3) ^ 2) :=
  Rep_congr (Rep_tmul B.DT h1 h2 h3 (Rep_tkm B h1 h2 h3) (Rep_tkm B h1 h2 h3)) (sq _).symm

theorem Rep_tK2 : B.tK2.Rep t1 t2 t3 (KK B.b2 (B.sv t3)) := by
  unfold BoxD.tK2 KK
  cases B.b2
  · exact Rep_tkm2 B h1 h2 h3
  · exact Rep_tkp2 B h1 h2 h3

theorem Rep_tK3 : B.tK3.Rep t1 t2 t3 (KK B.b3 (B.sv t3)) := by
  unfold BoxD.tK3 KK
  cases B.b3
  · exact Rep_tkm2 B h1 h2 h3
  · exact Rep_tkp2 B h1 h2 h3

theorem Rep_tX3 : B.tX3.Rep t1 t2 t3 (((B.xv t1 : ℝ) : ℂ) ^ 3) :=
  Rep_congr (Rep_tmul B.DT h1 h2 h3 (Rep_tmul B.DT h1 h2 h3 (Rep_tX B) (Rep_tX B)) (Rep_tX B)) (by ring)

theorem Rep_tY3 : B.tY3.Rep t1 t2 t3 (((B.yv t2 : ℝ) : ℂ) ^ 3) :=
  Rep_congr (Rep_tmul B.DT h1 h2 h3 (Rep_tmul B.DT h1 h2 h3 (Rep_tY B) (Rep_tY B)) (Rep_tY B)) (by ring)

theorem Rep_tc : B.tc.Rep t1 t2 t3 (KK B.b2 (B.sv t3) ^ 2) :=
  Rep_congr (Rep_tmul B.DT h1 h2 h3 (Rep_tK2 B h1 h2 h3) (Rep_tK2 B h1 h2 h3)) (sq _).symm

theorem Rep_tk0K2 : B.tk0K2.Rep t1 t2 t3 (kP (B.sv t3) ^ 2 * KK B.b2 (B.sv t3)) :=
  Rep_tmul B.DT h1 h2 h3 (Rep_tkp2 B h1 h2 h3) (Rep_tK2 B h1 h2 h3)

theorem Rep_tk0k0 : B.tk0k0.Rep t1 t2 t3 (kP (B.sv t3) ^ 2 * kP (B.sv t3) ^ 2) :=
  Rep_tmul B.DT h1 h2 h3 (Rep_tkp2 B h1 h2 h3) (Rep_tkp2 B h1 h2 h3)

theorem Rep_tp3 : B.tp3.Rep t1 t2 t3 (2 * (kP (B.sv t3) ^ 2 * KK B.b2 (B.sv t3))) :=
  Rep_tmul B.DT h1 h2 h3 Rep_two (Rep_tk0K2 B h1 h2 h3)

theorem Rep_tp2 : B.tp2.Rep t1 t2 t3 (kP (B.sv t3) ^ 2 * kP (B.sv t3) ^ 2 + ((B.xv t1 : ℝ) : ℂ) ^ 3 * KK B.b2 (B.sv t3) ^ 2 +
    ((B.yv t2 : ℝ) : ℂ) ^ 3 * (KK B.b3 (B.sv t3) * KK B.b3 (B.sv t3))) :=
  Rep_tadd (Rep_tadd (Rep_tk0k0 B h1 h2 h3) (Rep_tmul B.DT h1 h2 h3 (Rep_tX3 B h1 h2 h3) (Rep_tc B h1 h2 h3)))
    (Rep_tmul B.DT h1 h2 h3 (Rep_tY3 B h1 h2 h3) (Rep_tmul B.DT h1 h2 h3 (Rep_tK3 B h1 h2 h3) (Rep_tK3 B h1 h2 h3)))

theorem Rep_tp1 : B.tp1.Rep t1 t2 t3 (2 * (((B.xv t1 : ℝ) : ℂ) ^ 3 * (kP (B.sv t3) ^ 2 * KK B.b2 (B.sv t3)))) :=
  Rep_tmul B.DT h1 h2 h3 Rep_two (Rep_tmul B.DT h1 h2 h3 (Rep_tX3 B h1 h2 h3) (Rep_tk0K2 B h1 h2 h3))

theorem Rep_tp0 : B.tp0.Rep t1 t2 t3 (((B.xv t1 : ℝ) : ℂ) ^ 3 * (kP (B.sv t3) ^ 2 * kP (B.sv t3) ^ 2)) :=
  Rep_tmul B.DT h1 h2 h3 (Rep_tX3 B h1 h2 h3) (Rep_tk0k0 B h1 h2 h3)

theorem Rep_ta (L : List Term) : (B.ta L).Rep t1 t2 t3 (B.av L t1 t2 t3) := Rep_exact L B.QA

theorem Rep_tS12 : B.tS12.Rep t1 t2 t3 (B.av B.A1 t1 t2 t3 + B.av B.A2 t1 t2 t3) :=
  Rep_tadd (Rep_ta B h1 h2 h3 _) (Rep_ta B h1 h2 h3 _)

theorem Rep_tS34 : B.tS34.Rep t1 t2 t3 (B.av B.A3 t1 t2 t3 + B.av B.A4 t1 t2 t3) :=
  Rep_tadd (Rep_ta B h1 h2 h3 _) (Rep_ta B h1 h2 h3 _)

theorem Rep_tP12 : B.tP12.Rep t1 t2 t3 (B.av B.A1 t1 t2 t3 * B.av B.A2 t1 t2 t3) :=
  Rep_tmul B.DT h1 h2 h3 (Rep_ta B h1 h2 h3 _) (Rep_ta B h1 h2 h3 _)

theorem Rep_tP34 : B.tP34.Rep t1 t2 t3 (B.av B.A3 t1 t2 t3 * B.av B.A4 t1 t2 t3) :=
  Rep_tmul B.DT h1 h2 h3 (Rep_ta B h1 h2 h3 _) (Rep_ta B h1 h2 h3 _)

theorem Rep_td3 : B.td3.Rep t1 t2 t3 (2 * (kP (B.sv t3) ^ 2 * KK B.b2 (B.sv t3)) + KK B.b2 (B.sv t3) ^ 2 *
    ((B.av B.A1 t1 t2 t3 + B.av B.A2 t1 t2 t3) + (B.av B.A3 t1 t2 t3 + B.av B.A4 t1 t2 t3))) :=
  Rep_tadd (Rep_tp3 B h1 h2 h3) (Rep_tmul B.DT h1 h2 h3 (Rep_tc B h1 h2 h3) (Rep_tadd (Rep_tS12 B h1 h2 h3) (Rep_tS34 B h1 h2 h3)))

theorem Rep_td2 : B.td2.Rep t1 t2 t3 ((kP (B.sv t3) ^ 2 * kP (B.sv t3) ^ 2 + ((B.xv t1 : ℝ) : ℂ) ^ 3 * KK B.b2 (B.sv t3) ^ 2 +
    ((B.yv t2 : ℝ) : ℂ) ^ 3 * (KK B.b3 (B.sv t3) * KK B.b3 (B.sv t3))) - KK B.b2 (B.sv t3) ^ 2 *
    ((B.av B.A1 t1 t2 t3 * B.av B.A2 t1 t2 t3 + B.av B.A3 t1 t2 t3 * B.av B.A4 t1 t2 t3) +
      (B.av B.A1 t1 t2 t3 + B.av B.A2 t1 t2 t3) * (B.av B.A3 t1 t2 t3 + B.av B.A4 t1 t2 t3))) :=
  Rep_tsub (Rep_tp2 B h1 h2 h3) (Rep_tmul B.DT h1 h2 h3 (Rep_tc B h1 h2 h3)
    (Rep_tadd (Rep_tadd (Rep_tP12 B h1 h2 h3) (Rep_tP34 B h1 h2 h3)) (Rep_tmul B.DT h1 h2 h3 (Rep_tS12 B h1 h2 h3) (Rep_tS34 B h1 h2 h3))))

theorem Rep_td1 : B.td1.Rep t1 t2 t3 (2 * (((B.xv t1 : ℝ) : ℂ) ^ 3 * (kP (B.sv t3) ^ 2 * KK B.b2 (B.sv t3))) + KK B.b2 (B.sv t3) ^ 2 *
    ((B.av B.A1 t1 t2 t3 * B.av B.A2 t1 t2 t3) * (B.av B.A3 t1 t2 t3 + B.av B.A4 t1 t2 t3) +
      (B.av B.A1 t1 t2 t3 + B.av B.A2 t1 t2 t3) * (B.av B.A3 t1 t2 t3 * B.av B.A4 t1 t2 t3))) :=
  Rep_tadd (Rep_tp1 B h1 h2 h3) (Rep_tmul B.DT h1 h2 h3 (Rep_tc B h1 h2 h3)
    (Rep_tadd (Rep_tmul B.DT h1 h2 h3 (Rep_tP12 B h1 h2 h3) (Rep_tS34 B h1 h2 h3)) (Rep_tmul B.DT h1 h2 h3 (Rep_tS12 B h1 h2 h3) (Rep_tP34 B h1 h2 h3))))

theorem Rep_td0 : B.td0.Rep t1 t2 t3 (((B.xv t1 : ℝ) : ℂ) ^ 3 * (kP (B.sv t3) ^ 2 * kP (B.sv t3) ^ 2) - KK B.b2 (B.sv t3) ^ 2 *
    ((B.av B.A1 t1 t2 t3 * B.av B.A2 t1 t2 t3) * (B.av B.A3 t1 t2 t3 * B.av B.A4 t1 t2 t3))) :=
  Rep_tsub (Rep_tp0 B h1 h2 h3) (Rep_tmul B.DT h1 h2 h3 (Rep_tc B h1 h2 h3) (Rep_tmul B.DT h1 h2 h3 (Rep_tP12 B h1 h2 h3) (Rep_tP34 B h1 h2 h3)))

end reps

/-! ## the theorem of one box -/

theorem norm_le_Dn {T : TM} {t1 t2 t3 : ℝ} {z : ℂ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (h : T.Rep t1 t2 t3 z) :
    ‖z‖ ≤ (BoxD.Dn T : ℝ) / 2 ^ T.q := by
  rw [le_div_iff₀ (by positivity)]
  have := norm_le_of_Rep h1 h2 h3 h
  unfold BoxD.Dn
  push_cast
  exact this

theorem abs_le_one_of {X0 HX : ℤ} {Q : ℕ} (h : X0.natAbs + HX.natAbs ≤ 2 ^ Q) {t : ℝ} (ht : |t| ≤ 1) :
    ‖(((X0 : ℝ) + (HX : ℝ) * t) / 2 ^ Q : ℝ)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Q), div_le_one (by positivity)]
  have hc : ((X0.natAbs + HX.natAbs : ℕ) : ℝ) ≤ ((2 ^ Q : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [natAbs_cast] at hc
  have a := abs_add_le (X0 : ℝ) ((HX : ℝ) * t)
  have b : |(HX : ℝ) * t| ≤ |(HX : ℝ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht
  linarith

/-- **the theorem of one box** -/
theorem box_sound (B : BoxD) (hc : B.check = true) {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {w : ℂ}
    (hw : quartE (B.xv t1) (B.yv t2) (B.sv t3) B.b2 B.b3 w = 0) :
    ‖w - B.av B.A1 t1 t2 t3‖ ≤ (B.e1 : ℝ) / 2 ^ B.QE ∨ ‖w - B.av B.A2 t1 t2 t3‖ ≤ (B.e2 : ℝ) / 2 ^ B.QE ∨
    ‖w - B.av B.A3 t1 t2 t3‖ ≤ (B.e3 : ℝ) / 2 ^ B.QE ∨ ‖w - B.av B.A4 t1 t2 t3‖ ≤ (B.e4 : ℝ) / 2 ^ B.QE := by
  simp only [BoxD.check, BoxD.rootOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨p12, p13, p14, p23, p24, p34, q12, q13, q14, q23, q24, q34, bx, byy, r1, r2, r3, r4⟩ := hc
  -- the bound of w (L3)
  have hx1 : ‖((B.xv t1 : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact abs_le_one_of bx h1
  have hy1 : ‖((B.yv t2 : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact abs_le_one_of byy h2
  have hW : ‖w‖ ≤ 3 := root_bound (KK_ne B.b2 (B.sv t3)) (by rw [norm_kP2, norm_KK]) (by rw [norm_KK, norm_KK]) hx1 hy1 hw
  -- the coefficients and their bounds
  have N3 := norm_le_Dn h1 h2 h3 (Rep_td3 B h1 h2 h3)
  have N2 := norm_le_Dn h1 h2 h3 (Rep_td2 B h1 h2 h3)
  have N1 := norm_le_Dn h1 h2 h3 (Rep_td1 B h1 h2 h3)
  have N0 := norm_le_Dn h1 h2 h3 (Rep_td0 B h1 h2 h3)
  -- L2
  have hP := prod_of_root (c := KK B.b2 (B.sv t3) ^ 2) (a1 := B.av B.A1 t1 t2 t3) (a2 := B.av B.A2 t1 t2 t3)
    (a3 := B.av B.A3 t1 t2 t3) (a4 := B.av B.A4 t1 t2 t3) hw hW N0 N1 N2 N3 (by unfold quartE; ring)
  -- del = Delta / 2 ^ Qm
  have hq0 : B.td0.q ≤ B.Qm := le_trans (le_max_left _ _) (le_max_left _ _)
  have hq1 : B.td1.q ≤ B.Qm := le_trans (le_max_right _ _) (le_max_left _ _)
  have hq2 : B.td2.q ≤ B.Qm := le_trans (le_max_left _ _) (le_max_right _ _)
  have hq3 : B.td3.q ≤ B.Qm := le_trans (le_max_right _ _) (le_max_right _ _)
  have tq : ∀ (n q : ℕ), q ≤ B.Qm → (n : ℝ) / 2 ^ q = (n * 2 ^ (B.Qm - q) : ℝ) / 2 ^ B.Qm := fun n q hq => by
    have pw : (2 : ℝ) ^ B.Qm = 2 ^ (B.Qm - q) * 2 ^ q := by rw [← pow_add, Nat.sub_add_cancel hq]
    rw [pw, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hdel : (BoxD.Dn B.td0 : ℝ) / 2 ^ B.td0.q + (BoxD.Dn B.td1 : ℝ) / 2 ^ B.td1.q * 3 + (BoxD.Dn B.td2 : ℝ) / 2 ^ B.td2.q * 3 ^ 2 +
      (BoxD.Dn B.td3 : ℝ) / 2 ^ B.td3.q * 3 ^ 3 = (B.Delta : ℝ) / 2 ^ B.Qm := by
    rw [tq _ _ hq0, tq _ _ hq1, tq _ _ hq2, tq _ _ hq3]
    unfold BoxD.Delta
    push_cast
    ring
  have hP' := hP.trans_eq hdel
  -- separations
  have sep : ∀ {Ai Aj : List Term} {sij : ℕ}, sepOK Ai Aj sij = true →
      (sij : ℝ) / 2 ^ B.QA ≤ ‖B.av Ai t1 t2 t3 - B.av Aj t1 t2 t3‖ := by
    intro Ai Aj sij h
    have := sep_sound h h1 h2 h3
    unfold BoxD.av
    rw [← sub_div, norm_div, norm_pow, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right this (by positivity)
  have pos : ∀ n : ℕ, 0 < n → (0 : ℝ) < (n : ℝ) / 2 ^ B.QA := fun n hn =>
    div_pos (by exact_mod_cast hn) (by positivity)
  -- the radii
  have p3 : (2 : ℝ) ^ (B.QE + 3 * B.QA) = 2 ^ B.QE * (2 ^ B.QA * 2 ^ B.QA * 2 ^ B.QA) := by ring
  have rad : ∀ {e sa sb sc : ℕ}, 8 * B.Delta * 2 ^ (B.QE + 3 * B.QA) ≤ e * (sa * sb * sc) * 2 ^ B.Qm →
      8 * ((B.Delta : ℝ) / 2 ^ B.Qm) ≤ (e : ℝ) / 2 ^ B.QE * ((sa : ℝ) / 2 ^ B.QA * ((sb : ℝ) / 2 ^ B.QA) * ((sc : ℝ) / 2 ^ B.QA)) := by
    intro e sa sb sc h
    have hr : (8 : ℝ) * (B.Delta : ℝ) * 2 ^ (B.QE + 3 * B.QA) ≤ (e : ℝ) * ((sa : ℝ) * (sb : ℝ) * (sc : ℝ)) * 2 ^ B.Qm := by
      exact_mod_cast h
    rw [p3] at hr
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    have lhs : 8 * ((B.Delta : ℝ) / 2 ^ B.Qm) = (8 * (B.Delta : ℝ)) / 2 ^ B.Qm := by ring
    rw [lhs, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hc1 : (1 : ℝ) ≤ ‖KK B.b2 (B.sv t3) ^ 2‖ := by
    rw [norm_pow, norm_KK]
    have h0 : (1 : ℝ) ≤ 1 + B.sv t3 ^ 2 := by have := sq_nonneg (B.sv t3); linarith
    exact one_le_pow₀ h0
  exact near_of_prod_rad hc1 hP' (pos _ p12) (pos _ p13) (pos _ p14) (pos _ p23) (pos _ p24) (pos _ p34)
    (sep q12) (sep q13) (sep q14) (sep q23) (sep q24) (sep q34) (rad r1) (rad r2) (rad r3) (rad r4)

end SCLeaf1.K40Q

#print axioms SCLeaf1.K40Q.sep_sound
#print axioms SCLeaf1.K40Q.box_sound

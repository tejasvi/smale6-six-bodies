import HC2
import PT
import T4A

set_option autoImplicit false

/-!
# T4B.lean: the second solution of the order four condition in the numbers of the program

* `second_prog`: the stage `li` is the vector of a solution with forcing `(f2, f3, f0)` in the rows W and `(g2, g3, g0)` in the rows Z.
* `ra_prog`: the stage `ra` gives the ratios `dz_ij / Z_ij`, `dw_ij / W_ij`.
* `pairsZ`, `pairsW`: the pair terms of the forcing in the numbers of the stage `se`.
-/

namespace KST.Ty

open KSM KS KSB KSL

variable {K : KT} {xi : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} {g : SForm ℝ} {c : SCol ℝ} {n : SFr ℝ}
  {m0 cc cc' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

/-! ### the stage `li` -/

/-- the three equations of the numbers `C` of the stage `li` -/
theorem li_sol (S : St K xi q l f j a r g c n) (hD : K.toKD.D3 ≠ 0) {f2 f3 f0 g2 g3 : ℝ} {d : SDi ℝ} {y : SLi ℝ} (T2 : d.TL2 = KD.k5i K.a2 K.b2)
    (T3 : d.TL3 = KD.k5i K.a3 K.b3) (el : Eli f2 f3 f0 g2 g3 q l f j a g n d y) (θ : ℝ) :
    KD.Csol K.toKD (θ * y.C0) (θ * y.C1) (θ * y.C2) (θ * y.y1) (θ * y.y2) (θ * y.z2) (θ * y.y3) (θ * y.z3) := by
  have hT := K.hT
  have eg := S.eg
  have hDh : K.toKD.t0 * g.Dh ≠ 0 := by
    intro h0; apply hD; rw [D3_eq S.pG S.eg]; linear_combination (K.toKD.K ^ 3 * K.toKD.t0 ^ 2 * K.T ^ 2) * h0
  have iD : y.iD * (K.toKD.t0 * g.Dh) = 1 := by rw [el.iD, S.pF.t0]; exact inv_mul_cancel₀ hDh
  have iT : K.T⁻¹ * K.T = 1 := inv_mul_cancel₀ hT
  have hq2 : K.T * y.q2 = 2 * (y.A1 * (y.tE * K.T)) + -2 * (K.m * K.u * y.U2) + -2 * (K.n * K.v * y.U3) := by
    rw [el.q2, S.hq.T, S.hq.u, S.hq.v, S.pA.m, S.pA.n]
    linear_combination (2 * (y.A1 * (y.tE * K.T)) + -2 * (K.m * K.u * y.U2) + -2 * (K.n * K.v * y.U3)) * iT
  have p0 : K.toKD.Q (KD.yV (θ * y.y1) (θ * y.y2) (θ * y.z2) (θ * y.y3) (θ * y.z3)) K.toKD.Xe = θ * (K.toKD.K * y.q0) := by
    rw [el.q0, el.A1, el.tE, el.S2, el.S3, T2, T3, S.hl.R2, S.hl.R3, S.pN.ip5, S.pN.iE, S.pF.t0, S.hq.s, S.hq.u, S.hq.v, S.pA.m, S.pA.n]
    simp only [KD.Q, KD.AC, KD.Xe, KD.yV]; ring
  have p1 : K.toKD.Q (KD.yV (θ * y.y1) (θ * y.y2) (θ * y.z2) (θ * y.y3) (θ * y.z3)) K.toKD.Xw = θ * (K.toKD.K * y.q1) := by
    rw [el.q1, el.A1, el.S2, el.S3, el.U2, el.U3, T2, T3, S.hl.R2, S.hl.R3, S.pN.ip5, S.pF.t0, S.hq.u, S.hq.v, S.hq.B2, S.hq.B3, S.hq.T, S.pA.m, S.pA.n]
    simp only [KD.Q, KD.AC, KD.Xw, KD.yV]; ring
  have p2 : K.toKD.Q (KD.yV (θ * y.y1) (θ * y.y2) (θ * y.z2) (θ * y.y3) (θ * y.z3)) K.toKD.Xa = θ * (K.toKD.K * (K.T * y.q2)) := by
    rw [hq2, el.A1, el.tE, el.U2, el.U3, T2, T3, S.hl.R2, S.hl.R3, S.pN.ip5, S.pN.iE, S.pF.t0]
    simp only [KD.Q, KD.AC, KD.Xa, KD.yV]; ring
  have a1 : g.c11 * g.ee + g.c12 * g.ew + g.c13 * g.ea = g.Dh := by rw [eg.Dh]; ring
  have a2 : g.c12 * g.ee + g.c22 * g.ew + g.c23 * g.ea = 0 := by rw [eg.c12, eg.c22, eg.c23]; ring
  have a3 : g.c13 * g.ee + g.c23 * g.ew + g.c33 * g.ea = 0 := by rw [eg.c13, eg.c23, eg.c33]; ring
  have b1 : g.c11 * g.ew + g.c12 * g.ww + g.c13 * g.wa = 0 := by rw [eg.c11, eg.c12, eg.c13]; ring
  have b2 : g.c12 * g.ew + g.c22 * g.ww + g.c23 * g.wa = g.Dh := by rw [eg.Dh, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23]; ring
  have b3 : g.c13 * g.ew + g.c23 * g.ww + g.c33 * g.wa = 0 := by rw [eg.c13, eg.c23, eg.c33]; ring
  have d1 : g.c11 * g.ea + g.c12 * g.wa + g.c13 * g.aa = 0 := by rw [eg.c11, eg.c12, eg.c13]; ring
  have d2 : g.c12 * g.ea + g.c22 * g.wa + g.c23 * g.aa = 0 := by rw [eg.c12, eg.c22, eg.c23]; ring
  have d3 : g.c13 * g.ea + g.c23 * g.wa + g.c33 * g.aa = g.Dh := by rw [eg.Dh, eg.c11, eg.c12, eg.c13, eg.c23, eg.c33]; ring
  constructor
  · rw [p0, K.toKD.Q_symm K.toKD.Xw K.toKD.Xe, K.toKD.Q_symm K.toKD.Xa K.toKD.Xe, S.pG.ee, S.pG.ew, S.pG.ea, el.C0, el.C1, el.C2, S.hq.T]
    linear_combination -(θ * K.toKD.K * K.toKD.t0 * y.iD) * (y.q0 * a1 + y.q1 * a2 + y.q2 * a3) - (θ * K.toKD.K * y.q0) * iD -
      (θ * K.toKD.K * K.toKD.t0 * y.iD * (g.c13 * y.q0 + g.c23 * y.q1 + g.c33 * y.q2) * g.ea) * iT
  · rw [p1, K.toKD.Q_symm K.toKD.Xa K.toKD.Xw, S.pG.ew, S.pG.ww, S.pG.wa, el.C0, el.C1, el.C2, S.hq.T]
    linear_combination -(θ * K.toKD.K * K.toKD.t0 * y.iD) * (y.q0 * b1 + y.q1 * b2 + y.q2 * b3) - (θ * K.toKD.K * y.q1) * iD -
      (θ * K.toKD.K * K.toKD.t0 * y.iD * (g.c13 * y.q0 + g.c23 * y.q1 + g.c33 * y.q2) * g.wa) * iT
  · rw [p2, S.pG.ea, S.pG.wa, S.pG.aa, el.C0, el.C1, el.C2, S.hq.T]
    linear_combination -(θ * K.toKD.K * K.toKD.t0 * K.T * y.iD) * (y.q0 * d1 + y.q1 * d2 + y.q2 * d3) - (θ * K.toKD.K * K.T * y.q2) * iD -
      (θ * K.toKD.K * K.toKD.t0 * K.T * y.iD * (g.c13 * y.q0 + g.c23 * y.q1 + g.c33 * y.q2) * g.aa) * iT

/-- **the stage `li` is the second solution** -/
theorem second_prog (S : St K xi q l f j a r g c n) (hD : K.toKD.D3 ≠ 0) {f2 f3 f0 g2 g3 g0 : ℝ} {d : SDi ℝ} {y : SLi ℝ} (T2 : d.TL2 = KD.k5i K.a2 K.b2)
    (T3 : d.TL3 = KD.k5i K.a3 K.b3) (el : Eli f2 f3 f0 g2 g3 q l f j a g n d y) {x : KD.Vec} {δ b ρ δ' b' ρ' θ : ℝ} (hx : K.toKD.IsX x δ b ρ δ' b' ρ')
    (hr : KD.RowsG K.toKD x (θ * f2) (θ * f3) (θ * f0) (θ * g2) (θ * g3) g0) : VEq x θ y.e01 y.r2 y.j2 y.r3 y.j3 (y.C0 * K.toKD.t3) := by
  have i2 := S.pN.i2
  have i3 := S.pN.i3
  have hy : KD.Fpart K.toKD (θ * f2) (θ * f3) (θ * f0) (θ * g2) (θ * g3) g0 (θ * y.y1) (θ * y.y2) (θ * y.z2) (θ * y.y3) (θ * y.z3) := by
    refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩
    · rw [el.y2, el.z2, el.c4, el.c6, S.pJ.x2, S.pN.W2]; linear_combination -(θ * g2) * i2
    · rw [el.y2, el.z2, el.c4, el.c6, S.pJ.x2, S.pN.W2]; linear_combination -(θ * f2) * i2
    · rw [el.y3, el.z3, el.c5, el.c7, S.pJ.x3, S.pN.W3]; linear_combination -(θ * g3) * i3
    · rw [el.y3, el.z3, el.c5, el.c7, S.pJ.x3, S.pN.W3]; linear_combination -(θ * f3) * i3
    · rw [el.y1, el.u0, el.y2, el.z2, el.y3, el.z3, el.c4, el.c6, el.c5, el.c7, S.pJ.x2, S.pN.W2, S.pJ.x3, S.pN.W3, S.pA.m, S.pA.n]
      linear_combination -(θ * K.m * K.x2 * f2 / 2) * i2 - (θ * K.n * K.x3 * f3 / 2) * i3
  have h := KD.rep_solve hD hx hr hy (li_sol S hD T2 T3 el θ)
  constructor
  · rw [h.e01, el.e01, el.tE, S.pF.t0, S.pN.iE, S.hq.s, S.hq.B2, S.hq.B3, S.hq.T]
    simp only [KD.Xe, KD.Xw, KD.Xa]; ring
  · rw [h.r02, el.r2, el.uB, S.hq.u, S.hq.B3]
    simp only [KD.Xe, KD.Xw, KD.Xa]; ring
  · rw [h.j02, el.j2, el.uB, S.hq.u, S.hq.B3, S.hq.T]
    simp only [KD.Xe, KD.Xw, KD.Xa]; ring
  · rw [h.r03, el.r3, el.vB, S.hq.v, S.hq.B2]
    simp only [KD.Xe, KD.Xw, KD.Xa]; ring
  · rw [h.j03, el.j3, el.vB, S.hq.v, S.hq.B2, S.hq.T]
    simp only [KD.Xe, KD.Xw, KD.Xa]; ring
  · rw [h.e23]; ring

/-! ### the stage `ra` -/

/-- the ratios `dz_ij / Z_ij` -/
structure Rat (θ : ℝ) (Z dz : Fin 4 → ℂ) (r1 r2r r2i r3r r3i r4 : ℝ) : Prop where
  h01 : (dz 0 - dz 1) / (Z 0 - Z 1) = (θ : ℂ) * (r1 : ℂ)
  h02 : (dz 0 - dz 2) / (Z 0 - Z 2) = (θ : ℂ) * Cx r2r r2i
  h03 : (dz 0 - dz 3) / (Z 0 - Z 3) = (θ : ℂ) * Cx r3r r3i
  h23 : (dz 2 - dz 3) / (Z 2 - Z 3) = (θ : ℂ) * (r4 : ℂ)

theorem I_sub_ne (x : ℝ) : Complex.I - (x : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.I_im, Complex.ofReal_im, Complex.zero_im] at h1
  norm_num at h1

theorem rat_of {c M x2 x3 θ d0 p d2 d3 a_ b_ q_ r2r r2i r3r r3i r4 : ℝ} {Z dz : Fin 4 → ℂ} (hc : c * M ≠ 0) (hx : x2 - x3 ≠ 0) (hZ : Half c M x2 x3 Z)
    (hd : HalfD c M d0 p d2 d3 dz) (ha : d0 - d2 = θ * a_) (hb : d0 - d3 = θ * b_) (hq : p = θ * q_) (h2 : a_ = -(x2 * r2r) - r2i) (h2' : q_ = r2r - x2 * r2i)
    (h3 : b_ = -(x3 * r3r) - r3i) (h3' : q_ = r3r - x3 * r3i) (h4 : b_ - a_ = (x2 - x3) * r4) : Rat θ Z dz q_ r2r r2i r3r r3i r4 := by
  have hcC : (c : ℂ) * M ≠ 0 := by exact_mod_cast hc
  have hxC : (x2 : ℂ) - x3 ≠ 0 := by exact_mod_cast hx
  have a2 : (d0 : ℂ) - d2 = θ * (-(x2 * r2r) - r2i) := by rw [h2] at ha; exact_mod_cast ha
  have a3 : (d0 : ℂ) - d3 = θ * (-(x3 * r3r) - r3i) := by rw [h3] at hb; exact_mod_cast hb
  have q2 : (p : ℂ) = θ * (r2r - x2 * r2i) := by rw [h2'] at hq; exact_mod_cast hq
  have q3 : (p : ℂ) = θ * (r3r - x3 * r3i) := by rw [h3'] at hq; exact_mod_cast hq
  have a4 : (d2 : ℂ) - d3 = θ * ((x2 - x3) * r4) := by
    have : d2 - d3 = θ * ((x2 - x3) * r4) := by linear_combination hb - ha + θ * h4
    exact_mod_cast this
  constructor
  · rw [div_eq_iff (by rw [hZ.h01]; exact mul_ne_zero hcC (mul_ne_zero two_ne_zero Complex.I_ne_zero)), hd.h0, hd.h1, hZ.h01, hq]
    push_cast; ring
  · rw [div_eq_iff (by rw [hZ.h02]; exact mul_ne_zero hcC (I_sub_ne x2)), hd.h0, hd.h2, hZ.h02]
    unfold Cx
    linear_combination ((c : ℂ) * M) * a2 + ((c : ℂ) * M * Complex.I) * q2 - ((c : ℂ) * M * θ * r2i) * Complex.I_sq
  · rw [div_eq_iff (by rw [hZ.h03]; exact mul_ne_zero hcC (I_sub_ne x3)), hd.h0, hd.h3, hZ.h03]
    unfold Cx
    linear_combination ((c : ℂ) * M) * a3 + ((c : ℂ) * M * Complex.I) * q3 - ((c : ℂ) * M * θ * r3i) * Complex.I_sq
  · rw [div_eq_iff (by rw [hZ.h23]; exact mul_ne_zero hcC hxC), hd.h2, hd.h3, hZ.h23]
    linear_combination ((c : ℂ) * M) * a4

theorem one_ratio {x a q nx r i : ℝ} (hn : nx = (1 + x * x)⁻¹) (hr : r = nx * (q - x * a)) (hi : i = -(nx * (a + x * q))) : a = -(x * r) - i ∧ q = r - x * i := by
  have h : nx * (1 + x * x) = 1 := by rw [hn]; exact inv_mul_cancel₀ (add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg x)).ne'
  constructor
  · rw [hr, hi]; linear_combination -a * h
  · rw [hr, hi]; linear_combination -q * h

/-- **the stage `ra`: the ratios of a solution** -/
theorem ra_prog (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) {d : SDi ℝ} {t : SRa ℝ} (er : Era j n d t) {dz dw : Fin 4 → ℂ}
    {θ d0 p d2 d3 d0' p' d2' d3' : ℝ} (hz : HalfD cc (2 + K.m + K.n) d0 p d2 d3 dz) (hw : HalfD cc' (2 + K.m + K.n) d0' p' d2' d3' dw)
    (ha : d0 - d2 = θ * d.a_) (hb : d0 - d3 = θ * d.b_) (hq : p = θ * d.q) (ha' : d0' - d2' = θ * d.a1) (hb' : d0' - d3' = θ * d.b1) (hq' : p' = θ * d.q1) :
    Rat θ Z dz t.r1 t.r2r t.r2i t.r3r t.r3i t.r4 ∧ Rat θ W dw t.s1 t.s2r t.s2i t.s3r t.s3i t.s4 := by
  have hM := (M_pos K.toKD).ne'
  have x2 := S.pJ.x2
  have x3 := S.pJ.x3
  have w2 := S.pN.W2
  have w3 := S.pN.W3
  obtain ⟨u1, u2⟩ := one_ratio (x := K.x2) (a := d.a_) (q := d.q) (nx := t.nx2) (r := t.r2r) (i := t.r2i) (by rw [er.nx2, x2]) (by rw [er.r2r, x2]) (by rw [er.r2i, x2])
  obtain ⟨u3, u4⟩ := one_ratio (x := K.x3) (a := d.b_) (q := d.q) (nx := t.nx3) (r := t.r3r) (i := t.r3i) (by rw [er.nx3, x3]) (by rw [er.r3r, x3]) (by rw [er.r3i, x3])
  obtain ⟨v1, v2⟩ := one_ratio (x := K.W2) (a := d.a1) (q := d.q1) (nx := t.nW2) (r := t.s2r) (i := t.s2i) (by rw [er.nW2, w2]) (by rw [er.s2r, w2]) (by rw [er.s2i, w2])
  obtain ⟨v3, v4⟩ := one_ratio (x := K.W3) (a := d.b1) (q := d.q1) (nx := t.nW3) (r := t.s3r) (i := t.s3i) (by rw [er.nW3, w3]) (by rw [er.s3r, w3]) (by rw [er.s3i, w3])
  rw [er.r1, er.s1]
  constructor
  · refine rat_of (mul_ne_zero h.hc.ne' hM) K.toKD.x23_ne (half_Z h) hz ha hb hq u1 u2 u3 u4 ?_
    rw [er.r4, x2, x3]; linear_combination -(d.b_ - d.a_) * mul_inv_cancel₀ K.toKD.x23_ne
  · refine rat_of (mul_ne_zero h.hc'.ne hM) K.toKD.W23_ne (half_W h) hw ha' hb' hq' v1 v2 v3 v4 ?_
    rw [er.s4, w2, w3]; linear_combination -(d.b1 - d.a1) * mul_inv_cancel₀ K.toKD.W23_ne

/-! ### the pair terms of the forcing: the stage `se` -/

section se

variable {cr ci c2 c3 θ : ℝ} {e : SSo ℝ} {d : SDi ℝ} {t : SRa ℝ} {z : SCu ℝ} {b : SSe ℝ} {dz dw : Fin 4 → ℂ}

theorem u2_val (S : St K xi q l f j a r g c n) (es : Ese cr ci c2 c3 q f j a n e d t z b) : Cx K.a2 K.b2 ^ 3 = Cx b.u2r b.u2i := by
  have h2 : K.a2 * (K.T * K.toKD.ta) = K.b2 := by linear_combination ta_mul S.a2
  have h : Cx K.a2 K.b2 ^ 3 = Cx (K.a2 ^ 2 - K.b2 ^ 2) (2 * K.a2 * K.b2) * Cx K.a2 K.b2 := by
    have h1 : Cx K.a2 K.b2 * Cx K.a2 K.b2 = Cx (K.a2 ^ 2 - K.b2 ^ 2) (2 * K.a2 * K.b2) := by rw [cx_mul]; congr 1 <;> ring
    rw [← h1]; ring
  rw [h, cx_mul, es.u2r, es.u2i, S.pN.p2r, S.pN.p2i, S.pN.t2, S.hq.a2, S.hq.T, h2]

theorem u3_val (S : St K xi q l f j a r g c n) (es : Ese cr ci c2 c3 q f j a n e d t z b) : Cx K.a3 K.b3 ^ 3 = Cx b.u3r b.u3i := by
  have h2 : K.a3 * (K.T * K.toKD.tb) = K.b3 := by linear_combination tb_mul S.a3
  have h : Cx K.a3 K.b3 ^ 3 = Cx (K.a3 ^ 2 - K.b3 ^ 2) (2 * K.a3 * K.b3) * Cx K.a3 K.b3 := by
    have h1 : Cx K.a3 K.b3 * Cx K.a3 K.b3 = Cx (K.a3 ^ 2 - K.b3 ^ 2) (2 * K.a3 * K.b3) := by rw [cx_mul]; congr 1 <;> ring
    rw [← h1]; ring
  rw [h, cx_mul, es.u3r, es.u3i, S.pN.p3r, S.pN.p3i, S.pN.t3_, S.hq.a3, S.hq.T, h2]

theorem half_cx {c M x2 : ℝ} {v : ℂ} (h : v = (c : ℂ) * M * (Complex.I - x2)) : v = (c : ℂ) * M * Cx (-x2) 1 := by
  rw [h]; unfold Cx; push_cast; ring

theorem half_cx1 {c M : ℝ} {v : ℂ} (h : v = (c : ℂ) * M * (2 * Complex.I)) : v = (c : ℂ) * M * Cx 0 2 := by
  rw [h]; unfold Cx; push_cast; ring

/-- the pair terms of the rows Z -/
theorem pairsZ (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (es : Ese cr ci c2 c3 q f j a n e d t z b)
    (rz : Rat θ Z dz t.r1 t.r2r t.r2i t.r3r t.r3i t.r4) (rw' : Rat θ W dw t.s1 t.s2r t.s2i t.s3r t.s3i t.s4) :
    (m0 : ℂ) * z2p Z W P dz dw 0 1 = ((cc * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx 0 (2 * (b.p3 * (3 * (t.r1 * t.r1) + 6 * (t.r1 * t.s1) + 15 * (t.s1 * t.s1)))) ∧
      (m0 : ℂ) * z2p Z W P dz dw 0 2 = ((cc * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx b.G2r b.G2i ∧
      (m0 : ℂ) * z2p Z W P dz dw 0 3 = ((cc * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx b.G3r b.G3i ∧
      (m0 : ℂ) * z2p Z W P dz dw 2 3 = ((cc * (θ ^ 2 / 8) : ℝ) : ℂ) * (b.G4 : ℂ) := by
  have hs := h.hq.ne'
  have hs3 : s ^ 3 = m0 * (2 + K.m + K.n) := h.hq3
  have hP := pairs_of h
  have hZ := half_Z h
  have p3 : (b.p3 : ℂ) = (K.pi : ℂ) ^ 3 := by
    have : b.p3 = K.pi ^ 3 := by rw [es.p3, S.pF.t0]; unfold KD.t0; ring
    exact_mod_cast this
  have g3 : (b.g33 : ℂ) = (K.g : ℂ) ^ 3 := by
    have : b.g33 = K.g ^ 3 := by rw [es.g33, S.pN.t3]; unfold KD.t3; ring
    exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold z2p
    rw [qz_pair hs hs3 hP.h01 (half_cx1 hZ.h01) rz.h01 rw'.h01, ← p3]
    unfold Cx; push_cast; ring
  · unfold z2p
    rw [qz_pair hs hs3 hP.h02 (half_cx hZ.h02) rz.h02 rw'.h02, es.G2r, es.G2i, S.pJ.x2]
    change _ * (Cx K.a2 K.b2 ^ 3 * _) = _
    rw [u2_val S es]
    simp only [cx_mul, cx_smul, cx_add]
  · unfold z2p
    rw [qz_pair hs hs3 hP.h03 (half_cx hZ.h03) rz.h03 rw'.h03, es.G3r, es.G3i, S.pJ.x3]
    change _ * (Cx K.a3 K.b3 ^ 3 * _) = _
    rw [u3_val S es]
    simp only [cx_mul, cx_smul, cx_add]
  · unfold z2p
    rw [qz_pair hs hs3 hP.h23 hZ.h23 rz.h23 rw'.h23, es.G4, S.pJ.x2, S.pJ.x3]
    push_cast; rw [g3]

/-- the pair terms of the rows W -/
theorem pairsW (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (es : Ese cr ci c2 c3 q f j a n e d t z b)
    (rz : Rat θ Z dz t.r1 t.r2r t.r2i t.r3r t.r3i t.r4) (rw' : Rat θ W dw t.s1 t.s2r t.s2i t.s3r t.s3i t.s4) :
    (m0 : ℂ) * w2p Z W P dz dw 0 1 = ((cc' * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx 0 b.H1 ∧
      (m0 : ℂ) * w2p Z W P dz dw 0 2 = ((cc' * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx b.H2r b.H2i ∧
      (m0 : ℂ) * w2p Z W P dz dw 0 3 = ((cc' * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx b.H3r b.H3i ∧
      (m0 : ℂ) * w2p Z W P dz dw 2 3 = ((cc' * (θ ^ 2 / 8) : ℝ) : ℂ) * (b.H4 : ℂ) := by
  have hs := h.hq.ne'
  have hs3 : s ^ 3 = m0 * (2 + K.m + K.n) := h.hq3
  have hP := pairs_of h
  have hW := half_W h
  have p3 : (b.p3 : ℂ) = (K.pi : ℂ) ^ 3 := by
    have : b.p3 = K.pi ^ 3 := by rw [es.p3, S.pF.t0]; unfold KD.t0; ring
    exact_mod_cast this
  have g3 : (b.g33 : ℂ) = (K.g : ℂ) ^ 3 := by
    have : b.g33 = K.g ^ 3 := by rw [es.g33, S.pN.t3]; unfold KD.t3; ring
    exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold w2p
    rw [qw_pair hs hs3 hP.h01 (half_cx1 hW.h01) rz.h01 rw'.h01, ← p3, es.H1]
    unfold Cx; push_cast; ring
  · unfold w2p
    rw [qw_pair hs hs3 hP.h02 (half_cx hW.h02) rz.h02 rw'.h02, es.H2r, es.H2i, S.pN.W2]
    change _ * (Cx K.a2 K.b2 ^ 3 * _) = _
    rw [u2_val S es]
    simp only [cx_mul, cx_smul, cx_add]
  · unfold w2p
    rw [qw_pair hs hs3 hP.h03 (half_cx hW.h03) rz.h03 rw'.h03, es.H3r, es.H3i, S.pN.W3]
    change _ * (Cx K.a3 K.b3 ^ 3 * _) = _
    rw [u3_val S es]
    simp only [cx_mul, cx_smul, cx_add]
  · unfold w2p
    rw [qw_pair hs hs3 hP.h23 hW.h23 rz.h23 rw'.h23, es.H4, S.pN.W2, S.pN.W3]
    push_cast; rw [g3]

end se

end KST.Ty

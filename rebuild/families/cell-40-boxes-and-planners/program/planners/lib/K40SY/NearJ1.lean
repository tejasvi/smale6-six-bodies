import K40SY.NearV7

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40SY.NearJ1` (k40Leaf1, 2026-12-24): solutions closed under "nearest to the polynomial `i` of the tube box", and the join of a cell

* **`box_near`**: for a root of the quartic at a point of the box: if `A_i` is the nearest of the four polynomials, then the root lies in the tube `i` (proof of `SCLeaf1.K40Q.box_sound`, last step with the given index); `cell_near`: the same at a point of a cell;
* **`ClosedN b2 b3 T i B`**: no `WDat` at a point of the box `B` whose `w2` is nearest to the polynomial `i` of `T`; `ClosedS`: the same for a start `S : SN`; halves, borders;
* **`closedN_of_tube`**: a solution closed with the start `tube` is closed in this sense (checked tube box of the cell);
* **`cellV`**: a cell from four such solutions: EVERY number `w2` is nearest to one of the four, no check of the tubes is needed; `ordN`: the order of the other three.
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE K40G RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

/-- **the nearest polynomial has the root in its tube** -/
theorem box_near (B : BoxD) (hc : B.check = true) {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {w : ℂ}
    (hw : quartE (B.xv t1) (B.yv t2) (B.sv t3) B.b2 B.b3 w = 0) :
    (‖w - B.av B.A1 t1 t2 t3‖ ≤ ‖w - B.av B.A2 t1 t2 t3‖ → ‖w - B.av B.A1 t1 t2 t3‖ ≤ ‖w - B.av B.A3 t1 t2 t3‖ → ‖w - B.av B.A1 t1 t2 t3‖ ≤ ‖w - B.av B.A4 t1 t2 t3‖ → ‖w - B.av B.A1 t1 t2 t3‖ ≤ (B.e1 : ℝ) / 2 ^ B.QE) ∧
    (‖w - B.av B.A2 t1 t2 t3‖ ≤ ‖w - B.av B.A1 t1 t2 t3‖ → ‖w - B.av B.A2 t1 t2 t3‖ ≤ ‖w - B.av B.A3 t1 t2 t3‖ → ‖w - B.av B.A2 t1 t2 t3‖ ≤ ‖w - B.av B.A4 t1 t2 t3‖ → ‖w - B.av B.A2 t1 t2 t3‖ ≤ (B.e2 : ℝ) / 2 ^ B.QE) ∧
    (‖w - B.av B.A3 t1 t2 t3‖ ≤ ‖w - B.av B.A1 t1 t2 t3‖ → ‖w - B.av B.A3 t1 t2 t3‖ ≤ ‖w - B.av B.A2 t1 t2 t3‖ → ‖w - B.av B.A3 t1 t2 t3‖ ≤ ‖w - B.av B.A4 t1 t2 t3‖ → ‖w - B.av B.A3 t1 t2 t3‖ ≤ (B.e3 : ℝ) / 2 ^ B.QE) ∧
    (‖w - B.av B.A4 t1 t2 t3‖ ≤ ‖w - B.av B.A1 t1 t2 t3‖ → ‖w - B.av B.A4 t1 t2 t3‖ ≤ ‖w - B.av B.A2 t1 t2 t3‖ → ‖w - B.av B.A4 t1 t2 t3‖ ≤ ‖w - B.av B.A3 t1 t2 t3‖ → ‖w - B.av B.A4 t1 t2 t3‖ ≤ (B.e4 : ℝ) / 2 ^ B.QE) := by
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
  have rev {x y : ℂ} {s : ℝ} (h : s ≤ ‖x - y‖) : s ≤ ‖y - x‖ := by rw [norm_sub_rev]; exact h
  exact ⟨fun a b c => rad_of_seps hc1 (norm_nonneg _) (pos _ p12) (pos _ p13) (pos _ p14) (rev (sep q12)) (rev (sep q13)) (rev (sep q14)) (rad r1) (case_one hP' a b c),
    fun a b c => rad_of_seps hc1 (norm_nonneg _) (pos _ p12) (pos _ p23) (pos _ p24) (sep q12) (rev (sep q23)) (rev (sep q24)) (rad r2) (case_two hP' a b c),
    fun a b c => rad_of_seps hc1 (norm_nonneg _) (pos _ p13) (pos _ p23) (pos _ p34) (sep q13) (sep q23) (rev (sep q34)) (rad r3) (case_three hP' a b c),
    fun a b c => rad_of_seps hc1 (norm_nonneg _) (pos _ p14) (pos _ p24) (pos _ p34) (sep q14) (sep q24) (sep q34) (rad r4) (case_four hP' a b c)⟩

/-- **at a point of a cell**: a solution that is nearest to the polynomial `i` lies in the tube `i` (as `BoxD.cell_tubes`) -/
theorem cell_near (D : BoxD) (hc : D.check = true) (Bm : MBox)
    (hX0 : D.X0 = (Bm.i1 : ℤ) ^ 2 + ((Bm.i1 : ℤ) + 1) ^ 2) (hHX : D.HX = 2 * (Bm.i1 : ℤ) + 1) (hQX : D.QX = 2 * Bm.k1 + 1)
    (hY0 : D.Y0 = (Bm.i2 : ℤ) ^ 2 + ((Bm.i2 : ℤ) + 1) ^ 2) (hHY : D.HY = 2 * (Bm.i2 : ℤ) + 1) (hQY : D.QY = 2 * Bm.k2 + 1)
    (hS0 : D.S0 = 2 * (Bm.i3 : ℤ) + 1) (hHS : D.HS = 1) (hQS : D.QS = Bm.k3 + 1)
    {ξ η s : ℝ} (hB : Bm.Mem ξ η s) {w2 w3 : ℂ}
    (hL : RowL (kapP s ^ 2) (Kc D.b2 s) (Kc D.b3 s) w2 w3) (hC : RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) w2 w3) (i : Fin 4) (hn : cndN D i ξ η s w2) :
    D.tube i ξ η s w2 := by
  obtain ⟨p, -, eξ, eη, es⟩ := MBox.pnt hB (z := 0) (by simp)
  have bxx := sq_in_box (k := Bm.k1) (i := Bm.i1) p.h1
  have byy := sq_in_box (k := Bm.k2) (i := Bm.i2) p.h2
  rw [← hX0, ← hHX, ← hQX] at bxx
  rw [← hY0, ← hHY, ← hQY] at byy
  obtain ⟨u1, pu1, qu1⟩ := tcoord_exists bxx
  obtain ⟨u2, pu2, qu2⟩ := tcoord_exists byy
  have ex : ξ ^ 2 = D.xv u1 := by rw [eξ]; unfold BoxD.xv; unfold MBox.X; rw [qu1]; ring
  have ey : η ^ 2 = D.yv u2 := by rw [eη]; unfold BoxD.yv; unfold MBox.Y; rw [qu2]; ring
  have es' : s = D.sv p.t3 := by
    rw [es]; unfold BoxD.sv MBox.S co; rw [hS0, hHS, hQS]; push_cast; ring
  have hw : quartE (D.xv u1) (D.yv u2) (D.sv p.t3) D.b2 D.b3 w2 = 0 := by
    have h := quart_root hL hC
    rw [quart_eval] at h
    rw [← ex, ← ey, ← es']
    exact h
  have bs := box_near D hc pu1 pu2 p.h3 hw
  have pX : (0 : ℝ) < D.HX := by rw [hHX]; push_cast; positivity
  have pY : (0 : ℝ) < D.HY := by rw [hHY]; push_cast; positivity
  have hu1 : (ξ * ξ * 2 ^ D.QX - D.X0) / D.HX = u1 := by
    have h2 : ξ * ξ = ((D.X0 : ℝ) + D.HX * u1) / 2 ^ D.QX := by rw [← _root_.sq, ex]; rfl
    rw [h2]; field_simp; ring
  have hu2 : (η * η * 2 ^ D.QY - D.Y0) / D.HY = u2 := by
    have h2 : η * η = ((D.Y0 : ℝ) + D.HY * u2) / 2 ^ D.QY := by rw [← _root_.sq, ey]; rfl
    rw [h2]; field_simp; ring
  have hu3 : (s * 2 ^ D.QS - D.S0) / D.HS = p.t3 := by
    rw [es']; unfold BoxD.sv; rw [hHS]; push_cast; field_simp; ring
  have ea (j : Fin 4) : aT D j ξ η s = D.av (D.tA j) u1 u2 p.t3 := by unfold aT BoxD.av; rw [hu1, hu2, hu3]
  have n (j : Fin 4) : ‖w2 - D.av (D.tA i) u1 u2 p.t3‖ ≤ ‖w2 - D.av (D.tA j) u1 u2 p.t3‖ := by rw [← ea, ← ea]; exact hn j
  simp only [BoxD.tube, tubeC]
  rw [hu1, hu2, hu3]
  obtain ⟨b1, b2, b3, b4⟩ := bs
  fin_cases i
  · exact b1 (n 1) (n 2) (n 3)
  · exact b2 (n 0) (n 2) (n 3)
  · exact b3 (n 0) (n 1) (n 3)
  · exact b4 (n 0) (n 1) (n 2)

/-! ## closed solutions -/

/-- **closed for the root nearest to the polynomial `i` of `T`** -/
def ClosedN (b2 b3 : Bool) (T : BoxD) (i : Fin 4) (B : MBox) : Prop := ∀ ξ η s : ℝ, B.Mem ξ η s → η ≤ ξ → 0 < η → ∀ (w2 w3 : ℂ) (r : RedN ℂ), cndN T i ξ η s w2 → ¬ WDat (ξ ^ 2) (η ^ 2) s b2 b3 w2 w3 r

/-- the same for a start -/
def ClosedS (b2 b3 : Bool) (S : SN) (B : MBox) : Prop := ClosedN b2 b3 S.T S.i B

/-- no point of the region in a box outside -/
theorem offX_no {B : MBox} (h : G2.offX B = true) {ξ η s : ℝ} (hB : B.Mem ξ η s) (hle : η ≤ ξ) (hs : (1 + s) ^ 2 < 2) : False := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have h1 : 2 * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + B.i3) ^ 2 := Nat.le_of_ble_eq_true h
    have p : (0 : ℝ) < 2 ^ B.k3 := by positivity
    have h' : (2 : ℝ) * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 := by exact_mod_cast h1
    have c : (B.i3 : ℝ) ≤ s * 2 ^ B.k3 := hB.2.2.1
    have k0 : (0 : ℝ) ≤ B.i3 := Nat.cast_nonneg _
    have e : (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 ≤ ((1 + s) * 2 ^ B.k3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e2 : ((1 + s) * 2 ^ B.k3) ^ 2 = (1 + s) ^ 2 * (2 ^ B.k3) ^ 2 := by ring
    have q : (0 : ℝ) < (2 ^ B.k3) ^ 2 := by positivity
    exact absurd hs (not_lt.mpr (le_of_mul_le_mul_right (by linarith) q))
  · have h1 : (B.i1 + 1) * 2 ^ B.k2 < B.i2 * 2 ^ B.k1 := by
      have := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h)
      rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this
    have h2 : ((B.i1 : ℝ) + 1) * 2 ^ B.k2 < B.i2 * 2 ^ B.k1 := by exact_mod_cast h1
    have p1 : (0 : ℝ) < 2 ^ B.k1 := by positivity
    have p2 : (0 : ℝ) < 2 ^ B.k2 := by positivity
    have c1 : (B.i2 : ℝ) * 2 ^ B.k1 ≤ η * 2 ^ B.k2 * 2 ^ B.k1 := mul_le_mul_of_nonneg_right hB.2.1.1 p1.le
    have c2 : ξ * 2 ^ B.k1 * 2 ^ B.k2 ≤ ((B.i1 : ℝ) + 1) * 2 ^ B.k2 := mul_le_mul_of_nonneg_right hB.1.2 p2.le
    have c3 : η * (2 ^ B.k2 * 2 ^ B.k1) ≤ ξ * (2 ^ B.k2 * 2 ^ B.k1) := mul_le_mul_of_nonneg_right hle (by positivity)
    linarith

theorem ClosedS_off (b2 b3 : Bool) (S : SN) (B : MBox) (h : G2.offX B = true) : ClosedS b2 b3 S B := fun _ _ _ hB hle _ _ _ _ _ W => offX_no h hB hle W.low

theorem ClosedS_h1 (b2 b3 : Bool) (S : SN) (k1 i1 k2 i2 k3 i3 : ℕ) (h0 : ClosedS b2 b3 S ⟨k1 + 1, 2 * i1, k2, i2, k3, i3⟩) (h1 : ClosedS b2 b3 S ⟨k1 + 1, 2 * i1 + 1, k2, i2, k3, i3⟩) : ClosedS b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ :=
  fun ξ η s h => (half_mem h.1).elim (fun a => h0 ξ η s ⟨a, h.2⟩) (fun a => h1 ξ η s ⟨a, h.2⟩)
theorem ClosedS_h2 (b2 b3 : Bool) (S : SN) (k1 i1 k2 i2 k3 i3 : ℕ) (h0 : ClosedS b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2, k3, i3⟩) (h1 : ClosedS b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2 + 1, k3, i3⟩) : ClosedS b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ :=
  fun ξ η s h => (half_mem h.2.1).elim (fun a => h0 ξ η s ⟨h.1, a, h.2.2⟩) (fun a => h1 ξ η s ⟨h.1, a, h.2.2⟩)
theorem ClosedS_h3 (b2 b3 : Bool) (S : SN) (k1 i1 k2 i2 k3 i3 : ℕ) (h0 : ClosedS b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3⟩) (h1 : ClosedS b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3 + 1⟩) : ClosedS b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ :=
  fun ξ η s h => (half_mem h.2.2).elim (fun a => h0 ξ η s ⟨h.1, h.2.1, a⟩) (fun a => h1 ξ η s ⟨h.1, h.2.1, a⟩)

/-- **a solution closed with the start `tube` is closed for the root nearest to its polynomial** (the tube box is checked and belongs to the cell) -/
theorem closedN_of_tube {b2 b3 : Bool} {T : BoxD} {i : Fin 4} {m1 n1 n i1 i2 i3 : ℕ} (hc : T.check = true) (hf : G2.fitB b2 b3 T n i1 i2 i3 = true) (h : ClosedG b2 b3 (.tube T i m1 n1) ⟨n, i1, n, i2, n, i3⟩) : ClosedN b2 b3 T i ⟨n, i1, n, i2, n, i3⟩ := by
  intro ξ η s hB hle hη w2 w3 r hn W
  simp only [G2.fitB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
  obtain ⟨⟨e2, e3⟩, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := hf
  have hw := W.rows
  have q := cell_near T hc ⟨n, i1, n, i2, n, i3⟩ a1 a2 (Nat.eq_of_beq_eq_true a3) a4 a5 (Nat.eq_of_beq_eq_true a6) a7 a8 (Nat.eq_of_beq_eq_true a9) hB (w2 := w2) (w3 := w3) (by rw [e2, e3]; exact hw.L) hw.C i hn
  exact h ξ η s hB hle hη w2 w3 r q W

/-- **a cell from four solutions closed for "nearest"**: every number is nearest to one of the four polynomials -/
theorem cellV {b2 b3 : Bool} {T : BoxD} {n i j k : ℕ} (hj : 1 ≤ j) (h1 : ClosedN b2 b3 T 0 ⟨n, i, n, j, n, k⟩) (h2 : ClosedN b2 b3 T 1 ⟨n, i, n, j, n, k⟩) (h3 : ClosedN b2 b3 T 2 ⟨n, i, n, j, n, k⟩) (h4 : ClosedN b2 b3 T 3 ⟨n, i, n, j, n, k⟩) :
    CellN n b2 b3 i j k := by
  refine CellN.of_in fun ξ η s h => ?_
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hη : 0 < η := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) p2) h.b0
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp h.a0, (le_div_iff₀ p2).mp h.a1⟩, ⟨(div_le_iff₀ p2).mp h.b0, (le_div_iff₀ p2).mp h.b1⟩, ⟨(div_le_iff₀ p2).mp h.c0, (le_div_iff₀ p2).mp h.c1⟩⟩
  intro w2 w3 r W
  obtain ⟨q, hq⟩ := cndN_ex T ξ η s w2
  fin_cases q
  · exact h1 ξ η s hB h.le hη w2 w3 r hq W
  · exact h2 ξ η s hB h.le hη w2 w3 r hq W
  · exact h3 ξ η s hB h.le hη w2 w3 r hq W
  · exact h4 ξ η s hB h.le hη w2 w3 r hq W

/-- the other three polynomials, the nearest first (by the lower bounds of the distances that stand in the tube box) -/
def ordN (D : BoxD) (q : ℕ) : ℕ × ℕ × ℕ :=
  let ds (a b : ℕ) : ℕ := let x := min a b; let y := max a b; if x == 0 then (if y == 1 then D.s12 else if y == 2 then D.s13 else D.s14) else if x == 1 then (if y == 2 then D.s23 else D.s24) else D.s34
  match (([0, 1, 2, 3] : List ℕ).filter (· != q)) with
  | [a, b, c] =>
    let (a, b) := if ds q b < ds q a then (b, a) else (a, b)
    let (b, c) := if ds q c < ds q b then (c, b) else (b, c)
    let (a, b) := if ds q b < ds q a then (b, a) else (a, b)
    (a, b, c)
  | _ => (0, 0, 0)

end K40SY

#print axioms K40SY.box_near
#print axioms K40SY.cell_near
#print axioms K40SY.closedN_of_tube
#print axioms K40SY.cellV
#print axioms K40SY.ClosedS_off
#eval K40SY.ordN ⟨true, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], [], [], 5, 3, 4, 7, 1, 2, 0, 0, 0, 0, 0⟩ 1

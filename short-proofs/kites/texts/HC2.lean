import HC

set_option autoImplicit false

/-!
# HC2.lean: the full proof's first solution in the numbers of the program, and the cubic number

`b = c' theta M la (cr + i ci, .., c2, c3)` is the forcing (`SV`), `(cr, ci, c2, c3)` the forcing of the program, `la` the scale of the stage `so`.
* `first_full`: a solution of the full proof's rows with `dz_2 = 0` is `theta` times the numbers of `so`, `di`.
* `K0_prog`: `36 K M^2 Re k4CoreT3K = theta^3 s^5 Th`.
-/

namespace KSB

open KS KSM KSL

/-! ### the full proof's solution in the frame -/

theorem sv_conj {k : KD} {m0 br bi b2 b3 : ℝ} {b : Fin 4 → ℂ} (h : SV k m0 br bi b2 b3 b) : ∀ i, starRingEnd ℂ (b (Equiv.swap 0 1 i)) = b i := by
  apply four
  · rw [s01_0, h.h0, h.h1]; simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [s01_1, h.h0, h.h1]; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [s01_2, h.h2, Complex.conj_ofReal]
  · rw [s01_3, h.h3, Complex.conj_ofReal]

/-- a conjugate symmetric displacement with `dz_2 = 0` in the numbers of the frame, with its vector -/
structure Sol (k : KD) (c c' : ℝ) (dz dw : Fin 4 → ℂ) (x : KD.Vec) (a q e d0' q' d2' d3' : ℝ) : Prop where
  z : HalfD c (2 + k.m + k.n) a q 0 (a - e) dz
  w : HalfD c' (2 + k.m + k.n) d0' q' d2' d3' dw
  x : k.IsX x a e q (d0' - d2') (d0' - d3') q'

/-- the frame numbers of a solution with `dz_2 = 0` (any conjugate symmetric forcing) -/
theorem exists_sol {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Frame k m0 c c' s Z W P) (hD : k.D3 ≠ 0) {dz dw : Fin 4 → ℂ} (h2 : dz 2 = 0)
    (sz : CSym dz) (sw : CSym dw) : ∃ (x : KD.Vec) (a q e d0' q' d2' d3' : ℝ), Sol k c c' dz dw x a q e d0' q' d2' d3' := by
  have hM := M_pos k
  have hcM : c * (2 + k.m + k.n) ≠ 0 := mul_ne_zero h.hc.ne' hM.ne'
  have hcM' : c' * (2 + k.m + k.n) ≠ 0 := mul_ne_zero h.hc'.ne hM.ne'
  obtain ⟨d0, q, d2, d3, hdz⟩ := exists_halfD hcM sz.1 sz.2.1 sz.2.2
  obtain ⟨d0', q', d2', d3', hdw⟩ := exists_halfD hcM' sw.1 sw.2.1 sw.2.2
  have hd2 : d2 = 0 := by
    have h1 := hdz.h2
    rw [h2] at h1
    have h3 : ((c * (2 + k.m + k.n) : ℝ) : ℂ) * (d2 : ℂ) = 0 := by rw [Complex.ofReal_mul]; exact h1.symm
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (Complex.ofReal_ne_zero.mpr hcM))
  refine ⟨_, d0, q, d0 - d3, d0', q', d2', d3', ⟨?_, hdw, isX_XV (k.Bne_of_D3 hD) _ _ _ _ _ _⟩⟩
  rw [sub_sub_cancel, ← hd2]; exact hdz

/-- the rows of a solution with `dz_2 = 0`, forcing `c' (br + i bi, .., b2, b3)` in the rows W only -/
theorem first_sol {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Frame k m0 c c' s Z W P) (hD : k.D3 ≠ 0) {dz dw b : Fin 4 → ℂ} {br bi b2 b3 : ℝ}
    (hb : SV k m0 (c' * br) (c' * bi) (c' * b2) (c' * b3) b) (h2 : dz 2 = 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0)
    (hW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = b i) :
    ∃ (x : KD.Vec) (a q e d0' q' d2' d3' : ℝ), Sol k c c' dz dw x a q e d0' q' d2' d3' ∧ (2 + k.n) * a = k.n * e ∧
      k.M * (2 * d0' + k.m * d2' + k.n * d3') = 2 * br + k.m * b2 + k.n * b3 ∧
      KD.RowsG k x (b2 - (2 * d0' + k.m * d2' + k.n * d3')) (b3 - (2 * d0' + k.m * d2' + k.n * d3')) bi 0 0 0 := by
  obtain ⟨sz, sw⟩ := sol_sym h hD (g := fun _ => 0) (f := b) (by intro i; simp) (sv_conj hb) h2 hZ hW
  obtain ⟨x, a, q, e, d0', q', d2', d3', S⟩ := exists_sol h hD h2 sz sw
  have hx' : k.IsX x (a - 0) (a - (a - e)) q (d0' - d2') (d0' - d3') q' := by rw [sub_zero, sub_sub_cancel]; exact S.x
  obtain ⟨r1, r2, r3⟩ := rowsG_of_main h S.z S.w hx' (gr := 0) (gi := 0) (g2 := 0) (g3 := 0) (fr := br) (fi := bi) (f2 := b2) (f3 := b3)
    (by rw [hZ]; push_cast; ring) (by rw [hZ]; push_cast; ring) (by rw [hZ]; push_cast; ring) (by rw [hW, hb.h0]; push_cast; ring) (by rw [hW, hb.h2]; push_cast; ring)
    (by rw [hW, hb.h3]; push_cast; ring)
  have hM : k.M ≠ 0 := (M_pos k).ne'
  have e1 : 2 * a + k.m * 0 + k.n * (a - e) = 0 := by
    apply mul_left_cancel₀ hM; rw [r1]; ring
  rw [e1, sub_zero] at r3
  exact ⟨x, a, q, e, d0', q', d2', d3', S, by linear_combination e1, r2, r3⟩

variable {K : KT} {xi : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} {g : SForm ℝ} {c : SCol ℝ} {n : SFr ℝ}
  {m0 cc cc' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

/-- the first solution in the numbers of the program -/
structure Fst (K : KT) (cc cc' θ : ℝ) (dz dw : Fin 4 → ℂ) (e : SSo ℝ) (d : SDi ℝ) (Sp : ℝ) (x : KD.Vec) (a q e' d0' q' d2' d3' : ℝ) : Prop where
  S : Sol K.toKD cc cc' dz dw x a q e' d0' q' d2' d3'
  v : VEq x θ e.e01 e.r2 e.j2 e.r3 e.j3 e.e23
  a_ : a = θ * d.a_
  b_ : e' = θ * d.b_
  q : q = θ * d.q
  a1 : d0' - d2' = θ * d.a1
  b1 : d0' - d3' = θ * d.b1
  q1 : q' = θ * d.q1
  /-- the total of `dw` -/
  tot : 2 * d0' + K.m * d2' + K.n * d3' = θ * (e.la * Sp)

/-- **the full proof's first solution is `theta` times the numbers of the stages `so`, `di`** -/
theorem first_full (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (hD : K.toKD.D3 ≠ 0) {sc cr ci c2 c3 θ : ℝ} {ph : SPhi ℝ} {e : SSo ℝ} {d : SDi ℝ}
    (ep : Ephi q a cr c2 c3 ph) (ee : Eso sc q f j c ph n e) (ed : Edi e.e01 e.r2 e.j2 e.r3 e.j3 q l f j a n d) {dz dw b : Fin 4 → ℂ}
    (hb : SV K.toKD m0 (cc' * (θ * K.toKD.M * e.la * cr)) (cc' * (θ * K.toKD.M * e.la * ci)) (cc' * (θ * K.toKD.M * e.la * c2)) (cc' * (θ * K.toKD.M * e.la * c3)) b)
    (h2 : dz 2 = 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = b i) :
    ∃ (x : KD.Vec) (a q e' d0' q' d2' d3' : ℝ), Fst K cc cc' θ dz dw e d (2 * cr + K.m * c2 + K.n * c3) x a q e' d0' q' d2' d3' := by
  obtain ⟨x, a', q', e', d0', p', d2', d3', T, h1, h3, h4⟩ := first_sol h hD hb h2 hZ hW
  have hM : K.toKD.M ≠ 0 := (M_pos K.toKD).ne'
  have tot : 2 * d0' + K.m * d2' + K.n * d3' = θ * (e.la * (2 * cr + K.m * c2 + K.n * c3)) := by
    apply mul_left_cancel₀ hM; rw [h3]; ring
  rw [tot] at h4
  have f2 : θ * K.toKD.M * e.la * c2 - θ * (e.la * (2 * cr + K.m * c2 + K.n * c3)) = θ * (e.la * (K.toKD.M * c2 - (2 * cr + K.m * c2 + K.n * c3))) := by ring
  have f3 : θ * K.toKD.M * e.la * c3 - θ * (e.la * (2 * cr + K.m * c2 + K.n * c3)) = θ * (e.la * (K.toKD.M * c3 - (2 * cr + K.m * c2 + K.n * c3))) := by ring
  rw [f2, f3] at h4
  have v := first_prog S hD ee (F2 := K.toKD.M * c2 - (2 * cr + K.m * c2 + K.n * c3)) (F3 := K.toKD.M * c3 - (2 * cr + K.m * c2 + K.n * c3))
    (by rw [ep.a_, ep.S, S.pA.M, S.pA.m, S.pA.n, S.hq.B3]) (by rw [ep.b_, ep.S, S.pA.M, S.pA.m, S.pA.n, S.hq.B2]) T.x h4
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := disp_prog S ed T.x v h1
  exact ⟨x, a', q', e', d0', p', d2', d3', T, v, w1, w2, w3, w4, w5, w6, tot⟩

/-! ### the cubic number in the program -/

theorem hre_smul (θ r j R L pr pi : ℝ) : hre (θ * r) (θ * j) R L pr pi = θ ^ 3 * hre r j R L pr pi := by unfold hre; ring

theorem A3_prog (S : St K xi q l f j a r g c n) {cr ci c2 c3 θ : ℝ} {e : SSo ℝ} {d : SDi ℝ} {z : SCu ℝ} (ed : Edi e.e01 e.r2 e.j2 e.r3 e.j3 q l f j a n d)
    (ez : Ecu cr ci c2 c3 q l f a r n e d z) : A3 K.toKD (θ * e.e01) (θ * e.r2) (θ * e.j2) (θ * e.r3) (θ * e.j3) (θ * e.e23) = θ ^ 3 * z.A := by
  have T2 : d.TL2 = KD.k5i K.a2 K.b2 := by rw [ed.TL2, S.hq.T]; exact S.hl.L2
  have T3 : d.TL3 = KD.k5i K.a3 K.b3 := by rw [ed.TL3, S.hq.T]; exact S.hl.L3
  unfold A3
  rw [hre_smul, hre_smul, ez.A, ez.c01, ez.c23, ez.h2r, ez.h3r, ez.g2r, ez.g2i, ez.g3r, ez.g3i, T2, T3, S.hl.R2, S.hl.R3, S.pN.ip8, S.pN.ga8, S.pN.p2r, S.pN.p2i, S.pN.p3r, S.pN.p3i, S.pA.m, S.pA.n]
  unfold hre
  ring

theorem B3_prog (S : St K xi q l f j a r g c n) {cr ci c2 c3 θ : ℝ} {e : SSo ℝ} {d : SDi ℝ} {z : SCu ℝ} (ez : Ecu cr ci c2 c3 q l f a r n e d z) :
    B3 K.toKD (θ * e.e01) (θ * e.r2) (θ * e.j2) (θ * e.r3) (θ * e.j3) (θ * e.e23) (θ * d.a_) (θ * d.b_) (θ * d.q) (θ * d.a1) (θ * d.b1) (θ * d.q1) = θ ^ 3 * z.B := by
  unfold B3
  rw [ez.B, ez.w2r, ez.w2i, ez.w3r, ez.w3i, S.pA.m, S.pA.n]
  ring

theorem L3_prog (S : St K xi q l f j a r g c n) {cr ci c2 c3 θ κ : ℝ} {e : SSo ℝ} {d : SDi ℝ} {z : SCu ℝ} (ez : Ecu cr ci c2 c3 q l f a r n e d z) :
    L3 K (κ * cr) (κ * ci) (κ * c3) (θ * d.a_) (θ * d.b_) (θ * d.q) = κ * θ ^ 2 * z.L := by
  have h3 : a.z3⁻¹ = K.y3 ^ 2 := by rw [S.pA.z3]; exact inv_eq_of_mul_eq_one_left K.hy3s
  unfold L3
  rw [ez.L, ez.zr, ez.zi, ez.yr, ez.yi, ez.dd, h3, S.pR.R, S.pR.J, S.pA.n]
  ring

/-- **the cubic number of the full proof in the program** -/
theorem K0_prog (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (hD : K.toKD.D3 ≠ 0) {sc cr ci c2 c3 θ : ℝ} {ph : SPhi ℝ} {e : SSo ℝ} {d : SDi ℝ} {z : SCu ℝ}
    (ep : Ephi q a cr c2 c3 ph) (ee : Eso sc q f j c ph n e) (ed : Edi e.e01 e.r2 e.j2 e.r3 e.j3 q l f j a n d) (ez : Ecu cr ci c2 c3 q l f a r n e d z) {dz dw b : Fin 4 → ℂ}
    (hb : SV K.toKD m0 (cc' * (θ * K.toKD.M * e.la * cr)) (cc' * (θ * K.toKD.M * e.la * ci)) (cc' * (θ * K.toKD.M * e.la * c2)) (cc' * (θ * K.toKD.M * e.la * c3)) b)
    (h2 : dz 2 = 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = b i) :
    36 * K.toKD.K * K.toKD.M ^ 2 * (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P).re = θ ^ 3 * s ^ 5 * z.Th := by
  obtain ⟨x, a', q', e', d0', p', d2', d3', T⟩ := first_full S h hD ep ee ed hb h2 hZ hW
  have h1 := t3_real h T.S.z T.S.w T.S.x hb
  rw [T.v.e01, T.v.r02, T.v.j02, T.v.r03, T.v.j03, T.v.e23, T.a_, T.b_, T.q, T.a1, T.b1, T.q1, A3_prog S ed ez, B3_prog S ez] at h1
  have e1 : ∀ t, cc' * (θ * K.toKD.M * e.la * t) = cc' * θ * K.toKD.M * e.la * t := fun t => by ring
  rw [e1, e1, e1, L3_prog S ez] at h1
  have hq3 : s ^ 3 = m0 * K.toKD.M := h.hq3
  have hcc := h.hcc
  have hs := h.hq.ne'
  apply mul_left_cancel₀ hs
  rw [ez.Th, S.pF.K, S.pA.M]
  obtain ⟨t, ht⟩ : ∃ t, t = (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P).re := ⟨_, rfl⟩
  rw [← ht] at h1 ⊢
  linear_combination (36 * K.toKD.M ^ 2) * h1 + (θ ^ 3 * (10 * K.toKD.K * z.A + 54 * z.B) * (s ^ 3 + m0 * K.toKD.M)) * hq3 -
    (81 / 2 * θ ^ 3 * s * m0 * K.toKD.M ^ 3 * e.la * z.L) * hcc - (81 / 2 * θ ^ 3 * s ^ 3 * K.toKD.M ^ 2 * e.la * z.L) * hq3

end KSB

#print axioms KSB.first_full
#print axioms KSB.K0_prog

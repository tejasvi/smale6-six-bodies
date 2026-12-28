import T4C

set_option autoImplicit false

/-!
# T4E.lean: the four terms of the order four condition, `t4_false`

With `kap = c' theta M la`: `pT q1 = 2 m0^2 c kap^2 t1`, `q2b = m0 kap c c' theta t2`, `q2a = m0 kap M theta t3`, `s q4 = m0^2 theta^4 / 16 t4`.
For `la < 0`, `t1, t2, t3 < 0 < t4` all four terms of `t4N` are negative.
-/

namespace KST.Ty

open KSM KS KSB KSL

variable {K : KT} {xi : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} {g : SForm ℝ} {c : SCol ℝ} {n : SFr ℝ}
  {m0 cc cc' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}
  {cr ci c2 c3 θ κ : ℝ} {e : SSo ℝ} {d hh : SDi ℝ} {t yr : SRa ℝ} {z : SCu ℝ} {b' : SSe ℝ} {o : ST4 ℝ} {dz dw ez ew b : Fin 4 → ℂ}

/-! ### the first solution in the numbers of the stage `t4` -/

theorem n1_of (S : St K xi q l f j a r g c n) (eo : Et4 cr ci c2 c3 q f j a n e z d t b' hh yr o) (ez : Ecu cr ci c2 c3 q l f a r n e d z) {x : KD.Vec} {a1 p e1 d0' p' d2' d3' : ℝ}
    (T : Fst K cc cc' θ dz dw e d (2 * cr + K.m * c2 + K.n * c3) x a1 p e1 d0' p' d2' d3') : N1 K cc cc' θ dz dw d z.dd o.e0 o.dw2 o.dw3 := by
  have hM : K.toKD.M = 2 + K.m + K.n := rfl
  have e0 : o.e0 = e.la * (2 * cr + K.m * c2 + K.n * c3) + K.m * d.a1 + K.n * d.b1 := by rw [eo.e0, eo.Sm, S.pA.m, S.pA.n]
  have h0 : K.toKD.M * d0' = θ * o.e0 := by rw [e0, hM]; linear_combination T.tot + K.m * T.a1 + K.n * T.b1
  have h2 : K.toKD.M * d2' = θ * o.dw2 := by rw [eo.dw2, S.pA.M]; linear_combination h0 - K.toKD.M * T.a1
  have h3 : K.toKD.M * d3' = θ * o.dw3 := by rw [eo.dw3, S.pA.M]; linear_combination h0 - K.toKD.M * T.b1
  have h0C : (K.toKD.M : ℂ) * d0' = θ * o.e0 := by exact_mod_cast h0
  have h2C : (K.toKD.M : ℂ) * d2' = θ * o.dw2 := by exact_mod_cast h2
  have h3C : (K.toKD.M : ℂ) * d3' = θ * o.dw3 := by exact_mod_cast h3
  constructor
  · rw [T.S.z.h0, ← hM, T.a_, T.q]; unfold Cx; push_cast; ring
  · rw [T.S.z.h2]; push_cast; ring
  · rw [T.S.z.h3, ← hM, T.a_, T.b_, ez.dd]; push_cast; ring
  · rw [T.S.w.h0, ← hM, T.q1]; unfold Cx; push_cast; linear_combination (cc' : ℂ) * h0C
  · rw [T.S.w.h2, ← hM]; push_cast; linear_combination (cc' : ℂ) * h2C
  · rw [T.S.w.h3, ← hM]; push_cast; linear_combination (cc' : ℂ) * h3C

/-! ### terms 1, 2, 3 -/

theorem term1 (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (hb : Bf K m0 κ cr ci c2 c3 b) (eo : Et4 cr ci c2 c3 q f j a n e z d t b' hh yr o) :
    pT Z b * q1 b = ((2 * m0 ^ 2 * cc * κ ^ 2 * o.t1 : ℝ) : ℂ) := by
  have z0 : o.z0 = K.toKD.z0 := by rw [eo.z0, S.pA.m, S.pA.n, S.pJ.x2, S.pJ.x3]; unfold KD.z0; ring
  unfold pT q1
  rw [hb.h0, hb.h1, hb.h2, hb.h3, h.hZ0, h.hZ1, eo.t1, eo.Sm, z0, S.pA.M, S.pA.m, S.pA.n]
  unfold Cx; push_cast
  linear_combination (2 * (m0 : ℂ) ^ 2 * κ ^ 2 * cc * ci * K.toKD.M * (2 * cr + K.m * c2 + K.n * c3)) * Complex.I_sq

theorem term2 (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (hcz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i))
    (hcw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i)) (hb : Bf K m0 κ cr ci c2 c3 b) (eo : Et4 cr ci c2 c3 q f j a n e z d t b' hh yr o)
    (hN : N1 K cc cc' θ dz dw d z.dd o.e0 o.dw2 o.dw3) : q2b Z W b dz dw = ((m0 * κ * (cc * cc' * θ) * o.t2 : ℝ) : ℂ) := by
  have z0 : o.z0 = K.toKD.z0 := by rw [eo.z0, S.pA.m, S.pA.n, S.pJ.x2, S.pJ.x3]; unfold KD.z0; ring
  have w0 : o.w0 = K.toKD.w0 := by rw [eo.w0, S.pA.m, S.pA.n, S.pN.W2, S.pN.W3]; unfold KD.w0; ring
  have w3 : o.w3 = K.toKD.w3 := by rw [eo.w3, w0, S.pA.M, S.pN.W3]; unfold KD.w0 KD.w3 KD.M; ring
  have u0 : 2 * Z 0 * dw 0 - W 0 * dz 0 = ((cc * cc' * θ : ℝ) : ℂ) * Cx (2 * (K.toKD.z0 * o.e0 - K.toKD.M * (K.toKD.M * d.q1)) - (K.toKD.w0 * d.a_ - K.toKD.M * d.q) * K.toKD.M)
      (2 * (K.toKD.z0 * (K.toKD.M * d.q1) + K.toKD.M * o.e0) - (K.toKD.w0 * d.q + K.toKD.M * d.a_) * K.toKD.M) := by
    rw [hN.w0, hN.z0, h.hZ0, h.hW0]; unfold Cx; push_cast
    linear_combination ((cc : ℂ) * cc' * θ * (2 * K.toKD.M * (K.toKD.M * d.q1) - K.toKD.M * d.q * K.toKD.M)) * Complex.I_sq
  have v0 : b 0 * (2 * Z 0 * dw 0 - W 0 * dz 0) = ((m0 * κ * (cc * cc' * θ) : ℝ) : ℂ) * Cx o.A0r o.A0i := by
    rw [u0, hb.h0, eo.A0r, eo.A0i, z0, w0, S.pA.M, ← cx_mul]; push_cast; ring
  have v1 : b 1 * (2 * Z 1 * dw 1 - W 1 * dz 1) = ((m0 * κ * (cc * cc' * θ) : ℝ) : ℂ) * Cx o.A0r (-o.A0i) := by
    rw [← conj_val v0]
    have h1 := hcz 0
    have h2 := frame_Z h 0
    have h3 := hcw 0
    have h4 := frame_W h 0
    rw [s01_0] at h1 h2 h3 h4
    rw [map_mul, map_sub, map_mul, map_mul, map_mul, map_ofNat, ← h1, ← h2, ← h3, ← h4, hb.h0, hb.h1, map_mul, Complex.conj_ofReal, cx_conj]
  unfold q2b
  rw [v0, v1, hb.h2, hb.h3, hN.z2, hN.z3, hN.w2, hN.w3, h.hZ2, h.hZ3, h.hW3, eo.t2, w3, S.pA.m, S.pA.n, S.pA.M, S.pA.z2, S.pA.z3]
  unfold Cx; push_cast; ring

theorem term3 (S : St K xi q l f j a r g c n) {i3 : ℝ} (hB : Bt K m0 κ θ Z b dz d z b' i3) (eo : Et4 cr ci c2 c3 q f j a n e z d t b' hh yr o) :
    q2a Z b dz = ((m0 * κ * (K.toKD.M * θ) * o.t3 : ℝ) : ℂ) := by
  unfold q2a
  rw [hB.h2, hB.h3, hB.c1, conj_val hB.h0, hB.h0, eo.t3, S.pA.n]
  unfold Cx; push_cast; ring

/-! ### term 4 -/

theorem cx_rmul (a b r : ℝ) : Cx a b * (r : ℂ) = Cx (a * r) (b * r) := by unfold Cx; push_cast; ring

theorem qt_neg (Z W P a b e f : ℂ) : qtP (-Z) (-W) P (-a) (-b) (-e) (-f) = qtP Z W P a b e f := by unfold qtP; rw [neg_div_neg_eq, neg_div_neg_eq, neg_div_neg_eq, neg_div_neg_eq]

/-- the pair terms of `q4` -/
noncomputable abbrev t4p (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (dz dw ez ew : Fin 4 → ℂ) (i j : Fin 4) : ℂ :=
  qtP (Z i - Z j) (W i - W j) (P i j) (dz i - dz j) (dw i - dw j) (ez i - ez j) (ew i - ew j)

theorem pairsT (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (eo : Et4 cr ci c2 c3 q f j a n e z d t b' hh yr o)
    (rz : Rat θ Z dz t.r1 t.r2r t.r2i t.r3r t.r3i t.r4) (rw' : Rat θ W dw t.s1 t.s2r t.s2i t.s3r t.s3i t.s4)
    (rz' : Rat (θ ^ 2 / 8) Z ez yr.r1 yr.r2r yr.r2i yr.r3r yr.r3i yr.r4) (rw'' : Rat (θ ^ 2 / 8) W ew yr.s1 yr.s2r yr.s2i yr.s3r yr.s3i yr.s4) :
    (s : ℂ) * t4p Z W P dz dw ez ew 0 1 = ((θ ^ 4 / 16 : ℝ) : ℂ) * ((K.pi * o.X1 : ℝ) : ℂ) ∧
      (s : ℂ) * t4p Z W P dz dw ez ew 0 2 = ((θ ^ 4 / 16 : ℝ) : ℂ) * Cx o.X2r o.X2i ∧
      (s : ℂ) * t4p Z W P dz dw ez ew 0 3 = ((θ ^ 4 / 16 : ℝ) : ℂ) * Cx o.X3r o.X3i ∧
      (s : ℂ) * t4p Z W P dz dw ez ew 2 3 = ((θ ^ 4 / 16 : ℝ) : ℂ) * ((K.g * o.X4 : ℝ) : ℂ) := by
  have hP := pairs_of h
  have k2 : K.a2 * (K.T * K.toKD.ta) = K.b2 := by linear_combination ta_mul S.a2
  have k3 : K.a3 * (K.T * K.toKD.tb) = K.b3 := by linear_combination tb_mul S.a3
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold t4p
    rw [qt_pair hP.h01 rz.h01 rw'.h01 rz'.h01 rw''.h01, eo.X1]
    unfold qX; push_cast; ring
  · unfold t4p
    rw [qt_pair hP.h02 rz.h02 rw'.h02 rz'.h02 rw''.h02, eo.X2r, eo.X2i, S.hq.a2, S.hq.T, S.pN.t2, k2]
    change _ * (Cx K.a2 K.b2 * _) = _
    unfold qX
    simp only [cx_mul, cx_smul, cx_rmul, cx_add, cx_sub]
  · unfold t4p
    rw [qt_pair hP.h03 rz.h03 rw'.h03 rz'.h03 rw''.h03, eo.X3r, eo.X3i, S.hq.a3, S.hq.T, S.pN.t3_, k3]
    change _ * (Cx K.a3 K.b3 * _) = _
    unfold qX
    simp only [cx_mul, cx_smul, cx_rmul, cx_add, cx_sub]
  · unfold t4p
    rw [qt_pair hP.h23 rz.h23 rw'.h23 rz'.h23 rw''.h23, eo.X4]
    unfold qX; push_cast; ring

theorem t4p_conj (h : Frame K.toKD m0 cc cc' s Z W P) (hz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i)) (hw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i))
    (hz' : ∀ i, ez (Equiv.swap 0 1 i) = starRingEnd ℂ (ez i)) (hw' : ∀ i, ew (Equiv.swap 0 1 i) = starRingEnd ℂ (ew i)) (i j : Fin 4) (hij : i ≠ j) :
    starRingEnd ℂ (t4p Z W P dz dw ez ew i j) = t4p Z W P dz dw ez ew (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  unfold t4p; rw [qt_conj]; simp only [map_sub, ← frame_Z h, ← frame_W h, ← hz, ← hw, ← hz', ← hw', ← frame_P h i j hij]

/-- the sum of the pair terms -/
theorem g4_val (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (eo : Et4 cr ci c2 c3 q f j a n e z d t b' hh yr o)
    (hz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i)) (hw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i))
    (hz' : ∀ i, ez (Equiv.swap 0 1 i) = starRingEnd ℂ (ez i)) (hw' : ∀ i, ew (Equiv.swap 0 1 i) = starRingEnd ℂ (ew i))
    (rz : Rat θ Z dz t.r1 t.r2r t.r2i t.r3r t.r3i t.r4) (rw' : Rat θ W dw t.s1 t.s2r t.s2i t.s3r t.s3i t.s4)
    (rz' : Rat (θ ^ 2 / 8) Z ez yr.r1 yr.r2r yr.r2i yr.r3r yr.r3i yr.r4) (rw'' : Rat (θ ^ 2 / 8) W ew yr.s1 yr.s2r yr.s2i yr.s3r yr.s3i yr.s4) :
    (s : ℂ) * g4 ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw ez ew = ((m0 ^ 2 * (θ ^ 4 / 16) * o.g4 : ℝ) : ℂ) := by
  obtain ⟨p01, p02, p03, p23⟩ := pairsT S h eo rz rw' rz' rw''
  have p12 : (s : ℂ) * t4p Z W P dz dw ez ew 1 2 = ((θ ^ 4 / 16 : ℝ) : ℂ) * Cx o.X2r (-o.X2i) := by
    have h1 := conj_val p02
    rwa [map_mul, Complex.conj_ofReal, t4p_conj h hz hw hz' hw' 0 2 (by decide), s01_0, s01_2] at h1
  have p13 : (s : ℂ) * t4p Z W P dz dw ez ew 1 3 = ((θ ^ 4 / 16 : ℝ) : ℂ) * Cx o.X3r (-o.X3i) := by
    have h1 := conj_val p03
    rwa [map_mul, Complex.conj_ofReal, t4p_conj h hz hw hz' hw' 0 3 (by decide), s01_0, s01_3] at h1
  have e1 : o.pi = K.pi := by rw [eo.pi, S.pF.iq, abs_of_pos S.hp]; ring
  have e2 : o.gi = K.g := by rw [eo.gi, S.pN.ga, inv_inv]
  have hg : o.g4 = K.pi * o.X1 + 2 * (K.m * o.X2r) + 2 * (K.n * o.X3r) + K.m * K.n * (K.g * o.X4) := by rw [eo.g4, e1, e2, S.pA.m, S.pA.n]
  have hd : g4 ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw ez ew =
      (m0 : ℂ) * (m0 : ℂ) * t4p Z W P dz dw ez ew 0 1 + (m0 : ℂ) * ((m0 * K.m : ℝ) : ℂ) * t4p Z W P dz dw ez ew 0 2 + (m0 : ℂ) * ((m0 * K.n : ℝ) : ℂ) * t4p Z W P dz dw ez ew 0 3 +
        (m0 : ℂ) * ((m0 * K.m : ℝ) : ℂ) * t4p Z W P dz dw ez ew 1 2 + (m0 : ℂ) * ((m0 * K.n : ℝ) : ℂ) * t4p Z W P dz dw ez ew 1 3 +
        ((m0 * K.m : ℝ) : ℂ) * ((m0 * K.n : ℝ) : ℂ) * t4p Z W P dz dw ez ew 2 3 := rfl
  rw [hd, hg]
  unfold Cx at p02 p03 p12 p13
  push_cast at p01 p02 p03 p12 p13 p23 ⊢
  linear_combination (m0 : ℂ) ^ 2 * p01 + ((m0 : ℂ) ^ 2 * K.m) * (p02 + p12) + ((m0 : ℂ) ^ 2 * K.n) * (p03 + p13) + ((m0 : ℂ) ^ 2 * K.m * K.n) * p23

theorem term4 (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (eo : Et4 cr ci c2 c3 q f j a n e z d t b' hh yr o)
    (es : Ese cr ci c2 c3 q f j a n e d t z b') (hκ : κ = cc' * (θ * K.toKD.M * e.la)) (hB : Bt K m0 κ θ Z b dz d z b' o.i3)
    (hN : N1 K cc cc' θ dz dw d z.dd o.e0 o.dw2 o.dw3)
    (hz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i)) (hw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i))
    {d0 p d3 d0' p' d2' d3' : ℝ} (hN' : N2 K cc cc' (θ ^ 2 / 8) ez ew hh d0 p d3 d0' p' d2' d3')
    (rz : Rat θ Z dz t.r1 t.r2r t.r2i t.r3r t.r3i t.r4) (rw' : Rat θ W dw t.s1 t.s2r t.s2i t.s3r t.s3i t.s4)
    (rz' : Rat (θ ^ 2 / 8) Z ez yr.r1 yr.r2r yr.r2i yr.r3r yr.r3i yr.r4) (rw'' : Rat (θ ^ 2 / 8) W ew yr.s1 yr.s2r yr.s2i yr.s3r yr.s3i yr.s4) :
    (s : ℂ) * q4 ![m0, m0, m0 * K.m, m0 * K.n] Z W P b dz dw ez ew = ((m0 ^ 2 * (θ ^ 4 / 16) * o.t4 : ℝ) : ℂ) := by
  have hM : K.toKD.M = 2 + K.m + K.n := rfl
  have hz' := halfD_cs hN'.z
  have hw' := halfD_cs hN'.w
  have G := g4_val S h eo hz hw hz' hw' rz rw' rz' rw''
  have hn := Z_ne h
  have zz : ∀ (v : Fin 4 → ℂ) (k : Fin 4), Z k * (v k / Z k) = v k := fun v k => by rw [mul_comm, div_mul_cancel₀ _ (hn k)]
  have za : ∀ k, b k * Z k * (dz k / Z k) * (ez k / Z k) = b k * (dz k / Z k) * ez k := fun k => by
    linear_combination (b k * (dz k / Z k)) * zz ez k
  have zb : ∀ k, b k * Z k * (dz k / Z k) ^ 3 = b k * (dz k / Z k) * (dz k * (dz k / Z k)) := fun k => by
    linear_combination (b k * (dz k / Z k) ^ 2) * zz dz k
  -- the second solution
  have a0 : d0 = θ ^ 2 / 8 * hh.a_ := by have := hN'.a_; rwa [sub_zero] at this
  have a3 : d3 = θ ^ 2 / 8 * o.hd := by rw [eo.hd]; linear_combination a0 - hN'.b_
  have E0 : ez 0 = ((cc * K.toKD.M * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx hh.a_ hh.q := by rw [hN'.z.h0, ← hM, a0, hN'.q]; unfold Cx; push_cast; ring
  have E3 : ez 3 = ((cc * K.toKD.M * (θ ^ 2 / 8) * o.hd : ℝ) : ℂ) := by rw [hN'.z.h3, ← hM, a3]; push_cast; ring
  -- the two sums
  have s0 : b 0 * (dz 0 / Z 0) * ez 0 = ((m0 * κ * cc * K.toKD.M ^ 2 * (θ ^ 3 / 8) : ℝ) : ℂ) * Cx o.D0r o.D0i := by
    rw [hB.h0, E0, eo.D0r, eo.D0i, ← cx_mul]; push_cast; ring
  have s1 : b 1 * (dz 1 / Z 1) * ez 1 = starRingEnd ℂ (b 0 * (dz 0 / Z 0) * ez 0) := by
    have h1 := hz' 0
    rw [s01_0] at h1
    rw [hB.c1, h1, ← map_mul]
  have w0 : b 0 * (dz 0 / Z 0) * (dz 0 * (dz 0 / Z 0)) = ((m0 * κ * cc * K.toKD.M ^ 3 * θ ^ 3 : ℝ) : ℂ) * Cx o.U0r o.U0i := by
    have h1 : Cx o.U0r o.U0i = Cx b'.b0r b'.b0i * ((Cx d.a_ d.q * Cx d.a_ d.q) * Cx z.yr z.yi) := by rw [cx_mul, cx_mul, cx_mul, eo.U0r, eo.U0i]
    rw [hB.h0, hB.q0, hN.z0, h1]; push_cast; ring
  have w1 : b 1 * (dz 1 / Z 1) * (dz 1 * (dz 1 / Z 1)) = starRingEnd ℂ (b 0 * (dz 0 / Z 0) * (dz 0 * (dz 0 / Z 0))) := by
    have h1 := hz 0
    have h2 := frame_Z h 0
    rw [s01_0] at h1 h2
    rw [hB.c1, map_mul _ (b 0 * (dz 0 / Z 0)), map_mul _ (dz 0), map_div₀, ← h1, ← h2]
  have A : b 0 * Z 0 * (dz 0 / Z 0) * (ez 0 / Z 0) + b 1 * Z 1 * (dz 1 / Z 1) * (ez 1 / Z 1) + b 2 * Z 2 * (dz 2 / Z 2) * (ez 2 / Z 2) + b 3 * Z 3 * (dz 3 / Z 3) * (ez 3 / Z 3) =
      ((m0 * κ * cc * K.toKD.M ^ 2 * (θ ^ 3 / 8) * o.s1 : ℝ) : ℂ) := by
    rw [za, za, za, za, s1, conj_val s0, s0, hB.h2, hB.h3, E3, eo.s1, S.pA.n]
    unfold Cx; push_cast; ring
  have B : b 0 * Z 0 * (dz 0 / Z 0) ^ 3 + b 1 * Z 1 * (dz 1 / Z 1) ^ 3 + b 2 * Z 2 * (dz 2 / Z 2) ^ 3 + b 3 * Z 3 * (dz 3 / Z 3) ^ 3 =
      ((m0 * κ * cc * K.toKD.M ^ 3 * θ ^ 3 * o.s2 : ℝ) : ℂ) := by
    rw [zb, zb, zb, zb, w1, conj_val w0, w0, hB.h2, hB.h3, hB.q3, hN.z3, eo.s2, S.pA.n]
    unfold Cx; push_cast; ring
  -- the constants
  have hK := K.toKD.K_pos.ne'
  have hka : K.toKD.K * q.ka = 1 := S.pG.Kka
  have hs3 : s ^ 3 = m0 * K.toKD.M := h.hq3
  have hcc := h.hcc
  have LK : o.LK = e.la * K.toKD.M * K.toKD.M * q.ka := by rw [eo.LK, es.LM, S.pA.M]
  have k1 : s * (m0 * κ * cc * K.toKD.M ^ 2) = -(m0 ^ 2 * θ * o.LK) := by
    rw [LK, hκ]
    linear_combination -(s * m0 * cc * cc' * θ * K.toKD.M ^ 3 * e.la) * hka + (s * m0 * θ * K.toKD.M * e.la * q.ka) * hcc - (m0 * θ * K.toKD.M * e.la * q.ka) * hs3
  have key : s * (3 / 2 * (m0 * κ * cc * K.toKD.M ^ 2 * (θ ^ 3 / 8) * o.s1) - 5 / 4 * (m0 * κ * cc * K.toKD.M ^ 3 * θ ^ 3 * o.s2)) - 1 / 2 * (m0 ^ 2 * (θ ^ 4 / 16) * o.g4) =
      m0 ^ 2 * (θ ^ 4 / 16) * o.t4 := by
    rw [eo.t4, S.pA.M]
    linear_combination (3 / 16 * θ ^ 3 * o.s1 - 5 / 4 * K.toKD.M * θ ^ 3 * o.s2) * k1
  unfold q4
  rw [A, B, ← key]
  push_cast at G ⊢
  linear_combination -(1 / 2) * G

/-! ### the end -/

/-- **the four signs of the program contradict the order four condition** -/
theorem t4_false (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (hD : K.toKD.D3 ≠ 0) {sc : ℝ} {ph : SPhi ℝ} {y : SLi ℝ}
    (ep : Ephi q a cr c2 c3 ph) (ee : Eso sc q f j c ph n e) (ed : Edi e.e01 e.r2 e.j2 e.r3 e.j3 q l f j a n d) (ez' : Ecu cr ci c2 c3 q l f a r n e d z)
    (er : Era j n d t) (es : Ese cr ci c2 c3 q f j a n e d t z b') (el : Eli b'.f2 b'.f3 b'.f0 b'.g2 b'.g3 q l f j a g n d y)
    (eh : Edi y.e01 y.r2 y.j2 y.r3 y.j3 q l f j a n hh) (er' : Era j n hh yr) (eo : Et4 cr ci c2 c3 q f j a n e z d t b' hh yr o)
    (hb : SV K.toKD m0 (cc' * (θ * K.toKD.M * e.la * cr)) (cc' * (θ * K.toKD.M * e.la * ci)) (cc' * (θ * K.toKD.M * e.la * c2)) (cc' * (θ * K.toKD.M * e.la * c3)) b)
    (hθ : θ ≠ 0) (hla : e.la < 0) (h1 : o.t1 < 0) (h2 : o.t2 < 0) (h3 : o.t3 < 0) (h4 : 0 < o.t4) : ¬ T4S ![m0, m0, m0 * K.m, m0 * K.n] Z W P b := by
  rintro ⟨ca, cb, cd, hca, hcb, hcd, H⟩
  obtain ⟨dz, dw, ez, ew, z2, z2', hZ, hW, hZ', hW', hT⟩ := H 2
  obtain ⟨x, a1, p, e1, d0', p', d2', d3', T⟩ := first_full S h hD ep ee ed hb z2 hZ hW
  have hcz := halfD_cs T.S.z
  have hcw := halfD_cs T.S.w
  have hB := bf_of hb
  have hN := n1_of S eo ez' T
  have hBt := bt_of S h hcz hB hN ez' es
  rw [← eo.i3] at hBt
  obtain ⟨rz, rw'⟩ := ra_prog S h er T.S.z T.S.w (by rw [sub_zero]; exact T.a_) (by rw [sub_sub_cancel]; exact T.b_) T.q T.a1 T.b1 T.q1
  have T2 : d.TL2 = KD.k5i K.a2 K.b2 := by rw [ed.TL2, S.hq.T]; exact S.hl.L2
  have T3 : d.TL3 = KD.k5i K.a3 K.b3 := by rw [ed.TL3, S.hq.T]; exact S.hl.L3
  obtain ⟨gr, gi, fr, R⟩ := row2 S h hcz hcw rfl hBt es rz rw'
  obtain ⟨e0, ep', e3, e0', ep'', e2', e3', hN'⟩ := second_full S h hD T2 T3 hcz hcw (sv_conj hb) R el eh z2' hZ' hW'
  obtain ⟨rz', rw''⟩ := ra_prog S h er' hN'.z hN'.w hN'.a_ hN'.b_ hN'.q hN'.a1 hN'.b1 hN'.q1
  have t1 := term1 S h hB eo
  have t2 := term2 S h hcz hcw hB eo hN
  have t3 := term3 S hBt eo
  have t4 := term4 S h eo es rfl hBt hN hcz hcw hN' rz rw' rz' rw''
  have hM : 0 < K.toKD.M := M_pos K.toKD
  have hs := h.hq
  have hm0 := h.hm0
  have hc := h.hc
  have hc' := h.hc'
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = cc' * (θ * K.toKD.M * e.la) := ⟨_, rfl⟩
  rw [← hκ] at t1 t2 t3
  have hsum : s * (2 * m0 ^ 2 * cc * κ ^ 2 * o.t1) - ca * (s * (m0 * κ * (cc * cc' * θ) * o.t2)) + cb * (s * (m0 * κ * (K.toKD.M * θ) * o.t3)) - cd * (m0 ^ 2 * (θ ^ 4 / 16) * o.t4) = 0 := by
    apply Complex.ofReal_injective
    unfold t4N at hT
    rw [t1, t2, t3] at hT
    push_cast at hT t4 ⊢
    linear_combination (s : ℂ) * hT + (cd : ℂ) * t4
  have hla' : e.la ≠ 0 := hla.ne
  have p1 : 0 < cc' * e.la := mul_pos_of_neg_of_neg hc' hla
  have p2 : 0 < θ ^ 2 := by positivity
  have p3 : 0 < κ * θ := by
    have : κ * θ = cc' * e.la * (θ ^ 2 * K.toKD.M) := by rw [hκ]; ring
    rw [this]; exact mul_pos p1 (mul_pos p2 hM)
  have p4 : κ ≠ 0 := by intro h0; rw [h0, zero_mul] at p3; exact lt_irrefl 0 p3
  have q1' : s * (2 * m0 ^ 2 * cc * κ ^ 2 * o.t1) < 0 := by
    have : s * (2 * m0 ^ 2 * cc * κ ^ 2 * o.t1) = (s * (2 * m0 ^ 2 * cc * κ ^ 2)) * o.t1 := by ring
    rw [this]; exact mul_neg_of_pos_of_neg (by positivity) h1
  have q2' : 0 < ca * (s * (m0 * κ * (cc * cc' * θ) * o.t2)) := by
    have : ca * (s * (m0 * κ * (cc * cc' * θ) * o.t2)) = (ca * s * m0 * cc * (κ * θ)) * (cc' * o.t2) := by ring
    rw [this]; exact mul_pos (mul_pos (by positivity) p3) (mul_pos_of_neg_of_neg hc' h2)
  have q3' : cb * (s * (m0 * κ * (K.toKD.M * θ) * o.t3)) < 0 := by
    have : cb * (s * (m0 * κ * (K.toKD.M * θ) * o.t3)) = (cb * s * m0 * K.toKD.M * (κ * θ)) * o.t3 := by ring
    rw [this]; exact mul_neg_of_pos_of_neg (mul_pos (by positivity) p3) h3
  have q4' : 0 < cd * (m0 ^ 2 * (θ ^ 4 / 16) * o.t4) := by positivity
  linarith

end KST.Ty

#print axioms KST.Ty.t4_false

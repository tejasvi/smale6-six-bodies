import T4B

set_option autoImplicit false

/-!
# T4C.lean: the four terms of the order four condition in the numbers of the program

* `row2`: the forcing of the second solution in the frame. `second_full`: the full proof's second solution is `theta^2 / 8` times the numbers of the stages `li`, `di`.
* `term1` .. `term4`: with `kap = c' theta M la`:
  `pT q1 = 2 m0^2 c kap^2 t1`, `q2b = m0 kap c c' theta t2`, `q2a = m0 kap M theta t3`, `s q4 = m0^2 theta^4 / 16 t4`.
* `t4_false`: `la < 0`, `t1, t2, t3 < 0 < t4` contradict `T4S`.
-/

namespace KST.Ty

open KSM KS KSB KSL

variable {K : KT} {xi : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} {g : SForm ℝ} {c : SCol ℝ} {n : SFr ℝ}
  {m0 cc cc' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}
  {cr ci c2 c3 θ κ : ℝ} {e : SSo ℝ} {d : SDi ℝ} {t : SRa ℝ} {z : SCu ℝ} {b' : SSe ℝ} {dz dw ez ew b : Fin 4 → ℂ}

/-! ### conjugate symmetry -/

theorem halfD_cs {c M d0 p d2 d3 : ℝ} {dz : Fin 4 → ℂ} (h : HalfD c M d0 p d2 d3 dz) : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i) := by
  apply KSB.four
  · rw [s01_0, h.h0, h.h1]; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [s01_1, h.h0, h.h1]; simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [s01_2, h.h2]; simp only [map_mul, Complex.conj_ofReal]
  · rw [s01_3, h.h3]; simp only [map_mul, Complex.conj_ofReal]

theorem z2p_conj (h : Frame K.toKD m0 cc cc' s Z W P) (hz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i)) (hw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i))
    (i j : Fin 4) (hij : i ≠ j) : starRingEnd ℂ (z2p Z W P dz dw i j) = z2p Z W P dz dw (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  unfold z2p; rw [qz_conj]; simp only [map_sub, ← frame_Z h, ← frame_W h, ← hz, ← hw, ← frame_P h i j hij]

theorem w2p_conj (h : Frame K.toKD m0 cc cc' s Z W P) (hz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i)) (hw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i))
    (i j : Fin 4) (hij : i ≠ j) : starRingEnd ℂ (w2p Z W P dz dw i j) = w2p Z W P dz dw (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  unfold w2p; rw [qw_conj]; simp only [map_sub, ← frame_Z h, ← frame_W h, ← hz, ← hw, ← frame_P h i j hij]

/-- a value and its conjugate -/
theorem conj_val {x : ℂ} {v p i : ℝ} (h : x = (v : ℂ) * Cx p i) : starRingEnd ℂ x = (v : ℂ) * Cx p (-i) := by rw [h, map_mul, Complex.conj_ofReal, cx_conj]

/-! ### the forcing terms -/

/-- the forcing `m_k kap (cr + i ci, cr - i ci, c2, c3)` -/
structure Bf (K : KT) (m0 κ cr ci c2 c3 : ℝ) (b : Fin 4 → ℂ) : Prop where
  h0 : b 0 = ((m0 * κ : ℝ) : ℂ) * Cx cr ci
  h1 : b 1 = ((m0 * κ : ℝ) : ℂ) * Cx cr (-ci)
  h2 : b 2 = ((m0 * K.m * κ * c2 : ℝ) : ℂ)
  h3 : b 3 = ((m0 * K.n * κ * c3 : ℝ) : ℂ)

theorem bf_of {la : ℝ} (hb : SV K.toKD m0 (cc' * (θ * K.toKD.M * la * cr)) (cc' * (θ * K.toKD.M * la * ci)) (cc' * (θ * K.toKD.M * la * c2)) (cc' * (θ * K.toKD.M * la * c3)) b) :
    Bf K m0 (cc' * (θ * K.toKD.M * la)) cr ci c2 c3 b := by
  constructor
  · rw [hb.h0]; unfold Cx; push_cast; ring
  · rw [hb.h1]; unfold Cx; push_cast; ring
  · rw [hb.h2]; congr 1; ring
  · rw [hb.h3]; congr 1; ring

/-- the first solution, final form -/
structure N1 (K : KT) (cc cc' θ : ℝ) (dz dw : Fin 4 → ℂ) (d : SDi ℝ) (dd e0 dw2 dw3 : ℝ) : Prop where
  z0 : dz 0 = ((cc * K.toKD.M * θ : ℝ) : ℂ) * Cx d.a_ d.q
  z2 : dz 2 = 0
  z3 : dz 3 = ((cc * K.toKD.M * θ * dd : ℝ) : ℂ)
  w0 : dw 0 = ((cc' * θ : ℝ) : ℂ) * Cx e0 (K.toKD.M * d.q1)
  w2 : dw 2 = ((cc' * θ * dw2 : ℝ) : ℂ)
  w3 : dw 3 = ((cc' * θ * dw3 : ℝ) : ℂ)

/-- `(z0 + i M)^-1` -/
theorem y_inv (S : St K xi q l f j a r g c n) (ez : Ecu cr ci c2 c3 q l f a r n e d z) : Cx z.yr z.yi * Cx K.toKD.z0 K.toKD.M = 1 := by
  have h1 := KT_root K
  have e1 : z.yr = K.p ^ 2 - K.q ^ 2 := by rw [ez.yr, S.pR.R, S.pR.J]; ring
  have e2 : z.yi = 2 * K.p * K.q := by rw [ez.yi, S.pR.R, S.pR.J]; ring
  have h2 : Cx z.yr z.yi = ((K.p : ℂ) + (K.q : ℂ) * Complex.I) ^ 2 := by
    rw [e1, e2]; unfold Cx; push_cast; linear_combination -((K.q : ℂ) ^ 2) * Complex.I_sq
  rw [h2]; exact h1

theorem Z0_cx (h : Frame K.toKD m0 cc cc' s Z W P) : Z 0 = (cc : ℂ) * Cx K.toKD.z0 K.toKD.M := h.hZ0
theorem W0_cx (h : Frame K.toKD m0 cc cc' s Z W P) : W 0 = (cc' : ℂ) * Cx K.toKD.w0 K.toKD.M := h.hW0

/-- the numbers `dz_k / Z_k`, `b_k dz_k / Z_k` -/
structure Bt (K : KT) (m0 κ θ : ℝ) (Z b dz : Fin 4 → ℂ) (d : SDi ℝ) (z : SCu ℝ) (b' : SSe ℝ) (i3 : ℝ) : Prop where
  q0 : dz 0 / Z 0 = ((K.toKD.M * θ : ℝ) : ℂ) * (Cx d.a_ d.q * Cx z.yr z.yi)
  q3 : dz 3 / Z 3 = ((K.toKD.M * θ * i3 : ℝ) : ℂ)
  h0 : b 0 * (dz 0 / Z 0) = ((m0 * κ * (K.toKD.M * θ) : ℝ) : ℂ) * Cx b'.b0r b'.b0i
  h2 : b 2 * (dz 2 / Z 2) = 0
  h3 : b 3 * (dz 3 / Z 3) = ((m0 * K.n * κ * (K.toKD.M * θ) : ℝ) : ℂ) * (b'.b3 : ℂ)
  c1 : b 1 * (dz 1 / Z 1) = starRingEnd ℂ (b 0 * (dz 0 / Z 0))

theorem bt_of (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (hcz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i)) (hb : Bf K m0 κ cr ci c2 c3 b)
    {e0 dw2 dw3 : ℝ} (hN : N1 K cc cc' θ dz dw d z.dd e0 dw2 dw3) (ez : Ecu cr ci c2 c3 q l f a r n e d z) (es : Ese cr ci c2 c3 q f j a n e d t z b') :
    Bt K m0 κ θ Z b dz d z b' (z.dd * a.z3⁻¹) := by
  have hy := y_inv S ez
  have hn := Z_ne h
  have hz3 : (K.toKD.z3 : ℂ) * ((K.toKD.z3⁻¹ : ℝ) : ℂ) = 1 := by
    have h1 : K.toKD.z3 * K.toKD.z3⁻¹ = 1 := by
      apply mul_inv_cancel₀
      intro h0
      have h2 := K.hy3s
      rw [h0, mul_zero] at h2
      exact zero_ne_one h2
    exact_mod_cast h1
  have q0 : dz 0 / Z 0 = ((K.toKD.M * θ : ℝ) : ℂ) * (Cx d.a_ d.q * Cx z.yr z.yi) := by
    rw [div_eq_iff (hn 0), hN.z0, Z0_cx h]
    push_cast
    linear_combination -((cc : ℂ) * K.toKD.M * θ * Cx d.a_ d.q) * hy
  have q3 : dz 3 / Z 3 = ((K.toKD.M * θ * (z.dd * a.z3⁻¹) : ℝ) : ℂ) := by
    rw [div_eq_iff (hn 3), hN.z3, h.hZ3, S.pA.z3]
    push_cast at hz3 ⊢
    linear_combination -((cc : ℂ) * K.toKD.M * θ * z.dd) * hz3
  refine ⟨q0, q3, ?_, ?_, ?_, ?_⟩
  · rw [q0, hb.h0, es.b0r, es.b0i]
    have h1 : Cx cr ci * (Cx d.a_ d.q * Cx z.yr z.yi) = Cx (cr * (d.a_ * z.yr - d.q * z.yi) - ci * (d.a_ * z.yi + d.q * z.yr)) (cr * (d.a_ * z.yi + d.q * z.yr) + ci * (d.a_ * z.yr - d.q * z.yi)) := by
      rw [cx_mul, cx_mul]
    rw [← h1]; push_cast; ring
  · rw [hN.z2, zero_div, mul_zero]
  · rw [q3, hb.h3, es.b3]; push_cast; ring
  · have h1 := hcz 0
    have h2 := frame_Z h 0
    rw [s01_0] at h1 h2
    rw [map_mul, map_div₀, ← h1, ← h2, hb.h0, hb.h1, map_mul, Complex.conj_ofReal, cx_conj]

/-! ### the rows of the second solution -/

/-- the forcing of the second solution in the numbers of the stage `se`, `tau = theta^2 / 8` -/
structure Row2 (K : KT) (m0 cc cc' τ : ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (b dz dw : Fin 4 → ℂ) (b' : SSe ℝ) (gr gi fr : ℝ) : Prop where
  z0 : rhsZ2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw 0 = ((m0 * cc : ℝ) : ℂ) * ((gr : ℂ) + (gi : ℂ) * Complex.I)
  z2 : rhsZ2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw 2 = ((m0 * K.m * cc : ℝ) : ℂ) * ((τ * b'.g2 : ℝ) : ℂ)
  z3 : rhsZ2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw 3 = ((m0 * K.n * cc : ℝ) : ℂ) * ((τ * b'.g3 : ℝ) : ℂ)
  w0 : rhsW2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P b dz dw 0 = ((m0 * cc' : ℝ) : ℂ) * ((fr : ℂ) + ((τ * b'.f0 : ℝ) : ℂ) * Complex.I)
  w2 : rhsW2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P b dz dw 2 = ((m0 * K.m * cc' : ℝ) : ℂ) * ((τ * (b'.f2 + b'.Sf) : ℝ) : ℂ)
  w3 : rhsW2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P b dz dw 3 = ((m0 * K.n * cc' : ℝ) : ℂ) * ((τ * (b'.f3 + b'.Sf) : ℝ) : ℂ)
  sz : 2 * gr + K.m * (τ * b'.g2) + K.n * (τ * b'.g3) = 0
  sw : 2 * fr + K.m * (τ * (b'.f2 + b'.Sf)) + K.n * (τ * (b'.f3 + b'.Sf)) = K.toKD.M * (τ * b'.Sf)

theorem row2 (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (hcz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i))
    (hcw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i)) (hκ : κ = cc' * (θ * K.toKD.M * e.la)) {i3 : ℝ} (hB : Bt K m0 κ θ Z b dz d z b' i3)
    (es : Ese cr ci c2 c3 q f j a n e d t z b') (rz : Rat θ Z dz t.r1 t.r2r t.r2i t.r3r t.r3i t.r4) (rw' : Rat θ W dw t.s1 t.s2r t.s2i t.s3r t.s3i t.s4) :
    ∃ gr gi fr : ℝ, Row2 K m0 cc cc' (θ ^ 2 / 8) Z W P b dz dw b' gr gi fr := by
  obtain ⟨p01, p02, p03, p23⟩ := pairsZ S h es rz rw'
  obtain ⟨v01, v02, v03, v23⟩ := pairsW S h es rz rw'
  have p12 : (m0 : ℂ) * z2p Z W P dz dw 1 2 = ((cc * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx b'.G2r (-b'.G2i) := by
    have h1 := conj_val p02
    rwa [map_mul, Complex.conj_ofReal, z2p_conj h hcz hcw 0 2 (by decide), s01_0, s01_2] at h1
  have p13 : (m0 : ℂ) * z2p Z W P dz dw 1 3 = ((cc * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx b'.G3r (-b'.G3i) := by
    have h1 := conj_val p03
    rwa [map_mul, Complex.conj_ofReal, z2p_conj h hcz hcw 0 3 (by decide), s01_0, s01_3] at h1
  have v12 : (m0 : ℂ) * w2p Z W P dz dw 1 2 = ((cc' * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx b'.H2r (-b'.H2i) := by
    have h1 := conj_val v02
    rwa [map_mul, Complex.conj_ofReal, w2p_conj h hcz hcw 0 2 (by decide), s01_0, s01_2] at h1
  have v13 : (m0 : ℂ) * w2p Z W P dz dw 1 3 = ((cc' * (θ ^ 2 / 8) : ℝ) : ℂ) * Cx b'.H3r (-b'.H3i) := by
    have h1 := conj_val v03
    rwa [map_mul, Complex.conj_ofReal, w2p_conj h hcz hcw 0 3 (by decide), s01_0, s01_3] at h1
  have hs := h.hsym
  have g2 : b'.g2 = -2 * b'.G2r + K.n * b'.G4 := by rw [es.g2, S.pA.n]
  have g3 : b'.g3 = -2 * b'.G3r - K.m * b'.G4 := by rw [es.g3, S.pA.m]
  have f2 : b'.f2 + b'.Sf = -2 * b'.H2r + K.n * b'.H4 := by rw [es.f2, S.pA.n]; ring
  have f3 : b'.f3 + b'.Sf = -2 * b'.H3r - K.m * b'.H4 - K.toKD.M * b'.LM12 * b'.b3 := by rw [es.f3, S.pA.m, S.pA.M]; ring
  have f0 : b'.f0 = b'.H1 + K.m * b'.H2i + K.n * b'.H3i - K.toKD.M * b'.LM12 * b'.b0i := by rw [es.f0, S.pA.m, S.pA.n, S.pA.M]
  have hL : 3 / 2 * (κ * (K.toKD.M * θ)) = cc' * (θ ^ 2 / 8) * (K.toKD.M * b'.LM12) := by rw [hκ, es.LM12, es.LM, S.pA.M]; ring
  have hLC : 3 / 2 * ((κ : ℂ) * ((K.toKD.M : ℂ) * θ)) = cc' * ((θ : ℂ) ^ 2 / 8) * ((K.toKD.M : ℂ) * b'.LM12) := by
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) hL
    push_cast at h1; linear_combination h1
  obtain ⟨Gi, hGi⟩ : ∃ x : ℝ, x = 2 * (b'.p3 * (3 * (t.r1 * t.r1) + 6 * (t.r1 * t.s1) + 15 * (t.s1 * t.s1))) := ⟨_, rfl⟩
  rw [← hGi] at p01
  have hB0 := hB.h0
  have hB2 := hB.h2
  have hB3 := hB.h3
  refine ⟨θ ^ 2 / 8 * (K.m * b'.G2r + K.n * b'.G3r), θ ^ 2 / 8 * (Gi + K.m * b'.G2i + K.n * b'.G3i),
    θ ^ 2 / 8 * (K.m * b'.H2r + K.n * b'.H3r - K.toKD.M * b'.LM12 * b'.b0r), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rhsZ2_0]
    unfold Cx at p01 p02 p03
    push_cast at p01 p02 p03 ⊢
    linear_combination (m0 : ℂ) * p01 + ((m0 : ℂ) * K.m) * p02 + ((m0 : ℂ) * K.n) * p03
  · rw [rhsZ2_2 _ _ _ _ _ _ _ _ hs, g2]
    unfold Cx at p02 p12
    push_cast at p02 p12 p23 ⊢
    linear_combination -((m0 : ℂ) * K.m) * p02 - ((m0 : ℂ) * K.m) * p12 + ((m0 : ℂ) * K.m * K.n) * p23
  · rw [rhsZ2_3 _ _ _ _ _ _ _ _ hs, g3]
    unfold Cx at p03 p13
    push_cast at p03 p13 p23 ⊢
    linear_combination -((m0 : ℂ) * K.n) * p03 - ((m0 : ℂ) * K.n) * p13 - ((m0 : ℂ) * K.n * K.m) * p23
  · rw [rhsW2_0, f0]
    unfold Cx at v01 v02 v03 hB0
    push_cast at v01 v02 v03 hB0 ⊢
    linear_combination (m0 : ℂ) * v01 + ((m0 : ℂ) * K.m) * v02 + ((m0 : ℂ) * K.n) * v03 - 3 / 2 * hB0 - ((m0 : ℂ) * ((b'.b0r : ℂ) + b'.b0i * Complex.I)) * hLC
  · rw [rhsW2_2 _ _ _ _ _ _ _ _ _ hs, f2, hB2]
    unfold Cx at v02 v12
    push_cast at v02 v12 v23 ⊢
    linear_combination -((m0 : ℂ) * K.m) * v02 - ((m0 : ℂ) * K.m) * v12 + ((m0 : ℂ) * K.m * K.n) * v23
  · rw [rhsW2_3 _ _ _ _ _ _ _ _ _ hs, f3]
    unfold Cx at v03 v13
    push_cast at v03 v13 v23 hB3 ⊢
    linear_combination -((m0 : ℂ) * K.n) * v03 - ((m0 : ℂ) * K.n) * v13 - ((m0 : ℂ) * K.n * K.m) * v23 - 3 / 2 * hB3 - ((m0 : ℂ) * K.n * b'.b3) * hLC
  · rw [g2, g3]; ring
  · rw [f2, f3, es.Sf, es.sb, S.pA.n]; ring

/-! ### the second solution -/

/-- the second solution, final form -/
structure N2 (K : KT) (cc cc' τ : ℝ) (ez ew : Fin 4 → ℂ) (h : SDi ℝ) (d0 p d3 d0' p' d2' d3' : ℝ) : Prop where
  z : HalfD cc (2 + K.m + K.n) d0 p 0 d3 ez
  w : HalfD cc' (2 + K.m + K.n) d0' p' d2' d3' ew
  a_ : d0 - 0 = τ * h.a_
  b_ : d0 - d3 = τ * h.b_
  q : p = τ * h.q
  a1 : d0' - d2' = τ * h.a1
  b1 : d0' - d3' = τ * h.b1
  q1 : p' = τ * h.q1

theorem second_full (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (hD : K.toKD.D3 ≠ 0) (T2 : d.TL2 = KD.k5i K.a2 K.b2) (T3 : d.TL3 = KD.k5i K.a3 K.b3)
    (hcz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i)) (hcw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i))
    (hcb : ∀ i, starRingEnd ℂ (b (Equiv.swap 0 1 i)) = b i) {τ gr gi fr : ℝ} (R : Row2 K m0 cc cc' τ Z W P b dz dw b' gr gi fr) {y : SLi ℝ} {hh : SDi ℝ}
    (el : Eli b'.f2 b'.f3 b'.f0 b'.g2 b'.g3 q l f j a g n d y) (eh : Edi y.e01 y.r2 y.j2 y.r3 y.j3 q l f j a n hh) (h2 : ez 2 = 0)
    (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * K.m, m0 * K.n] Z W P ez ew i = rhsZ2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i)
    (hW : ∀ i, K4LinRowW ![m0, m0, m0 * K.m, m0 * K.n] Z W P ez ew i = rhsW2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P b dz dw i) :
    ∃ d0 p d3 d0' p' d2' d3' : ℝ, N2 K cc cc' τ ez ew hh d0 p d3 d0' p' d2' d3' := by
  have hm := mass_s01 m0 (m0 * K.m) (m0 * K.n)
  obtain ⟨sz, sw⟩ := sol_sym h hD (g := fun i => rhsZ2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i) (f := fun i => rhsW2 ![m0, m0, m0 * K.m, m0 * K.n] Z W P b dz dw i)
    (fun i => rhsZ2_cs hm (frame_Z h) (frame_W h) (frame_P h) hcz hcw i) (fun i => rhsW2_cs hm (frame_Z h) (frame_W h) (frame_P h) hcz hcw hcb i) h2 hZ hW
  obtain ⟨x, a', p, e', d0', p', d2', d3', T⟩ := exists_sol h hD h2 sz sw
  have hx' : K.toKD.IsX x (a' - 0) (a' - (a' - e')) p (d0' - d2') (d0' - d3') p' := by rw [sub_zero, sub_sub_cancel]; exact T.x
  obtain ⟨r1, r2, r3⟩ := rowsG_of_main h T.z T.w hx' (gr := gr) (gi := gi) (g2 := τ * b'.g2) (g3 := τ * b'.g3) (fr := fr) (fi := τ * b'.f0) (f2 := τ * (b'.f2 + b'.Sf))
    (f3 := τ * (b'.f3 + b'.Sf)) (by rw [hZ]; exact R.z0) (by rw [hZ]; exact R.z2) (by rw [hZ]; exact R.z3) (by rw [hW]; exact R.w0) (by rw [hW]; exact R.w2)
    (by rw [hW]; exact R.w3)
  have hM : K.toKD.M ≠ 0 := (M_pos K.toKD).ne'
  have t1 : 2 * a' + K.m * 0 + K.n * (a' - e') = 0 := by apply mul_left_cancel₀ hM; rw [r1, R.sz, mul_zero]
  have t2 : 2 * d0' + K.m * d2' + K.n * d3' = τ * b'.Sf := by apply mul_left_cancel₀ hM; rw [r2, R.sw]
  have f2 : τ * (b'.f2 + b'.Sf) - τ * b'.Sf = τ * b'.f2 := by ring
  have f3 : τ * (b'.f3 + b'.Sf) - τ * b'.Sf = τ * b'.f3 := by ring
  rw [t1, t2, sub_zero, sub_zero, f2, f3] at r3
  have v := second_prog S hD T2 T3 el T.x r3
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := disp_prog S eh T.x v (by linear_combination t1)
  exact ⟨a', p, a' - e', d0', p', d2', d3', T.z, T.w, by rw [sub_zero]; exact w1, by rw [sub_sub_cancel]; exact w2, w3, w4, w5, w6⟩

end KST.Ty

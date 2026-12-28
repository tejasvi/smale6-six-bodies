import K40W.TwoV1

set_option autoImplicit false

/-!
# `K40W.FoldLV1` (k40Leaf1, 2026-12-23): the fold condition of a datum in the letters of a node, in the order of the chart (algebra)

A datum lies on a curve of solutions with constant masses and constant `m5` (first order). So with `R` = the relation and `f = g T / (B D)` = the light mass from the row of `p`:
`R_1 F_2 - R_2 F_1 = 0`, `F_i = (g T)_i B D - g T (B D)_i`, in ANY two directions of the plane (mass parameter, unknown). Here with two directions in which every letter has a simple logarithmic derivative:
direction 1: `A_k' = 6 δ_k A_k`, `u' = (δ_q - δ_p) u`, `v' = (δ_j - δ_p) v` (the cubic stays); direction 2: along the cubic, `u' = -(W0 + U) u`, `v' = -U v`.
* `rO`, `nO`, `gO`: the polynomials in the order of the chart over every commutative ring; `LetO`: the letters of a datum in two directions (`D2`) in this order; `DV`, `dvG`: the numbers of a direction;
* `LetO.dir`: what a direction makes of the relation and the light mass; **`LetO.fold`**: the determinant is 0.
-/

namespace K40W

open K40F K40COV TrivSqZeroExt RGC.K40B.Chart

section Ring

variable {R : Type} [CommRing R]

/-- the relation in the order of the chart -/
def rO (Ap Aq Aj u v hp hq hj : R) : R := Ap * (Aj * v ^ 2 - Aq * u ^ 2) * (u * v) * hp + Aq * (Ap - Aj * v ^ 2) * v * hq + Aj * (Aq * u ^ 2 - Ap) * u * hj
/-- the numerator of the light mass -/
def nO (Ap Aq Aj u v hp hq hj : R) : R := Ap * (Aq - Aj) * ((u * v) ^ 3 * hp) + Aq * (Aj - Ap) * (v ^ 3 * hq) + Aj * (Ap - Aq) * (u ^ 3 * hj)
def gO (Ap Aq Aj u v : R) : R := (Aq - Aj) * (u ^ 2 * v ^ 2) + (Aj - Ap) * v ^ 2 + (Ap - Aq) * u ^ 2
/-- the letter of the body `p` removed -/
theorem nO_split (Ap Aq Aj u v hp hq hj : R) :
    gO Ap Aq Aj u v * (u ^ 3 * hj - v ^ 3 * hq) * (Aq * Aj) = -((Aj * v ^ 2 - Aq * u ^ 2) * nO Ap Aq Aj u v hp hq hj) + (Aq - Aj) * (u * v) ^ 2 * rO Ap Aq Aj u v hp hq hj := by
  unfold gO nO rO; ring

end Ring

/-- **the letters of a datum in two directions, in the order of the chart**; `δ_k` = logarithmic derivative of `A_k` in direction 1 -/
structure LetO (mp mq mj Ap Aq Aj δp δq δj wp wq wj u v hp hq hj : ℂ) (Bp Bq Bj zp zq zj Y gp gq gj : D2) : Prop where
  bp : Bp = mk2 Ap (δp * Ap) 0
  bq : Bq = mk2 Aq (δq * Aq) 0
  bj : Bj = mk2 Aj (δj * Aj) 0
  zp0 : zp.fst = wp
  zq0 : zq.fst = wq
  zj0 : zj.fst = wj
  kp : Bp * zp ^ 2 = mk2 mp 0 0 ^ 2
  kq : Bq * zq ^ 2 = mk2 mq 0 0 ^ 2
  kj : Bj * zj ^ 2 = mk2 mj 0 0 ^ 2
  hv : Y.fst = v
  cub : zp + zq * mk2 u 0 1 ^ 3 + zj * Y ^ 3 = 0
  gp0 : gp.fst = hp
  gq0 : gq.fst = hq
  gj0 : gj.fst = hj
  ep : gp ^ 2 * ((Bq - Bj) * (Y ^ 2 - mk2 u 0 1 ^ 2)) ^ 3 = 1
  eq : gq ^ 2 * ((Bj - Bp) * (1 - Y ^ 2)) ^ 3 = 1
  ej : gj ^ 2 * ((Bp - Bq) * (mk2 u 0 1 ^ 2 - 1)) ^ 3 = 1
  J : JJ (rO Bp Bq Bj (mk2 u 0 1) Y gp gq gj) (mk2 mq 0 0 * Bq * zp - mk2 mp 0 0 * Bp * zq * mk2 u 0 1 ^ 3) (nO Bp Bq Bj (mk2 u 0 1) Y gp gq gj) = 0
  r0 : rO Ap Aq Aj u v hp hq hj = 0

/-! ## one direction -/

section Dual

/-- a weight along a direction -/
theorem w_dir {A w m δ α : ℂ} {Z : DualNumber ℂ} (h : mkD A (α * (δ * A)) * Z ^ 2 = mkD m 0 ^ 2) (h0 : Z.fst = w) (hA : A ≠ 0) (hw : w ≠ 0) : Z = mkD w (-(α * δ / 2) * w) := by
  refine TrivSqZeroExt.ext h0 ?_
  have e := congrArg TrivSqZeroExt.snd h
  rw [pow_two, pow_two, DualNumber.snd_mul, DualNumber.snd_mul, DualNumber.snd_mul, fst_mul, h0, fst_mkD, snd_mkD, fst_mkD, snd_mkD] at e
  rw [snd_mkD]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hA) hw) ?_
  linear_combination e

/-- a letter along a direction -/
theorem h_dir {a a' d d' h la i : ℂ} {g : DualNumber ℂ} (e : g ^ 2 * (mkD a a' * mkD d d') ^ 3 = 1) (h0 : g.fst = h) (ha : la * a = a') (hd : i * d = 1) : g = mkD h (h * (-(3 / 2) * (la + d' * i))) := by
  refine TrivSqZeroExt.ext h0 ?_
  have e' : g * g * (mkD a a' * mkD d d' * (mkD a a' * mkD d d' * (mkD a a' * mkD d d'))) = 1 := by rw [← e]; ring
  have k0 := congrArg TrivSqZeroExt.fst e'
  have k1 := congrArg TrivSqZeroExt.snd e'
  simp only [DualNumber.snd_mul, fst_mul, h0, fst_mkD, snd_mkD, fst_one, snd_one] at k0 k1
  rw [snd_mkD]
  have n : (2 : ℂ) * h * (a * d) ^ 3 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (pow_ne_zero 3 ?_)
    · rintro rfl; norm_num at k0
    · intro h1; rw [h1] at k0; norm_num at k0
  refine mul_left_cancel₀ n ?_
  rw [← ha] at k1
  linear_combination k1 + 3 * h ^ 2 * a ^ 3 * d ^ 2 * d' * hd

/-- the third unknown along a direction -/
theorem v_dir {wp wq wj wp' wq' wj' u u' v κ : ℂ} {Y : DualNumber ℂ} (h : mkD wp wp' + mkD wq wq' * mkD u u' ^ 3 + mkD wj wj' * Y ^ 3 = 0) (h0 : Y.fst = v) (nj : wj ≠ 0) (nv : v ≠ 0)
    (hc : wp' + wq' * u ^ 3 + 3 * wq * u ^ 2 * u' + wj' * v ^ 3 + 3 * wj * v ^ 3 * κ = 0) : Y = mkD v (κ * v) := by
  refine TrivSqZeroExt.ext h0 ?_
  have h' : mkD wp wp' + mkD wq wq' * (mkD u u' * (mkD u u' * mkD u u')) + mkD wj wj' * (Y * (Y * Y)) = 0 := by rw [← h]; ring
  have e := congrArg TrivSqZeroExt.snd h'
  simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, fst_mul, h0, fst_mkD, snd_mkD, snd_zero] at e
  rw [snd_mkD]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero three_ne_zero nj) (pow_ne_zero 2 nv)) ?_
  linear_combination e - hc

/-- a quotient with a common factor `Q` and a constant `M`, up to a multiple of a number that is 0 -/
theorem quot_dir {G H Q B N D R K : DualNumber ℂ} {M : ℂ} (e1 : G * Q = -(B * N) + K * R) (e2 : H * Q * mkD M 0 = -(B * D)) (hR : R.fst = 0) :
    Q.fst ^ 2 * M * (G.snd * H.fst - G.fst * H.snd) = B.fst ^ 2 * (N.snd * D.fst - N.fst * D.snd) - K.fst * B.fst * D.fst * R.snd := by
  have a0 := congrArg TrivSqZeroExt.fst e1
  have a1 := congrArg TrivSqZeroExt.snd e1
  have b0 := congrArg TrivSqZeroExt.fst e2
  have b1 := congrArg TrivSqZeroExt.snd e2
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_neg, TrivSqZeroExt.fst_neg, DualNumber.snd_mul, fst_mul, fst_mkD, snd_mkD, hR] at a0 a1 b0 b1
  linear_combination (H.fst * Q.fst * M) * a1 - (G.fst * Q.fst) * b1 + (-(B.fst * N.snd) - B.snd * N.fst + K.fst * R.snd) * b0 + (B.fst * D.snd + B.snd * D.fst) * a0

end Dual

/-! ## the numbers of a direction -/

/-- derivatives of the polynomials `B, Bq, Bj, g, D` and logarithmic derivatives of `u, v, h_p, h_q, h_j` -/
structure DV where
  B1 : ℂ
  Bq1 : ℂ
  Bj1 : ℂ
  g1 : ℂ
  D1 : ℂ
  ku : ℂ
  kv : ℂ
  lp : ℂ
  lq : ℂ
  lj : ℂ

/-- the direction with `A_k' = α δ_k A_k`, `u' = κu u`, `v' = κv v`; `la_k` = logarithmic derivative of `a_k` for `α = 1`; `i_k = 1 / d_k` -/
noncomputable def dvG (Ap Aq Aj δp δq δj D0 D1 lap laq laj u v ip iq ij α κu κv : ℂ) : DV where
  B1 := Ap * Aj * (α * (δp + δj) + 2 * κv) * v ^ 2 - Ap * Aq * (α * (δp + δq) + 2 * κu) * u ^ 2
  Bq1 := Ap * Aq * (α * (δp + δq)) - Aq * Aj * (α * (δq + δj) + 2 * κv) * v ^ 2
  Bj1 := Aq * Aj * (α * (δq + δj) + 2 * κu) * u ^ 2 - Ap * Aj * (α * (δp + δj))
  g1 := (α * (δq * Aq - δj * Aj) + 2 * (κu + κv) * (Aq - Aj)) * (u ^ 2 * v ^ 2) + (α * (δj * Aj - δp * Ap) + 2 * κv * (Aj - Ap)) * v ^ 2 + (α * (δp * Ap - δq * Aq) + 2 * κu * (Ap - Aq)) * u ^ 2
  D1 := -(D0 * (α * (3 / 2 * δp + δj))) - D1 * (3 * κu - α * (3 / 2 * δq + δj)) * u ^ 3
  ku := κu
  kv := κv
  lp := -(3 / 2) * (α * lap + 2 * (κv * v ^ 2 - κu * u ^ 2) * ip)
  lq := -(3 / 2) * (α * laq + -(2 * κv * v ^ 2) * iq)
  lj := -(3 / 2) * (α * laj + 2 * κu * u ^ 2 * ij)

/-- the relation along a direction -/
def rdV (B Bq Bj u v hp hq hj : ℂ) (E : DV) : ℂ := u * (v * hp) * (E.B1 + B * (E.ku + E.kv + E.lp)) + v * hq * (E.Bq1 + Bq * (E.kv + E.lq)) + u * hj * (E.Bj1 + Bj * (E.ku + E.lj))
/-- the light mass along a direction: `(g T)' B D - g T (B D)'` -/
def fdV (B g D u v hq hj : ℂ) (E : DV) : ℂ :=
  u ^ 3 * hj * (E.g1 * (B * D) - g * (E.B1 * D + B * E.D1) + g * (B * D) * (3 * E.ku + E.lj)) - v ^ 3 * hq * (E.g1 * (B * D) - g * (E.B1 * D + B * E.D1) + g * (B * D) * (3 * E.kv + E.lq))

section Main

variable {mp mq mj Ap Aq Aj δp δq δj wp wq wj u v hp hq hj D0 D1 lap laq laj ip iq ij M : ℂ} {Bp Bq Bj zp zq zj Y gp gq gj : D2}

/-- what is known at a mass point and a point of the chart besides the letters in two directions -/
structure PtO (M mp mq Ap Aq Aj δp δq δj wp wq wj u v D0 D1 lap laq laj ip iq ij : ℂ) : Prop where
  nM : M ≠ 0
  np : Ap ≠ 0
  nq : Aq ≠ 0
  nj : Aj ≠ 0
  ep : wp ≠ 0
  eq : wq ≠ 0
  ej : wj ≠ 0
  nv : v ≠ 0
  h0 : D0 * (M * (Ap * Aq * Aj)) = -(mq * Aq * wp)
  h1 : D1 * (M * (Ap * Aq * Aj)) = -(mp * Ap * wq)
  lp : lap * (Aq - Aj) = δq * Aq - δj * Aj
  lq : laq * (Aj - Ap) = δj * Aj - δp * Ap
  lj : laj * (Ap - Aq) = δp * Ap - δq * Aq
  ip : ip * (v ^ 2 - u ^ 2) = 1
  iq : iq * (1 - v ^ 2) = 1
  ij : ij * (u ^ 2 - 1) = 1

/-- **one direction**: `x_k' = α x.1 + κu u x.2` for the numbers in two directions -/
theorem LetO.dir (L : LetO mp mq mj Ap Aq Aj δp δq δj wp wq wj u v hp hq hj Bp Bq Bj zp zq zj Y gp gq gj) (P : PtO M mp mq Ap Aq Aj δp δq δj wp wq wj u v D0 D1 lap laq laj ip iq ij) {α κu κv : ℂ}
    (hc : -(α / 2) * (δp * wp + δq * wq * u ^ 3 + δj * wj * v ^ 3) + 3 * wq * u ^ 3 * κu + 3 * wj * v ^ 3 * κv = 0) {R D N : D2} (hR : R = rO Bp Bq Bj (mk2 u 0 1) Y gp gq gj)
    (hD : D = mk2 mq 0 0 * Bq * zp - mk2 mp 0 0 * Bp * zq * mk2 u 0 1 ^ 3) (hN : N = nO Bp Bq Bj (mk2 u 0 1) Y gp gq gj) {E : DV} (hE : E = dvG Ap Aq Aj δp δq δj D0 D1 lap laq laj u v ip iq ij α κu κv) :
    α * R.snd.1 + κu * u * R.snd.2 = rdV (Ap * Aj * v ^ 2 - Ap * Aq * u ^ 2) (Ap * Aq - Aq * Aj * v ^ 2) (Aq * Aj * u ^ 2 - Ap * Aj) u v hp hq hj E ∧
    (Aq * Aj) ^ 2 * M * fdV (Ap * Aj * v ^ 2 - Ap * Aq * u ^ 2) (gO Ap Aq Aj u v) (D0 - D1 * u ^ 3) u v hq hj E =
      (Aj * v ^ 2 - Aq * u ^ 2) ^ 2 * ((α * N.snd.1 + κu * u * N.snd.2) * D.fst - N.fst * (α * D.snd.1 + κu * u * D.snd.2)) -
        (Aq - Aj) * (u * v) ^ 2 * (Aj * v ^ 2 - Aq * u ^ 2) * D.fst * (α * R.snd.1 + κu * u * R.snd.2) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = dirMap α (κu * u) := ⟨_, rfl⟩
  have eA (A δ : ℂ) : φ (mk2 A (δ * A) 0) = mkD A (α * (δ * A)) := by rw [hφ, dirMap_mk2, mul_zero, add_zero]
  have eu : φ (mk2 u 0 1) = mkD u (κu * u) := by rw [hφ, dirMap_mk2, mul_zero, zero_add, mul_one]
  have em (m : ℂ) : φ (mk2 m 0 0) = mkD m 0 := by rw [hφ]; exact dirMap_inl _ _ m
  have ef (z : D2) : (φ z).fst = z.fst := by rw [hφ]; exact dirMap_fst _ _ z
  have es (z : D2) : (φ z).snd = α * z.snd.1 + κu * u * z.snd.2 := by rw [hφ]; exact dirMap_snd _ _ z
  have w1 : φ zp = mkD wp (-(α * δp / 2) * wp) := w_dir (by rw [← eA, ← L.bp, ← em, ← map_pow, ← map_pow, ← map_mul, L.kp]) (by rw [ef, L.zp0]) P.np P.ep
  have w2 : φ zq = mkD wq (-(α * δq / 2) * wq) := w_dir (by rw [← eA, ← L.bq, ← em, ← map_pow, ← map_pow, ← map_mul, L.kq]) (by rw [ef, L.zq0]) P.nq P.eq
  have w3 : φ zj = mkD wj (-(α * δj / 2) * wj) := w_dir (by rw [← eA, ← L.bj, ← em, ← map_pow, ← map_pow, ← map_mul, L.kj]) (by rw [ef, L.zj0]) P.nj P.ej
  have ev : φ Y = mkD v (κv * v) := by
    refine v_dir (wp := wp) (wq := wq) (wj := wj) (u := u) (u' := κu * u) (wp' := -(α * δp / 2) * wp) (wq' := -(α * δq / 2) * wq) (wj' := -(α * δj / 2) * wj) ?_ (by rw [ef, L.hv]) P.ej P.nv (by linear_combination hc)
    rw [← w1, ← w2, ← w3, ← eu, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, L.cub, map_zero]
  have dsub (a b a' b' : ℂ) : mkD a a' - mkD b b' = mkD (a - b) (a' - b') := rfl
  have dsq (a a' : ℂ) : mkD a a' ^ 2 = mkD (a ^ 2) (2 * a * a') := by
    rw [pow_two]; refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, fst_mkD, fst_mkD, pow_two]
    · rw [DualNumber.snd_mul, fst_mkD, snd_mkD, snd_mkD]; ring
  have d1 : (1 : DualNumber ℂ) = mkD 1 0 := rfl
  have l1 : φ gp = mkD hp (hp * E.lp) := by
    have e := congrArg φ L.ep
    simp only [map_mul, map_pow, map_sub, map_one] at e
    rw [L.bq, L.bj, eA, eA, ev, eu, dsq, dsq, dsub, dsub] at e
    rw [h_dir (la := α * lap) (i := ip) e (by rw [ef, L.gp0]) (by linear_combination α * P.lp) P.ip, hE]; congr 1; unfold dvG; ring
  have l2 : φ gq = mkD hq (hq * E.lq) := by
    have e := congrArg φ L.eq
    simp only [map_mul, map_pow, map_sub, map_one] at e
    rw [L.bp, L.bj, eA, eA, ev, d1, dsq, dsub, dsub] at e
    rw [h_dir (la := α * laq) (i := iq) e (by rw [ef, L.gq0]) (by linear_combination α * P.lq) P.iq, hE]; congr 1; unfold dvG; ring
  have l3 : φ gj = mkD hj (hj * E.lj) := by
    have e := congrArg φ L.ej
    simp only [map_mul, map_pow, map_sub, map_one] at e
    rw [L.bp, L.bq, eA, eA, eu, d1, dsq, dsub, dsub] at e
    rw [h_dir (la := α * laj) (i := ij) e (by rw [ef, L.gj0]) (by linear_combination α * P.lj) P.ij, hE]; congr 1; unfold dvG; ring
  have dmul (a b a' b' : ℂ) : mkD a a' * mkD b b' = mkD (a * b) (a * b' + a' * b) := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, fst_mkD, fst_mkD, fst_mkD]
    · rw [DualNumber.snd_mul, fst_mkD, snd_mkD, snd_mkD, fst_mkD, snd_mkD]
  have dadd (a b a' b' : ℂ) : mkD a a' + mkD b b' = mkD (a + b) (a' + b') := rfl
  have dneg (a a' : ℂ) : -mkD a a' = mkD (-a) (-a') := rfl
  have dcu (a a' : ℂ) : mkD a a' ^ 3 = mkD (a ^ 3) (3 * a ^ 2 * a') := by
    rw [show mkD a a' ^ 3 = mkD a a' * mkD a a' ^ 2 by ring, dsq, dmul]; congr 1 <;> ring
  have hr (a b c d e f g h : D2) : φ (rO a b c d e f g h) = rO (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ g) (φ h) := by unfold rO; simp only [map_add, map_sub, map_mul, map_pow]
  have hn (a b c d e f g h : D2) : φ (nO a b c d e f g h) = nO (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ g) (φ h) := by unfold nO; simp only [map_add, map_sub, map_mul, map_pow]
  have b1 : E.B1 = Ap * Aj * (α * (δp + δj) + 2 * κv) * v ^ 2 - Ap * Aq * (α * (δp + δq) + 2 * κu) * u ^ 2 := by rw [hE]; rfl
  have b2 : E.Bq1 = Ap * Aq * (α * (δp + δq)) - Aq * Aj * (α * (δq + δj) + 2 * κv) * v ^ 2 := by rw [hE]; rfl
  have b3 : E.Bj1 = Aq * Aj * (α * (δq + δj) + 2 * κu) * u ^ 2 - Ap * Aj * (α * (δp + δj)) := by rw [hE]; rfl
  have b4 : E.g1 = (α * (δq * Aq - δj * Aj) + 2 * (κu + κv) * (Aq - Aj)) * (u ^ 2 * v ^ 2) + (α * (δj * Aj - δp * Ap) + 2 * κv * (Aj - Ap)) * v ^ 2 + (α * (δp * Ap - δq * Aq) + 2 * κu * (Ap - Aq)) * u ^ 2 := by rw [hE]; rfl
  have b5 : E.D1 = -(D0 * (α * (3 / 2 * δp + δj))) - D1 * (3 * κu - α * (3 / 2 * δq + δj)) * u ^ 3 := by rw [hE]; rfl
  have b6 : E.ku = κu := by rw [hE]; rfl
  have b7 : E.kv = κv := by rw [hE]; rfl
  clear hE
  have fR : φ R = rO (mkD Ap (α * (δp * Ap))) (mkD Aq (α * (δq * Aq))) (mkD Aj (α * (δj * Aj))) (mkD u (κu * u)) (mkD v (κv * v)) (mkD hp (hp * E.lp)) (mkD hq (hq * E.lq)) (mkD hj (hj * E.lj)) := by
    rw [hR, hr, l1, l2, l3, ev, eu, L.bp, L.bq, L.bj, eA, eA, eA]
  have fN : φ N = nO (mkD Ap (α * (δp * Ap))) (mkD Aq (α * (δq * Aq))) (mkD Aj (α * (δj * Aj))) (mkD u (κu * u)) (mkD v (κv * v)) (mkD hp (hp * E.lp)) (mkD hq (hq * E.lq)) (mkD hj (hj * E.lj)) := by
    rw [hN, hn, l1, l2, l3, ev, eu, L.bp, L.bq, L.bj, eA, eA, eA]
  have fD : φ D = mkD mq 0 * mkD Aq (α * (δq * Aq)) * mkD wp (-(α * δp / 2) * wp) - mkD mp 0 * mkD Ap (α * (δp * Ap)) * mkD wq (-(α * δq / 2) * wq) * mkD u (κu * u) ^ 3 := by
    rw [hD]; simp only [map_sub, map_mul, map_pow]; rw [em, em, w1, w2, eu, L.bp, L.bq, eA, eA]
  have sR : (φ R).snd = rdV (Ap * Aj * v ^ 2 - Ap * Aq * u ^ 2) (Ap * Aq - Aq * Aj * v ^ 2) (Aq * Aj * u ^ 2 - Ap * Aj) u v hp hq hj E := by
    rw [fR]; unfold rO rdV
    simp only [dsq, dmul, dsub, dadd, snd_mkD]
    rw [b1, b2, b3, b6, b7]; ring
  refine ⟨by rw [← es]; exact sR, ?_⟩
  have zR : (φ R).fst = 0 := by
    rw [fR, ← L.r0]; unfold rO; simp only [dsq, dmul, dsub, dadd, fst_mkD]
  have e3 : mkD (D0 - D1 * u ^ 3) E.D1 * (mkD M 0 * (mkD Ap (α * (δp * Ap)) * mkD Aq (α * (δq * Aq)) * mkD Aj (α * (δj * Aj)))) = -φ D := by
    rw [fD]
    simp only [dcu, dmul, dsub, dneg]
    rw [b5]
    congr 1
    · linear_combination P.h0 - u ^ 3 * P.h1
    · linear_combination (α * (δq - δp / 2)) * P.h0 - (u ^ 3 * (α * (δp - δq / 2) + 3 * κu)) * P.h1
  obtain ⟨p, hp'⟩ : ∃ p, p = mkD Ap (α * (δp * Ap)) := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = mkD Aq (α * (δq * Aq)) := ⟨_, rfl⟩
  obtain ⟨j, hj'⟩ : ∃ j, j = mkD Aj (α * (δj * Aj)) := ⟨_, rfl⟩
  have key := quot_dir (G := gO p q j (mkD u (κu * u)) (mkD v (κv * v)) * (mkD u (κu * u) ^ 3 * mkD hj (hj * E.lj) - mkD v (κv * v) ^ 3 * mkD hq (hq * E.lq))) (H := p * (j * mkD v (κv * v) ^ 2 - q * mkD u (κu * u) ^ 2) * mkD (D0 - D1 * u ^ 3) E.D1)
    (Q := q * j) (B := j * mkD v (κv * v) ^ 2 - q * mkD u (κu * u) ^ 2) (N := φ N) (D := φ D) (R := φ R) (K := (q - j) * (mkD u (κu * u) * mkD v (κv * v)) ^ 2) (M := M)
    (by rw [fN, fR, ← hp', ← hq', ← hj']; exact nO_split _ _ _ _ _ _ _ _) (by rw [← hp', ← hq', ← hj'] at e3; linear_combination (j * mkD v (κv * v) ^ 2 - q * mkD u (κu * u) ^ 2) * e3) zR
  rw [es, es, es, ef, ef, hp', hq', hj'] at key
  unfold gO at key
  simp only [dsq, dcu, dmul, dsub, dadd, snd_mkD, fst_mkD] at key
  unfold fdV gO
  rw [b1, b4, b6, b7]
  linear_combination key

/-- **the fold condition** -/
theorem LetO.fold (L : LetO mp mq mj Ap Aq Aj δp δq δj wp wq wj u v hp hq hj Bp Bq Bj zp zq zj Y gp gq gj) (P : PtO M mp mq Ap Aq Aj δp δq δj wp wq wj u v D0 D1 lap laq laj ip iq ij) {W0 U1 : ℂ}
    (hW : W0 = D0 * (mp * Ap)) (hU : U1 = D1 * (mq * Aq)) {E1 E2 : DV} (h1 : E1 = dvG Ap Aq Aj δp δq δj D0 D1 lap laq laj u v ip iq ij 6 (δq - δp) (δj - δp))
    (h2 : E2 = dvG Ap Aq Aj δp δq δj D0 D1 lap laq laj u v ip iq ij 0 (-(W0 + U1 * u ^ 3)) (-(U1 * u ^ 3))) :
    rdV (Ap * Aj * v ^ 2 - Ap * Aq * u ^ 2) (Ap * Aq - Aq * Aj * v ^ 2) (Aq * Aj * u ^ 2 - Ap * Aj) u v hp hq hj E1 * fdV (Ap * Aj * v ^ 2 - Ap * Aq * u ^ 2) (gO Ap Aq Aj u v) (D0 - D1 * u ^ 3) u v hq hj E2 -
      rdV (Ap * Aj * v ^ 2 - Ap * Aq * u ^ 2) (Ap * Aq - Aq * Aj * v ^ 2) (Aq * Aj * u ^ 2 - Ap * Aj) u v hp hq hj E2 * fdV (Ap * Aj * v ^ 2 - Ap * Aq * u ^ 2) (gO Ap Aq Aj u v) (D0 - D1 * u ^ 3) u v hq hj E1 = 0 := by
  have cv : wp + wq * u ^ 3 + wj * v ^ 3 = 0 := by
    have := congrArg TrivSqZeroExt.fst L.cub
    rw [fst_add, fst_add, fst_mul, fst_mul, fst_pow, fst_pow, L.zp0, L.zq0, L.zj0, L.hv, mk2_fst, fst_zero] at this
    exact this
  have hWU : wq * W0 = wp * U1 := by
    have n : M * (Ap * Aq * Aj) ≠ 0 := mul_ne_zero P.nM (mul_ne_zero (mul_ne_zero P.np P.nq) P.nj)
    refine mul_left_cancel₀ n ?_
    rw [hW, hU]; linear_combination (wq * (mp * Ap)) * P.h0 - (wp * (mq * Aq)) * P.h1
  obtain ⟨r1, f1⟩ := L.dir P (α := 6) (κu := δq - δp) (κv := δj - δp) (by linear_combination (-3 * δp) * cv) rfl rfl rfl h1
  obtain ⟨r2, f2⟩ := L.dir P (α := 0) (κu := -(W0 + U1 * u ^ 3)) (κv := -(U1 * u ^ 3)) (by linear_combination (-3 * (U1 * u ^ 3)) * cv - 3 * u ^ 3 * hWU) rfl rfl rfl h2
  have j := L.J
  unfold JJ at j
  refine (mul_eq_zero.mp (?_ : (Aq * Aj) ^ 2 * M * _ = 0)).resolve_left (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero P.nq P.nj)) P.nM)
  rw [← r1, ← r2]
  obtain ⟨R, hR⟩ : ∃ R, R = rO Bp Bq Bj (mk2 u 0 1) Y gp gq gj := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = nO Bp Bq Bj (mk2 u 0 1) Y gp gq gj := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = mk2 mq 0 0 * Bq * zp - mk2 mp 0 0 * Bp * zq * mk2 u 0 1 ^ 3 := ⟨_, rfl⟩
  rw [← hR, ← hN, ← hD] at j f1 f2
  rw [← hR]
  linear_combination (6 * R.snd.1 + (δq - δp) * u * R.snd.2) * f2 - (0 * R.snd.1 + -(W0 + U1 * u ^ 3) * u * R.snd.2) * f1 - ((Aj * v ^ 2 - Aq * u ^ 2) ^ 2 * 6 * (-(W0 + U1 * u ^ 3) * u)) * j

end Main

/-! ## the letters of a datum in the order of the chart -/

theorem JJ_neg3 (R D N : D2) : JJ (-R) (-D) (-N) = -JJ R D N := by
  unfold JJ
  rw [fst_neg, fst_neg, snd_neg, snd_neg, snd_neg, Prod.fst_neg, Prod.snd_neg, Prod.fst_neg, Prod.snd_neg, Prod.fst_neg, Prod.snd_neg]; ring

section RingC

variable {R : Type} [CommRing R] (B2 B3 z2 z3 mx my U Y h1 h2 h3 b1 b2 b3 s1 s2 s3 : R)

/-- a letter with the factors of its cube -/
theorem let_cu {a s d e e' : R} (h : a ^ 2 * e ^ 3 = 1) (h' : s ^ 2 * d = 1) (he : e' = e * d) : (a * s ^ 3) ^ 2 * e' ^ 3 = 1 := by
  calc (a * s ^ 3) ^ 2 * e' ^ 3 = (a ^ 2 * e ^ 3) * (s ^ 2 * d) ^ 3 := by rw [he]; ring
    _ = 1 := by rw [h, h', one_pow, one_mul]

theorem rO_c0 : rO 1 B3 B2 U Y h1 h3 h2 = -(RRr B2 B3 1 Y U h1 h2 h3) := by unfold rO RRr; ring
theorem dO_c0 : my * B3 * 1 - 1 * 1 * z3 * U ^ 3 = -(dd2 my B3 z3 1 U) := by unfold dd2; ring
theorem nO_c0 : nO 1 B3 B2 U Y (b1 * s1 ^ 3) (b3 * s3 ^ 3) (b2 * s2 ^ 3) = -(NN 1 B2 B3 (gg Y U b1 s1) (gg U 1 b2 s2) (gg 1 Y b3 s3)) := by unfold nO NN gg; ring
theorem rO_c1 : rO 1 B2 B3 U Y h1 h2 h3 = (RRr B2 B3 1 U Y h1 h2 h3) := by unfold rO RRr; ring
theorem dO_c1 : mx * B2 * 1 - 1 * 1 * z2 * U ^ 3 = (dd3 mx B2 z2 1 U) := by unfold dd3; ring
theorem nO_c1 : nO 1 B2 B3 U Y (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3) = (NN 1 B2 B3 (gg U Y b1 s1) (gg Y 1 b2 s2) (gg 1 U b3 s3)) := by unfold nO NN gg; ring
theorem rO_c2 : rO B2 1 B3 U Y h2 h1 h3 = -(RRr B2 B3 U 1 Y h1 h2 h3) := by unfold rO RRr; ring
theorem dO_c2 : 1 * 1 * z2 - mx * B2 * 1 * U ^ 3 = -(dd3 mx B2 z2 U 1) := by unfold dd3; ring
theorem nO_c2 : nO B2 1 B3 U Y (b2 * s2 ^ 3) (b1 * s1 ^ 3) (b3 * s3 ^ 3) = -(NN 1 B2 B3 (gg 1 Y b1 s1) (gg Y U b2 s2) (gg U 1 b3 s3)) := by unfold nO NN gg; ring
theorem rO_c3 : rO B2 B3 1 U Y h2 h3 h1 = (RRr B2 B3 Y 1 U h1 h2 h3) := by unfold rO RRr; ring
theorem dO_c3 : my * B3 * z2 - mx * B2 * z3 * U ^ 3 = (dd1 mx my B2 B3 z2 z3 1 U) := by unfold dd1; ring
theorem nO_c3 : nO B2 B3 1 U Y (b2 * s2 ^ 3) (b3 * s3 ^ 3) (b1 * s1 ^ 3) = (NN 1 B2 B3 (gg 1 U b1 s1) (gg U Y b2 s2) (gg Y 1 b3 s3)) := by unfold nO NN gg; ring
theorem rO_c4 : rO B3 B2 1 U Y h3 h2 h1 = -(RRr B2 B3 Y U 1 h1 h2 h3) := by unfold rO RRr; ring
theorem dO_c4 : mx * B2 * z3 - my * B3 * z2 * U ^ 3 = -(dd1 mx my B2 B3 z2 z3 U 1) := by unfold dd1; ring
theorem nO_c4 : nO B3 B2 1 U Y (b3 * s3 ^ 3) (b2 * s2 ^ 3) (b1 * s1 ^ 3) = -(NN 1 B2 B3 (gg U 1 b1 s1) (gg 1 Y b2 s2) (gg Y U b3 s3)) := by unfold nO NN gg; ring
theorem rO_c5 : rO B3 1 B2 U Y h3 h1 h2 = (RRr B2 B3 U Y 1 h1 h2 h3) := by unfold rO RRr; ring
theorem dO_c5 : 1 * 1 * z3 - my * B3 * 1 * U ^ 3 = (dd2 my B3 z3 U 1) := by unfold dd2; ring
theorem nO_c5 : nO B3 1 B2 U Y (b3 * s3 ^ 3) (b1 * s1 ^ 3) (b2 * s2 ^ 3) = (NN 1 B2 B3 (gg Y 1 b1 s1) (gg 1 U b2 s2) (gg U Y b3 s3)) := by unfold nO NN gg; ring

end RingC

section Chart

variable {x y : ℝ} {A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 δ2 δ3 : ℂ} {f V : ℝ} {B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 : D2}

theorem one_mk2 : (1 : D2) = mk2 1 (0 * 1) 0 := by rw [zero_mul]; rfl
theorem one_k : (1 : D2) * 1 ^ 2 = mk2 1 0 0 ^ 2 := by rw [one_mul]; rfl
theorem fst_cu {b s : D2} {a t : ℂ} (h : b.fst = a) (h' : s.fst = t) : (b * s ^ 3).fst = a * t ^ 3 := by rw [fst_mul, fst_pow, h, h']

/-- chart 0: the places of `1, u, v` are 1, 3, 2 -/
theorem letO_c0 (g : Good 0 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 f V) (L : Let3 0 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3) (e2 : δ2 * A2 = (y : ℂ)) (e3 : δ3 * A3 = -(x : ℂ)) :
    LetO 1 (y : ℂ) (x : ℂ) 1 A3 A2 0 δ3 δ2 1 w3 w2 u v (α1 * τ1 ^ 3) (α3 * τ3 ^ 3) (α2 * τ2 ^ 3) 1 B3 B2 1 z3 z2 Y (b1 * s1 ^ 3) (b3 * s3 ^ 3) (b2 * s2 ^ 3) := by
  have h2 : B2 = mk2 A2 (δ2 * A2) 0 := by rw [e2]; exact L.hB2
  have h3 : B3 = mk2 A3 (δ3 * A3) 0 := by rw [e3]; exact L.hB3
  have f1 : s1 ^ 2 * ((mk2 u 0 1) ^ 2 - Y ^ 2) = 1 := L.f1
  have f2 : s2 ^ 2 * (1 ^ 2 - (mk2 u 0 1) ^ 2) = 1 := L.f2
  have f3 : s3 ^ 2 * (Y ^ 2 - 1 ^ 2) = 1 := L.f3
  have jj := g.jj B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 L _ _ _ rfl rfl rfl
  have row : RRr A2 A3 1 v u (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3) = 0 := g.row
  refine ⟨one_mk2, h3, h2, rfl, L.hz3, L.hz2, one_k, L.k3, L.k2, L.hv, L.cub, fst_cu L.ha1 L.hs1, fst_cu L.ha3 L.hs3, fst_cu L.ha2 L.hs2, let_cu L.e1 f1 (by ring), let_cu L.e3 f3 (by ring), let_cu L.e2 f2 (by ring), ?_, ?_⟩
  · rw [rO_c0 B2 B3 (mk2 u 0 1) Y (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3), nO_c0]
    have i2 := dO_c0 B3 z3 (mk2 (y : ℂ) 0 0) (mk2 u 0 1)
    rw [show ((mk2 (y : ℂ) 0 0) * B3 * 1 - (mk2 1 0 0) * 1 * z3 * mk2 u 0 1 ^ 3 : D2) = -(dd2 (mk2 (y : ℂ) 0 0) B3 z3 1 (mk2 u 0 1)) from i2]
    rw [JJ_neg3]; exact neg_eq_zero.mpr jj.2.1
  · rw [rO_c0]; exact neg_eq_zero.mpr row
/-- chart 1: the places of `1, u, v` are 1, 2, 3 -/
theorem letO_c1 (g : Good 1 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 f V) (L : Let3 1 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3) (e2 : δ2 * A2 = (y : ℂ)) (e3 : δ3 * A3 = -(x : ℂ)) :
    LetO 1 (x : ℂ) (y : ℂ) 1 A2 A3 0 δ2 δ3 1 w2 w3 u v (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3) 1 B2 B3 1 z2 z3 Y (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3) := by
  have h2 : B2 = mk2 A2 (δ2 * A2) 0 := by rw [e2]; exact L.hB2
  have h3 : B3 = mk2 A3 (δ3 * A3) 0 := by rw [e3]; exact L.hB3
  have f1 : s1 ^ 2 * (Y ^ 2 - (mk2 u 0 1) ^ 2) = 1 := L.f1
  have f2 : s2 ^ 2 * (1 ^ 2 - Y ^ 2) = 1 := L.f2
  have f3 : s3 ^ 2 * ((mk2 u 0 1) ^ 2 - 1 ^ 2) = 1 := L.f3
  have jj := g.jj B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 L _ _ _ rfl rfl rfl
  have row : RRr A2 A3 1 u v (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3) = 0 := g.row
  refine ⟨one_mk2, h2, h3, rfl, L.hz2, L.hz3, one_k, L.k2, L.k3, L.hv, L.cub, fst_cu L.ha1 L.hs1, fst_cu L.ha2 L.hs2, fst_cu L.ha3 L.hs3, let_cu L.e1 f1 (by ring), let_cu L.e2 f2 (by ring), let_cu L.e3 f3 (by ring), ?_, ?_⟩
  · rw [rO_c1 B2 B3 (mk2 u 0 1) Y (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3), nO_c1]
    have i2 := dO_c1 B2 z2 (mk2 (x : ℂ) 0 0) (mk2 u 0 1)
    rw [show ((mk2 (x : ℂ) 0 0) * B2 * 1 - (mk2 1 0 0) * 1 * z2 * mk2 u 0 1 ^ 3 : D2) = (dd3 (mk2 (x : ℂ) 0 0) B2 z2 1 (mk2 u 0 1)) from i2]
    exact jj.2.2
  · rw [rO_c1]; exact row
/-- chart 2: the places of `1, u, v` are 2, 1, 3 -/
theorem letO_c2 (g : Good 2 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 f V) (L : Let3 2 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3) (e2 : δ2 * A2 = (y : ℂ)) (e3 : δ3 * A3 = -(x : ℂ)) :
    LetO (x : ℂ) 1 (y : ℂ) A2 1 A3 δ2 0 δ3 w2 1 w3 u v (α2 * τ2 ^ 3) (α1 * τ1 ^ 3) (α3 * τ3 ^ 3) B2 1 B3 z2 1 z3 Y (b2 * s2 ^ 3) (b1 * s1 ^ 3) (b3 * s3 ^ 3) := by
  have h2 : B2 = mk2 A2 (δ2 * A2) 0 := by rw [e2]; exact L.hB2
  have h3 : B3 = mk2 A3 (δ3 * A3) 0 := by rw [e3]; exact L.hB3
  have f1 : s1 ^ 2 * (Y ^ 2 - 1 ^ 2) = 1 := L.f1
  have f2 : s2 ^ 2 * ((mk2 u 0 1) ^ 2 - Y ^ 2) = 1 := L.f2
  have f3 : s3 ^ 2 * (1 ^ 2 - (mk2 u 0 1) ^ 2) = 1 := L.f3
  have jj := g.jj B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 L _ _ _ rfl rfl rfl
  have row : RRr A2 A3 u 1 v (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3) = 0 := g.row
  refine ⟨h2, one_mk2, h3, L.hz2, rfl, L.hz3, L.k2, one_k, L.k3, L.hv, L.cub, fst_cu L.ha2 L.hs2, fst_cu L.ha1 L.hs1, fst_cu L.ha3 L.hs3, let_cu L.e2 f2 (by ring), let_cu L.e1 f1 (by ring), let_cu L.e3 f3 (by ring), ?_, ?_⟩
  · rw [rO_c2 B2 B3 (mk2 u 0 1) Y (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3), nO_c2]
    have i2 := dO_c2 B2 z2 (mk2 (x : ℂ) 0 0) (mk2 u 0 1)
    rw [show ((mk2 1 0 0) * 1 * z2 - (mk2 (x : ℂ) 0 0) * B2 * 1 * mk2 u 0 1 ^ 3 : D2) = -(dd3 (mk2 (x : ℂ) 0 0) B2 z2 (mk2 u 0 1) 1) from i2]
    rw [JJ_neg3]; exact neg_eq_zero.mpr jj.2.2
  · rw [rO_c2]; exact neg_eq_zero.mpr row
/-- chart 3: the places of `1, u, v` are 2, 3, 1 -/
theorem letO_c3 (g : Good 3 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 f V) (L : Let3 3 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3) (e2 : δ2 * A2 = (y : ℂ)) (e3 : δ3 * A3 = -(x : ℂ)) :
    LetO (x : ℂ) (y : ℂ) 1 A2 A3 1 δ2 δ3 0 w2 w3 1 u v (α2 * τ2 ^ 3) (α3 * τ3 ^ 3) (α1 * τ1 ^ 3) B2 B3 1 z2 z3 1 Y (b2 * s2 ^ 3) (b3 * s3 ^ 3) (b1 * s1 ^ 3) := by
  have h2 : B2 = mk2 A2 (δ2 * A2) 0 := by rw [e2]; exact L.hB2
  have h3 : B3 = mk2 A3 (δ3 * A3) 0 := by rw [e3]; exact L.hB3
  have f1 : s1 ^ 2 * ((mk2 u 0 1) ^ 2 - 1 ^ 2) = 1 := L.f1
  have f2 : s2 ^ 2 * (Y ^ 2 - (mk2 u 0 1) ^ 2) = 1 := L.f2
  have f3 : s3 ^ 2 * (1 ^ 2 - Y ^ 2) = 1 := L.f3
  have jj := g.jj B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 L _ _ _ rfl rfl rfl
  have row : RRr A2 A3 v 1 u (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3) = 0 := g.row
  refine ⟨h2, h3, one_mk2, L.hz2, L.hz3, rfl, L.k2, L.k3, one_k, L.hv, L.cub, fst_cu L.ha2 L.hs2, fst_cu L.ha3 L.hs3, fst_cu L.ha1 L.hs1, let_cu L.e2 f2 (by ring), let_cu L.e3 f3 (by ring), let_cu L.e1 f1 (by ring), ?_, ?_⟩
  · rw [rO_c3 B2 B3 (mk2 u 0 1) Y (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3), nO_c3]
    have i2 := dO_c3 B2 B3 z2 z3 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) (mk2 u 0 1)
    rw [show ((mk2 (y : ℂ) 0 0) * B3 * z2 - (mk2 (x : ℂ) 0 0) * B2 * z3 * mk2 u 0 1 ^ 3 : D2) = (dd1 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) B2 B3 z2 z3 1 (mk2 u 0 1)) from i2]
    exact jj.1
  · rw [rO_c3]; exact row
/-- chart 4: the places of `1, u, v` are 3, 2, 1 -/
theorem letO_c4 (g : Good 4 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 f V) (L : Let3 4 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3) (e2 : δ2 * A2 = (y : ℂ)) (e3 : δ3 * A3 = -(x : ℂ)) :
    LetO (y : ℂ) (x : ℂ) 1 A3 A2 1 δ3 δ2 0 w3 w2 1 u v (α3 * τ3 ^ 3) (α2 * τ2 ^ 3) (α1 * τ1 ^ 3) B3 B2 1 z3 z2 1 Y (b3 * s3 ^ 3) (b2 * s2 ^ 3) (b1 * s1 ^ 3) := by
  have h2 : B2 = mk2 A2 (δ2 * A2) 0 := by rw [e2]; exact L.hB2
  have h3 : B3 = mk2 A3 (δ3 * A3) 0 := by rw [e3]; exact L.hB3
  have f1 : s1 ^ 2 * (1 ^ 2 - (mk2 u 0 1) ^ 2) = 1 := L.f1
  have f2 : s2 ^ 2 * (Y ^ 2 - 1 ^ 2) = 1 := L.f2
  have f3 : s3 ^ 2 * ((mk2 u 0 1) ^ 2 - Y ^ 2) = 1 := L.f3
  have jj := g.jj B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 L _ _ _ rfl rfl rfl
  have row : RRr A2 A3 v u 1 (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3) = 0 := g.row
  refine ⟨h3, h2, one_mk2, L.hz3, L.hz2, rfl, L.k3, L.k2, one_k, L.hv, L.cub, fst_cu L.ha3 L.hs3, fst_cu L.ha2 L.hs2, fst_cu L.ha1 L.hs1, let_cu L.e3 f3 (by ring), let_cu L.e2 f2 (by ring), let_cu L.e1 f1 (by ring), ?_, ?_⟩
  · rw [rO_c4 B2 B3 (mk2 u 0 1) Y (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3), nO_c4]
    have i2 := dO_c4 B2 B3 z2 z3 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) (mk2 u 0 1)
    rw [show ((mk2 (x : ℂ) 0 0) * B2 * z3 - (mk2 (y : ℂ) 0 0) * B3 * z2 * mk2 u 0 1 ^ 3 : D2) = -(dd1 (mk2 (x : ℂ) 0 0) (mk2 (y : ℂ) 0 0) B2 B3 z2 z3 (mk2 u 0 1) 1) from i2]
    rw [JJ_neg3]; exact neg_eq_zero.mpr jj.1
  · rw [rO_c4]; exact neg_eq_zero.mpr row
/-- chart 5: the places of `1, u, v` are 3, 1, 2 -/
theorem letO_c5 (g : Good 5 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 f V) (L : Let3 5 x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3) (e2 : δ2 * A2 = (y : ℂ)) (e3 : δ3 * A3 = -(x : ℂ)) :
    LetO (y : ℂ) 1 (x : ℂ) A3 1 A2 δ3 0 δ2 w3 1 w2 u v (α3 * τ3 ^ 3) (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) B3 1 B2 z3 1 z2 Y (b3 * s3 ^ 3) (b1 * s1 ^ 3) (b2 * s2 ^ 3) := by
  have h2 : B2 = mk2 A2 (δ2 * A2) 0 := by rw [e2]; exact L.hB2
  have h3 : B3 = mk2 A3 (δ3 * A3) 0 := by rw [e3]; exact L.hB3
  have f1 : s1 ^ 2 * (1 ^ 2 - Y ^ 2) = 1 := L.f1
  have f2 : s2 ^ 2 * ((mk2 u 0 1) ^ 2 - 1 ^ 2) = 1 := L.f2
  have f3 : s3 ^ 2 * (Y ^ 2 - (mk2 u 0 1) ^ 2) = 1 := L.f3
  have jj := g.jj B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3 L _ _ _ rfl rfl rfl
  have row : RRr A2 A3 u v 1 (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3) = 0 := g.row
  refine ⟨h3, one_mk2, h2, L.hz3, rfl, L.hz2, L.k3, one_k, L.k2, L.hv, L.cub, fst_cu L.ha3 L.hs3, fst_cu L.ha1 L.hs1, fst_cu L.ha2 L.hs2, let_cu L.e3 f3 (by ring), let_cu L.e1 f1 (by ring), let_cu L.e2 f2 (by ring), ?_, ?_⟩
  · rw [rO_c5 B2 B3 (mk2 u 0 1) Y (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3), nO_c5]
    have i2 := dO_c5 B3 z3 (mk2 (y : ℂ) 0 0) (mk2 u 0 1)
    rw [show ((mk2 1 0 0) * 1 * z3 - (mk2 (y : ℂ) 0 0) * B3 * 1 * mk2 u 0 1 ^ 3 : D2) = (dd2 (mk2 (y : ℂ) 0 0) B3 z3 (mk2 u 0 1) 1) from i2]
    exact jj.2.1
  · rw [rO_c5]; exact row

/-- **the letters of a datum in the order of the chart**, all six charts -/
theorem letO_of {c : Fin 6} (g : Good c x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 f V) (L : Let3 c x y A2 A3 w2 w3 u v α1 α2 α3 τ1 τ2 τ3 B2 B3 z2 z3 Y b1 b2 b3 s1 s2 s3) (e2 : δ2 * A2 = (y : ℂ)) (e3 : δ3 * A3 = -(x : ℂ)) :
    LetO (oP c 1 (x : ℂ) (y : ℂ)) (oQ c 1 (x : ℂ) (y : ℂ)) (oJ c 1 (x : ℂ) (y : ℂ)) (oP c 1 A2 A3) (oQ c 1 A2 A3) (oJ c 1 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c 1 w2 w3) (oQ c 1 w2 w3) (oJ c 1 w2 w3) u v
      (oP c (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3)) (oQ c (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3)) (oJ c (α1 * τ1 ^ 3) (α2 * τ2 ^ 3) (α3 * τ3 ^ 3))
      (oP c 1 B2 B3) (oQ c 1 B2 B3) (oJ c 1 B2 B3) (oP c 1 z2 z3) (oQ c 1 z2 z3) (oJ c 1 z2 z3) Y (oP c (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3)) (oQ c (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3)) (oJ c (b1 * s1 ^ 3) (b2 * s2 ^ 3) (b3 * s3 ^ 3)) := by
  fin_cases c
  · exact letO_c0 g L e2 e3
  · exact letO_c1 g L e2 e3
  · exact letO_c2 g L e2 e3
  · exact letO_c3 g L e2 e3
  · exact letO_c4 g L e2 e3
  · exact letO_c5 g L e2 e3

end Chart

end K40W

#print axioms K40W.LetO.fold
#print axioms K40W.letO_of

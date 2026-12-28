import RspBox
import TileSoundN
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000

/-!
# RspBoxN: the second tile of a box in `(T, v)` of a real class

`rsp_core`: what the second tile gives before any exclusion: with `det` not zero the linear layer has one solution, and `H = v oA + S^2 oB`.
`boxW_sound`: the window test: `H = 0` gives `e S^2 < b v` and, with `lo`, `a v < e S^2`. (The proof of `rsp_core` is the one of `boxC_sound`, written by a script.) -/

namespace P32T
open GK F7W PTM PT WT Complex P32L

theorem rsp_core {cb : Bl} {B : BoxD} (h : posOk cb B = true) (hg : (pinsB (B.bl ++ cb) LAY B.xc B.hw).2 = true)
    (htube : tubeOkG RspS LAY B.R (pinsB (B.bl ++ cb) LAY B.xc B.hw).1 = true) (hnear : nearOk LAY 15 B.R B.P = true) {q : TL ℝ} (hq : Act q) (hc : InB cb (cls q))
    (hv : 0 < q.v) (hT : pt2 q ∈ (tG LAY 2 15 B.tP).box) :
    ∃ (z : Fin 24 → ℂ) (x : Xn ℂ), Pins 2 (pinsB (B.bl ++ cb)) (pvR q) ∧ (tG LAY 2 24 B.tR).InTube (pt2 q) z ∧
      (∀ j, semAt LAY.SC (toBn LAY B.tR.xc B.tR.hw (pt2 q)) (List.ofFn z) (pvR q (pt2 q)) (RspOutP one40) (RspOutO.getD j 0) =
        ([x.oA, x.oB, (qC q).toPt.v * x.oA + (qC q).toPt.S * (qC q).toPt.S * x.oB, dA (qC q).toPt * dD (qC q).toPt - dB (qC q).toPt * dC (qC q).toPt, 1, -1] : List ℂ).getD j
          (semAt LAY.SC (toBn LAY B.tR.xc B.tR.hw (pt2 q)) (List.ofFn z) (pvR q (pt2 q)) (RspOutP one40) (RspOutO.getD j 0))) ∧
      (dA (qC q).toPt * dD (qC q).toPt - dB (qC q).toPt * dC (qC q).toPt ≠ 0 →
        (∀ y : Un ℂ, Lin (qC q).toPt ⟨0, 0, 0, 0, 0⟩ y → y = ⟨0, 0, 0, 0, 0⟩) ∧
        ∀ y : Un ℂ, Lin (qC q).toPt (rhsH (PH2 (qC q) (m3C q)) (PH3 (qC q) (m2C q)) (PH0 (qC q))) y →
          HH (qC q).toPt y ((qC q).toPt.om * PH0 (qC q)) (PH2 (qC q) (m3C q)) (PH3 (qC q) (m2C q)) = (qC q).toPt.v * x.oA + (qC q).toPt.S^2 * x.oB) := by
  have hT' : pt2 q ∈ (tG LAY 2 24 B.tR).box := hT
  obtain ⟨-, -, -, hout⟩ := pos_box h hq hc hT
  have hbox : boxOk 2 B.tR = true := by
    simp only [posOk, Bool.and_eq_true] at h
    exact h.1
  have hpv : Pins 2 (pinsB (B.bl ++ cb)) (pvR q) := pinsB_ok (hout.append hc)
  have hgood : (tG LAY 2 24 B.tR).Good (ZF 24 (FR q)) := gt_good (T := B.tR) facts RspS_ok hpv (meansR q) hbox hg htube
  obtain ⟨hcen, hlen, hrad⟩ := tubeOkG_len htube
  obtain ⟨z, hz, hin⟩ := hgood.ex _ hT'
  obtain ⟨hl, htl⟩ := second h hq hc (by norm_num) hT' hcen hnear hin (fun i hi => by
    have h1 : FR q (pt2 q) z i = 0 := hz i (by omega)
    rwa [FR, ite_eq_left hi] at h1)
  have hc1 : (List.ofFn z).getD 1 0 = (q.c : ℂ) := hl 1 (by norm_num)
  have hl2 : lt2 (List.ofFn z) (pvR q (pt2 q)) = m2C q := by
    show ((List.ofFn z).getD 1 0)^3 * ((outF q 9 : ℝ) : ℂ) = _
    rw [hc1]
    rfl
  have hl3 : lt3 (List.ofFn z) (pvR q (pt2 q)) = m3C q := by
    show ((List.ofFn z).getD 1 0)^3 * ((outF q 10 : ℝ) : ℂ) = _
    rw [hc1]
    rfl
  set x : Xn ℂ := xn (List.ofFn z) with hx
  set p : Pt ℂ := (qC q).toPt with hp
  set k2 : ℂ := PH2 (qC q) (m3C q) with hk2
  set k3 : ℂ := PH3 (qC q) (m2C q) with hk3
  set k0 : ℂ := PH0 (qC q) with hk0
  have hlin : ∀ i < 9, linF p x k2 k3 k0 i = 0 := by
    intro i hi
    have h1 : FR q (pt2 q) z (i + 15) = 0 := hz (i + 15) (by omega)
    rw [FR, ite_eq_right (by omega), Nat.add_sub_cancel, htl, hl2, hl3] at h1
    exact h1
  -- the linear part is unique
  have huniq : ∀ d : Xn ℂ, (∀ i < 9, linH p d k2 k3 k0 i = 0) → d = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    intro d hd
    have h1 := lin_zero hgood hT' hin hz (d := dvec d) (fun e i hi => by
      show FR q (pt2 q) (fun i => z i + e * dvec d i) i = 0
      have e1 : tlR (List.ofFn fun i => z i + e * dvec d i) (pvR q (pt2 q)) = tlMap Complex.ofRealHom q :=
        (tlR_congr _ (dvec_first z d e)).trans htl
      have e2 : lt2 (List.ofFn fun i => z i + e * dvec d i) (pvR q (pt2 q)) = m2C q := by
        rw [← hl2]
        simp only [lt2, dvec_first z d e 1 (by norm_num)]
      have e3 : lt3 (List.ofFn fun i => z i + e * dvec d i) (pvR q (pt2 q)) = m3C q := by
        rw [← hl3]
        simp only [lt3, dvec_first z d e 1 (by norm_num)]
      by_cases hi' : i < 15
      · rw [FR, ite_eq_left hi', e1, ← htl]
        have h2 : FR q (pt2 q) z i = 0 := hz i hi
        rwa [FR, ite_eq_left hi'] at h2
      · rw [FR, ite_eq_right hi', e1, e2, e3, xn_dvec]
        show linF p (xL x d e) k2 k3 k0 (i - 15) = 0
        rw [linF_line p x d e k2 k3 k0 (by omega), hlin _ (by omega), hd _ (by omega), mul_zero, add_zero])
    have g : ∀ (j : ℕ) (hj : j < 24), dvec d ⟨j, hj⟩ = 0 := fun j hj => h1 ⟨j, hj⟩
    cases d
    simp only [Xn.mk.injEq]
    exact ⟨g 15 (by norm_num), g 16 (by norm_num), g 17 (by norm_num), g 18 (by norm_num), g 19 (by norm_num), g 20 (by norm_num),
      g 21 (by norm_num), g 22 (by norm_num), g 23 (by norm_num)⟩
  -- the exclusion
  have hvC : p.v ≠ 0 := by
    show Complex.ofRealHom q.v ≠ 0
    exact Complex.ofReal_ne_zero.mpr hv.ne'
  have htC : 1 + p.t ≠ 0 := by
    have h1 : (1 + q.t : ℝ) ≠ 0 := by have := hq.t0; positivity
    show (1 : ℂ) + (q.t : ℂ) ≠ 0
    exact_mod_cast h1
  have hsem : ∀ j, semAt LAY.SC (toBn LAY B.tR.xc B.tR.hw (pt2 q)) (List.ofFn z) (pvR q (pt2 q)) (RspOutP one40) (RspOutO.getD j 0) =
      ([x.oA, x.oB, p.v * x.oA + p.S * p.S * x.oB, dA p * dD p - dB p * dC p, 1, -1] : List ℂ).getD j (semAt LAY.SC (toBn LAY B.tR.xc B.tR.hw (pt2 q)) (List.ofFn z) (pvR q (pt2 q)) (RspOutP one40) (RspOutO.getD j 0)) := by
    intro j
    rcases j with _ | _ | _ | _ | _ | _ | j
    · exact RspOut_out0 one40_eq _ _ _
    · exact RspOut_out1 one40_eq _ _ _
    · refine (RspOut_out2 one40_eq _ _ _).trans ?_
      rw [htl]
      rfl
    · refine (RspOut_out3 one40_eq _ _ _).trans ?_
      rw [htl]
      rfl
    · exact RspOut_out4 one40_eq _ _ _
    · exact RspOut_out5 one40_eq _ _ _
    · rfl
  refine ⟨z, x, hpv, hin.inTube hgood, hsem, fun hdet' => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨w, hw, r0, r2, r7, r8⟩ := split p y hvC hdet' 0 0 0 k2 k3 k0
    have hL : Lin p (rhsH 0 0 0) (un p w) := by
      rw [hw]
      have e : (rhsH 0 0 0 : Rhs ℂ) = ⟨0, 0, 0, 0, 0⟩ := by simp only [rhsH, neg_zero, zero_div]
      rw [e]
      exact hy
    have h1 := huniq w (fun i hi => by
      by_cases h7 : i < 7
      · rw [linH, ite_eq_left h7]
        exact linF_of_Lin p w hvC htC 0 0 0 hL r0 r2 h7
      · rw [linH, ite_eq_right h7]
        obtain rfl | rfl : i = 7 ∨ i = 8 := by omega
        · exact r7
        · exact r8)
    rw [← hw, h1]
    simp only [un, mul_zero, add_zero]
  · obtain ⟨w, hw, r0, r2, r7, r8⟩ := split p y hvC hdet' k2 k3 k0 k2 k3 k0
    have hL : Lin p (rhsH k2 k3 k0) (un p w) := by
      rw [hw]
      exact hy
    have hwl : ∀ i < 9, linF p w k2 k3 k0 i = 0 := by
      intro i hi
      by_cases h7 : i < 7
      · exact linF_of_Lin p w hvC htC k2 k3 k0 hL r0 r2 h7
      · obtain rfl | rfl : i = 7 ∨ i = 8 := by omega
        · exact r7
        · exact r8
    set d : Xn ℂ := ⟨w.U1 - x.U1, w.U2 - x.U2, w.L1 - x.L1, w.L2 - x.L2, w.W - x.W, w.G - x.G, w.Q - x.Q, w.oA - x.oA, w.oB - x.oB⟩ with hd
    have hxd : xL x d 1 = w := by
      cases w
      simp only [xL, hd, one_mul, add_sub_cancel]
    have h1 := huniq d (fun i hi => by
      have h2 := linF_line p x d 1 k2 k3 k0 hi
      rw [hxd, hwl i hi, hlin i hi] at h2
      linear_combination -h2)
    have hA : w.oA = x.oA := by
      have h2 : d.oA = 0 := by rw [h1]
      exact sub_eq_zero.mp h2
    have hB : w.oB = x.oB := by
      have h2 : d.oB = 0 := by rw [h1]
      exact sub_eq_zero.mp h2
    rw [← hw, HH_eq p w k2 k3 k0 r7 r8, hA, hB]

/-- **a passed (T, v) box of a real class** -/
theorem boxW_sound {cb : Bl} {B : BoxD} {lo : Bool} {a b e : ℕ} (h : posOk cb B = true) (hR : rspW cb B lo a b e = true) {q : TL ℝ} (hq : Act q)
    (hc : InB cb (cls q)) (hv : 0 < q.v) (hT : pt2 q ∈ (tG LAY 2 15 B.tP).box) :
    (∀ z : Un ℂ, Lin (qC q).toPt ⟨0, 0, 0, 0, 0⟩ z → z = ⟨0, 0, 0, 0, 0⟩) ∧
    ∀ z : Un ℂ, Lin (qC q).toPt (rhsH (PH2 (qC q) (m3C q)) (PH3 (qC q) (m2C q)) (PH0 (qC q))) z →
      HH (qC q).toPt z ((qC q).toPt.om * PH0 (qC q)) (PH2 (qC q) (m3C q)) (PH3 (qC q) (m2C q)) = 0 →
        (e : ℝ) * q.S^2 < b * q.v ∧ (lo = true → (a : ℝ) * q.v < e * q.S^2) := by
  have hT' : pt2 q ∈ (tG LAY 2 24 B.tR).box := hT
  have hbox : boxOk 2 B.tR = true := by
    simp only [posOk, Bool.and_eq_true] at h
    exact h.1
  simp only [rspW, Bool.and_eq_true] at hR
  obtain ⟨hg, htube, hnear, hwin⟩ := hR
  obtain ⟨z, x, hpv, htub, hsem, hcore⟩ := rsp_core h hg htube hnear hq hc hv hT
  obtain ⟨hcen, hlen, hrad⟩ := tubeOkG_len htube
  obtain ⟨hdet, t1, t2, t3⟩ := winOk_sound (T := B.tR) (m := 24) facts hpv hbox hg hcen hlen hrad (progWF_of_b rfl) hwin hT' htub hsem
  obtain ⟨hu, hH⟩ := hcore hdet
  refine ⟨hu, fun y hy h0 => ?_⟩
  rw [hH y hy] at h0
  have h0' : ((q.v : ℝ) : ℂ) * x.oA + ((q.S : ℝ) : ℂ)^2 * x.oB = 0 := h0
  have u1 : (I * ((b : ℂ) * x.oB + (e : ℂ) * x.oA)).re < 0 := t1
  have u2 : (I * x.oB).re < 0 := t2
  have re0 : (I * (((q.v : ℝ) : ℂ) * x.oA + ((q.S : ℝ) : ℂ)^2 * x.oB)).re = q.v * (I * x.oA).re + q.S^2 * (I * x.oB).re := by
    rw [show I * (((q.v : ℝ) : ℂ) * x.oA + ((q.S : ℝ) : ℂ)^2 * x.oB) = ((q.v : ℝ) : ℂ) * (I * x.oA) + ((q.S^2 : ℝ) : ℂ) * (I * x.oB) by push_cast; ring,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have e0 : q.v * (I * x.oA).re + q.S^2 * (I * x.oB).re = 0 := by
    rw [← re0, h0', mul_zero, Complex.zero_re]
  have cmb : ∀ n : ℕ, (I * ((n : ℂ) * x.oB + (e : ℂ) * x.oA)).re = (n : ℝ) * (I * x.oB).re + (e : ℝ) * (I * x.oA).re := by
    intro n
    rw [show I * ((n : ℂ) * x.oB + (e : ℂ) * x.oA) = ((n : ℝ) : ℂ) * (I * x.oB) + ((e : ℝ) : ℂ) * (I * x.oA) by push_cast; ring,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [cmb] at u1
  constructor
  · -- v (b B + e A) < 0 and v A = - S^2 B: (b v - e S^2) B < 0
    by_contra hcon
    push Not at hcon
    have h1 : q.v * ((b : ℝ) * (I * x.oB).re + (e : ℝ) * (I * x.oA).re) < 0 := mul_neg_of_pos_of_neg hv u1
    have h2 : (b * q.v - e * q.S^2) * (I * x.oB).re = q.v * ((b : ℝ) * (I * x.oB).re + (e : ℝ) * (I * x.oA).re) := by linear_combination (-(e : ℝ)) * e0
    have h3 : 0 ≤ (b * q.v - e * q.S^2) * (I * x.oB).re := mul_nonneg_of_nonpos_of_nonpos (by linarith) u2.le
    linarith
  · intro hlo
    obtain ⟨w1, w2⟩ := t3 hlo
    have w2' : (-I * ((a : ℂ) * x.oB + (e : ℂ) * x.oA)).re < 0 := w2
    rw [show -I * ((a : ℂ) * x.oB + (e : ℂ) * x.oA) = -(I * ((a : ℂ) * x.oB + (e : ℂ) * x.oA)) by ring, Complex.neg_re, cmb] at w2'
    by_contra hcon
    push Not at hcon
    have h1 : 0 < q.v * ((a : ℝ) * (I * x.oB).re + (e : ℝ) * (I * x.oA).re) := mul_pos hv (by linarith)
    have h2 : (a * q.v - e * q.S^2) * (I * x.oB).re = q.v * ((a : ℝ) * (I * x.oB).re + (e : ℝ) * (I * x.oA).re) := by linear_combination (-(e : ℝ)) * e0
    have h3 : (a * q.v - e * q.S^2) * (I * x.oB).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) u2.le
    linarith

end P32T

#print axioms P32T.boxW_sound

-- copy of the library file KSL3/LayPt7T1.lean without its comments: the program reads the statement of the theorem in it
import L323K.LaySSV1
import KSL3.LayLT1
import KSL3.LaySSK1
import L323K.LayFactsV1
import L323K.PointV4

set_option autoImplicit false
set_option maxHeartbeats 0

namespace EKL6.L323

open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG MixTMS EKP1 EKX1 EKX1.PK FarKill1 Q012T1 EKP3B.QuadKill EKP3B.QuadBox EKP3B.QuadBox3b NKTube NKTube.DC10 GBC127A1.TP
open EKP3B.QuadBoxE3 Smale6AllMasses.Class127Dziobek C127Asm

theorem lay_point7T {ρ : Fin 3 → ℝ} {u : Fin 10 → ℂ} (hρ : ∀ t, 0 < ρ t) (hz : Z10 ρ u) (hρ1 : ρ ∈ D1)
    (p b o : ℝ) (y : ℕ → ℂ) (hpd : p = V2.pbo1 ρ 0) (hbd : b = V2.pbo1 ρ 1) (hod : o = V2.pbo1 ρ 2)
    (hyd : y = VE.newE ((V2.pbo1 ρ 1 : ℝ) : ℂ) (xN (ofEV (psi1 ρ u))))
    (hr0 : y 0 * y 1 + 1 - (p : ℂ) ^ 3 * (o : ℂ) ^ 9 * y 9 = 0) (hr1 : y 0 * y 2 + 1 - (p : ℂ) ^ 3 * (o : ℂ) ^ 3 * y 10 = 0)
    (hr2 : (b : ℂ) ^ 6 * y 1 * y 2 + 1 - y 11 = 0) (hr4 : y 7 ^ 3 * y 10 ^ 2 = 1)

    (P0 o0 o1 b1 mhl : ℝ) (hP0 : p ≤ P0 * o ^ 3 * b ^ 4) (ho0 : o0 ≤ o) (ho1 : o ≤ o1) (hb1 : b ≤ b1)
    (ho0p : 0 < o0) (hmhl : 0 < mhl)
    (Zl0 Wl0 : ℝ) (hZl0p : 0 < Zl0) (hWl0p : 0 < Wl0)

    (rkal rkau rbu rhl rhu sabl sabu sahl sahu kabu ep Bwl Bwu : ℝ)
    (h3l : rkal ≤ ‖y 3‖) (h3u : ‖y 3‖ ≤ rkau) (h4u : ‖y 4‖ ≤ rbu) (h5l : rhl ≤ ‖y 5‖) (h5u : ‖y 5‖ ≤ rhu)
    (h6l : sabl ≤ ‖y 6‖) (h6u : ‖y 6‖ ≤ sabu) (h7l : sahl ≤ ‖y 7‖) (h7u : ‖y 7‖ ≤ sahu) (h9u : ‖y 9‖ ≤ kabu)
    (hep : ‖eLay (p : ℂ) (b : ℂ) (o : ℂ) y 0 - 1‖ ≤ ep)
    (hBwl : Bwl ≤ ‖y 7 - (p : ℂ) ^ 2 * (o : ℂ) ^ 6 * ((b : ℂ) ^ 4 * y 3 + y 5)‖)
    (hBwu : ‖y 7 - (p : ℂ) ^ 2 * (o : ℂ) ^ 6 * ((b : ℂ) ^ 4 * y 3 + y 5)‖ ≤ Bwu)
    (h3lp : 0 < rkal) (h5lp : 0 < rhl) (h6lp : 0 < sabl) (h7lp : 0 < sahl)

    (cZ cW cZ4 cW2 c26 c2 : ℝ)
    (mcZ : P0 ^ 2 * o1 ^ 16 * b1 ^ 12 ≤ cZ) (mcW : P0 ^ 2 * o1 ^ 12 * b1 ^ 12 ≤ cW) (mcZ4 : P0 ^ 2 * o1 ^ 16 * b1 ^ 8 ≤ cZ4)
    (mcW2 : P0 ^ 4 * o1 ^ 24 * b1 ^ 20 ≤ cW2) (mc26 : P0 ^ 2 * o1 ^ 12 * b1 ^ 8 ≤ c26) (mc2 : P0 ^ 2 * o1 ^ 6 * b1 ^ 8 ≤ c2)

    (E2u Z2l Z2u EWu Wl Wu : ℝ)
    (cE2 : cZ + cZ4 * rbu / rkal + cZ * sabu / (rkal * Zl0) ≤ E2u) (cZ2l : Z2l ≤ sabl / rkau - E2u) (cZ2u : sabu / rkal + E2u ≤ Z2u)
    (cEW : cW2 * rhu / (rkal * Wl0) ≤ EWu) (cWl : Wl ≤ Bwl / rkau - EWu) (cWu : Bwu / rkal + EWu ≤ Wu) (cWlp : 0 < Wl)

    (lbu twu wq ksT Lu y0r s2 s3 : ℝ) (clb : P0 * o1 ^ 6 * (kabu * Z2u) ≤ lbu) (ctw : c26 * rhu ≤ twu * (Wl * rkal)) (ctw1 : twu < 1)
    (cwq : twu ≤ wq * (1 - twu)) (cks : 1 ≤ ksT ^ 2 * sahl) (cks0 : 0 ≤ ksT) (cLuT : P0 * (ksT / rkal * (1 + wq)) + ep + lbu ≤ Lu) (hLu1 : Lu < 1)
    (cy0T : Lu ≤ y0r ^ 2 * (1 - Lu)) (cy0r : 0 ≤ y0r) (cs2 : Lu ≤ s2 ^ 2 * (Z2l - (1 + Lu) * cZ)) (cs20 : 0 ≤ s2) (cs2p : 0 < Z2l - (1 + Lu) * cZ)
    (cs3 : Lu ≤ s3 ^ 2 * (Wl - Lu * cW)) (cs30 : 0 ≤ s3) (cs3p : 0 < Wl - Lu * cW)
    (cT1 : c2 * y0r + P0 * o1 ^ 6 * s2 + P0 * s3 < 1)

    (cmh : mhl ≤ 1 - (b1 ^ 6 * o1 ^ 6 + (b1 ^ 6 * (c2 * o1 ^ 6) + o1 ^ 4)))

    (K n0u Bl Bu Hu Lb Bb Hb rb dsep dl Ub rsb Bvl rhoL eL0 eL1 eL2 c266 cA cB Gvl XLk X3Uk rhk sahk Glk : ℝ)
    (dn0 : ‖ne1 (p : ℂ) (b : ℂ) (o : ℂ) y‖ ≤ n0u) (dB1l : Bl ≤ ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 1‖)
    (dB1u : ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 1‖ ≤ Bu) (dH2 : ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 2‖ ≤ Hu)
    (dL6 : Lb ≤ ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 6‖) (dB7 : ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 7‖ ≤ Bb)
    (dH8 : ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 8‖ ≤ Hb)
    (dsp : dsep ≤ ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 1 - eO (p : ℂ) (b : ℂ) (o : ℂ) y 2‖)
    (cK1 : 1 < K) (cK2 : K ≤ 2) (cn0 : 0 < n0u) (crbu : 0 < rbu) (cBl : 0 < Bl) (cHu : 0 < Hu)
    (cUb : P0 ^ 3 * (o1 * b1) ^ 12 * n0u ≤ Ub) (cdich : K ^ 2 * Ub * Hu < (K - 1) * Bl ^ 2) (crsb : K * Ub / Bl ≤ rsb)
    (crsb1 : rsb < 1)
    (crb : 0 ≤ rb) (cqbb : Bb * rb + Hb * rb ^ 2 < Lb)
    (cdl0 : 0 ≤ dl) (cdl1 : dl ≤ 1) (cdl2 : dl * (3 * Hu + Bu) ≤ dsep - Ub) (cHB : 0 < 3 * Hu + Bu)

    (cwd : K ^ 2 * (cW * rkau) * (c26 * rhu) < (K - 1) * Bwl ^ 2) (cws1 : K * (c26 * rhu) ≤ Bwl) (cwl1 : K * (cW * rkau) ≤ Bwl)
    (cBvl : Bvl ≤ sabl - cZ * rkau - cZ4 * rbu) (cBvlp : 0 < Bvl) (cvd : K ^ 2 * (cZ * rkau) * (cZ4 * rbu) < (K - 1) * Bvl ^ 2)
    (cZl0 : Zl0 ≤ Bvl / (K * rkau) - cZ) (cWl0 : Wl0 ≤ Bwl / (K * rkau))

    (cL1a : rhoL ≤ Bl / (K * Hu)) (cL1 : Bl / (K * Hu) + 1 ≤ Bwl / (K * (cW * rkau)) * (Bl / (K * Hu) - rhoL))
    (cL2 : K * (c26 * rhu) / Bwl * (rhoL + dl + 1) ≤ dl) (crhoL : 0 ≤ rhoL)
    (cf0 : 0 ≤ eL0) (cf1 : 0 ≤ eL1) (cf2 : 0 ≤ eL2) (mc266 : P0 ^ 2 * o1 ^ 12 * b1 ^ 14 ≤ c266)
    (cw0 : c266 ^ 2 ≤ eL0 ^ 2 * rhoL * mhl ^ 2) (cw1 : (b1 * o1) ^ 12 ≤ eL1 ^ 2 * (Bl / (K * Hu)) * mhl ^ 2)
    (cw2 : o1 ^ 8 ≤ eL2 ^ 2 * rb * mhl ^ 2) (cfs : eL0 + eL1 + eL2 < 1)

    (cLS : rsb * (K * rhu / Bwl) < (1 - rsb) * (Bvl / (K * rkau * cW2) - b1 ^ 6 - K * rhu / Bwl))
    (mcA : P0 ^ 4 * o1 ^ 24 * b1 ^ 26 ≤ cA) (mcB : P0 ^ 4 * o1 ^ 32 * b1 ^ 20 ≤ cB) (cSLm : rsb ≤ mhl)
    (cSL : (1 + rsb) * (cA + K * rbu * cB / Bvl) < Bwl * (mhl - rsb) / (K * rkau))

    (cGvl : Gvl ≤ sabl - cZ4 * (b1 ^ 4 * rkau * (1 + K * cZ4 * rbu / Bvl) + rbu)) (cGvlp : 0 < Gvl)
    (cGlk : Glk ≤ sahk - b1 ^ 2 * (c26 * (b1 ^ 4 * rkau * (1 + K * (c26 * rhu) / Bwl) + rhu))) (cGlkp : 0 < Glk)
    (h5k : ‖y 5‖ ≤ rhk * b ^ 4) (h7k : sahk ≤ b ^ 2 * ‖y 7‖)
    (b0 : ℝ) (hb0 : b0 ≤ b) (hb00 : 0 < b0)
    (cXLk : XLk ≤ 1 - rhk / Glk - o1 ^ 8 * rbu / (Gvl * b0 ^ 6))
    (cX3Uk : 1 + o1 ^ 8 * rbu / (Gvl * b0 ^ 6) + (b1 ^ 6 * o1 ^ 6 * (1 + c2) + o1 ^ 4) * (rhk / Glk) ≤ X3Uk)
    (cSSk : rsb * X3Uk < XLk) :
    EKL1.QA (ρ, u) := by
  intro zp hp
  subst hpd hbd hod hyd
  have hl := lfacts hρ hz hρ1
  dsimp only at hl
  obtain ⟨pp, bp, op, M0, M1, M2, M3, U0, U2, U3, U4, U5, U6, U7, U8, U9⟩ := hl
  obtain ⟨-, -, -, E0, E1, E2, E3, ⟨lc, lB, c0, c1, c2', b0', b1', b2'⟩, -, -, -⟩ := facts1 hρ hz hρ1
  set p : ℝ := V2.pbo1 ρ 0 with hpd
  set b : ℝ := V2.pbo1 ρ 1 with hbd
  set o : ℝ := V2.pbo1 ρ 2 with hod
  set y : ℕ → ℂ := VE.newE ((b : ℝ) : ℂ) (xN (ofEV (psi1 ρ u))) with hyd

  have hP0p : 0 < P0 := by
    have h1 : 0 < P0 * o ^ 3 * b ^ 4 := lt_of_lt_of_le pp hP0
    have h2 : 0 < o ^ 3 * b ^ 4 := by positivity
    have e : P0 = (P0 * o ^ 3 * b ^ 4) / (o ^ 3 * b ^ 4) := by rw [eq_div_iff h2.ne']; ring
    rw [e]; exact div_pos h1 h2
  have mono := fun (a c d : ℕ) => lmono pp.le op.le bp.le hP0p.le hP0 ho1 hb1 a c d
  have ms2 : p ^ 2 ≤ c2 := by have := mono 2 0 0; norm_num at this; linarith only [this, mc2]
  have msZ : p ^ 2 * o ^ 10 * b ^ 4 ≤ cZ := by have := mono 2 10 4; norm_num at this; linarith only [this, mcZ]
  have msW : p ^ 2 * o ^ 6 * b ^ 4 ≤ cW := by have := mono 2 6 4; norm_num at this; linarith only [this, mcW]
  have msZ4 : p ^ 2 * o ^ 10 ≤ cZ4 := by have := mono 2 10 0; norm_num at this; linarith only [this, mcZ4]
  have ms26 : p ^ 2 * o ^ 6 ≤ c26 := by have := mono 2 6 0; norm_num at this; linarith only [this, mc26]
  have msW2 : p ^ 4 * o ^ 12 * b ^ 4 ≤ cW2 := by have := mono 4 12 4; norm_num at this; linarith only [this, mcW2]
  have ms266 : p ^ 2 * o ^ 6 * b ^ 6 ≤ c266 := by have := mono 2 6 6; norm_num at this; linarith only [this, mc266]
  have msA : p ^ 4 * o ^ 12 * b ^ 10 ≤ cA := by have := mono 4 12 10; norm_num at this; linarith only [this, mcA]
  have msB : p ^ 4 * o ^ 20 * b ^ 4 ≤ cB := by have := mono 4 20 4; norm_num at this; linarith only [this, mcB]
  have b10 : 0 ≤ b1 := le_trans bp.le hb1
  have o10 : 0 ≤ o1 := le_trans op.le ho1
  have b6 : b ^ 6 ≤ b1 ^ 6 := pow_le_pow_left₀ bp.le hb1 6
  have o6 : o ^ 6 ≤ o1 ^ 6 := pow_le_pow_left₀ op.le ho1 6
  have o4 : o ^ 4 ≤ o1 ^ 4 := pow_le_pow_left₀ op.le ho1 4

  have hmh : mhl ≤ 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) := by
    have t1 : b ^ 6 * o ^ 6 ≤ b1 ^ 6 * o1 ^ 6 := mul_le_mul b6 o6 (by positivity) (by positivity)
    have t2 : b ^ 6 * (p ^ 2 * o ^ 6) ≤ b1 ^ 6 * (c2 * o1 ^ 6) :=
      mul_le_mul b6 (mul_le_mul ms2 o6 (by positivity) (le_trans (by positivity) ms2)) (by positivity) (by positivity)
    linarith only [t1, t2, o4, cmh]
  have mhp : 0 < 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) := lt_of_lt_of_le hmhl hmh
  have mh1 : 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) ≤ 1 := by
    have : 0 ≤ b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4) := by positivity
    linarith only [this]

  have rkalp : 0 < rkal := h3lp
  have rkau0 : 0 < rkau := lt_of_lt_of_le h3lp (le_trans h3l h3u)
  have rhu0 : 0 < rhu := lt_of_lt_of_le h5lp (le_trans h5l h5u)
  have rbu0 : 0 ≤ rbu := le_trans (norm_nonneg _) h4u
  have cWp : 0 < cW := lt_of_lt_of_le (by positivity) msW
  have c26p : 0 < c26 := lt_of_lt_of_le (by positivity) ms26
  have cZp : 0 < cZ := lt_of_lt_of_le (by positivity) msZ
  have cZ4p : 0 < cZ4 := lt_of_lt_of_le (by positivity) msZ4
  have c2p : 0 ≤ c2 := le_trans (by positivity) ms2
  have K0 : 0 < K := by linarith only [cK1]
  have Bwlp : 0 < Bwl := lt_of_lt_of_le (by positivity) cwl1

  have hp3 : p ^ 3 * o ^ 3 ≤ P0 ^ 3 * (o * b) ^ 12 := by
    have := pow_le_pow_left₀ pp.le hP0 3
    calc p ^ 3 * o ^ 3 ≤ (P0 * o ^ 3 * b ^ 4) ^ 3 * o ^ 3 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = P0 ^ 3 * (o * b) ^ 12 := by ring
  have hob : (o * b) ^ 12 ≤ (o1 * b1) ^ 12 := pow_le_pow_left₀ (by positivity) (mul_le_mul ho1 hb1 bp.le o10) 12
  have n0e : eO (p : ℂ) (b : ℂ) (o : ℂ) y 0 = (p : ℂ) * ne1 (p : ℂ) (b : ℂ) (o : ℂ) y := eO0_eq _ _ _ _ hr0 hr1
  obtain ⟨U, hUd⟩ : ∃ x : ℝ, x = p ^ 3 * o ^ 3 * n0u := ⟨_, rfl⟩
  have hU : ‖lc * PN ρ u 1‖ ≤ U := by
    rw [c0, n0e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < p ^ 2 * o ^ 3), abs_of_pos pp, hUd]
    calc p ^ 2 * o ^ 3 * (p * ‖ne1 (p : ℂ) (b : ℂ) (o : ℂ) y‖) ≤ p ^ 2 * o ^ 3 * (p * n0u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dn0 pp.le) (by positivity)
      _ = p ^ 3 * o ^ 3 * n0u := by ring
  have hBm : Bl ≤ ‖lc * BN ρ u 1‖ := by rw [c1]; exact dB1l
  have hBuN : ‖lc * BN ρ u 1‖ ≤ Bu := by rw [c1]; exact dB1u
  have hH : ‖lc * PN ρ u 3‖ ≤ Hu := by rw [c2']; exact dH2
  have hδ : dsep ≤ ‖lc * BN ρ u 1 - lc * PN ρ u 3‖ := by rw [c1, c2']; exact dsp
  have hUb : U ≤ Ub := by
    rw [hUd]
    calc p ^ 3 * o ^ 3 * n0u ≤ P0 ^ 3 * (o * b) ^ 12 * n0u := mul_le_mul_of_nonneg_right hp3 cn0.le
      _ ≤ P0 ^ 3 * (o1 * b1) ^ 12 * n0u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hob (by positivity)) cn0.le
      _ ≤ Ub := cUb
  have Upos : 0 < U := by rw [hUd]; positivity
  have hKU : K ^ 2 * U * Hu < (K - 1) * Bl ^ 2 := by
    have : K ^ 2 * U * Hu ≤ K ^ 2 * Ub * Hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUb (by positivity)) cHu.le
    linarith only [this, cdich]
  obtain ⟨rs, hrsd⟩ : ∃ x : ℝ, x = K * U / Bl := ⟨_, rfl⟩
  obtain ⟨rl, hrld⟩ : ∃ x : ℝ, x = Bl / (K * Hu) := ⟨_, rfl⟩
  have hs : Hu * rs ^ 2 - Bl * rs + U < 0 := by
    rw [hrsd]
    have e : Hu * (K * U / Bl) ^ 2 - Bl * (K * U / Bl) + U = U * (Hu * K ^ 2 * U / Bl ^ 2 - (K - 1)) := by field_simp <;> ring
    rw [e]; apply mul_neg_of_pos_of_neg Upos
    rw [sub_neg, div_lt_iff₀ (by positivity)]; linarith only [hKU]
  have hl : Hu * rl ^ 2 - Bl * rl + U < 0 := by
    rw [hrld]
    have e : Hu * (Bl / (K * Hu)) ^ 2 - Bl * (Bl / (K * Hu)) + U = U - (K - 1) * Bl ^ 2 / (K ^ 2 * Hu) := by field_simp <;> ring
    rw [e, sub_neg, lt_div_iff₀ (by positivity)]; linarith only [hKU]
  have hrs0 : 0 ≤ rs := by rw [hrsd]; positivity
  have hsl : rs ≤ rl := by
    rw [hrsd, hrld, div_le_div_iff₀ cBl (by positivity)]
    have h1 : (K - 1) * Bl ^ 2 ≤ 1 * Bl ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [cK2]) (sq_nonneg _)
    linarith only [hKU, h1]
  have hrsb' : rs ≤ rsb := by
    rw [hrsd]; exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUb K0.le) cBl.le) crsb
  have hrs1 : rs < 1 := lt_of_le_of_lt hrsb' crsb1
  have hdl2r : dl * (3 * Hu + Bu) ≤ dsep - U := by linarith only [cdl2, hUb]

  have hLb : Lb ≤ ‖lB * PN ρ u 2‖ := by rw [b0']; exact dL6
  have hBb : ‖lB * BN ρ u 2‖ ≤ Bb := by rw [b1']; exact dB7
  have hHb : ‖lB * PN ρ u 3‖ ≤ Hb := by rw [b2']; exact dH8

  obtain ⟨lw, hlwd⟩ : ∃ z : ℂ, z = ((p ^ 2 * o ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have A4 : lw * u 4 = ((p ^ 2 * o ^ 6 * b ^ 4 : ℝ) : ℂ) * y 3 := by rw [U4, hlwd]; push_cast; ring
  have A8 : lw * u 8 = ((p ^ 2 * o ^ 6 : ℝ) : ℂ) * y 5 := by rw [U8, hlwd]; push_cast; ring
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast pp.ne'
  have hoc : (o : ℂ) ≠ 0 := by exact_mod_cast op.ne'
  have A6 : lw * (u 4 - u 6 + u 8) = -(y 7 - (p : ℂ) ^ 2 * (o : ℂ) ^ 6 * ((b : ℂ) ^ 4 * y 3 + y 5)) := by
    rw [hlwd, U4, U6, U8]; push_cast; field_simp <;> ring
  obtain ⟨Aw, hAwd⟩ : ∃ x : ℝ, x = p ^ 2 * o ^ 6 * b ^ 4 * rkau := ⟨_, rfl⟩
  obtain ⟨Cw, hCwd⟩ : ∃ x : ℝ, x = p ^ 2 * o ^ 6 * rhu := ⟨_, rfl⟩
  have hAw : ‖lw * u 4‖ ≤ Aw := by rw [A4, lnreal (by positivity), hAwd]; exact mul_le_mul_of_nonneg_left h3u (by positivity)
  have hCw : ‖lw * u 8‖ ≤ Cw := by rw [A8, lnreal (by positivity), hCwd]; exact mul_le_mul_of_nonneg_left h5u (by positivity)
  have hBw : Bwl ≤ ‖lw * (u 4 - u 6 + u 8)‖ := by rw [A6, norm_neg]; exact hBwl
  have Aw0 : 0 < Aw := by rw [hAwd]; positivity
  have Cw0 : 0 < Cw := by rw [hCwd]; positivity
  have AwB : Aw ≤ cW * rkau := by rw [hAwd]; exact mul_le_mul_of_nonneg_right msW rkau0.le
  have CwB : Cw ≤ c26 * rhu := by rw [hCwd]; exact mul_le_mul_of_nonneg_right ms26 rhu0.le
  have wdp : K ^ 2 * Aw * Cw < (K - 1) * Bwl ^ 2 := by
    have h1 : Aw * Cw ≤ (cW * rkau) * (c26 * rhu) := mul_le_mul AwB CwB Cw0.le (le_trans Aw0.le AwB)
    have h2 : K ^ 2 * (Aw * Cw) ≤ K ^ 2 * ((cW * rkau) * (c26 * rhu)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [h2, cwd]
  obtain ⟨ws, hwsd⟩ : ∃ x : ℝ, x = K * Cw / Bwl := ⟨_, rfl⟩
  obtain ⟨wl, hwld⟩ : ∃ x : ℝ, x = Bwl / (K * Aw) := ⟨_, rfl⟩
  have hws : Aw * ws ^ 2 - Bwl * ws + Cw < 0 := by
    rw [hwsd]
    have e : Aw * (K * Cw / Bwl) ^ 2 - Bwl * (K * Cw / Bwl) + Cw = Cw * (Aw * K ^ 2 * Cw / Bwl ^ 2 - (K - 1)) := by field_simp <;> ring
    rw [e]; apply mul_neg_of_pos_of_neg Cw0
    rw [sub_neg, div_lt_iff₀ (by positivity)]; linarith only [wdp]
  have hwl : Aw * wl ^ 2 - Bwl * wl + Cw < 0 := by
    rw [hwld]
    have e : Aw * (Bwl / (K * Aw)) ^ 2 - Bwl * (Bwl / (K * Aw)) + Cw = Cw - (K - 1) * Bwl ^ 2 / (K ^ 2 * Aw) := by field_simp <;> ring
    rw [e, sub_neg, lt_div_iff₀ (by positivity)]; linarith only [wdp]
  have hwsl : ws ≤ wl := by
    rw [hwsd, hwld, div_le_div_iff₀ Bwlp (by positivity)]
    have h1 : (K - 1) * Bwl ^ 2 ≤ 1 * Bwl ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [cK2]) (sq_nonneg _)
    linarith only [wdp, h1]
  have hws0 : 0 < ws := by rw [hwsd]; positivity
  have hws1 : ws ≤ 1 := by
    rw [hwsd, div_le_one Bwlp]; linarith only [mul_le_mul_of_nonneg_left CwB K0.le, cws1]
  have hwl1 : 1 ≤ wl := by
    rw [hwld, one_le_div (by positivity)]; linarith only [mul_le_mul_of_nonneg_left AwB K0.le, cwl1]
  have hwsb : ws ≤ K * (c26 * rhu) / Bwl := by
    rw [hwsd]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left CwB K0.le) Bwlp.le
  have hwlb : Bwl / (K * (cW * rkau)) ≤ wl := by
    rw [hwld]; exact div_le_div_of_nonneg_left Bwlp.le (by positivity) (mul_le_mul_of_nonneg_left AwB K0.le)

  obtain ⟨lv, hlvd⟩ : ∃ z : ℂ, z = ((p ^ 2 * o ^ 6 : ℝ) : ℂ) := ⟨_, rfl⟩
  have V4 : lv * u 4 = ((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 := by rw [U4, hlvd]; push_cast; ring
  have V7 : lv * u 7 = ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4 := by rw [U7, hlvd]; push_cast; ring
  have V5 : lv * (u 4 - u 5 + u 7) = ((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 - y 6 + ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4 := by
    rw [hlvd, U4, U5, U7]; push_cast; field_simp <;> ring
  obtain ⟨Av, hAvd⟩ : ∃ x : ℝ, x = p ^ 2 * o ^ 10 * b ^ 4 * rkau := ⟨_, rfl⟩
  obtain ⟨Cv, hCvd⟩ : ∃ x : ℝ, x = p ^ 2 * o ^ 10 * rbu := ⟨_, rfl⟩
  have hAv : ‖lv * u 4‖ ≤ Av := by rw [V4, lnreal (by positivity), hAvd]; exact mul_le_mul_of_nonneg_left h3u (by positivity)
  have hCv : ‖lv * u 7‖ ≤ Cv := by rw [V7, lnreal (by positivity), hCvd]; exact mul_le_mul_of_nonneg_left h4u (by positivity)
  have hBv : Bvl ≤ ‖lv * (u 4 - u 5 + u 7)‖ := by
    rw [V5]
    have a := norm_sub_norm_le (y 6) (((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 + ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4)
    have b' := norm_add_le (((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3) (((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4)
    rw [lnreal (by positivity), lnreal (by positivity)] at b'
    have c := mul_le_mul msZ h3u (norm_nonneg _) cZp.le
    have d := mul_le_mul msZ4 h4u (norm_nonneg _) cZ4p.le
    have e : ‖((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 - y 6 + ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4‖ =
        ‖y 6 - (((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 + ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4)‖ := by
      rw [← norm_neg]; congr 1; ring
    rw [e]
    linarith only [a, b', c, d, h6l, cBvl]
  have Av0 : 0 < Av := by rw [hAvd]; positivity
  have AvB : Av ≤ cZ * rkau := by rw [hAvd]; exact mul_le_mul_of_nonneg_right msZ rkau0.le
  have CvB : Cv ≤ cZ4 * rbu := by rw [hCvd]; exact mul_le_mul_of_nonneg_right msZ4 rbu0
  have rbup : 0 < rbu := crbu
  have Cv0 : 0 < Cv := by rw [hCvd]; positivity
  have vdp : K ^ 2 * Av * Cv < (K - 1) * Bvl ^ 2 := by
    have h1 : Av * Cv ≤ (cZ * rkau) * (cZ4 * rbu) := mul_le_mul AvB CvB Cv0.le (le_trans Av0.le AvB)
    have h2 : K ^ 2 * (Av * Cv) ≤ K ^ 2 * ((cZ * rkau) * (cZ4 * rbu)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [h2, cvd]
  obtain ⟨vs, hvsd⟩ : ∃ x : ℝ, x = K * Cv / Bvl := ⟨_, rfl⟩
  obtain ⟨vl, hvld⟩ : ∃ x : ℝ, x = Bvl / (K * Av) := ⟨_, rfl⟩
  have hvs : Av * vs ^ 2 - Bvl * vs + Cv < 0 := by
    rw [hvsd]
    have e : Av * (K * Cv / Bvl) ^ 2 - Bvl * (K * Cv / Bvl) + Cv = Cv * (Av * K ^ 2 * Cv / Bvl ^ 2 - (K - 1)) := by field_simp <;> ring
    rw [e]; apply mul_neg_of_pos_of_neg Cv0
    rw [sub_neg, div_lt_iff₀ (by positivity)]; linarith only [vdp]
  have hvl : Av * vl ^ 2 - Bvl * vl + Cv < 0 := by
    rw [hvld]
    have e : Av * (Bvl / (K * Av)) ^ 2 - Bvl * (Bvl / (K * Av)) + Cv = Cv - (K - 1) * Bvl ^ 2 / (K ^ 2 * Av) := by field_simp <;> ring
    rw [e, sub_neg, lt_div_iff₀ (by positivity)]; linarith only [vdp]
  have hvsl : vs ≤ vl := by
    rw [hvsd, hvld, div_le_div_iff₀ cBvlp (by positivity)]
    have h1 : (K - 1) * Bvl ^ 2 ≤ 1 * Bvl ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [cK2]) (sq_nonneg _)
    linarith only [vdp, h1]
  have hvsb : vs ≤ K * cZ4 * rbu / Bvl := by
    rw [hvsd]
    apply div_le_div_of_nonneg_right _ cBvlp.le
    have := mul_le_mul_of_nonneg_left CvB K0.le; linarith only [this]

  obtain ⟨k1r, k2r, k3r⟩ := ldict_rho ρ
  have q0 : ρ 0 * p ^ 2 = 1 := by
    have h : b ^ 6 * o ^ 6 = b ^ 6 * (p ^ 2 * o ^ 6) * ρ 0 := by rw [← M1, ← M0, k1r]
    have hb6 : 0 < b ^ 6 * o ^ 6 := by positivity
    have h' : b ^ 6 * o ^ 6 * (ρ 0 * p ^ 2) = b ^ 6 * o ^ 6 * 1 := by linarith only [h]
    exact mul_left_cancel₀ hb6.ne' h'
  have q1 : ρ 1 * (b ^ 6 * p ^ 2 * o ^ 2) = 1 := by
    have h : o ^ 4 = b ^ 6 * (p ^ 2 * o ^ 6) * ρ 1 := by rw [← M2, ← M0, k2r]
    have ho4 : 0 < o ^ 4 := by positivity
    have h' : o ^ 4 * (ρ 1 * (b ^ 6 * p ^ 2 * o ^ 2)) = o ^ 4 * 1 := by linarith only [h]
    exact mul_left_cancel₀ ho4.ne' h'
  have q2' : ρ 2 * (b ^ 6 * p ^ 2 * o ^ 6) = 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) := by
    have h : 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) = b ^ 6 * (p ^ 2 * o ^ 6) * ρ 2 := by rw [← M3, ← M0, k3r]
    linarith only [h]
  have hr0' : ρ 0 = 1 / p ^ 2 := by rw [eq_div_iff (by positivity)]; exact q0
  have hr1' : ρ 1 = 1 / (b ^ 6 * p ^ 2 * o ^ 2) := by rw [eq_div_iff (by positivity)]; exact q1
  have hr2' : ρ 2 = (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (b ^ 6 * p ^ 2 * o ^ 6) := by
    rw [eq_div_iff (by positivity)]; exact q2'

  have hLS : rs * ((1 + ρ 0 + ρ 1 + ρ 2) * ws) < (1 - rs) * (ρ 1 * vl - 1 - ρ 2 * ws) := by
    have e1 : (1 + ρ 0 + ρ 1 + ρ 2) * ws = K * rhu / (b ^ 6 * Bwl) := by
      rw [hr0', hr1', hr2', hwsd, hCwd]; field_simp <;> ring
    have e2 : ρ 1 * vl = Bvl / (K * rkau * (b ^ 10 * p ^ 4 * o ^ 12)) := by rw [hr1', hvld, hAvd]; field_simp <;> ring
    have e3 : ρ 2 * ws = K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / (b ^ 6 * Bwl) := by
      rw [hr2', hwsd, hCwd]; field_simp <;> ring
    have key : rs * (K * rhu / Bwl) < (1 - rs) * (Bvl / (K * rkau * (b ^ 4 * p ^ 4 * o ^ 12)) - b ^ 6 -
        K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / Bwl) := by
      have l1 : rs * (K * rhu / Bwl) ≤ rsb * (K * rhu / Bwl) := mul_le_mul_of_nonneg_right hrsb' (by positivity)
      have m4 : b ^ 4 * p ^ 4 * o ^ 12 ≤ cW2 := by linarith only [msW2]
      have l2 : Bvl / (K * rkau * cW2) ≤ Bvl / (K * rkau * (b ^ 4 * p ^ 4 * o ^ 12)) :=
        div_le_div_of_nonneg_left cBvlp.le (by positivity) (mul_le_mul_of_nonneg_left m4 (by positivity))
      have l3 : K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / Bwl ≤ K * rhu / Bwl := by
        apply div_le_div_of_nonneg_right _ Bwlp.le
        have := mul_le_mul_of_nonneg_left mh1 K0.le
        have := mul_le_mul_of_nonneg_right this rhu0.le
        linarith only [this]
      have hbox : 0 < Bvl / (K * rkau * cW2) - b1 ^ 6 - K * rhu / Bwl := by
        have t : 0 ≤ rsb * (K * rhu / Bwl) := mul_nonneg (le_trans hrs0 hrsb') (by positivity)
        by_contra hneg; push_neg at hneg
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith only [crsb1] : (0 : ℝ) ≤ 1 - rsb) hneg
        linarith only [t, this, cLS]
      have l4 : (1 - rsb) * (Bvl / (K * rkau * cW2) - b1 ^ 6 - K * rhu / Bwl) ≤
          (1 - rs) * (Bvl / (K * rkau * (b ^ 4 * p ^ 4 * o ^ 12)) - b ^ 6 -
            K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / Bwl) := by
        apply mul_le_mul (by linarith only [hrsb']) (by linarith only [l2, l3, b6]) hbox.le (by linarith only [hrs1])
      linarith only [l1, l4, cLS]
    rw [e1, e2, e3]
    have t1 : rs * (K * rhu / (b ^ 6 * Bwl)) = rs * (K * rhu / Bwl) / b ^ 6 := by field_simp
    have t2 : (1 - rs) * (Bvl / (K * rkau * (b ^ 10 * p ^ 4 * o ^ 12)) - 1 -
        K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / (b ^ 6 * Bwl)) =
        (1 - rs) * (Bvl / (K * rkau * (b ^ 4 * p ^ 4 * o ^ 12)) - b ^ 6 -
          K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / Bwl) / b ^ 6 := by
      field_simp <;> ring
    rw [t1, t2]
    exact div_lt_div_of_pos_right key (by positivity)

  have e4 : ρ 2 - rs * (1 + ρ 0 + ρ 1) =
      ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) - rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) /
        (b ^ 6 * p ^ 2 * o ^ 6) := by
    rw [hr0', hr1', hr2']; field_simp <;> ring
  have Nlo : mhl - rsb ≤ (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
      rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) := by
    have t0 : 0 ≤ b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4) := by positivity
    have t1 : rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) ≤ rs * 1 := mul_le_mul_of_nonneg_left (by linarith only [mhp]) hrs0
    linarith only [t1, hmh, hrsb']
  have hSLc : 0 ≤ ρ 2 - rs * (1 + ρ 0 + ρ 1) := by
    rw [e4]; apply div_nonneg _ (by positivity); linarith only [Nlo, cSLm]
  have hSL : (1 + rs) * (1 + ρ 1 * vs) < wl * (ρ 2 - rs * (1 + ρ 0 + ρ 1)) := by
    have e5 : ρ 1 * vs = K * o ^ 8 * rbu / (b ^ 6 * Bvl) := by rw [hr1', hvsd, hCvd]; field_simp <;> ring
    have e6 : wl * (ρ 2 - rs * (1 + ρ 0 + ρ 1)) = Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
        rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau * (b ^ 10 * p ^ 4 * o ^ 12)) := by
      rw [e4, hwld, hAwd]; field_simp <;> ring
    have key2 : (1 + rs) * (b ^ 10 * p ^ 4 * o ^ 12 + K * rbu * (p ^ 4 * o ^ 20 * b ^ 4) / Bvl) <
        Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
          rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau) := by
      have mA : b ^ 10 * p ^ 4 * o ^ 12 ≤ cA := by linarith only [msA]
      have l1 : K * rbu * (p ^ 4 * o ^ 20 * b ^ 4) / Bvl ≤ K * rbu * cB / Bvl :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left msB (by positivity)) cBvlp.le
      have l2 : (1 + rs) * (b ^ 10 * p ^ 4 * o ^ 12 + K * rbu * (p ^ 4 * o ^ 20 * b ^ 4) / Bvl) ≤
          (1 + rsb) * (cA + K * rbu * cB / Bvl) :=
        mul_le_mul (by linarith only [hrsb']) (by linarith only [mA, l1]) (by positivity) (by linarith only [hrsb', hrs0])
      have l3 : Bwl * (mhl - rsb) / (K * rkau) ≤ Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
          rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Nlo Bwlp.le) (by positivity)
      linarith only [l2, l3, cSL]
    rw [e5, e6]
    have t3 : (1 + rs) * (1 + K * o ^ 8 * rbu / (b ^ 6 * Bvl)) =
        (1 + rs) * (b ^ 10 * p ^ 4 * o ^ 12 + K * rbu * (p ^ 4 * o ^ 20 * b ^ 4) / Bvl) / (b ^ 10 * p ^ 4 * o ^ 12) := by
      field_simp <;> ring
    have t4 : Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
        rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau * (b ^ 10 * p ^ 4 * o ^ 12)) =
        Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
          rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau) / (b ^ 10 * p ^ 4 * o ^ 12) := by
      field_simp
    rw [t3, t4]
    exact div_lt_div_of_pos_right key2 (by positivity)

  rw [← hrld] at cL1a cL1 cw1
  have hL1 : rhoL * wl ≤ rl * wl - rl - 1 := by
    have : Bwl / (K * (cW * rkau)) * (rl - rhoL) ≤ wl * (rl - rhoL) := mul_le_mul_of_nonneg_right hwlb (by linarith only [cL1a])
    linarith only [this, cL1]
  have hL2 : rhoL * ws ≤ dl * (1 - ws) - ws := by
    have : ws * (rhoL + dl + 1) ≤ K * (c26 * rhu) / Bwl * (rhoL + dl + 1) :=
      mul_le_mul_of_nonneg_right hwsb (by linarith only [crhoL, cdl0])
    linarith only [this, cL2]
  set h : ℝ := mt3 ρ with hhd
  have W0 : wr ρ 0 = p ^ 2 * (b * o) ^ 6 / h := by
    have : wr ρ 0 = mt0 ρ / mt3 ρ := by
      show 1 / ρ 2 = _; unfold mt0 mt3; have := (hρ 2).ne'; have hSs := (Ssum_pos hρ).ne'; field_simp <;> (try rw [div_self hSs])
    rw [this, E1]; ring
  have W1 : wr ρ 1 = (b * o) ^ 6 / h := by
    have : wr ρ 1 = mt1 ρ / mt3 ρ := by
      show ρ 0 / ρ 2 = _; unfold mt1 mt3; have := (hρ 2).ne'; have hSs := (Ssum_pos hρ).ne'; field_simp <;> (try rw [div_self hSs])
    rw [this, E0]; ring
  have W2 : wr ρ 2 = o ^ 4 / h := by
    have : wr ρ 2 = mt2 ρ / mt3 ρ := by
      show ρ 1 / ρ 2 = _; unfold mt2 mt3; have := (hρ 2).ne'; have hSs := (Ssum_pos hρ).ne'; field_simp <;> (try rw [div_self hSs])
    rw [this, E2]
  have hhL : mhl ≤ h := by rw [E3]; exact hmh
  have hh2 : 0 < h ^ 2 := by have := lt_of_lt_of_le hmhl hhL; positivity
  have hhL2 : mhl ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hmhl.le hhL 2
  have hL20 : 0 < mhl ^ 2 := by positivity
  have shareOf : ∀ (a A E : ℝ), a ≤ A → A ≤ E * mhl ^ 2 → 0 ≤ a → a / h ^ 2 ≤ E := by
    intro a A E h1 h2 h3
    have E0' : 0 ≤ E := by
      by_contra hE; push_neg at hE
      have : E * mhl ^ 2 < 0 := mul_neg_of_neg_of_pos hE hL20
      linarith only [this, h1, h2, h3]
    rw [div_le_iff₀ hh2]
    have := mul_le_mul_of_nonneg_left hhL2 E0'
    linarith only [this, h1, h2]
  have wL0 : wr ρ 0 ^ 2 ≤ eL0 ^ 2 * rhoL := by
    have e : wr ρ 0 ^ 2 = (p ^ 2 * o ^ 6 * b ^ 6) ^ 2 / h ^ 2 := by rw [W0, div_pow]; ring
    rw [e]
    exact shareOf _ _ _ (pow_le_pow_left₀ (by positivity) ms266 2) (by linarith only [cw0]) (by positivity)
  have wL1 : wr ρ 1 ^ 2 ≤ eL1 ^ 2 * rl := by
    have e : wr ρ 1 ^ 2 = (o * b) ^ 12 / h ^ 2 := by rw [W1, div_pow]; ring
    have bo12 : (o * b) ^ 12 ≤ (b1 * o1) ^ 12 := by rw [show b1 * o1 = o1 * b1 by ring]; exact hob
    rw [e]
    exact shareOf _ _ _ bo12 (by linarith only [cw1]) (by positivity)
  have wL2 : wr ρ 2 ^ 2 ≤ eL2 ^ 2 * rb := by
    have e : wr ρ 2 ^ 2 = o ^ 8 / h ^ 2 := by rw [W2, div_pow]; ring
    rw [e]
    exact shareOf _ _ _ (pow_le_pow_left₀ op.le ho1 8) (by linarith only [cw2]) (by positivity)

  have rhk0 : 0 ≤ rhk := by
    by_contra hn
    push_neg at hn
    have := mul_neg_of_neg_of_pos hn (by positivity : (0 : ℝ) < b ^ 4)
    linarith only [this, h5k, norm_nonneg (y 5)]
  have X3U0 : 0 ≤ X3Uk := le_trans (by positivity) cX3Uk
  have cSS' : rs * X3Uk < XLk := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrsb' X3U0) cSSk
  have hSS : ‖zp 2 - 1‖ ≤ vs → ‖zp 3 - 1‖ ≤ ws →
      rs * ‖1 - (ρ 1 : ℂ) * (zp 2 - 1) + (1 + (ρ 0 : ℂ) + (ρ 1 : ℂ)) * (zp 3 - 1)‖ < ‖1 - (ρ 1 : ℂ) * (zp 2 - 1) - (ρ 2 : ℂ) * (zp 3 - 1)‖ :=
    fun hv hw => lay_ssK zp hp p b o y pp bp op M0 M1 M2 M3 U4 U5 U6 U7 U8 o1 b1 mhl c2 cZ4 c26 ho1 hb1 hmh ms2 msZ4 ms26
      rkau rbu rhl rhu sabl sahl sahu (K * cZ4 * rbu / Bvl) (K * (c26 * rhu) / Bwl) rs Gvl XLk X3Uk rhk sahk Glk h3u h4u h5l h5u h6l h5k h7k
      hrs0 hmhl h5lp cGvl cGvlp cGlk cGlkp b0 hb0 hb00 cXLk cX3Uk cSS' (le_trans hv hvsb) (le_trans hw hwsb)

  have hLL : vl ≤ ‖zp 2 - 1‖ → wl ≤ ‖zp 3 - 1‖ → EKL1.HQall ρ u zp := by
    intro hvl' hwl'
    have hZl0' : Zl0 ≤ ‖((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * zp 2‖ := by
      rw [lnreal (by positivity)]
      have a : ‖zp 2 - 1‖ - 1 ≤ ‖zp 2‖ := by have := norm_sub_le (zp 2) 1; rw [norm_one] at this; linarith only [this]
      have e : p ^ 2 * o ^ 10 * b ^ 4 * vl = Bvl / (K * rkau) := by rw [hvld, hAvd]; field_simp
      have c : p ^ 2 * o ^ 10 * b ^ 4 * (vl - 1) ≤ p ^ 2 * o ^ 10 * b ^ 4 * ‖zp 2‖ :=
        mul_le_mul_of_nonneg_left (by linarith only [a, hvl']) (by positivity)
      linarith only [c, e, msZ, cZl0]
    have hWl0' : Wl0 ≤ ‖((p ^ 2 * o ^ 6 * b ^ 4 : ℝ) : ℂ) * (zp 3 - 1)‖ := by
      rw [lnreal (by positivity)]
      have e : p ^ 2 * o ^ 6 * b ^ 4 * wl = Bwl / (K * rkau) := by rw [hwld, hAwd]; field_simp
      have c : p ^ 2 * o ^ 6 * b ^ 4 * wl ≤ p ^ 2 * o ^ 6 * b ^ 4 * ‖zp 3 - 1‖ := mul_le_mul_of_nonneg_left hwl' (by positivity)
      linarith only [c, e, cWl0]
    exact lay_LT hρ hz zp hp p b o y pp bp op M0 M1 M2 M3 U0 U2 U3 U4 U5 U6 U7 U8 U9 hr0 hr1 hr2 hr4 P0 o1 b1 mhl hP0 ho1 hb1 hmhl hmh Zl0 Wl0
      hZl0p hWl0p hZl0' hWl0' rkal rkau rbu rhl rhu sabl sabu sahl kabu ep Bwl Bwu h3l h3u h4u h5l h5u h6l h6u h7l h9u hep hBwl hBwu h3lp h5lp h6lp h7lp
      cZ cW cZ4 cW2 c26 c2 mcZ mcW mcZ4 mcW2 mc26 mc2 E2u Z2l Z2u EWu Wl Wu cE2 cZ2l cZ2u cEW cWl cWu cWlp
      lbu twu wq ksT Lu y0r s2 s3 clb ctw ctw1 cwq cks cks0 cLuT hLu1 cy0T cy0r cs2 cs20 cs2p cs3 cs30 cs3p cT1
  exact lay_qa_root ρ u (hρ 0) (hρ 1) (hρ 2) lB lc lw lv rb Lb Bb Hb crb hLb hBb hHb cqbb U Bl Hu rs rl hU hBm hH hrs0 hsl hs hl hrs1
    Bu dsep dl hBuN hδ cdl0 cdl1 hdl2r cHB Aw Bwl Cw ws wl hAw hBw hCw hwsl hws hwl hws0 hws1 hwl1
    Av Bvl Cv vs vl hAv hBv hCv hvsl hvs hvl rhoL eL0 eL1 eL2 hL1 hL2 cf0 cf1 cf2 wL0 wL1 wL2 cfs hLS hSLc hSL zp hp hSS hLL

end EKL6.L323

#print axioms EKL6.L323.lay_point7T


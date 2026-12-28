import P1CLS1.GB.CEdSem
import CaseIpB2SliceG2BridgeIU_v1
import P1CLS1H.CplxCover

set_option autoImplicit false
set_option maxHeartbeats 400000

/-!
`P1CLS1H.PartCEA` (p1cls1h, 2026-12-10, hand-written; v2 = p1cls1's CE Pair v3 statement forms): part CE of the
Cplx_pos cover (P1CLS1H.CplxCover.RCE), from
  (1) RegionCE : p1cls1's region_GBCEd (P1CLS1.GB.CEdR) with its InIv / RP bounds written as plain rationals,
  (2) PairKCE / PairQCE / PairHQCE : the types of p1cls1's P1CLS1.GB.CEdPa.chartLemma_GBCEd / chartQ3_GBCEd /
      hQ_of_Q3_GBCEd (CEdPair.lean free A1 with hA1 : (A1 : C) = tau^10 u_sD, free u with
      hu : u_iu2i = tau^5 u, hf : tau^15 u_sD + tau^5 u <> 0, P = tau^3 m, Q = tau^3 qb),
  and gbipbnd2's ksysU_of_ksysI / chartQ3_U at u = 1 / chartPt_CplxPos A1 s.
The chart point: sig = cpSig A1 s, tau = sig^(1/5), m = P / tau^3, qb = Q / tau^3 (P1CLS1H.CplxGeom.ce_chart);
hf holds since tau^15 u_sD + tau^5 u = tau^5 (A1 + u) and Re u = Re (1 / iu) > 0 (CplxGeom.inv_chartPt_re_pos).
-/

namespace P1CLS1H.PartCEA

open Smale6AllMasses.CaseIpB2.SliceSemV1
open Smale6AllMasses.CaseIpB2.SliceChartV1
open Smale6AllMasses.CaseIpB2.SliceG2BridgeIU
open P1CLS1.GB.CEdS
open P1CLS1H.CplxGeom
open P1CLS1H.CplxCover

/-- p1cls1's region_GBCEd with plain rational bounds (SC = 2^40; RP_GBCEd / SC = 1). -/
def RegionCE : Prop :=
  forall (tau s A3 : Real) (m qb : Complex),
    0 <= tau -> tau <= 634646728021 / 1099511627776 -> 1 / 16 <= s -> s <= 15 / 16 ->
    -1 <= m.re -> m.re <= 1 -> -1 <= m.im -> m.im <= 1 ->
    0 <= P1CLS1.GB.CCHelp.ccRtArg (tau ^ 5) s -> 0 < A3 -> A3 ^ 3 = P1CLS1.GB.CCHelp.ccWre (tau ^ 5) s ->
    qb ^ 3 = GBCEd_Q3 tau A3 s m qb -> norm m <= 1 ->
    (13 / 20 ≤ ‖m‖ ∧ (tau ^ 5) ^ 2 * (1 + 7 * s) ≤ 1 ∧ 5 / 2 * tau ^ 2 < ‖m‖ ∧ tau ^ 3 * ‖m‖ ≤ 1 / 8) ->
    Not (KSys_GBCEd tau A3 s m qb)

/-- the type of P1CLS1.GB.CEdPa.chartLemma_GBCEd. -/
def PairKCE : Prop :=
  forall (tau A3 s : Real) (m qb : Complex) (_htau0 : 0 < tau) (A1 : Real)
    (_hA1 : (A1 : Complex) = (tau : Complex) ^ 10 * GBCEd_u_sD tau A3 s m qb) (u : Complex)
    (_hu : GBCEd_u_iu2i tau A3 s m qb = (tau : Complex) ^ 5 * u)
    (_hf : ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u) ≠ 0)
    (_hQ : ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u) * ((tau : Complex) ^ 3 * qb) ^ 3 =
      (-Complex.I * ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u * ((tau : Complex) ^ 3 * m) ^ 3)))
    (_h : KSysU A1 A3 u ((tau : Complex) ^ 3 * m) ((tau : Complex) ^ 3 * qb)),
    KSys_GBCEd tau A3 s m qb

/-- the type of P1CLS1.GB.CEdPa.chartQ3_GBCEd. -/
def PairQCE : Prop :=
  forall (tau A3 s : Real) (m qb : Complex) (_htau : (tau : Complex) ≠ 0) (A1 : Real)
    (_hA1 : (A1 : Complex) = (tau : Complex) ^ 10 * GBCEd_u_sD tau A3 s m qb) (u : Complex)
    (_hu : GBCEd_u_iu2i tau A3 s m qb = (tau : Complex) ^ 5 * u)
    (_hf : ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u) ≠ 0)
    (_hQ : ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u) * ((tau : Complex) ^ 3 * qb) ^ 3 =
      (-Complex.I * ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u * ((tau : Complex) ^ 3 * m) ^ 3)))
    (_h : ((tau : Complex) ^ 3 * qb) ^ 3 = U_Q3 A1 A3 u ((tau : Complex) ^ 3 * m) ((tau : Complex) ^ 3 * qb)),
    qb ^ 3 = GBCEd_Q3 tau A3 s m qb

/-- the type of P1CLS1.GB.CEdPa.hQ_of_Q3_GBCEd. -/
def PairHQCE : Prop :=
  forall (tau A3 s : Real) (m qb : Complex) (_htau : (tau : Complex) ≠ 0) (A1 : Real)
    (_hA1 : (A1 : Complex) = (tau : Complex) ^ 10 * GBCEd_u_sD tau A3 s m qb) (u : Complex)
    (_hu : GBCEd_u_iu2i tau A3 s m qb = (tau : Complex) ^ 5 * u)
    (_hf : ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u) ≠ 0)
    (_h : ((tau : Complex) ^ 3 * qb) ^ 3 = U_Q3 A1 A3 u ((tau : Complex) ^ 3 * m) ((tau : Complex) ^ 3 * qb)),
    ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u) * ((tau : Complex) ^ 3 * qb) ^ 3 =
      (-Complex.I * ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u * ((tau : Complex) ^ 3 * m) ^ 3))

/-- 1 / chartPt_CplxPos A1 s in CE chart terms (sig = tau^5). -/
theorem inv_chartPt_CE {A1 s tau : Real} (A3 : Real) (m qb : Complex)
    (hpt : chartPt_CplxPos A1 s = ((tau ^ 5 : Real) : Complex) * (((((tau ^ 5) ^ 2 * tau ^ 5 * gF (tau ^ 5) s : Real)) : Complex) -
      Complex.I * ((Real.sqrt (gRtArg (tau ^ 5) s) : Real) : Complex))) :
    1 / chartPt_CplxPos A1 s = (1 / (tau : Complex) ^ 5) * GBCEd_u_iu2i tau A3 s m qb := by
  have hrt : P1CLS1.GB.CCHelp.ccRtArg (tau ^ 5) s = gRtArg (tau ^ 5) s := rfl
  rw [hpt, one_div, mul_inv]
  unfold GBCEd_u_iu2i GBCEd_u_a1 GBCEd_u_sD GBCEd_x_var0
  rw [hrt]
  generalize Real.sqrt (gRtArg (tau ^ 5) s) = Y
  unfold gF gE gD
  push_cast
  ring

theorem partCE_of (hReg : RegionCE) (hPK : PairKCE) (hPQ : PairQCE) (hHQ : PairHQCE) : CplxPart RCE := by
  intro A1 s A3 P Q hA hA8 hs0 hs1 hy hA3 hW hR hQ hQ3 hK
  obtain ⟨hR8, hRp, hRm0, hRm1⟩ := hR
  obtain ⟨hsg, hdom, hA1e, hWe, hrt, hpt, hpt0⟩ := parent_facts hA hA8 hs0 hs1 hy
  have hreu := inv_chartPt_re_pos hA hA8 hs0 hs1
  obtain ⟨tau, m, htau, ht5, hPe, htop, hm1, hDom⟩ := ce_chart hsg hdom hR8 hRp hRm0 hRm1
  have htc0 : (tau : Complex) ≠ 0 := by exact_mod_cast htau.ne'
  obtain ⟨qb, hQe⟩ : exists qb : Complex, Q = (tau : Complex) ^ 3 * qb :=
    ⟨Q / (tau : Complex) ^ 3, by field_simp⟩
  -- the chart point in tau
  rw [← ht5] at hpt hA1e hWe hrt
  obtain ⟨u, hudef⟩ : exists u : Complex, u = 1 / chartPt_CplxPos A1 s := ⟨_, rfl⟩
  have hu1 : u = (1 / (tau : Complex) ^ 5) * GBCEd_u_iu2i tau A3 s m qb := by
    rw [hudef]
    exact inv_chartPt_CE A3 m qb hpt
  have hu : GBCEd_u_iu2i tau A3 s m qb = (tau : Complex) ^ 5 * u := by
    rw [hu1, ← mul_assoc, mul_one_div_cancel (pow_ne_zero 5 htc0), one_mul]
  have hA1c : (A1 : Complex) = (tau : Complex) ^ 10 * GBCEd_u_sD tau A3 s m qb := by
    rw [hA1e]
    unfold GBCEd_u_sD GBCEd_x_var0 gD
    push_cast
    ring
  have hf : ((tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u) ≠ 0 := by
    have e : (tau : Complex) ^ 15 * GBCEd_u_sD tau A3 s m qb + (tau : Complex) ^ 5 * u =
        (tau : Complex) ^ 5 * ((A1 : Complex) + u) := by
      rw [hA1c]
      ring
    rw [e]
    refine mul_ne_zero (pow_ne_zero 5 htc0) ?_
    intro h0
    have h1 := congrArg Complex.re h0
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re, hudef] at h1
    linarith
  -- parent K-system and cube-root relation at u = 1 / chartPt
  have hKU := ksysU_of_ksysI A1 A3 (chartPt_CplxPos A1 s) P Q hpt0 hK
  have hQU := chartQ3_U A1 A3 (1 / chartPt_CplxPos A1 s) P Q (one_div_ne_zero hpt0)
    (by rw [one_div_one_div]; exact hQ3)
  rw [← hudef, hPe, hQe] at hKU hQU
  have hQf := hHQ tau A3 s m qb htc0 A1 hA1c u hu hf hQU
  have hq := hPQ tau A3 s m qb htc0 A1 hA1c u hu hf hQf hQU
  have hKc := hPK tau A3 s m qb htau A1 hA1c u hu hf hQf hKU
  -- the region theorem
  have hre := abs_le.mp (le_trans (Complex.abs_re_le_norm m) hm1)
  have him := abs_le.mp (le_trans (Complex.abs_im_le_norm m) hm1)
  have hrt' : 0 <= P1CLS1.GB.CCHelp.ccRtArg (tau ^ 5) s := hrt
  have hW' : A3 ^ 3 = P1CLS1.GB.CCHelp.ccWre (tau ^ 5) s := by rw [hW, hWe]; rfl
  exact hReg tau s A3 m qb (le_of_lt htau) htop (le_of_lt hs0) hs1 hre.1 hre.2 him.1 him.2 hrt' hA3 hW' hq hm1 hDom hKc

end P1CLS1H.PartCEA

import LHBB1.LHBLeaf.K1B0000P1
import HBT3L.L3SBATubeIfaceLV1
import HBT3L.L3SBMirV1
import C147LB.LHBChkKitV2

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! LHBB1.L3SBLChk.K1B0000P1 (lhbBand1 lhbb1_chk_v4 = c147bk1 lhb_chk_v3 + L-forms + partial modules, mode H3bL): the ATube checks of the LHB corner leaves of LHBB1.LHBLeaf.K1B0000P1 (vsh0L1 HBT3L.L3SB.CertOKB3 / HBT3L.L3SB.LeafChecksB3L): per leaf c,
R2, the seven LeafChecks posTc, the certificate, and killWB3r_i (posTc HBT3L.L3SB.psiKWB3r, the hpw of the region kill) where it passes (.kills.tsv).
Python twin: exact TM mirror. -/

namespace LHBB1.L3SBLChk.K1B0000P1

open HA1.GK LHBB1.LHBLeaf.K1B0000P1

def c_0 : Int := 43284275075042760240136192
def R2_0 : Int := 3686426225008816872317484638666753
def L10_0 : Int := 26559922791424
def L9_0 : Int := 309060919754752
theorem nz2_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) (HBT3L.L3SA.nz2A3 c_0)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) (HBT3L.L3SA.nz3A3 c_0)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) (HBT3L.L3SA.ballA3L R2_0 L10_0)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) (HBT3L.L3SB.rootB3L R2_0 L9_0)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_0 : HBT3L.L3SB.CertOKB3 D0 Q0 :=
  ⟨rfl, rfl, fun _ _ => rfl, D0_hQ, C147LB.kcheckT_of_ellOK _ _ D0_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_0 : HBT3L.L3SB.LeafChecksB3L D0 Q0 c_0 R2_0 L10_0 L9_0 :=
  ⟨by decide, nz2_0, nz3_0, h1_0, sep2_0, sep3_0, ball_0, root_0, by decide, by decide, by decide⟩
theorem killWB3r_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_1 : Int := 219637078127814925248102400
def R2_1 : Int := 15281795140272443634068079022008434689
def L10_1 : Int := 10000000000
def L9_1 : Int := 256000000000
theorem nz2_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) (HBT3L.L3SA.nz2A3 c_1)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) (HBT3L.L3SA.nz3A3 c_1)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) (HBT3L.L3SA.ballA3L R2_1 L10_1)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) (HBT3L.L3SB.rootB3L R2_1 L9_1)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_1 : HBT3L.L3SB.CertOKB3 D1 Q1 :=
  ⟨rfl, rfl, fun _ _ => rfl, D1_hQ, C147LB.kcheckT_of_ellOK _ _ D1_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_1 : HBT3L.L3SB.LeafChecksB3L D1 Q1 c_1 R2_1 L10_1 L9_1 :=
  ⟨by decide, nz2_1, nz3_1, h1_1, sep2_1, sep3_1, ball_1, root_1, by decide, by decide, by decide⟩

def c_2 : Int := 14470858597851467337433088
def R2_2 : Int := 11191256985011918650552275173377
def L10_2 : Int := 6278211847988224
def L9_2 : Int := 42295321923289088
theorem nz2_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) (HBT3L.L3SA.nz2A3 c_2)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) (HBT3L.L3SA.nz3A3 c_2)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) (HBT3L.L3SA.ballA3L R2_2 L10_2)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) (HBT3L.L3SB.rootB3L R2_2 L9_2)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_2 : HBT3L.L3SB.CertOKB3 D2 Q2 :=
  ⟨rfl, rfl, fun _ _ => rfl, D2_hQ, C147LB.kcheckT_of_ellOK _ _ D2_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_2 : HBT3L.L3SB.LeafChecksB3L D2 Q2 c_2 R2_2 L10_2 L9_2 :=
  ⟨by decide, nz2_2, nz3_2, h1_2, sep2_2, sep3_2, ball_2, root_2, by decide, by decide, by decide⟩
theorem killWB3r_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_3 : Int := 2812628033816557497876480
def R2_3 : Int := 919668469346909801865543681
def L10_3 : Int := 310584820834420916224
def L9_3 : Int := 709908161907247808512
theorem nz2_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) (HBT3L.L3SA.nz2A3 c_3)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) (HBT3L.L3SA.nz3A3 c_3)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) (HBT3L.L3SA.ballA3L R2_3 L10_3)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) (HBT3L.L3SB.rootB3L R2_3 L9_3)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_3 : HBT3L.L3SB.CertOKB3 D3 Q3 :=
  ⟨rfl, rfl, fun _ _ => rfl, D3_hQ, C147LB.kcheckT_of_ellOK _ _ D3_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_3 : HBT3L.L3SB.LeafChecksB3L D3 Q3 c_3 R2_3 L10_3 L9_3 :=
  ⟨by decide, nz2_3, nz3_3, h1_3, sep2_3, sep3_3, ball_3, root_3, by decide, by decide, by decide⟩
theorem killWB3r_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_4 : Int := 811148712544050605662928896
def R2_4 : Int := 129645090634710230572707328709836039782401
def L10_4 : Int := 1048576
def L9_4 : Int := 67108864
theorem nz2_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) (HBT3L.L3SA.nz2A3 c_4)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) (HBT3L.L3SA.nz3A3 c_4)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) (HBT3L.L3SA.ballA3L R2_4 L10_4)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) (HBT3L.L3SB.rootB3L R2_4 L9_4)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_4 : HBT3L.L3SB.CertOKB3 D4 Q4 :=
  ⟨rfl, rfl, fun _ _ => rfl, D4_hQ, C147LB.kcheckT_of_ellOK _ _ D4_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_4 : HBT3L.L3SB.LeafChecksB3L D4 Q4 c_4 R2_4 L10_4 L9_4 :=
  ⟨by decide, nz2_4, nz3_4, h1_4, sep2_4, sep3_4, ball_4, root_4, by decide, by decide, by decide⟩

def c_5 : Int := 2803128613290669642874880
def R2_5 : Int := 529590085722302623097290753
def L10_5 : Int := 370722131411856638976
def L9_5 : Int := 832498821416099119104
theorem nz2_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) (HBT3L.L3SA.nz2A3 c_5)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) (HBT3L.L3SA.nz3A3 c_5)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) (HBT3L.L3SA.ballA3L R2_5 L10_5)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) (HBT3L.L3SB.rootB3L R2_5 L9_5)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_5 : HBT3L.L3SB.CertOKB3 D5 Q5 :=
  ⟨rfl, rfl, fun _ _ => rfl, D5_hQ, C147LB.kcheckT_of_ellOK _ _ D5_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_5 : HBT3L.L3SB.LeafChecksB3L D5 Q5 c_5 R2_5 L10_5 L9_5 :=
  ⟨by decide, nz2_5, nz3_5, h1_5, sep2_5, sep3_5, ball_5, root_5, by decide, by decide, by decide⟩
theorem killWB3r_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_6 : Int := 4225148131167226061389824
def R2_6 : Int := 11459677312357585476338581505
def L10_6 : Int := 6428888932339941376
def L9_6 : Int := 21655204824724013056
theorem nz2_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) (HBT3L.L3SA.nz2A3 c_6)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) (HBT3L.L3SA.nz3A3 c_6)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) (HBT3L.L3SA.ballA3L R2_6 L10_6)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) (HBT3L.L3SB.rootB3L R2_6 L9_6)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_6 : HBT3L.L3SB.CertOKB3 D6 Q6 :=
  ⟨rfl, rfl, fun _ _ => rfl, D6_hQ, C147LB.kcheckT_of_ellOK _ _ D6_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_6 : HBT3L.L3SB.LeafChecksB3L D6 Q6 c_6 R2_6 L10_6 L9_6 :=
  ⟨by decide, nz2_6, nz3_6, h1_6, sep2_6, sep3_6, ball_6, root_6, by decide, by decide, by decide⟩
theorem killWB3r_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_7 : Int := 4310104548498786039627776
def R2_7 : Int := 14470343997684853484204064769
def L10_7 : Int := 6428888932339941376
def L9_7 : Int := 21655204824724013056
theorem nz2_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) (HBT3L.L3SA.nz2A3 c_7)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) (HBT3L.L3SA.nz3A3 c_7)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) (HBT3L.L3SA.ballA3L R2_7 L10_7)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) (HBT3L.L3SB.rootB3L R2_7 L9_7)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_7 : HBT3L.L3SB.CertOKB3 D7 Q7 :=
  ⟨rfl, rfl, fun _ _ => rfl, D7_hQ, C147LB.kcheckT_of_ellOK _ _ D7_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_7 : HBT3L.L3SB.LeafChecksB3L D7 Q7 c_7 R2_7 L10_7 L9_7 :=
  ⟨by decide, nz2_7, nz3_7, h1_7, sep2_7, sep3_7, ball_7, root_7, by decide, by decide, by decide⟩
theorem killWB3r_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_8 : Int := 6769006740418615450796032
def R2_8 : Int := 107285083343571851747033874433
def L10_8 : Int := 839299365868340224
def L9_8 : Int := 3465494155843469312
theorem nz2_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) (HBT3L.L3SA.nz2A3 c_8)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) (HBT3L.L3SA.nz3A3 c_8)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) (HBT3L.L3SA.ballA3L R2_8 L10_8)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) (HBT3L.L3SB.rootB3L R2_8 L9_8)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_8 : HBT3L.L3SB.CertOKB3 D8 Q8 :=
  ⟨rfl, rfl, fun _ _ => rfl, D8_hQ, C147LB.kcheckT_of_ellOK _ _ D8_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_8 : HBT3L.L3SB.LeafChecksB3L D8 Q8 c_8 R2_8 L10_8 L9_8 :=
  ⟨by decide, nz2_8, nz3_8, h1_8, sep2_8, sep3_8, ball_8, root_8, by decide, by decide, by decide⟩
theorem killWB3r_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_9 : Int := 2783034174692979424362496
def R2_9 : Int := 824950602916743117033963521
def L10_9 : Int := 179084769654285362176
def L9_9 : Int := 432506613504689176576
theorem nz2_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) (HBT3L.L3SA.nz2A3 c_9)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) (HBT3L.L3SA.nz3A3 c_9)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) (HBT3L.L3SA.ballA3L R2_9 L10_9)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) (HBT3L.L3SB.rootB3L R2_9 L9_9)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_9 : HBT3L.L3SB.CertOKB3 D9 Q9 :=
  ⟨rfl, rfl, fun _ _ => rfl, D9_hQ, C147LB.kcheckT_of_ellOK _ _ D9_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_9 : HBT3L.L3SB.LeafChecksB3L D9 Q9 c_9 R2_9 L10_9 L9_9 :=
  ⟨by decide, nz2_9, nz3_9, h1_9, sep2_9, sep3_9, ball_9, root_9, by decide, by decide, by decide⟩
theorem killWB3r_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_10 : Int := 2621149027376506593083392
def R2_10 : Int := 523915747901566497591394305
def L10_10 : Int := 259374246010000000000
def L9_10 : Int := 603634608896000000000
theorem nz2_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) (HBT3L.L3SA.nz2A3 c_10)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) (HBT3L.L3SA.nz3A3 c_10)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) (HBT3L.L3SA.ballA3L R2_10 L10_10)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) (HBT3L.L3SB.rootB3L R2_10 L9_10)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_10 : HBT3L.L3SB.CertOKB3 D10 Q10 :=
  ⟨rfl, rfl, fun _ _ => rfl, D10_hQ, C147LB.kcheckT_of_ellOK _ _ D10_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_10 : HBT3L.L3SB.LeafChecksB3L D10 Q10 c_10 R2_10 L10_10 L9_10 :=
  ⟨by decide, nz2_10, nz3_10, h1_10, sep2_10, sep3_10, ball_10, root_10, by decide, by decide, by decide⟩
theorem killWB3r_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_11 : Int := 3727043071007352242044928
def R2_11 : Int := 3128354457800222523076378625
def L10_11 : Int := 81707280688754689024
def L9_11 : Int := 213439427105318371328
theorem nz2_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) (HBT3L.L3SA.nz2A3 c_11)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) (HBT3L.L3SA.nz3A3 c_11)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) (HBT3L.L3SA.ballA3L R2_11 L10_11)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) (HBT3L.L3SB.rootB3L R2_11 L9_11)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_11 : HBT3L.L3SB.CertOKB3 D11 Q11 :=
  ⟨rfl, rfl, fun _ _ => rfl, D11_hQ, C147LB.kcheckT_of_ellOK _ _ D11_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_11 : HBT3L.L3SB.LeafChecksB3L D11 Q11 c_11 R2_11 L10_11 L9_11 :=
  ⟨by decide, nz2_11, nz3_11, h1_11, sep2_11, sep3_11, ball_11, root_11, by decide, by decide, by decide⟩
theorem killWB3r_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_12 : Int := 60525236484339125758984192
def R2_12 : Int := 12524455375416390866358516542603265
def L10_12 : Int := 10240000000000
def L9_12 : Int := 131072000000000
theorem nz2_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) (HBT3L.L3SA.nz2A3 c_12)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) (HBT3L.L3SA.nz3A3 c_12)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) (HBT3L.L3SA.ballA3L R2_12 L10_12)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) (HBT3L.L3SB.rootB3L R2_12 L9_12)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_12 : HBT3L.L3SB.CertOKB3 D12 Q12 :=
  ⟨rfl, rfl, fun _ _ => rfl, D12_hQ, C147LB.kcheckT_of_ellOK _ _ D12_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_12 : HBT3L.L3SB.LeafChecksB3L D12 Q12 c_12 R2_12 L10_12 L9_12 :=
  ⟨by decide, nz2_12, nz3_12, h1_12, sep2_12, sep3_12, ball_12, root_12, by decide, by decide, by decide⟩
theorem killWB3r_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_13 : Int := 90891477151902825625681920
def R2_13 : Int := 190321780912462082282938520861409281
def L10_13 : Int := 289254654976
def L9_13 : Int := 5289227976704
theorem nz2_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) (HBT3L.L3SA.nz2A3 c_13)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) (HBT3L.L3SA.nz3A3 c_13)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) (HBT3L.L3SA.ballA3L R2_13 L10_13)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) (HBT3L.L3SB.rootB3L R2_13 L9_13)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_13 : HBT3L.L3SB.CertOKB3 D13 Q13 :=
  ⟨rfl, rfl, fun _ _ => rfl, D13_hQ, C147LB.kcheckT_of_ellOK _ _ D13_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_13 : HBT3L.L3SB.LeafChecksB3L D13 Q13 c_13 R2_13 L10_13 L9_13 :=
  ⟨by decide, nz2_13, nz3_13, h1_13, sep2_13, sep3_13, ball_13, root_13, by decide, by decide, by decide⟩

def c_14 : Int := 59914815383074185383247872
def R2_14 : Int := 15027880878403730222188832076333057
def L10_14 : Int := 3570467226624
def L9_14 : Int := 50779978334208
theorem nz2_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) (HBT3L.L3SA.nz2A3 c_14)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) (HBT3L.L3SA.nz3A3 c_14)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) (HBT3L.L3SA.ballA3L R2_14 L10_14)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) (HBT3L.L3SB.rootB3L R2_14 L9_14)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_14 : HBT3L.L3SB.CertOKB3 D14 Q14 :=
  ⟨rfl, rfl, fun _ _ => rfl, D14_hQ, C147LB.kcheckT_of_ellOK _ _ D14_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_14 : HBT3L.L3SB.LeafChecksB3L D14 Q14 c_14 R2_14 L10_14 L9_14 :=
  ⟨by decide, nz2_14, nz3_14, h1_14, sep2_14, sep3_14, ball_14, root_14, by decide, by decide, by decide⟩
theorem killWB3r_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_15 : Int := 4181782176950245826494464
def R2_15 : Int := 4315045951489998990321123329
def L10_15 : Int := 43438845422363213824
def L9_15 : Int := 120873309001358508032
theorem nz2_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) (HBT3L.L3SA.nz2A3 c_15)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) (HBT3L.L3SA.nz3A3 c_15)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) HBT3L.L3SB.sep2B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) HBT3L.L3SB.sep3B3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) (HBT3L.L3SA.ballA3L R2_15 L10_15)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) (HBT3L.L3SB.rootB3L R2_15 L9_15)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_15 : HBT3L.L3SB.CertOKB3 D15 Q15 :=
  ⟨rfl, rfl, fun _ _ => rfl, D15_hQ, C147LB.kcheckT_of_ellOK _ _ D15_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide), C147LB.LHBChk.bOf_nonneg_of _ 0 (by decide)⟩
theorem checks_15 : HBT3L.L3SB.LeafChecksB3L D15 Q15 c_15 R2_15 L10_15 L9_15 :=
  ⟨by decide, nz2_15, nz3_15, h1_15, sep2_15, sep3_15, ball_15, root_15, by decide, by decide, by decide⟩
theorem killWB3r_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) HBT3L.L3SB.psiKWB3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

end LHBB1.L3SBLChk.K1B0000P1

#print axioms LHBB1.L3SBLChk.K1B0000P1.cert_0
#print axioms LHBB1.L3SBLChk.K1B0000P1.checks_0

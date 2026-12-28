import LHBB1.LHBLeaf.K1I0000P0
import HBT3L.L3SAATubeIfaceLV1
import HBT3L.L3SAMirV1
import C147LB.LHBChkKitV2

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! LHBB1.L3SALChk.K1I0000P0 (lhbBand1 lhbb1_chk_v4 = c147bk1 lhb_chk_v3 + L-forms + partial modules, mode H3aL): the ATube checks of the LHB corner leaves of LHBB1.LHBLeaf.K1I0000P0 (vsh0L1 HBT3L.L3SA.CertOKA3 / HBT3L.L3SA.LeafChecksA3L): per leaf c,
R2, the seven LeafChecks posTc, the certificate, and killWA3r_i (posTc HBT3L.L3SA.psiKWA3r, the hpw of the region kill) where it passes (.kills.tsv).
Python twin: exact TM mirror. -/

namespace LHBB1.L3SALChk.K1I0000P0

open HA1.GK LHBB1.LHBLeaf.K1I0000P0

def c_0 : Int := 3185004994482202740785152
def R2_0 : Int := 2551413477733251220408107009
def L10_0 : Int := 17490122876598091776
def L9_0 : Int := 53303231623917993984
theorem nz2_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) (HBT3L.L3SA.nz2A3 c_0)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) (HBT3L.L3SA.nz3A3 c_0)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) (HBT3L.L3SA.ballA3L R2_0 L10_0)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) (HBT3L.L3SA.rootA3L R2_0 L9_0)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_0 : HBT3L.L3SA.CertOKA3 D0 Q0 :=
  ⟨rfl, rfl, fun _ _ => rfl, D0_hQ, C147LB.kcheckT_of_ellOK _ _ D0_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_0 : HBT3L.L3SA.LeafChecksA3L D0 Q0 c_0 R2_0 L10_0 L9_0 :=
  ⟨by decide, nz2_0, nz3_0, h1_0, sep2_0, sep3_0, ball_0, root_0, by decide, by decide, by decide⟩
theorem killWA3r_0 : C147LB.posTc D0 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q0) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_1 : Int := 3347057240864421673172992
def R2_1 : Int := 3031090448088807062766616577
def L10_1 : Int := 13744803133596058624
def L9_1 : Int := 42910604904885256192
theorem nz2_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) (HBT3L.L3SA.nz2A3 c_1)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) (HBT3L.L3SA.nz3A3 c_1)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) (HBT3L.L3SA.ballA3L R2_1 L10_1)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) (HBT3L.L3SA.rootA3L R2_1 L9_1)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_1 : HBT3L.L3SA.CertOKA3 D1 Q1 :=
  ⟨rfl, rfl, fun _ _ => rfl, D1_hQ, C147LB.kcheckT_of_ellOK _ _ D1_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_1 : HBT3L.L3SA.LeafChecksA3L D1 Q1 c_1 R2_1 L10_1 L9_1 :=
  ⟨by decide, nz2_1, nz3_1, h1_1, sep2_1, sep3_1, ball_1, root_1, by decide, by decide, by decide⟩
theorem killWA3r_1 : C147LB.posTc D1 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q1) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_2 : Int := 4691765822353133401014272
def R2_2 : Int := 34324852255524202806150955009
def L10_2 : Int := 1152921504606846976
def L9_2 : Int := 4611686018427387904
theorem nz2_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) (HBT3L.L3SA.nz2A3 c_2)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) (HBT3L.L3SA.nz3A3 c_2)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) (HBT3L.L3SA.ballA3L R2_2 L10_2)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) (HBT3L.L3SA.rootA3L R2_2 L9_2)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_2 : HBT3L.L3SA.CertOKA3 D2 Q2 :=
  ⟨rfl, rfl, fun _ _ => rfl, D2_hQ, C147LB.kcheckT_of_ellOK _ _ D2_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_2 : HBT3L.L3SA.LeafChecksA3L D2 Q2 c_2 R2_2 L10_2 L9_2 :=
  ⟨by decide, nz2_2, nz3_2, h1_2, sep2_2, sep3_2, ball_2, root_2, by decide, by decide, by decide⟩
theorem killWA3r_2 : C147LB.posTc D2 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q2) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_3 : Int := 75324192470516495638593536
def R2_3 : Int := 105637109039632504227753608603500545
def L10_3 : Int := 289254654976
def L9_3 : Int := 5289227976704
theorem nz2_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) (HBT3L.L3SA.nz2A3 c_3)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) (HBT3L.L3SA.nz3A3 c_3)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) (HBT3L.L3SA.ballA3L R2_3 L10_3)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_3 : C147LB.posTc D3 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q3) (HBT3L.L3SA.rootA3L R2_3 L9_3)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_3 : HBT3L.L3SA.CertOKA3 D3 Q3 :=
  ⟨rfl, rfl, fun _ _ => rfl, D3_hQ, C147LB.kcheckT_of_ellOK _ _ D3_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_3 : HBT3L.L3SA.LeafChecksA3L D3 Q3 c_3 R2_3 L10_3 L9_3 :=
  ⟨by decide, nz2_3, nz3_3, h1_3, sep2_3, sep3_3, ball_3, root_3, by decide, by decide, by decide⟩

def c_4 : Int := 98047423056955779959488512
def R2_4 : Int := 435942370061289682016543696748544001
def L10_4 : Int := 61917364224
def L9_4 : Int := 1320903770112
theorem nz2_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) (HBT3L.L3SA.nz2A3 c_4)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) (HBT3L.L3SA.nz3A3 c_4)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) (HBT3L.L3SA.ballA3L R2_4 L10_4)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_4 : C147LB.posTc D4 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q4) (HBT3L.L3SA.rootA3L R2_4 L9_4)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_4 : HBT3L.L3SA.CertOKA3 D4 Q4 :=
  ⟨rfl, rfl, fun _ _ => rfl, D4_hQ, C147LB.kcheckT_of_ellOK _ _ D4_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_4 : HBT3L.L3SA.LeafChecksA3L D4 Q4 c_4 R2_4 L10_4 L9_4 :=
  ⟨by decide, nz2_4, nz3_4, h1_4, sep2_4, sep3_4, ball_4, root_4, by decide, by decide, by decide⟩

def c_5 : Int := 2835810151848367284551680
def R2_5 : Int := 1191961502960487474961317889
def L10_5 : Int := 43438845422363213824
def L9_5 : Int := 120873309001358508032
theorem nz2_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) (HBT3L.L3SA.nz2A3 c_5)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) (HBT3L.L3SA.nz3A3 c_5)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) (HBT3L.L3SA.ballA3L R2_5 L10_5)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) (HBT3L.L3SA.rootA3L R2_5 L9_5)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_5 : HBT3L.L3SA.CertOKA3 D5 Q5 :=
  ⟨rfl, rfl, fun _ _ => rfl, D5_hQ, C147LB.kcheckT_of_ellOK _ _ D5_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_5 : HBT3L.L3SA.LeafChecksA3L D5 Q5 c_5 R2_5 L10_5 L9_5 :=
  ⟨by decide, nz2_5, nz3_5, h1_5, sep2_5, sep3_5, ball_5, root_5, by decide, by decide, by decide⟩
theorem killWA3r_5 : C147LB.posTc D5 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q5) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_6 : Int := 48293863422602416836575232
def R2_6 : Int := 8546861815861324378116388265394177
def L10_6 : Int := 3570467226624
def L9_6 : Int := 50779978334208
theorem nz2_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) (HBT3L.L3SA.nz2A3 c_6)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) (HBT3L.L3SA.nz3A3 c_6)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) (HBT3L.L3SA.ballA3L R2_6 L10_6)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) (HBT3L.L3SA.rootA3L R2_6 L9_6)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_6 : HBT3L.L3SA.CertOKA3 D6 Q6 :=
  ⟨rfl, rfl, fun _ _ => rfl, D6_hQ, C147LB.kcheckT_of_ellOK _ _ D6_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_6 : HBT3L.L3SA.LeafChecksA3L D6 Q6 c_6 R2_6 L10_6 L9_6 :=
  ⟨by decide, nz2_6, nz3_6, h1_6, sep2_6, sep3_6, ball_6, root_6, by decide, by decide, by decide⟩
theorem killWA3r_6 : C147LB.posTc D6 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q6) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_7 : Int := 4539559786243013348425728
def R2_7 : Int := 21703919842991550843469168641
def L10_7 : Int := 1568336880910795776
def L9_7 : Int := 6083246083532783616
theorem nz2_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) (HBT3L.L3SA.nz2A3 c_7)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) (HBT3L.L3SA.nz3A3 c_7)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) (HBT3L.L3SA.ballA3L R2_7 L10_7)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) (HBT3L.L3SA.rootA3L R2_7 L9_7)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_7 : HBT3L.L3SA.CertOKA3 D7 Q7 :=
  ⟨rfl, rfl, fun _ _ => rfl, D7_hQ, C147LB.kcheckT_of_ellOK _ _ D7_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_7 : HBT3L.L3SA.LeafChecksA3L D7 Q7 c_7 R2_7 L10_7 L9_7 :=
  ⟨by decide, nz2_7, nz3_7, h1_7, sep2_7, sep3_7, ball_7, root_7, by decide, by decide, by decide⟩
theorem killWA3r_7 : C147LB.posTc D7 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q7) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_8 : Int := 2916736455903320427462656
def R2_8 : Int := 1073304083907729348802641921
def L10_8 : Int := 53861511409489970176
def L9_8 : Int := 146686669370525876224
theorem nz2_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) (HBT3L.L3SA.nz2A3 c_8)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) (HBT3L.L3SA.nz3A3 c_8)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) (HBT3L.L3SA.ballA3L R2_8 L10_8)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) (HBT3L.L3SA.rootA3L R2_8 L9_8)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_8 : HBT3L.L3SA.CertOKA3 D8 Q8 :=
  ⟨rfl, rfl, fun _ _ => rfl, D8_hQ, C147LB.kcheckT_of_ellOK _ _ D8_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_8 : HBT3L.L3SA.LeafChecksA3L D8 Q8 c_8 R2_8 L10_8 L9_8 :=
  ⟨by decide, nz2_8, nz3_8, h1_8, sep2_8, sep3_8, ball_8, root_8, by decide, by decide, by decide⟩
theorem killWA3r_8 : C147LB.posTc D8 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q8) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_9 : Int := 5134509795230350051377152
def R2_9 : Int := 34720737047128438294278307841
def L10_9 : Int := 839299365868340224
def L9_9 : Int := 3465494155843469312
theorem nz2_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) (HBT3L.L3SA.nz2A3 c_9)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) (HBT3L.L3SA.nz3A3 c_9)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) (HBT3L.L3SA.ballA3L R2_9 L10_9)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) (HBT3L.L3SA.rootA3L R2_9 L9_9)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_9 : HBT3L.L3SA.CertOKA3 D9 Q9 :=
  ⟨rfl, rfl, fun _ _ => rfl, D9_hQ, C147LB.kcheckT_of_ellOK _ _ D9_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_9 : HBT3L.L3SA.LeafChecksA3L D9 Q9 c_9 R2_9 L10_9 L9_9 :=
  ⟨by decide, nz2_9, nz3_9, h1_9, sep2_9, sep3_9, ball_9, root_9, by decide, by decide, by decide⟩
theorem killWA3r_9 : C147LB.posTc D9 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q9) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_10 : Int := 2875781909224409092063232
def R2_10 : Int := 2330804461079307503269838849
def L10_10 : Int := 22130157888803070976
def L9_10 : Int := 65875818831785885696
theorem nz2_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) (HBT3L.L3SA.nz2A3 c_10)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) (HBT3L.L3SA.nz3A3 c_10)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) (HBT3L.L3SA.ballA3L R2_10 L10_10)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) (HBT3L.L3SA.rootA3L R2_10 L9_10)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_10 : HBT3L.L3SA.CertOKA3 D10 Q10 :=
  ⟨rfl, rfl, fun _ _ => rfl, D10_hQ, C147LB.kcheckT_of_ellOK _ _ D10_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_10 : HBT3L.L3SA.LeafChecksA3L D10 Q10 c_10 R2_10 L10_10 L9_10 :=
  ⟨by decide, nz2_10, nz3_10, h1_10, sep2_10, sep3_10, ball_10, root_10, by decide, by decide, by decide⟩
theorem killWA3r_10 : C147LB.posTc D10 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q10) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_11 : Int := 535344498181549666712158208
def R2_11 : Int := 38563620911594763529876246464100936187905
def L10_11 : Int := 1048576
def L9_11 : Int := 67108864
theorem nz2_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) (HBT3L.L3SA.nz2A3 c_11)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) (HBT3L.L3SA.nz3A3 c_11)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) (HBT3L.L3SA.ballA3L R2_11 L10_11)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_11 : C147LB.posTc D11 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q11) (HBT3L.L3SA.rootA3L R2_11 L9_11)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_11 : HBT3L.L3SA.CertOKA3 D11 Q11 :=
  ⟨rfl, rfl, fun _ _ => rfl, D11_hQ, C147LB.kcheckT_of_ellOK _ _ D11_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_11 : HBT3L.L3SA.LeafChecksA3L D11 Q11 c_11 R2_11 L10_11 L9_11 :=
  ⟨by decide, nz2_11, nz3_11, h1_11, sep2_11, sep3_11, ball_11, root_11, by decide, by decide, by decide⟩

def c_12 : Int := 59520409103950265630851072
def R2_12 : Int := 32595625686152074227836860353216513
def L10_12 : Int := 1099511627776
def L9_12 : Int := 17592186044416
theorem nz2_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) (HBT3L.L3SA.nz2A3 c_12)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) (HBT3L.L3SA.nz3A3 c_12)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) (HBT3L.L3SA.ballA3L R2_12 L10_12)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_12 : C147LB.posTc D12 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q12) (HBT3L.L3SA.rootA3L R2_12 L9_12)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_12 : HBT3L.L3SA.CertOKA3 D12 Q12 :=
  ⟨rfl, rfl, fun _ _ => rfl, D12_hQ, C147LB.kcheckT_of_ellOK _ _ D12_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_12 : HBT3L.L3SA.LeafChecksA3L D12 Q12 c_12 R2_12 L10_12 L9_12 :=
  ⟨by decide, nz2_12, nz3_12, h1_12, sep2_12, sep3_12, ball_12, root_12, by decide, by decide, by decide⟩

def c_13 : Int := 3282961600896081325981696
def R2_13 : Int := 3052302873020272186031603713
def L10_13 : Int := 13744803133596058624
def L9_13 : Int := 42910604904885256192
theorem nz2_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) (HBT3L.L3SA.nz2A3 c_13)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) (HBT3L.L3SA.nz3A3 c_13)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) (HBT3L.L3SA.ballA3L R2_13 L10_13)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) (HBT3L.L3SA.rootA3L R2_13 L9_13)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_13 : HBT3L.L3SA.CertOKA3 D13 Q13 :=
  ⟨rfl, rfl, fun _ _ => rfl, D13_hQ, C147LB.kcheckT_of_ellOK _ _ D13_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_13 : HBT3L.L3SA.LeafChecksA3L D13 Q13 c_13 R2_13 L10_13 L9_13 :=
  ⟨by decide, nz2_13, nz3_13, h1_13, sep2_13, sep3_13, ball_13, root_13, by decide, by decide, by decide⟩
theorem killWA3r_13 : C147LB.posTc D13 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q13) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_14 : Int := 2969777759752713341501440
def R2_14 : Int := 2099908450581474538474700801
def L10_14 : Int := 22130157888803070976
def L9_14 : Int := 65875818831785885696
theorem nz2_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) (HBT3L.L3SA.nz2A3 c_14)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) (HBT3L.L3SA.nz3A3 c_14)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) (HBT3L.L3SA.ballA3L R2_14 L10_14)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) (HBT3L.L3SA.rootA3L R2_14 L9_14)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_14 : HBT3L.L3SA.CertOKA3 D14 Q14 :=
  ⟨rfl, rfl, fun _ _ => rfl, D14_hQ, C147LB.kcheckT_of_ellOK _ _ D14_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_14 : HBT3L.L3SA.LeafChecksA3L D14 Q14 c_14 R2_14 L10_14 L9_14 :=
  ⟨by decide, nz2_14, nz3_14, h1_14, sep2_14, sep3_14, ball_14, root_14, by decide, by decide, by decide⟩
theorem killWA3r_14 : C147LB.posTc D14 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q14) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

def c_15 : Int := 2695774600160578359001088
def R2_15 : Int := 944352129340127070952357889
def L10_15 : Int := 53861511409489970176
def L9_15 : Int := 146686669370525876224
theorem nz2_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) (HBT3L.L3SA.nz2A3 c_15)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem nz3_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) (HBT3L.L3SA.nz3A3 c_15)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem h1_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) HBT3L.L3SA.h1A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep2_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) HBT3L.L3SA.sep2A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem sep3_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) HBT3L.L3SA.sep3A3) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem ball_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) (HBT3L.L3SA.ballA3L R2_15 L10_15)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem root_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) (HBT3L.L3SA.rootA3L R2_15 L9_15)) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)
theorem cert_15 : HBT3L.L3SA.CertOKA3 D15 Q15 :=
  ⟨rfl, rfl, fun _ _ => rfl, D15_hQ, C147LB.kcheckT_of_ellOK _ _ D15_ell,
    C147LB.LHBChk.aOf_pos_of _ 0 (by decide), C147LB.LHBChk.bOf_le_one_of _ 0 (by decide)⟩
theorem checks_15 : HBT3L.L3SA.LeafChecksA3L D15 Q15 c_15 R2_15 L10_15 L9_15 :=
  ⟨by decide, nz2_15, nz3_15, h1_15, sep2_15, sep3_15, ball_15, root_15, by decide, by decide, by decide⟩
theorem killWA3r_15 : C147LB.posTc D15 (C147LB.Shift.subst (C147LB.Shift.shiftσ 3 9 Q15) HBT3L.L3SA.psiKWA3r) = true := TM3S1.HBK.posTc_of_posTcF _ _ (by decide +kernel)

end LHBB1.L3SALChk.K1I0000P0

#print axioms LHBB1.L3SALChk.K1I0000P0.cert_0
#print axioms LHBB1.L3SALChk.K1I0000P0.checks_0

/- T4QR010c0c0q0Pil: from the checks of 1 files to the statement about their boxes, and from these to that about the larger box. -/
import NSVT4QSound_v3
import NSNFBox_v1
import NSO2WPackGlue_v3
import KDecide_v3
import T4QR010c0c0q0N000_m000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4QR010c0c0q0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def Pm_T4QR010c0c0q0N000_m000 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.R, 0)).1
theorem leaf_T4QR010c0c0q0N000_m000 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.okAt j = true) : Pm_T4QR010c0c0q0N000_m000 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.bx h).2))
theorem root_T4QR010c0c0q0N000_m000 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 210 kdecide%
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 0 105 105 105 210 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 0 52 53 52 105 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 0 26 26 26 52 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 0 13 13 13 26 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 0 6 7 6 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 0 3 3 3 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 0 1 2 1 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 0 (leaf_T4QR010c0c0q0N000_m000 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch0))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 1 1 1 2 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 1 (leaf_T4QR010c0c0q0N000_m000 1 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch1))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 2 (leaf_T4QR010c0c0q0N000_m000 2 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch2))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 3 1 2 4 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 3 (leaf_T4QR010c0c0q0N000_m000 3 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch3))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 4 1 1 5 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 4 (leaf_T4QR010c0c0q0N000_m000 4 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch4))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 5 (leaf_T4QR010c0c0q0N000_m000 5 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch5)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 6 3 4 9 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 6 1 2 7 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 6 (leaf_T4QR010c0c0q0N000_m000 6 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch6))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 7 1 1 8 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 7 (leaf_T4QR010c0c0q0N000_m000 7 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch7))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 8 (leaf_T4QR010c0c0q0N000_m000 8 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch8))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 9 2 2 11 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 9 1 1 10 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 9 (leaf_T4QR010c0c0q0N000_m000 9 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch9))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 10 (leaf_T4QR010c0c0q0N000_m000 10 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch10)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 11 1 1 12 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 11 (leaf_T4QR010c0c0q0N000_m000 11 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch11))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 12 (leaf_T4QR010c0c0q0N000_m000 12 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch12))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 13 6 7 19 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 13 3 3 16 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 13 1 2 14 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 13 (leaf_T4QR010c0c0q0N000_m000 13 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch13))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 14 1 1 15 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 14 (leaf_T4QR010c0c0q0N000_m000 14 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch14))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 15 (leaf_T4QR010c0c0q0N000_m000 15 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch15))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 16 1 2 17 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 16 (leaf_T4QR010c0c0q0N000_m000 16 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch16))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 17 1 1 18 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 17 (leaf_T4QR010c0c0q0N000_m000 17 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch17))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 18 (leaf_T4QR010c0c0q0N000_m000 18 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch18)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 19 3 4 22 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 19 1 2 20 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 19 (leaf_T4QR010c0c0q0N000_m000 19 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch19))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 20 1 1 21 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 20 (leaf_T4QR010c0c0q0N000_m000 20 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch20))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 21 (leaf_T4QR010c0c0q0N000_m000 21 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch21))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 22 2 2 24 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 22 1 1 23 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 22 (leaf_T4QR010c0c0q0N000_m000 22 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch22))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 23 (leaf_T4QR010c0c0q0N000_m000 23 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch23)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 24 1 1 25 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 24 (leaf_T4QR010c0c0q0N000_m000 24 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch24))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 25 (leaf_T4QR010c0c0q0N000_m000 25 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch25)))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 26 13 13 39 26 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 26 6 7 32 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 26 3 3 29 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 26 1 2 27 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 26 (leaf_T4QR010c0c0q0N000_m000 26 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch26))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 27 1 1 28 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 27 (leaf_T4QR010c0c0q0N000_m000 27 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch27))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 28 (leaf_T4QR010c0c0q0N000_m000 28 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch28))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 29 1 2 30 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 29 (leaf_T4QR010c0c0q0N000_m000 29 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch29))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 30 1 1 31 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 30 (leaf_T4QR010c0c0q0N000_m000 30 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch30))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 31 (leaf_T4QR010c0c0q0N000_m000 31 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch31)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 32 3 4 35 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 32 1 2 33 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 32 (leaf_T4QR010c0c0q0N000_m000 32 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch32))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 33 1 1 34 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 33 (leaf_T4QR010c0c0q0N000_m000 33 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch33))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 34 (leaf_T4QR010c0c0q0N000_m000 34 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch34))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 35 2 2 37 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 35 1 1 36 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 35 (leaf_T4QR010c0c0q0N000_m000 35 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch35))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 36 (leaf_T4QR010c0c0q0N000_m000 36 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch36)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 37 1 1 38 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 37 (leaf_T4QR010c0c0q0N000_m000 37 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch37))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 38 (leaf_T4QR010c0c0q0N000_m000 38 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch38))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 39 6 7 45 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 39 3 3 42 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 39 1 2 40 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 39 (leaf_T4QR010c0c0q0N000_m000 39 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch39))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 40 1 1 41 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 40 (leaf_T4QR010c0c0q0N000_m000 40 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch40))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 41 (leaf_T4QR010c0c0q0N000_m000 41 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch41))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 42 1 2 43 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 42 (leaf_T4QR010c0c0q0N000_m000 42 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch42))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 43 1 1 44 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 43 (leaf_T4QR010c0c0q0N000_m000 43 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch43))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 44 (leaf_T4QR010c0c0q0N000_m000 44 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch44)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 45 3 4 48 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 45 1 2 46 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 45 (leaf_T4QR010c0c0q0N000_m000 45 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch45))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 46 1 1 47 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 46 (leaf_T4QR010c0c0q0N000_m000 46 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch46))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 47 (leaf_T4QR010c0c0q0N000_m000 47 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch47))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 48 2 2 50 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 48 1 1 49 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 48 (leaf_T4QR010c0c0q0N000_m000 48 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch48))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 49 (leaf_T4QR010c0c0q0N000_m000 49 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch49)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 50 1 1 51 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 50 (leaf_T4QR010c0c0q0N000_m000 50 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch50))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 51 (leaf_T4QR010c0c0q0N000_m000 51 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch51))))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 52 26 27 78 53 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 52 13 13 65 26 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 52 6 7 58 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 52 3 3 55 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 52 1 2 53 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 52 (leaf_T4QR010c0c0q0N000_m000 52 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch52))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 53 1 1 54 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 53 (leaf_T4QR010c0c0q0N000_m000 53 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch53))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 54 (leaf_T4QR010c0c0q0N000_m000 54 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch54))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 55 1 2 56 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 55 (leaf_T4QR010c0c0q0N000_m000 55 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch55))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 56 1 1 57 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 56 (leaf_T4QR010c0c0q0N000_m000 56 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch56))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 57 (leaf_T4QR010c0c0q0N000_m000 57 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch57)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 58 3 4 61 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 58 1 2 59 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 58 (leaf_T4QR010c0c0q0N000_m000 58 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch58))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 59 1 1 60 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 59 (leaf_T4QR010c0c0q0N000_m000 59 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch59))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 60 (leaf_T4QR010c0c0q0N000_m000 60 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch60))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 61 2 2 63 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 61 1 1 62 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 61 (leaf_T4QR010c0c0q0N000_m000 61 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch61))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 62 (leaf_T4QR010c0c0q0N000_m000 62 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch62)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 63 1 1 64 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 63 (leaf_T4QR010c0c0q0N000_m000 63 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch63))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 64 (leaf_T4QR010c0c0q0N000_m000 64 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch64))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 65 6 7 71 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 65 3 3 68 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 65 1 2 66 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 65 (leaf_T4QR010c0c0q0N000_m000 65 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch65))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 66 1 1 67 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 66 (leaf_T4QR010c0c0q0N000_m000 66 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch66))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 67 (leaf_T4QR010c0c0q0N000_m000 67 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch67))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 68 1 2 69 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 68 (leaf_T4QR010c0c0q0N000_m000 68 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch68))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 69 1 1 70 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 69 (leaf_T4QR010c0c0q0N000_m000 69 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch69))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 70 (leaf_T4QR010c0c0q0N000_m000 70 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch70)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 71 3 4 74 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 71 1 2 72 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 71 (leaf_T4QR010c0c0q0N000_m000 71 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch71))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 72 1 1 73 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 72 (leaf_T4QR010c0c0q0N000_m000 72 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch72))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 73 (leaf_T4QR010c0c0q0N000_m000 73 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch73))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 74 2 2 76 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 74 1 1 75 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 74 (leaf_T4QR010c0c0q0N000_m000 74 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch74))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 75 (leaf_T4QR010c0c0q0N000_m000 75 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch75)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 76 1 1 77 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 76 (leaf_T4QR010c0c0q0N000_m000 76 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch76))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 77 (leaf_T4QR010c0c0q0N000_m000 77 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch77)))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 78 13 14 91 27 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 78 6 7 84 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 78 3 3 81 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 78 1 2 79 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 78 (leaf_T4QR010c0c0q0N000_m000 78 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch78))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 79 1 1 80 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 79 (leaf_T4QR010c0c0q0N000_m000 79 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch79))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 80 (leaf_T4QR010c0c0q0N000_m000 80 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch80))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 81 1 2 82 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 81 (leaf_T4QR010c0c0q0N000_m000 81 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch81))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 82 1 1 83 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 82 (leaf_T4QR010c0c0q0N000_m000 82 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch82))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 83 (leaf_T4QR010c0c0q0N000_m000 83 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch83)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 84 3 4 87 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 84 1 2 85 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 84 (leaf_T4QR010c0c0q0N000_m000 84 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch84))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 85 1 1 86 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 85 (leaf_T4QR010c0c0q0N000_m000 85 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch85))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 86 (leaf_T4QR010c0c0q0N000_m000 86 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch86))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 87 2 2 89 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 87 1 1 88 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 87 (leaf_T4QR010c0c0q0N000_m000 87 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch87))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 88 (leaf_T4QR010c0c0q0N000_m000 88 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch88)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 89 1 1 90 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 89 (leaf_T4QR010c0c0q0N000_m000 89 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch89))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 90 (leaf_T4QR010c0c0q0N000_m000 90 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch90))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 91 7 7 98 14 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 91 3 4 94 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 91 1 2 92 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 91 (leaf_T4QR010c0c0q0N000_m000 91 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch91))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 92 1 1 93 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 92 (leaf_T4QR010c0c0q0N000_m000 92 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch92))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 93 (leaf_T4QR010c0c0q0N000_m000 93 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch93))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 94 2 2 96 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 94 1 1 95 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 94 (leaf_T4QR010c0c0q0N000_m000 94 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch94))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 95 (leaf_T4QR010c0c0q0N000_m000 95 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch95)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 96 1 1 97 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 96 (leaf_T4QR010c0c0q0N000_m000 96 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch96))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 97 (leaf_T4QR010c0c0q0N000_m000 97 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch97)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 98 3 4 101 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 98 1 2 99 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 98 (leaf_T4QR010c0c0q0N000_m000 98 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch98))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 99 1 1 100 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 99 (leaf_T4QR010c0c0q0N000_m000 99 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch99))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 100 (leaf_T4QR010c0c0q0N000_m000 100 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch100))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 101 2 2 103 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 101 1 1 102 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 101 (leaf_T4QR010c0c0q0N000_m000 101 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch101))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 102 (leaf_T4QR010c0c0q0N000_m000 102 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch102)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 103 1 1 104 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 103 (leaf_T4QR010c0c0q0N000_m000 103 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch103))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 104 (leaf_T4QR010c0c0q0N000_m000 104 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch104)))))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 105 52 53 157 105 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 105 26 26 131 52 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 105 13 13 118 26 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 105 6 7 111 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 105 3 3 108 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 105 1 2 106 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 105 (leaf_T4QR010c0c0q0N000_m000 105 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch105))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 106 1 1 107 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 106 (leaf_T4QR010c0c0q0N000_m000 106 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch106))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 107 (leaf_T4QR010c0c0q0N000_m000 107 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch107))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 108 1 2 109 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 108 (leaf_T4QR010c0c0q0N000_m000 108 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch108))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 109 1 1 110 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 109 (leaf_T4QR010c0c0q0N000_m000 109 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch109))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 110 (leaf_T4QR010c0c0q0N000_m000 110 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch110)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 111 3 4 114 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 111 1 2 112 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 111 (leaf_T4QR010c0c0q0N000_m000 111 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch111))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 112 1 1 113 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 112 (leaf_T4QR010c0c0q0N000_m000 112 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch112))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 113 (leaf_T4QR010c0c0q0N000_m000 113 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch113))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 114 2 2 116 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 114 1 1 115 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 114 (leaf_T4QR010c0c0q0N000_m000 114 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch114))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 115 (leaf_T4QR010c0c0q0N000_m000 115 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch115)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 116 1 1 117 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 116 (leaf_T4QR010c0c0q0N000_m000 116 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch116))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 117 (leaf_T4QR010c0c0q0N000_m000 117 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch117))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 118 6 7 124 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 118 3 3 121 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 118 1 2 119 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 118 (leaf_T4QR010c0c0q0N000_m000 118 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch118))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 119 1 1 120 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 119 (leaf_T4QR010c0c0q0N000_m000 119 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch119))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 120 (leaf_T4QR010c0c0q0N000_m000 120 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch120))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 121 1 2 122 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 121 (leaf_T4QR010c0c0q0N000_m000 121 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch121))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 122 1 1 123 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 122 (leaf_T4QR010c0c0q0N000_m000 122 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch122))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 123 (leaf_T4QR010c0c0q0N000_m000 123 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch123)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 124 3 4 127 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 124 1 2 125 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 124 (leaf_T4QR010c0c0q0N000_m000 124 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch124))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 125 1 1 126 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 125 (leaf_T4QR010c0c0q0N000_m000 125 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch125))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 126 (leaf_T4QR010c0c0q0N000_m000 126 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch126))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 127 2 2 129 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 127 1 1 128 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 127 (leaf_T4QR010c0c0q0N000_m000 127 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch127))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 128 (leaf_T4QR010c0c0q0N000_m000 128 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch128)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 129 1 1 130 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 129 (leaf_T4QR010c0c0q0N000_m000 129 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch129))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 130 (leaf_T4QR010c0c0q0N000_m000 130 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch130)))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 131 13 13 144 26 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 131 6 7 137 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 131 3 3 134 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 131 1 2 132 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 131 (leaf_T4QR010c0c0q0N000_m000 131 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch131))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 132 1 1 133 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 132 (leaf_T4QR010c0c0q0N000_m000 132 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch132))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 133 (leaf_T4QR010c0c0q0N000_m000 133 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch133))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 134 1 2 135 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 134 (leaf_T4QR010c0c0q0N000_m000 134 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch134))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 135 1 1 136 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 135 (leaf_T4QR010c0c0q0N000_m000 135 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch135))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 136 (leaf_T4QR010c0c0q0N000_m000 136 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch136)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 137 3 4 140 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 137 1 2 138 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 137 (leaf_T4QR010c0c0q0N000_m000 137 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch137))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 138 1 1 139 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 138 (leaf_T4QR010c0c0q0N000_m000 138 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch138))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 139 (leaf_T4QR010c0c0q0N000_m000 139 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch139))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 140 2 2 142 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 140 1 1 141 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 140 (leaf_T4QR010c0c0q0N000_m000 140 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch140))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 141 (leaf_T4QR010c0c0q0N000_m000 141 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch141)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 142 1 1 143 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 142 (leaf_T4QR010c0c0q0N000_m000 142 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch142))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 143 (leaf_T4QR010c0c0q0N000_m000 143 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch143))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 144 6 7 150 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 144 3 3 147 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 144 1 2 145 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 144 (leaf_T4QR010c0c0q0N000_m000 144 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch144))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 145 1 1 146 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 145 (leaf_T4QR010c0c0q0N000_m000 145 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch145))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 146 (leaf_T4QR010c0c0q0N000_m000 146 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch146))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 147 1 2 148 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 147 (leaf_T4QR010c0c0q0N000_m000 147 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch147))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 148 1 1 149 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 148 (leaf_T4QR010c0c0q0N000_m000 148 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch148))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 149 (leaf_T4QR010c0c0q0N000_m000 149 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch149)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 150 3 4 153 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 150 1 2 151 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 150 (leaf_T4QR010c0c0q0N000_m000 150 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch150))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 151 1 1 152 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 151 (leaf_T4QR010c0c0q0N000_m000 151 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch151))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 152 (leaf_T4QR010c0c0q0N000_m000 152 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch152))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 153 2 2 155 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 153 1 1 154 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 153 (leaf_T4QR010c0c0q0N000_m000 153 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch153))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 154 (leaf_T4QR010c0c0q0N000_m000 154 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch154)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 155 1 1 156 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 155 (leaf_T4QR010c0c0q0N000_m000 155 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch155))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 156 (leaf_T4QR010c0c0q0N000_m000 156 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch156))))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 157 26 27 183 53 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 157 13 13 170 26 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 157 6 7 163 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 157 3 3 160 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 157 1 2 158 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 157 (leaf_T4QR010c0c0q0N000_m000 157 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch157))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 158 1 1 159 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 158 (leaf_T4QR010c0c0q0N000_m000 158 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch158))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 159 (leaf_T4QR010c0c0q0N000_m000 159 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch159))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 160 1 2 161 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 160 (leaf_T4QR010c0c0q0N000_m000 160 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch160))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 161 1 1 162 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 161 (leaf_T4QR010c0c0q0N000_m000 161 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch161))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 162 (leaf_T4QR010c0c0q0N000_m000 162 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch162)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 163 3 4 166 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 163 1 2 164 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 163 (leaf_T4QR010c0c0q0N000_m000 163 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch163))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 164 1 1 165 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 164 (leaf_T4QR010c0c0q0N000_m000 164 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch164))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 165 (leaf_T4QR010c0c0q0N000_m000 165 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch165))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 166 2 2 168 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 166 1 1 167 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 166 (leaf_T4QR010c0c0q0N000_m000 166 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch166))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 167 (leaf_T4QR010c0c0q0N000_m000 167 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch167)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 168 1 1 169 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 168 (leaf_T4QR010c0c0q0N000_m000 168 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch168))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 169 (leaf_T4QR010c0c0q0N000_m000 169 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch169))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 170 6 7 176 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 170 3 3 173 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 170 1 2 171 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 170 (leaf_T4QR010c0c0q0N000_m000 170 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch170))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 171 1 1 172 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 171 (leaf_T4QR010c0c0q0N000_m000 171 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch171))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 172 (leaf_T4QR010c0c0q0N000_m000 172 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch172))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 173 1 2 174 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 173 (leaf_T4QR010c0c0q0N000_m000 173 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch173))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 174 1 1 175 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 174 (leaf_T4QR010c0c0q0N000_m000 174 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch174))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 175 (leaf_T4QR010c0c0q0N000_m000 175 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch175)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 176 3 4 179 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 176 1 2 177 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 176 (leaf_T4QR010c0c0q0N000_m000 176 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch176))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 177 1 1 178 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 177 (leaf_T4QR010c0c0q0N000_m000 177 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch177))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 178 (leaf_T4QR010c0c0q0N000_m000 178 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch178))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 179 2 2 181 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 179 1 1 180 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 179 (leaf_T4QR010c0c0q0N000_m000 179 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch179))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 180 (leaf_T4QR010c0c0q0N000_m000 180 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch180)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 181 1 1 182 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 181 (leaf_T4QR010c0c0q0N000_m000 181 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch181))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 182 (leaf_T4QR010c0c0q0N000_m000 182 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch182)))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 183 13 14 196 27 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 183 6 7 189 13 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 183 3 3 186 6 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 183 1 2 184 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 183 (leaf_T4QR010c0c0q0N000_m000 183 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch183))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 184 1 1 185 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 184 (leaf_T4QR010c0c0q0N000_m000 184 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch184))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 185 (leaf_T4QR010c0c0q0N000_m000 185 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch185))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 186 1 2 187 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 186 (leaf_T4QR010c0c0q0N000_m000 186 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch186))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 187 1 1 188 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 187 (leaf_T4QR010c0c0q0N000_m000 187 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch187))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 188 (leaf_T4QR010c0c0q0N000_m000 188 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch188)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 189 3 4 192 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 189 1 2 190 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 189 (leaf_T4QR010c0c0q0N000_m000 189 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch189))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 190 1 1 191 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 190 (leaf_T4QR010c0c0q0N000_m000 190 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch190))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 191 (leaf_T4QR010c0c0q0N000_m000 191 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch191))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 192 2 2 194 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 192 1 1 193 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 192 (leaf_T4QR010c0c0q0N000_m000 192 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch192))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 193 (leaf_T4QR010c0c0q0N000_m000 193 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch193)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 194 1 1 195 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 194 (leaf_T4QR010c0c0q0N000_m000 194 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch194))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 195 (leaf_T4QR010c0c0q0N000_m000 195 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch195))))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 196 7 7 203 14 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 196 3 4 199 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 196 1 2 197 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 196 (leaf_T4QR010c0c0q0N000_m000 196 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch196))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 197 1 1 198 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 197 (leaf_T4QR010c0c0q0N000_m000 197 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch197))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 198 (leaf_T4QR010c0c0q0N000_m000 198 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch198))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 199 2 2 201 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 199 1 1 200 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 199 (leaf_T4QR010c0c0q0N000_m000 199 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch199))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 200 (leaf_T4QR010c0c0q0N000_m000 200 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch200)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 201 1 1 202 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 201 (leaf_T4QR010c0c0q0N000_m000 201 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch201))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 202 (leaf_T4QR010c0c0q0N000_m000 202 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch202)))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 203 3 4 206 7 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 203 1 2 204 3 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 203 (leaf_T4QR010c0c0q0N000_m000 203 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch203))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 204 1 1 205 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 204 (leaf_T4QR010c0c0q0N000_m000 204 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch204))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 205 (leaf_T4QR010c0c0q0N000_m000 205 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch205))))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 206 2 2 208 4 rfl rfl
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 206 1 1 207 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 206 (leaf_T4QR010c0c0q0N000_m000 206 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch206))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 207 (leaf_T4QR010c0c0q0N000_m000 207 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch207)))
    (PackW.allR_split Pm_T4QR010c0c0q0N000_m000 208 1 1 209 2 rfl rfl
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 208 (leaf_T4QR010c0c0q0N000_m000 208 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch208))
    (PackW.allR_one Pm_T4QR010c0c0q0N000_m000 209 (leaf_T4QR010c0c0q0N000_m000 209 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.ch209)))))))))))

def pbox : Box := { a0 := 1030792151040, b0 := 1047972020224, a1 := 1030792151040, b1 := 1047972020224, a2 := 5181326478536, b2 := 5208312553945, a3 := 0, b3 := 1264438371942, a4 := 0, b4 := 1264438371942 }
noncomputable def T1 : NSTree := unpackT (nat_lit 0x8)
noncomputable def E1 : List (Prod Box Nat) := (Smale6AllMasses.CaseIpB2.NSWV.T4Q3.treeCheckG 0 pbox 255 T1).2
def PT (k : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (E1.getD k (pbox, 0)).1
theorem pilot_K : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT pbox :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG pbox T1 E1 kdecide%
    (PackW.mem_of_allR E1 (pbox, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 1 kdecide%
    (PackW.allR_one PT 0 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (E1.getD 0 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4QR010c0c0q0N000_m000.R) root_T4QR010c0c0q0N000_m000)))

theorem pilot_T4QR010c0c0q0 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT pbox := pilot_K

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4QR010c0c0q0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4QR010c0c0q0.pilot_T4QR010c0c0q0

/- T4G002q0N000G: from the checks of 13 files to the statement about their boxes, and from these to that about the larger box. -/
import NSVT4QSound_v3
import NSNFBox_v1
import NSO2WPackGlue_v3
import KDecide_v3
import T4G002q0N000_m000
import T4G002q0N000_m001
import T4G002q0N000_m002
import T4G002q0N000_m003
import T4G002q0N000_m004
import T4G002q0N000_m005
import T4G002q0N000_m006
import T4G002q0N000_m007
import T4G002q0N000_m008
import T4G002q0N000_m009
import T4G002q0N000_m010
import T4G002q0N000_m011
import T4G002q0N000_m012

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000G

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2W

def Pm_T4G002q0N000_m000 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.R, 0)).1
theorem leaf_T4G002q0N000_m000 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.okAt j = true) : Pm_T4G002q0N000_m000 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.bx h).2))
theorem root_T4G002q0N000_m000 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 1 kdecide%
    (PackW.allR_one Pm_T4G002q0N000_m000 0 (leaf_T4G002q0N000_m000 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.ch0)))

def Pm_T4G002q0N000_m001 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.R, 0)).1
theorem leaf_T4G002q0N000_m001 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.okAt j = true) : Pm_T4G002q0N000_m001 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.bx h).2))
theorem root_T4G002q0N000_m001 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 1 kdecide%
    (PackW.allR_one Pm_T4G002q0N000_m001 0 (leaf_T4G002q0N000_m001 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.ch0)))

def Pm_T4G002q0N000_m002 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.R, 0)).1
theorem leaf_T4G002q0N000_m002 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.okAt j = true) : Pm_T4G002q0N000_m002 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.bx h).2))
theorem root_T4G002q0N000_m002 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 1 kdecide%
    (PackW.allR_one Pm_T4G002q0N000_m002 0 (leaf_T4G002q0N000_m002 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.ch0)))

def Pm_T4G002q0N000_m003 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.R, 0)).1
theorem leaf_T4G002q0N000_m003 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.okAt j = true) : Pm_T4G002q0N000_m003 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.bx h).2))
theorem root_T4G002q0N000_m003 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 54 kdecide%
    (PackW.allR_split Pm_T4G002q0N000_m003 0 27 27 27 54 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 0 13 14 13 27 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 0 6 7 6 13 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 0 3 3 3 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 0 1 2 1 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 0 (leaf_T4G002q0N000_m003 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch0))
    (PackW.allR_split Pm_T4G002q0N000_m003 1 1 1 2 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 1 (leaf_T4G002q0N000_m003 1 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch1))
    (PackW.allR_one Pm_T4G002q0N000_m003 2 (leaf_T4G002q0N000_m003 2 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch2))))
    (PackW.allR_split Pm_T4G002q0N000_m003 3 1 2 4 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 3 (leaf_T4G002q0N000_m003 3 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch3))
    (PackW.allR_split Pm_T4G002q0N000_m003 4 1 1 5 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 4 (leaf_T4G002q0N000_m003 4 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch4))
    (PackW.allR_one Pm_T4G002q0N000_m003 5 (leaf_T4G002q0N000_m003 5 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch5)))))
    (PackW.allR_split Pm_T4G002q0N000_m003 6 3 4 9 7 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 6 1 2 7 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 6 (leaf_T4G002q0N000_m003 6 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch6))
    (PackW.allR_split Pm_T4G002q0N000_m003 7 1 1 8 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 7 (leaf_T4G002q0N000_m003 7 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch7))
    (PackW.allR_one Pm_T4G002q0N000_m003 8 (leaf_T4G002q0N000_m003 8 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch8))))
    (PackW.allR_split Pm_T4G002q0N000_m003 9 2 2 11 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 9 1 1 10 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 9 (leaf_T4G002q0N000_m003 9 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch9))
    (PackW.allR_one Pm_T4G002q0N000_m003 10 (leaf_T4G002q0N000_m003 10 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch10)))
    (PackW.allR_split Pm_T4G002q0N000_m003 11 1 1 12 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 11 (leaf_T4G002q0N000_m003 11 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch11))
    (PackW.allR_one Pm_T4G002q0N000_m003 12 (leaf_T4G002q0N000_m003 12 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch12))))))
    (PackW.allR_split Pm_T4G002q0N000_m003 13 7 7 20 14 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 13 3 4 16 7 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 13 1 2 14 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 13 (leaf_T4G002q0N000_m003 13 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch13))
    (PackW.allR_split Pm_T4G002q0N000_m003 14 1 1 15 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 14 (leaf_T4G002q0N000_m003 14 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch14))
    (PackW.allR_one Pm_T4G002q0N000_m003 15 (leaf_T4G002q0N000_m003 15 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch15))))
    (PackW.allR_split Pm_T4G002q0N000_m003 16 2 2 18 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 16 1 1 17 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 16 (leaf_T4G002q0N000_m003 16 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch16))
    (PackW.allR_one Pm_T4G002q0N000_m003 17 (leaf_T4G002q0N000_m003 17 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch17)))
    (PackW.allR_split Pm_T4G002q0N000_m003 18 1 1 19 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 18 (leaf_T4G002q0N000_m003 18 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch18))
    (PackW.allR_one Pm_T4G002q0N000_m003 19 (leaf_T4G002q0N000_m003 19 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch19)))))
    (PackW.allR_split Pm_T4G002q0N000_m003 20 3 4 23 7 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 20 1 2 21 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 20 (leaf_T4G002q0N000_m003 20 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch20))
    (PackW.allR_split Pm_T4G002q0N000_m003 21 1 1 22 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 21 (leaf_T4G002q0N000_m003 21 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch21))
    (PackW.allR_one Pm_T4G002q0N000_m003 22 (leaf_T4G002q0N000_m003 22 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch22))))
    (PackW.allR_split Pm_T4G002q0N000_m003 23 2 2 25 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 23 1 1 24 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 23 (leaf_T4G002q0N000_m003 23 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch23))
    (PackW.allR_one Pm_T4G002q0N000_m003 24 (leaf_T4G002q0N000_m003 24 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch24)))
    (PackW.allR_split Pm_T4G002q0N000_m003 25 1 1 26 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 25 (leaf_T4G002q0N000_m003 25 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch25))
    (PackW.allR_one Pm_T4G002q0N000_m003 26 (leaf_T4G002q0N000_m003 26 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch26)))))))
    (PackW.allR_split Pm_T4G002q0N000_m003 27 13 14 40 27 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 27 6 7 33 13 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 27 3 3 30 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 27 1 2 28 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 27 (leaf_T4G002q0N000_m003 27 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch27))
    (PackW.allR_split Pm_T4G002q0N000_m003 28 1 1 29 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 28 (leaf_T4G002q0N000_m003 28 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch28))
    (PackW.allR_one Pm_T4G002q0N000_m003 29 (leaf_T4G002q0N000_m003 29 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch29))))
    (PackW.allR_split Pm_T4G002q0N000_m003 30 1 2 31 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 30 (leaf_T4G002q0N000_m003 30 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch30))
    (PackW.allR_split Pm_T4G002q0N000_m003 31 1 1 32 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 31 (leaf_T4G002q0N000_m003 31 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch31))
    (PackW.allR_one Pm_T4G002q0N000_m003 32 (leaf_T4G002q0N000_m003 32 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch32)))))
    (PackW.allR_split Pm_T4G002q0N000_m003 33 3 4 36 7 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 33 1 2 34 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 33 (leaf_T4G002q0N000_m003 33 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch33))
    (PackW.allR_split Pm_T4G002q0N000_m003 34 1 1 35 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 34 (leaf_T4G002q0N000_m003 34 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch34))
    (PackW.allR_one Pm_T4G002q0N000_m003 35 (leaf_T4G002q0N000_m003 35 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch35))))
    (PackW.allR_split Pm_T4G002q0N000_m003 36 2 2 38 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 36 1 1 37 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 36 (leaf_T4G002q0N000_m003 36 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch36))
    (PackW.allR_one Pm_T4G002q0N000_m003 37 (leaf_T4G002q0N000_m003 37 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch37)))
    (PackW.allR_split Pm_T4G002q0N000_m003 38 1 1 39 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 38 (leaf_T4G002q0N000_m003 38 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch38))
    (PackW.allR_one Pm_T4G002q0N000_m003 39 (leaf_T4G002q0N000_m003 39 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch39))))))
    (PackW.allR_split Pm_T4G002q0N000_m003 40 7 7 47 14 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 40 3 4 43 7 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 40 1 2 41 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 40 (leaf_T4G002q0N000_m003 40 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch40))
    (PackW.allR_split Pm_T4G002q0N000_m003 41 1 1 42 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 41 (leaf_T4G002q0N000_m003 41 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch41))
    (PackW.allR_one Pm_T4G002q0N000_m003 42 (leaf_T4G002q0N000_m003 42 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch42))))
    (PackW.allR_split Pm_T4G002q0N000_m003 43 2 2 45 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 43 1 1 44 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 43 (leaf_T4G002q0N000_m003 43 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch43))
    (PackW.allR_one Pm_T4G002q0N000_m003 44 (leaf_T4G002q0N000_m003 44 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch44)))
    (PackW.allR_split Pm_T4G002q0N000_m003 45 1 1 46 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 45 (leaf_T4G002q0N000_m003 45 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch45))
    (PackW.allR_one Pm_T4G002q0N000_m003 46 (leaf_T4G002q0N000_m003 46 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch46)))))
    (PackW.allR_split Pm_T4G002q0N000_m003 47 3 4 50 7 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 47 1 2 48 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 47 (leaf_T4G002q0N000_m003 47 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch47))
    (PackW.allR_split Pm_T4G002q0N000_m003 48 1 1 49 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 48 (leaf_T4G002q0N000_m003 48 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch48))
    (PackW.allR_one Pm_T4G002q0N000_m003 49 (leaf_T4G002q0N000_m003 49 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch49))))
    (PackW.allR_split Pm_T4G002q0N000_m003 50 2 2 52 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m003 50 1 1 51 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 50 (leaf_T4G002q0N000_m003 50 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch50))
    (PackW.allR_one Pm_T4G002q0N000_m003 51 (leaf_T4G002q0N000_m003 51 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch51)))
    (PackW.allR_split Pm_T4G002q0N000_m003 52 1 1 53 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m003 52 (leaf_T4G002q0N000_m003 52 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch52))
    (PackW.allR_one Pm_T4G002q0N000_m003 53 (leaf_T4G002q0N000_m003 53 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.ch53)))))))))

def Pm_T4G002q0N000_m004 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.R, 0)).1
theorem leaf_T4G002q0N000_m004 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.okAt j = true) : Pm_T4G002q0N000_m004 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.bx h).2))
theorem root_T4G002q0N000_m004 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 33 kdecide%
    (PackW.allR_split Pm_T4G002q0N000_m004 0 16 17 16 33 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 0 8 8 8 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 0 4 4 4 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 0 2 2 2 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 0 1 1 1 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 0 (leaf_T4G002q0N000_m004 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch0))
    (PackW.allR_one Pm_T4G002q0N000_m004 1 (leaf_T4G002q0N000_m004 1 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch1)))
    (PackW.allR_split Pm_T4G002q0N000_m004 2 1 1 3 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 2 (leaf_T4G002q0N000_m004 2 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch2))
    (PackW.allR_one Pm_T4G002q0N000_m004 3 (leaf_T4G002q0N000_m004 3 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch3))))
    (PackW.allR_split Pm_T4G002q0N000_m004 4 2 2 6 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 4 1 1 5 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 4 (leaf_T4G002q0N000_m004 4 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch4))
    (PackW.allR_one Pm_T4G002q0N000_m004 5 (leaf_T4G002q0N000_m004 5 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch5)))
    (PackW.allR_split Pm_T4G002q0N000_m004 6 1 1 7 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 6 (leaf_T4G002q0N000_m004 6 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch6))
    (PackW.allR_one Pm_T4G002q0N000_m004 7 (leaf_T4G002q0N000_m004 7 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch7)))))
    (PackW.allR_split Pm_T4G002q0N000_m004 8 4 4 12 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 8 2 2 10 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 8 1 1 9 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 8 (leaf_T4G002q0N000_m004 8 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch8))
    (PackW.allR_one Pm_T4G002q0N000_m004 9 (leaf_T4G002q0N000_m004 9 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch9)))
    (PackW.allR_split Pm_T4G002q0N000_m004 10 1 1 11 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 10 (leaf_T4G002q0N000_m004 10 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch10))
    (PackW.allR_one Pm_T4G002q0N000_m004 11 (leaf_T4G002q0N000_m004 11 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch11))))
    (PackW.allR_split Pm_T4G002q0N000_m004 12 2 2 14 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 12 1 1 13 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 12 (leaf_T4G002q0N000_m004 12 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch12))
    (PackW.allR_one Pm_T4G002q0N000_m004 13 (leaf_T4G002q0N000_m004 13 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch13)))
    (PackW.allR_split Pm_T4G002q0N000_m004 14 1 1 15 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 14 (leaf_T4G002q0N000_m004 14 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch14))
    (PackW.allR_one Pm_T4G002q0N000_m004 15 (leaf_T4G002q0N000_m004 15 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch15))))))
    (PackW.allR_split Pm_T4G002q0N000_m004 16 8 9 24 17 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 16 4 4 20 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 16 2 2 18 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 16 1 1 17 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 16 (leaf_T4G002q0N000_m004 16 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch16))
    (PackW.allR_one Pm_T4G002q0N000_m004 17 (leaf_T4G002q0N000_m004 17 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch17)))
    (PackW.allR_split Pm_T4G002q0N000_m004 18 1 1 19 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 18 (leaf_T4G002q0N000_m004 18 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch18))
    (PackW.allR_one Pm_T4G002q0N000_m004 19 (leaf_T4G002q0N000_m004 19 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch19))))
    (PackW.allR_split Pm_T4G002q0N000_m004 20 2 2 22 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 20 1 1 21 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 20 (leaf_T4G002q0N000_m004 20 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch20))
    (PackW.allR_one Pm_T4G002q0N000_m004 21 (leaf_T4G002q0N000_m004 21 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch21)))
    (PackW.allR_split Pm_T4G002q0N000_m004 22 1 1 23 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 22 (leaf_T4G002q0N000_m004 22 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch22))
    (PackW.allR_one Pm_T4G002q0N000_m004 23 (leaf_T4G002q0N000_m004 23 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch23)))))
    (PackW.allR_split Pm_T4G002q0N000_m004 24 4 5 28 9 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 24 2 2 26 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 24 1 1 25 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 24 (leaf_T4G002q0N000_m004 24 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch24))
    (PackW.allR_one Pm_T4G002q0N000_m004 25 (leaf_T4G002q0N000_m004 25 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch25)))
    (PackW.allR_split Pm_T4G002q0N000_m004 26 1 1 27 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 26 (leaf_T4G002q0N000_m004 26 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch26))
    (PackW.allR_one Pm_T4G002q0N000_m004 27 (leaf_T4G002q0N000_m004 27 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch27))))
    (PackW.allR_split Pm_T4G002q0N000_m004 28 2 3 30 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m004 28 1 1 29 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 28 (leaf_T4G002q0N000_m004 28 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch28))
    (PackW.allR_one Pm_T4G002q0N000_m004 29 (leaf_T4G002q0N000_m004 29 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch29)))
    (PackW.allR_split Pm_T4G002q0N000_m004 30 1 2 31 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 30 (leaf_T4G002q0N000_m004 30 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch30))
    (PackW.allR_split Pm_T4G002q0N000_m004 31 1 1 32 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m004 31 (leaf_T4G002q0N000_m004 31 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch31))
    (PackW.allR_one Pm_T4G002q0N000_m004 32 (leaf_T4G002q0N000_m004 32 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.ch32)))))))))

def Pm_T4G002q0N000_m005 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.R, 0)).1
theorem leaf_T4G002q0N000_m005 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.okAt j = true) : Pm_T4G002q0N000_m005 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.bx h).2))
theorem root_T4G002q0N000_m005 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 255 kdecide%
    (PackW.allR_split Pm_T4G002q0N000_m005 0 127 128 127 255 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 0 63 64 63 127 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 0 31 32 31 63 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 0 15 16 15 31 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 0 7 8 7 15 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 0 3 4 3 7 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 0 1 2 1 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 0 (leaf_T4G002q0N000_m005 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch0))
    (PackW.allR_split Pm_T4G002q0N000_m005 1 1 1 2 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 1 (leaf_T4G002q0N000_m005 1 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch1))
    (PackW.allR_one Pm_T4G002q0N000_m005 2 (leaf_T4G002q0N000_m005 2 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch2))))
    (PackW.allR_split Pm_T4G002q0N000_m005 3 2 2 5 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 3 1 1 4 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 3 (leaf_T4G002q0N000_m005 3 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch3))
    (PackW.allR_one Pm_T4G002q0N000_m005 4 (leaf_T4G002q0N000_m005 4 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch4)))
    (PackW.allR_split Pm_T4G002q0N000_m005 5 1 1 6 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 5 (leaf_T4G002q0N000_m005 5 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch5))
    (PackW.allR_one Pm_T4G002q0N000_m005 6 (leaf_T4G002q0N000_m005 6 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch6)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 7 4 4 11 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 7 2 2 9 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 7 1 1 8 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 7 (leaf_T4G002q0N000_m005 7 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch7))
    (PackW.allR_one Pm_T4G002q0N000_m005 8 (leaf_T4G002q0N000_m005 8 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch8)))
    (PackW.allR_split Pm_T4G002q0N000_m005 9 1 1 10 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 9 (leaf_T4G002q0N000_m005 9 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch9))
    (PackW.allR_one Pm_T4G002q0N000_m005 10 (leaf_T4G002q0N000_m005 10 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch10))))
    (PackW.allR_split Pm_T4G002q0N000_m005 11 2 2 13 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 11 1 1 12 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 11 (leaf_T4G002q0N000_m005 11 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch11))
    (PackW.allR_one Pm_T4G002q0N000_m005 12 (leaf_T4G002q0N000_m005 12 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch12)))
    (PackW.allR_split Pm_T4G002q0N000_m005 13 1 1 14 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 13 (leaf_T4G002q0N000_m005 13 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch13))
    (PackW.allR_one Pm_T4G002q0N000_m005 14 (leaf_T4G002q0N000_m005 14 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch14))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 15 8 8 23 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 15 4 4 19 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 15 2 2 17 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 15 1 1 16 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 15 (leaf_T4G002q0N000_m005 15 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch15))
    (PackW.allR_one Pm_T4G002q0N000_m005 16 (leaf_T4G002q0N000_m005 16 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch16)))
    (PackW.allR_split Pm_T4G002q0N000_m005 17 1 1 18 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 17 (leaf_T4G002q0N000_m005 17 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch17))
    (PackW.allR_one Pm_T4G002q0N000_m005 18 (leaf_T4G002q0N000_m005 18 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch18))))
    (PackW.allR_split Pm_T4G002q0N000_m005 19 2 2 21 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 19 1 1 20 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 19 (leaf_T4G002q0N000_m005 19 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch19))
    (PackW.allR_one Pm_T4G002q0N000_m005 20 (leaf_T4G002q0N000_m005 20 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch20)))
    (PackW.allR_split Pm_T4G002q0N000_m005 21 1 1 22 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 21 (leaf_T4G002q0N000_m005 21 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch21))
    (PackW.allR_one Pm_T4G002q0N000_m005 22 (leaf_T4G002q0N000_m005 22 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch22)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 23 4 4 27 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 23 2 2 25 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 23 1 1 24 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 23 (leaf_T4G002q0N000_m005 23 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch23))
    (PackW.allR_one Pm_T4G002q0N000_m005 24 (leaf_T4G002q0N000_m005 24 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch24)))
    (PackW.allR_split Pm_T4G002q0N000_m005 25 1 1 26 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 25 (leaf_T4G002q0N000_m005 25 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch25))
    (PackW.allR_one Pm_T4G002q0N000_m005 26 (leaf_T4G002q0N000_m005 26 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch26))))
    (PackW.allR_split Pm_T4G002q0N000_m005 27 2 2 29 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 27 1 1 28 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 27 (leaf_T4G002q0N000_m005 27 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch27))
    (PackW.allR_one Pm_T4G002q0N000_m005 28 (leaf_T4G002q0N000_m005 28 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch28)))
    (PackW.allR_split Pm_T4G002q0N000_m005 29 1 1 30 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 29 (leaf_T4G002q0N000_m005 29 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch29))
    (PackW.allR_one Pm_T4G002q0N000_m005 30 (leaf_T4G002q0N000_m005 30 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch30)))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 31 16 16 47 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 31 8 8 39 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 31 4 4 35 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 31 2 2 33 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 31 1 1 32 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 31 (leaf_T4G002q0N000_m005 31 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch31))
    (PackW.allR_one Pm_T4G002q0N000_m005 32 (leaf_T4G002q0N000_m005 32 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch32)))
    (PackW.allR_split Pm_T4G002q0N000_m005 33 1 1 34 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 33 (leaf_T4G002q0N000_m005 33 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch33))
    (PackW.allR_one Pm_T4G002q0N000_m005 34 (leaf_T4G002q0N000_m005 34 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch34))))
    (PackW.allR_split Pm_T4G002q0N000_m005 35 2 2 37 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 35 1 1 36 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 35 (leaf_T4G002q0N000_m005 35 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch35))
    (PackW.allR_one Pm_T4G002q0N000_m005 36 (leaf_T4G002q0N000_m005 36 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch36)))
    (PackW.allR_split Pm_T4G002q0N000_m005 37 1 1 38 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 37 (leaf_T4G002q0N000_m005 37 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch37))
    (PackW.allR_one Pm_T4G002q0N000_m005 38 (leaf_T4G002q0N000_m005 38 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch38)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 39 4 4 43 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 39 2 2 41 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 39 1 1 40 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 39 (leaf_T4G002q0N000_m005 39 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch39))
    (PackW.allR_one Pm_T4G002q0N000_m005 40 (leaf_T4G002q0N000_m005 40 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch40)))
    (PackW.allR_split Pm_T4G002q0N000_m005 41 1 1 42 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 41 (leaf_T4G002q0N000_m005 41 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch41))
    (PackW.allR_one Pm_T4G002q0N000_m005 42 (leaf_T4G002q0N000_m005 42 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch42))))
    (PackW.allR_split Pm_T4G002q0N000_m005 43 2 2 45 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 43 1 1 44 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 43 (leaf_T4G002q0N000_m005 43 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch43))
    (PackW.allR_one Pm_T4G002q0N000_m005 44 (leaf_T4G002q0N000_m005 44 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch44)))
    (PackW.allR_split Pm_T4G002q0N000_m005 45 1 1 46 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 45 (leaf_T4G002q0N000_m005 45 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch45))
    (PackW.allR_one Pm_T4G002q0N000_m005 46 (leaf_T4G002q0N000_m005 46 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch46))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 47 8 8 55 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 47 4 4 51 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 47 2 2 49 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 47 1 1 48 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 47 (leaf_T4G002q0N000_m005 47 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch47))
    (PackW.allR_one Pm_T4G002q0N000_m005 48 (leaf_T4G002q0N000_m005 48 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch48)))
    (PackW.allR_split Pm_T4G002q0N000_m005 49 1 1 50 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 49 (leaf_T4G002q0N000_m005 49 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch49))
    (PackW.allR_one Pm_T4G002q0N000_m005 50 (leaf_T4G002q0N000_m005 50 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch50))))
    (PackW.allR_split Pm_T4G002q0N000_m005 51 2 2 53 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 51 1 1 52 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 51 (leaf_T4G002q0N000_m005 51 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch51))
    (PackW.allR_one Pm_T4G002q0N000_m005 52 (leaf_T4G002q0N000_m005 52 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch52)))
    (PackW.allR_split Pm_T4G002q0N000_m005 53 1 1 54 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 53 (leaf_T4G002q0N000_m005 53 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch53))
    (PackW.allR_one Pm_T4G002q0N000_m005 54 (leaf_T4G002q0N000_m005 54 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch54)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 55 4 4 59 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 55 2 2 57 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 55 1 1 56 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 55 (leaf_T4G002q0N000_m005 55 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch55))
    (PackW.allR_one Pm_T4G002q0N000_m005 56 (leaf_T4G002q0N000_m005 56 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch56)))
    (PackW.allR_split Pm_T4G002q0N000_m005 57 1 1 58 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 57 (leaf_T4G002q0N000_m005 57 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch57))
    (PackW.allR_one Pm_T4G002q0N000_m005 58 (leaf_T4G002q0N000_m005 58 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch58))))
    (PackW.allR_split Pm_T4G002q0N000_m005 59 2 2 61 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 59 1 1 60 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 59 (leaf_T4G002q0N000_m005 59 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch59))
    (PackW.allR_one Pm_T4G002q0N000_m005 60 (leaf_T4G002q0N000_m005 60 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch60)))
    (PackW.allR_split Pm_T4G002q0N000_m005 61 1 1 62 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 61 (leaf_T4G002q0N000_m005 61 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch61))
    (PackW.allR_one Pm_T4G002q0N000_m005 62 (leaf_T4G002q0N000_m005 62 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch62))))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 63 32 32 95 64 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 63 16 16 79 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 63 8 8 71 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 63 4 4 67 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 63 2 2 65 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 63 1 1 64 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 63 (leaf_T4G002q0N000_m005 63 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch63))
    (PackW.allR_one Pm_T4G002q0N000_m005 64 (leaf_T4G002q0N000_m005 64 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch64)))
    (PackW.allR_split Pm_T4G002q0N000_m005 65 1 1 66 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 65 (leaf_T4G002q0N000_m005 65 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch65))
    (PackW.allR_one Pm_T4G002q0N000_m005 66 (leaf_T4G002q0N000_m005 66 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch66))))
    (PackW.allR_split Pm_T4G002q0N000_m005 67 2 2 69 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 67 1 1 68 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 67 (leaf_T4G002q0N000_m005 67 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch67))
    (PackW.allR_one Pm_T4G002q0N000_m005 68 (leaf_T4G002q0N000_m005 68 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch68)))
    (PackW.allR_split Pm_T4G002q0N000_m005 69 1 1 70 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 69 (leaf_T4G002q0N000_m005 69 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch69))
    (PackW.allR_one Pm_T4G002q0N000_m005 70 (leaf_T4G002q0N000_m005 70 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch70)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 71 4 4 75 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 71 2 2 73 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 71 1 1 72 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 71 (leaf_T4G002q0N000_m005 71 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch71))
    (PackW.allR_one Pm_T4G002q0N000_m005 72 (leaf_T4G002q0N000_m005 72 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch72)))
    (PackW.allR_split Pm_T4G002q0N000_m005 73 1 1 74 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 73 (leaf_T4G002q0N000_m005 73 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch73))
    (PackW.allR_one Pm_T4G002q0N000_m005 74 (leaf_T4G002q0N000_m005 74 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch74))))
    (PackW.allR_split Pm_T4G002q0N000_m005 75 2 2 77 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 75 1 1 76 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 75 (leaf_T4G002q0N000_m005 75 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch75))
    (PackW.allR_one Pm_T4G002q0N000_m005 76 (leaf_T4G002q0N000_m005 76 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch76)))
    (PackW.allR_split Pm_T4G002q0N000_m005 77 1 1 78 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 77 (leaf_T4G002q0N000_m005 77 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch77))
    (PackW.allR_one Pm_T4G002q0N000_m005 78 (leaf_T4G002q0N000_m005 78 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch78))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 79 8 8 87 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 79 4 4 83 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 79 2 2 81 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 79 1 1 80 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 79 (leaf_T4G002q0N000_m005 79 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch79))
    (PackW.allR_one Pm_T4G002q0N000_m005 80 (leaf_T4G002q0N000_m005 80 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch80)))
    (PackW.allR_split Pm_T4G002q0N000_m005 81 1 1 82 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 81 (leaf_T4G002q0N000_m005 81 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch81))
    (PackW.allR_one Pm_T4G002q0N000_m005 82 (leaf_T4G002q0N000_m005 82 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch82))))
    (PackW.allR_split Pm_T4G002q0N000_m005 83 2 2 85 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 83 1 1 84 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 83 (leaf_T4G002q0N000_m005 83 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch83))
    (PackW.allR_one Pm_T4G002q0N000_m005 84 (leaf_T4G002q0N000_m005 84 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch84)))
    (PackW.allR_split Pm_T4G002q0N000_m005 85 1 1 86 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 85 (leaf_T4G002q0N000_m005 85 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch85))
    (PackW.allR_one Pm_T4G002q0N000_m005 86 (leaf_T4G002q0N000_m005 86 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch86)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 87 4 4 91 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 87 2 2 89 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 87 1 1 88 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 87 (leaf_T4G002q0N000_m005 87 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch87))
    (PackW.allR_one Pm_T4G002q0N000_m005 88 (leaf_T4G002q0N000_m005 88 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch88)))
    (PackW.allR_split Pm_T4G002q0N000_m005 89 1 1 90 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 89 (leaf_T4G002q0N000_m005 89 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch89))
    (PackW.allR_one Pm_T4G002q0N000_m005 90 (leaf_T4G002q0N000_m005 90 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch90))))
    (PackW.allR_split Pm_T4G002q0N000_m005 91 2 2 93 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 91 1 1 92 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 91 (leaf_T4G002q0N000_m005 91 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch91))
    (PackW.allR_one Pm_T4G002q0N000_m005 92 (leaf_T4G002q0N000_m005 92 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch92)))
    (PackW.allR_split Pm_T4G002q0N000_m005 93 1 1 94 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 93 (leaf_T4G002q0N000_m005 93 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch93))
    (PackW.allR_one Pm_T4G002q0N000_m005 94 (leaf_T4G002q0N000_m005 94 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch94)))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 95 16 16 111 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 95 8 8 103 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 95 4 4 99 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 95 2 2 97 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 95 1 1 96 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 95 (leaf_T4G002q0N000_m005 95 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch95))
    (PackW.allR_one Pm_T4G002q0N000_m005 96 (leaf_T4G002q0N000_m005 96 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch96)))
    (PackW.allR_split Pm_T4G002q0N000_m005 97 1 1 98 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 97 (leaf_T4G002q0N000_m005 97 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch97))
    (PackW.allR_one Pm_T4G002q0N000_m005 98 (leaf_T4G002q0N000_m005 98 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch98))))
    (PackW.allR_split Pm_T4G002q0N000_m005 99 2 2 101 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 99 1 1 100 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 99 (leaf_T4G002q0N000_m005 99 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch99))
    (PackW.allR_one Pm_T4G002q0N000_m005 100 (leaf_T4G002q0N000_m005 100 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch100)))
    (PackW.allR_split Pm_T4G002q0N000_m005 101 1 1 102 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 101 (leaf_T4G002q0N000_m005 101 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch101))
    (PackW.allR_one Pm_T4G002q0N000_m005 102 (leaf_T4G002q0N000_m005 102 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch102)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 103 4 4 107 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 103 2 2 105 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 103 1 1 104 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 103 (leaf_T4G002q0N000_m005 103 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch103))
    (PackW.allR_one Pm_T4G002q0N000_m005 104 (leaf_T4G002q0N000_m005 104 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch104)))
    (PackW.allR_split Pm_T4G002q0N000_m005 105 1 1 106 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 105 (leaf_T4G002q0N000_m005 105 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch105))
    (PackW.allR_one Pm_T4G002q0N000_m005 106 (leaf_T4G002q0N000_m005 106 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch106))))
    (PackW.allR_split Pm_T4G002q0N000_m005 107 2 2 109 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 107 1 1 108 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 107 (leaf_T4G002q0N000_m005 107 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch107))
    (PackW.allR_one Pm_T4G002q0N000_m005 108 (leaf_T4G002q0N000_m005 108 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch108)))
    (PackW.allR_split Pm_T4G002q0N000_m005 109 1 1 110 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 109 (leaf_T4G002q0N000_m005 109 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch109))
    (PackW.allR_one Pm_T4G002q0N000_m005 110 (leaf_T4G002q0N000_m005 110 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch110))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 111 8 8 119 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 111 4 4 115 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 111 2 2 113 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 111 1 1 112 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 111 (leaf_T4G002q0N000_m005 111 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch111))
    (PackW.allR_one Pm_T4G002q0N000_m005 112 (leaf_T4G002q0N000_m005 112 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch112)))
    (PackW.allR_split Pm_T4G002q0N000_m005 113 1 1 114 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 113 (leaf_T4G002q0N000_m005 113 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch113))
    (PackW.allR_one Pm_T4G002q0N000_m005 114 (leaf_T4G002q0N000_m005 114 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch114))))
    (PackW.allR_split Pm_T4G002q0N000_m005 115 2 2 117 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 115 1 1 116 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 115 (leaf_T4G002q0N000_m005 115 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch115))
    (PackW.allR_one Pm_T4G002q0N000_m005 116 (leaf_T4G002q0N000_m005 116 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch116)))
    (PackW.allR_split Pm_T4G002q0N000_m005 117 1 1 118 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 117 (leaf_T4G002q0N000_m005 117 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch117))
    (PackW.allR_one Pm_T4G002q0N000_m005 118 (leaf_T4G002q0N000_m005 118 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch118)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 119 4 4 123 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 119 2 2 121 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 119 1 1 120 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 119 (leaf_T4G002q0N000_m005 119 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch119))
    (PackW.allR_one Pm_T4G002q0N000_m005 120 (leaf_T4G002q0N000_m005 120 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch120)))
    (PackW.allR_split Pm_T4G002q0N000_m005 121 1 1 122 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 121 (leaf_T4G002q0N000_m005 121 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch121))
    (PackW.allR_one Pm_T4G002q0N000_m005 122 (leaf_T4G002q0N000_m005 122 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch122))))
    (PackW.allR_split Pm_T4G002q0N000_m005 123 2 2 125 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 123 1 1 124 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 123 (leaf_T4G002q0N000_m005 123 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch123))
    (PackW.allR_one Pm_T4G002q0N000_m005 124 (leaf_T4G002q0N000_m005 124 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch124)))
    (PackW.allR_split Pm_T4G002q0N000_m005 125 1 1 126 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 125 (leaf_T4G002q0N000_m005 125 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch125))
    (PackW.allR_one Pm_T4G002q0N000_m005 126 (leaf_T4G002q0N000_m005 126 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch126)))))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 127 64 64 191 128 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 127 32 32 159 64 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 127 16 16 143 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 127 8 8 135 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 127 4 4 131 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 127 2 2 129 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 127 1 1 128 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 127 (leaf_T4G002q0N000_m005 127 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch127))
    (PackW.allR_one Pm_T4G002q0N000_m005 128 (leaf_T4G002q0N000_m005 128 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch128)))
    (PackW.allR_split Pm_T4G002q0N000_m005 129 1 1 130 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 129 (leaf_T4G002q0N000_m005 129 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch129))
    (PackW.allR_one Pm_T4G002q0N000_m005 130 (leaf_T4G002q0N000_m005 130 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch130))))
    (PackW.allR_split Pm_T4G002q0N000_m005 131 2 2 133 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 131 1 1 132 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 131 (leaf_T4G002q0N000_m005 131 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch131))
    (PackW.allR_one Pm_T4G002q0N000_m005 132 (leaf_T4G002q0N000_m005 132 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch132)))
    (PackW.allR_split Pm_T4G002q0N000_m005 133 1 1 134 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 133 (leaf_T4G002q0N000_m005 133 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch133))
    (PackW.allR_one Pm_T4G002q0N000_m005 134 (leaf_T4G002q0N000_m005 134 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch134)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 135 4 4 139 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 135 2 2 137 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 135 1 1 136 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 135 (leaf_T4G002q0N000_m005 135 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch135))
    (PackW.allR_one Pm_T4G002q0N000_m005 136 (leaf_T4G002q0N000_m005 136 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch136)))
    (PackW.allR_split Pm_T4G002q0N000_m005 137 1 1 138 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 137 (leaf_T4G002q0N000_m005 137 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch137))
    (PackW.allR_one Pm_T4G002q0N000_m005 138 (leaf_T4G002q0N000_m005 138 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch138))))
    (PackW.allR_split Pm_T4G002q0N000_m005 139 2 2 141 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 139 1 1 140 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 139 (leaf_T4G002q0N000_m005 139 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch139))
    (PackW.allR_one Pm_T4G002q0N000_m005 140 (leaf_T4G002q0N000_m005 140 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch140)))
    (PackW.allR_split Pm_T4G002q0N000_m005 141 1 1 142 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 141 (leaf_T4G002q0N000_m005 141 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch141))
    (PackW.allR_one Pm_T4G002q0N000_m005 142 (leaf_T4G002q0N000_m005 142 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch142))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 143 8 8 151 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 143 4 4 147 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 143 2 2 145 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 143 1 1 144 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 143 (leaf_T4G002q0N000_m005 143 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch143))
    (PackW.allR_one Pm_T4G002q0N000_m005 144 (leaf_T4G002q0N000_m005 144 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch144)))
    (PackW.allR_split Pm_T4G002q0N000_m005 145 1 1 146 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 145 (leaf_T4G002q0N000_m005 145 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch145))
    (PackW.allR_one Pm_T4G002q0N000_m005 146 (leaf_T4G002q0N000_m005 146 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch146))))
    (PackW.allR_split Pm_T4G002q0N000_m005 147 2 2 149 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 147 1 1 148 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 147 (leaf_T4G002q0N000_m005 147 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch147))
    (PackW.allR_one Pm_T4G002q0N000_m005 148 (leaf_T4G002q0N000_m005 148 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch148)))
    (PackW.allR_split Pm_T4G002q0N000_m005 149 1 1 150 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 149 (leaf_T4G002q0N000_m005 149 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch149))
    (PackW.allR_one Pm_T4G002q0N000_m005 150 (leaf_T4G002q0N000_m005 150 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch150)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 151 4 4 155 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 151 2 2 153 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 151 1 1 152 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 151 (leaf_T4G002q0N000_m005 151 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch151))
    (PackW.allR_one Pm_T4G002q0N000_m005 152 (leaf_T4G002q0N000_m005 152 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch152)))
    (PackW.allR_split Pm_T4G002q0N000_m005 153 1 1 154 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 153 (leaf_T4G002q0N000_m005 153 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch153))
    (PackW.allR_one Pm_T4G002q0N000_m005 154 (leaf_T4G002q0N000_m005 154 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch154))))
    (PackW.allR_split Pm_T4G002q0N000_m005 155 2 2 157 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 155 1 1 156 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 155 (leaf_T4G002q0N000_m005 155 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch155))
    (PackW.allR_one Pm_T4G002q0N000_m005 156 (leaf_T4G002q0N000_m005 156 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch156)))
    (PackW.allR_split Pm_T4G002q0N000_m005 157 1 1 158 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 157 (leaf_T4G002q0N000_m005 157 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch157))
    (PackW.allR_one Pm_T4G002q0N000_m005 158 (leaf_T4G002q0N000_m005 158 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch158)))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 159 16 16 175 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 159 8 8 167 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 159 4 4 163 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 159 2 2 161 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 159 1 1 160 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 159 (leaf_T4G002q0N000_m005 159 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch159))
    (PackW.allR_one Pm_T4G002q0N000_m005 160 (leaf_T4G002q0N000_m005 160 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch160)))
    (PackW.allR_split Pm_T4G002q0N000_m005 161 1 1 162 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 161 (leaf_T4G002q0N000_m005 161 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch161))
    (PackW.allR_one Pm_T4G002q0N000_m005 162 (leaf_T4G002q0N000_m005 162 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch162))))
    (PackW.allR_split Pm_T4G002q0N000_m005 163 2 2 165 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 163 1 1 164 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 163 (leaf_T4G002q0N000_m005 163 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch163))
    (PackW.allR_one Pm_T4G002q0N000_m005 164 (leaf_T4G002q0N000_m005 164 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch164)))
    (PackW.allR_split Pm_T4G002q0N000_m005 165 1 1 166 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 165 (leaf_T4G002q0N000_m005 165 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch165))
    (PackW.allR_one Pm_T4G002q0N000_m005 166 (leaf_T4G002q0N000_m005 166 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch166)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 167 4 4 171 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 167 2 2 169 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 167 1 1 168 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 167 (leaf_T4G002q0N000_m005 167 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch167))
    (PackW.allR_one Pm_T4G002q0N000_m005 168 (leaf_T4G002q0N000_m005 168 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch168)))
    (PackW.allR_split Pm_T4G002q0N000_m005 169 1 1 170 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 169 (leaf_T4G002q0N000_m005 169 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch169))
    (PackW.allR_one Pm_T4G002q0N000_m005 170 (leaf_T4G002q0N000_m005 170 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch170))))
    (PackW.allR_split Pm_T4G002q0N000_m005 171 2 2 173 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 171 1 1 172 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 171 (leaf_T4G002q0N000_m005 171 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch171))
    (PackW.allR_one Pm_T4G002q0N000_m005 172 (leaf_T4G002q0N000_m005 172 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch172)))
    (PackW.allR_split Pm_T4G002q0N000_m005 173 1 1 174 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 173 (leaf_T4G002q0N000_m005 173 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch173))
    (PackW.allR_one Pm_T4G002q0N000_m005 174 (leaf_T4G002q0N000_m005 174 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch174))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 175 8 8 183 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 175 4 4 179 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 175 2 2 177 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 175 1 1 176 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 175 (leaf_T4G002q0N000_m005 175 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch175))
    (PackW.allR_one Pm_T4G002q0N000_m005 176 (leaf_T4G002q0N000_m005 176 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch176)))
    (PackW.allR_split Pm_T4G002q0N000_m005 177 1 1 178 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 177 (leaf_T4G002q0N000_m005 177 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch177))
    (PackW.allR_one Pm_T4G002q0N000_m005 178 (leaf_T4G002q0N000_m005 178 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch178))))
    (PackW.allR_split Pm_T4G002q0N000_m005 179 2 2 181 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 179 1 1 180 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 179 (leaf_T4G002q0N000_m005 179 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch179))
    (PackW.allR_one Pm_T4G002q0N000_m005 180 (leaf_T4G002q0N000_m005 180 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch180)))
    (PackW.allR_split Pm_T4G002q0N000_m005 181 1 1 182 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 181 (leaf_T4G002q0N000_m005 181 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch181))
    (PackW.allR_one Pm_T4G002q0N000_m005 182 (leaf_T4G002q0N000_m005 182 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch182)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 183 4 4 187 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 183 2 2 185 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 183 1 1 184 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 183 (leaf_T4G002q0N000_m005 183 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch183))
    (PackW.allR_one Pm_T4G002q0N000_m005 184 (leaf_T4G002q0N000_m005 184 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch184)))
    (PackW.allR_split Pm_T4G002q0N000_m005 185 1 1 186 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 185 (leaf_T4G002q0N000_m005 185 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch185))
    (PackW.allR_one Pm_T4G002q0N000_m005 186 (leaf_T4G002q0N000_m005 186 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch186))))
    (PackW.allR_split Pm_T4G002q0N000_m005 187 2 2 189 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 187 1 1 188 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 187 (leaf_T4G002q0N000_m005 187 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch187))
    (PackW.allR_one Pm_T4G002q0N000_m005 188 (leaf_T4G002q0N000_m005 188 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch188)))
    (PackW.allR_split Pm_T4G002q0N000_m005 189 1 1 190 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 189 (leaf_T4G002q0N000_m005 189 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch189))
    (PackW.allR_one Pm_T4G002q0N000_m005 190 (leaf_T4G002q0N000_m005 190 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch190))))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 191 32 32 223 64 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 191 16 16 207 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 191 8 8 199 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 191 4 4 195 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 191 2 2 193 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 191 1 1 192 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 191 (leaf_T4G002q0N000_m005 191 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch191))
    (PackW.allR_one Pm_T4G002q0N000_m005 192 (leaf_T4G002q0N000_m005 192 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch192)))
    (PackW.allR_split Pm_T4G002q0N000_m005 193 1 1 194 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 193 (leaf_T4G002q0N000_m005 193 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch193))
    (PackW.allR_one Pm_T4G002q0N000_m005 194 (leaf_T4G002q0N000_m005 194 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch194))))
    (PackW.allR_split Pm_T4G002q0N000_m005 195 2 2 197 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 195 1 1 196 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 195 (leaf_T4G002q0N000_m005 195 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch195))
    (PackW.allR_one Pm_T4G002q0N000_m005 196 (leaf_T4G002q0N000_m005 196 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch196)))
    (PackW.allR_split Pm_T4G002q0N000_m005 197 1 1 198 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 197 (leaf_T4G002q0N000_m005 197 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch197))
    (PackW.allR_one Pm_T4G002q0N000_m005 198 (leaf_T4G002q0N000_m005 198 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch198)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 199 4 4 203 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 199 2 2 201 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 199 1 1 200 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 199 (leaf_T4G002q0N000_m005 199 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch199))
    (PackW.allR_one Pm_T4G002q0N000_m005 200 (leaf_T4G002q0N000_m005 200 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch200)))
    (PackW.allR_split Pm_T4G002q0N000_m005 201 1 1 202 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 201 (leaf_T4G002q0N000_m005 201 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch201))
    (PackW.allR_one Pm_T4G002q0N000_m005 202 (leaf_T4G002q0N000_m005 202 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch202))))
    (PackW.allR_split Pm_T4G002q0N000_m005 203 2 2 205 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 203 1 1 204 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 203 (leaf_T4G002q0N000_m005 203 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch203))
    (PackW.allR_one Pm_T4G002q0N000_m005 204 (leaf_T4G002q0N000_m005 204 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch204)))
    (PackW.allR_split Pm_T4G002q0N000_m005 205 1 1 206 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 205 (leaf_T4G002q0N000_m005 205 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch205))
    (PackW.allR_one Pm_T4G002q0N000_m005 206 (leaf_T4G002q0N000_m005 206 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch206))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 207 8 8 215 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 207 4 4 211 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 207 2 2 209 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 207 1 1 208 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 207 (leaf_T4G002q0N000_m005 207 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch207))
    (PackW.allR_one Pm_T4G002q0N000_m005 208 (leaf_T4G002q0N000_m005 208 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch208)))
    (PackW.allR_split Pm_T4G002q0N000_m005 209 1 1 210 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 209 (leaf_T4G002q0N000_m005 209 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch209))
    (PackW.allR_one Pm_T4G002q0N000_m005 210 (leaf_T4G002q0N000_m005 210 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch210))))
    (PackW.allR_split Pm_T4G002q0N000_m005 211 2 2 213 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 211 1 1 212 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 211 (leaf_T4G002q0N000_m005 211 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch211))
    (PackW.allR_one Pm_T4G002q0N000_m005 212 (leaf_T4G002q0N000_m005 212 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch212)))
    (PackW.allR_split Pm_T4G002q0N000_m005 213 1 1 214 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 213 (leaf_T4G002q0N000_m005 213 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch213))
    (PackW.allR_one Pm_T4G002q0N000_m005 214 (leaf_T4G002q0N000_m005 214 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch214)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 215 4 4 219 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 215 2 2 217 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 215 1 1 216 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 215 (leaf_T4G002q0N000_m005 215 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch215))
    (PackW.allR_one Pm_T4G002q0N000_m005 216 (leaf_T4G002q0N000_m005 216 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch216)))
    (PackW.allR_split Pm_T4G002q0N000_m005 217 1 1 218 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 217 (leaf_T4G002q0N000_m005 217 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch217))
    (PackW.allR_one Pm_T4G002q0N000_m005 218 (leaf_T4G002q0N000_m005 218 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch218))))
    (PackW.allR_split Pm_T4G002q0N000_m005 219 2 2 221 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 219 1 1 220 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 219 (leaf_T4G002q0N000_m005 219 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch219))
    (PackW.allR_one Pm_T4G002q0N000_m005 220 (leaf_T4G002q0N000_m005 220 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch220)))
    (PackW.allR_split Pm_T4G002q0N000_m005 221 1 1 222 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 221 (leaf_T4G002q0N000_m005 221 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch221))
    (PackW.allR_one Pm_T4G002q0N000_m005 222 (leaf_T4G002q0N000_m005 222 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch222)))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 223 16 16 239 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 223 8 8 231 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 223 4 4 227 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 223 2 2 225 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 223 1 1 224 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 223 (leaf_T4G002q0N000_m005 223 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch223))
    (PackW.allR_one Pm_T4G002q0N000_m005 224 (leaf_T4G002q0N000_m005 224 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch224)))
    (PackW.allR_split Pm_T4G002q0N000_m005 225 1 1 226 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 225 (leaf_T4G002q0N000_m005 225 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch225))
    (PackW.allR_one Pm_T4G002q0N000_m005 226 (leaf_T4G002q0N000_m005 226 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch226))))
    (PackW.allR_split Pm_T4G002q0N000_m005 227 2 2 229 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 227 1 1 228 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 227 (leaf_T4G002q0N000_m005 227 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch227))
    (PackW.allR_one Pm_T4G002q0N000_m005 228 (leaf_T4G002q0N000_m005 228 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch228)))
    (PackW.allR_split Pm_T4G002q0N000_m005 229 1 1 230 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 229 (leaf_T4G002q0N000_m005 229 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch229))
    (PackW.allR_one Pm_T4G002q0N000_m005 230 (leaf_T4G002q0N000_m005 230 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch230)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 231 4 4 235 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 231 2 2 233 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 231 1 1 232 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 231 (leaf_T4G002q0N000_m005 231 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch231))
    (PackW.allR_one Pm_T4G002q0N000_m005 232 (leaf_T4G002q0N000_m005 232 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch232)))
    (PackW.allR_split Pm_T4G002q0N000_m005 233 1 1 234 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 233 (leaf_T4G002q0N000_m005 233 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch233))
    (PackW.allR_one Pm_T4G002q0N000_m005 234 (leaf_T4G002q0N000_m005 234 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch234))))
    (PackW.allR_split Pm_T4G002q0N000_m005 235 2 2 237 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 235 1 1 236 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 235 (leaf_T4G002q0N000_m005 235 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch235))
    (PackW.allR_one Pm_T4G002q0N000_m005 236 (leaf_T4G002q0N000_m005 236 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch236)))
    (PackW.allR_split Pm_T4G002q0N000_m005 237 1 1 238 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 237 (leaf_T4G002q0N000_m005 237 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch237))
    (PackW.allR_one Pm_T4G002q0N000_m005 238 (leaf_T4G002q0N000_m005 238 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch238))))))
    (PackW.allR_split Pm_T4G002q0N000_m005 239 8 8 247 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 239 4 4 243 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 239 2 2 241 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 239 1 1 240 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 239 (leaf_T4G002q0N000_m005 239 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch239))
    (PackW.allR_one Pm_T4G002q0N000_m005 240 (leaf_T4G002q0N000_m005 240 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch240)))
    (PackW.allR_split Pm_T4G002q0N000_m005 241 1 1 242 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 241 (leaf_T4G002q0N000_m005 241 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch241))
    (PackW.allR_one Pm_T4G002q0N000_m005 242 (leaf_T4G002q0N000_m005 242 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch242))))
    (PackW.allR_split Pm_T4G002q0N000_m005 243 2 2 245 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 243 1 1 244 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 243 (leaf_T4G002q0N000_m005 243 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch243))
    (PackW.allR_one Pm_T4G002q0N000_m005 244 (leaf_T4G002q0N000_m005 244 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch244)))
    (PackW.allR_split Pm_T4G002q0N000_m005 245 1 1 246 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 245 (leaf_T4G002q0N000_m005 245 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch245))
    (PackW.allR_one Pm_T4G002q0N000_m005 246 (leaf_T4G002q0N000_m005 246 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch246)))))
    (PackW.allR_split Pm_T4G002q0N000_m005 247 4 4 251 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 247 2 2 249 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 247 1 1 248 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 247 (leaf_T4G002q0N000_m005 247 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch247))
    (PackW.allR_one Pm_T4G002q0N000_m005 248 (leaf_T4G002q0N000_m005 248 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch248)))
    (PackW.allR_split Pm_T4G002q0N000_m005 249 1 1 250 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 249 (leaf_T4G002q0N000_m005 249 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch249))
    (PackW.allR_one Pm_T4G002q0N000_m005 250 (leaf_T4G002q0N000_m005 250 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch250))))
    (PackW.allR_split Pm_T4G002q0N000_m005 251 2 2 253 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m005 251 1 1 252 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 251 (leaf_T4G002q0N000_m005 251 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch251))
    (PackW.allR_one Pm_T4G002q0N000_m005 252 (leaf_T4G002q0N000_m005 252 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch252)))
    (PackW.allR_split Pm_T4G002q0N000_m005 253 1 1 254 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m005 253 (leaf_T4G002q0N000_m005 253 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch253))
    (PackW.allR_one Pm_T4G002q0N000_m005 254 (leaf_T4G002q0N000_m005 254 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.ch254)))))))))))

def Pm_T4G002q0N000_m006 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.R, 0)).1
theorem leaf_T4G002q0N000_m006 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.okAt j = true) : Pm_T4G002q0N000_m006 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.bx h).2))
theorem root_T4G002q0N000_m006 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 88 kdecide%
    (PackW.allR_split Pm_T4G002q0N000_m006 0 44 44 44 88 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 0 22 22 22 44 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 0 11 11 11 22 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 0 5 6 5 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 0 2 3 2 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 0 1 1 1 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 0 (leaf_T4G002q0N000_m006 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch0))
    (PackW.allR_one Pm_T4G002q0N000_m006 1 (leaf_T4G002q0N000_m006 1 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch1)))
    (PackW.allR_split Pm_T4G002q0N000_m006 2 1 2 3 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 2 (leaf_T4G002q0N000_m006 2 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch2))
    (PackW.allR_split Pm_T4G002q0N000_m006 3 1 1 4 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 3 (leaf_T4G002q0N000_m006 3 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch3))
    (PackW.allR_one Pm_T4G002q0N000_m006 4 (leaf_T4G002q0N000_m006 4 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch4)))))
    (PackW.allR_split Pm_T4G002q0N000_m006 5 3 3 8 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 5 1 2 6 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 5 (leaf_T4G002q0N000_m006 5 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch5))
    (PackW.allR_split Pm_T4G002q0N000_m006 6 1 1 7 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 6 (leaf_T4G002q0N000_m006 6 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch6))
    (PackW.allR_one Pm_T4G002q0N000_m006 7 (leaf_T4G002q0N000_m006 7 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch7))))
    (PackW.allR_split Pm_T4G002q0N000_m006 8 1 2 9 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 8 (leaf_T4G002q0N000_m006 8 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch8))
    (PackW.allR_split Pm_T4G002q0N000_m006 9 1 1 10 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 9 (leaf_T4G002q0N000_m006 9 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch9))
    (PackW.allR_one Pm_T4G002q0N000_m006 10 (leaf_T4G002q0N000_m006 10 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch10))))))
    (PackW.allR_split Pm_T4G002q0N000_m006 11 5 6 16 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 11 2 3 13 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 11 1 1 12 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 11 (leaf_T4G002q0N000_m006 11 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch11))
    (PackW.allR_one Pm_T4G002q0N000_m006 12 (leaf_T4G002q0N000_m006 12 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch12)))
    (PackW.allR_split Pm_T4G002q0N000_m006 13 1 2 14 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 13 (leaf_T4G002q0N000_m006 13 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch13))
    (PackW.allR_split Pm_T4G002q0N000_m006 14 1 1 15 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 14 (leaf_T4G002q0N000_m006 14 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch14))
    (PackW.allR_one Pm_T4G002q0N000_m006 15 (leaf_T4G002q0N000_m006 15 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch15)))))
    (PackW.allR_split Pm_T4G002q0N000_m006 16 3 3 19 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 16 1 2 17 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 16 (leaf_T4G002q0N000_m006 16 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch16))
    (PackW.allR_split Pm_T4G002q0N000_m006 17 1 1 18 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 17 (leaf_T4G002q0N000_m006 17 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch17))
    (PackW.allR_one Pm_T4G002q0N000_m006 18 (leaf_T4G002q0N000_m006 18 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch18))))
    (PackW.allR_split Pm_T4G002q0N000_m006 19 1 2 20 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 19 (leaf_T4G002q0N000_m006 19 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch19))
    (PackW.allR_split Pm_T4G002q0N000_m006 20 1 1 21 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 20 (leaf_T4G002q0N000_m006 20 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch20))
    (PackW.allR_one Pm_T4G002q0N000_m006 21 (leaf_T4G002q0N000_m006 21 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch21)))))))
    (PackW.allR_split Pm_T4G002q0N000_m006 22 11 11 33 22 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 22 5 6 27 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 22 2 3 24 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 22 1 1 23 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 22 (leaf_T4G002q0N000_m006 22 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch22))
    (PackW.allR_one Pm_T4G002q0N000_m006 23 (leaf_T4G002q0N000_m006 23 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch23)))
    (PackW.allR_split Pm_T4G002q0N000_m006 24 1 2 25 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 24 (leaf_T4G002q0N000_m006 24 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch24))
    (PackW.allR_split Pm_T4G002q0N000_m006 25 1 1 26 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 25 (leaf_T4G002q0N000_m006 25 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch25))
    (PackW.allR_one Pm_T4G002q0N000_m006 26 (leaf_T4G002q0N000_m006 26 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch26)))))
    (PackW.allR_split Pm_T4G002q0N000_m006 27 3 3 30 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 27 1 2 28 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 27 (leaf_T4G002q0N000_m006 27 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch27))
    (PackW.allR_split Pm_T4G002q0N000_m006 28 1 1 29 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 28 (leaf_T4G002q0N000_m006 28 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch28))
    (PackW.allR_one Pm_T4G002q0N000_m006 29 (leaf_T4G002q0N000_m006 29 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch29))))
    (PackW.allR_split Pm_T4G002q0N000_m006 30 1 2 31 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 30 (leaf_T4G002q0N000_m006 30 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch30))
    (PackW.allR_split Pm_T4G002q0N000_m006 31 1 1 32 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 31 (leaf_T4G002q0N000_m006 31 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch31))
    (PackW.allR_one Pm_T4G002q0N000_m006 32 (leaf_T4G002q0N000_m006 32 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch32))))))
    (PackW.allR_split Pm_T4G002q0N000_m006 33 5 6 38 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 33 2 3 35 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 33 1 1 34 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 33 (leaf_T4G002q0N000_m006 33 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch33))
    (PackW.allR_one Pm_T4G002q0N000_m006 34 (leaf_T4G002q0N000_m006 34 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch34)))
    (PackW.allR_split Pm_T4G002q0N000_m006 35 1 2 36 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 35 (leaf_T4G002q0N000_m006 35 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch35))
    (PackW.allR_split Pm_T4G002q0N000_m006 36 1 1 37 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 36 (leaf_T4G002q0N000_m006 36 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch36))
    (PackW.allR_one Pm_T4G002q0N000_m006 37 (leaf_T4G002q0N000_m006 37 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch37)))))
    (PackW.allR_split Pm_T4G002q0N000_m006 38 3 3 41 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 38 1 2 39 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 38 (leaf_T4G002q0N000_m006 38 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch38))
    (PackW.allR_split Pm_T4G002q0N000_m006 39 1 1 40 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 39 (leaf_T4G002q0N000_m006 39 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch39))
    (PackW.allR_one Pm_T4G002q0N000_m006 40 (leaf_T4G002q0N000_m006 40 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch40))))
    (PackW.allR_split Pm_T4G002q0N000_m006 41 1 2 42 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 41 (leaf_T4G002q0N000_m006 41 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch41))
    (PackW.allR_split Pm_T4G002q0N000_m006 42 1 1 43 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 42 (leaf_T4G002q0N000_m006 42 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch42))
    (PackW.allR_one Pm_T4G002q0N000_m006 43 (leaf_T4G002q0N000_m006 43 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch43))))))))
    (PackW.allR_split Pm_T4G002q0N000_m006 44 22 22 66 44 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 44 11 11 55 22 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 44 5 6 49 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 44 2 3 46 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 44 1 1 45 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 44 (leaf_T4G002q0N000_m006 44 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch44))
    (PackW.allR_one Pm_T4G002q0N000_m006 45 (leaf_T4G002q0N000_m006 45 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch45)))
    (PackW.allR_split Pm_T4G002q0N000_m006 46 1 2 47 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 46 (leaf_T4G002q0N000_m006 46 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch46))
    (PackW.allR_split Pm_T4G002q0N000_m006 47 1 1 48 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 47 (leaf_T4G002q0N000_m006 47 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch47))
    (PackW.allR_one Pm_T4G002q0N000_m006 48 (leaf_T4G002q0N000_m006 48 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch48)))))
    (PackW.allR_split Pm_T4G002q0N000_m006 49 3 3 52 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 49 1 2 50 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 49 (leaf_T4G002q0N000_m006 49 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch49))
    (PackW.allR_split Pm_T4G002q0N000_m006 50 1 1 51 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 50 (leaf_T4G002q0N000_m006 50 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch50))
    (PackW.allR_one Pm_T4G002q0N000_m006 51 (leaf_T4G002q0N000_m006 51 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch51))))
    (PackW.allR_split Pm_T4G002q0N000_m006 52 1 2 53 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 52 (leaf_T4G002q0N000_m006 52 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch52))
    (PackW.allR_split Pm_T4G002q0N000_m006 53 1 1 54 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 53 (leaf_T4G002q0N000_m006 53 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch53))
    (PackW.allR_one Pm_T4G002q0N000_m006 54 (leaf_T4G002q0N000_m006 54 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch54))))))
    (PackW.allR_split Pm_T4G002q0N000_m006 55 5 6 60 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 55 2 3 57 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 55 1 1 56 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 55 (leaf_T4G002q0N000_m006 55 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch55))
    (PackW.allR_one Pm_T4G002q0N000_m006 56 (leaf_T4G002q0N000_m006 56 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch56)))
    (PackW.allR_split Pm_T4G002q0N000_m006 57 1 2 58 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 57 (leaf_T4G002q0N000_m006 57 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch57))
    (PackW.allR_split Pm_T4G002q0N000_m006 58 1 1 59 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 58 (leaf_T4G002q0N000_m006 58 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch58))
    (PackW.allR_one Pm_T4G002q0N000_m006 59 (leaf_T4G002q0N000_m006 59 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch59)))))
    (PackW.allR_split Pm_T4G002q0N000_m006 60 3 3 63 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 60 1 2 61 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 60 (leaf_T4G002q0N000_m006 60 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch60))
    (PackW.allR_split Pm_T4G002q0N000_m006 61 1 1 62 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 61 (leaf_T4G002q0N000_m006 61 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch61))
    (PackW.allR_one Pm_T4G002q0N000_m006 62 (leaf_T4G002q0N000_m006 62 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch62))))
    (PackW.allR_split Pm_T4G002q0N000_m006 63 1 2 64 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 63 (leaf_T4G002q0N000_m006 63 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch63))
    (PackW.allR_split Pm_T4G002q0N000_m006 64 1 1 65 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 64 (leaf_T4G002q0N000_m006 64 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch64))
    (PackW.allR_one Pm_T4G002q0N000_m006 65 (leaf_T4G002q0N000_m006 65 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch65)))))))
    (PackW.allR_split Pm_T4G002q0N000_m006 66 11 11 77 22 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 66 5 6 71 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 66 2 3 68 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 66 1 1 67 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 66 (leaf_T4G002q0N000_m006 66 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch66))
    (PackW.allR_one Pm_T4G002q0N000_m006 67 (leaf_T4G002q0N000_m006 67 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch67)))
    (PackW.allR_split Pm_T4G002q0N000_m006 68 1 2 69 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 68 (leaf_T4G002q0N000_m006 68 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch68))
    (PackW.allR_split Pm_T4G002q0N000_m006 69 1 1 70 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 69 (leaf_T4G002q0N000_m006 69 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch69))
    (PackW.allR_one Pm_T4G002q0N000_m006 70 (leaf_T4G002q0N000_m006 70 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch70)))))
    (PackW.allR_split Pm_T4G002q0N000_m006 71 3 3 74 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 71 1 2 72 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 71 (leaf_T4G002q0N000_m006 71 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch71))
    (PackW.allR_split Pm_T4G002q0N000_m006 72 1 1 73 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 72 (leaf_T4G002q0N000_m006 72 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch72))
    (PackW.allR_one Pm_T4G002q0N000_m006 73 (leaf_T4G002q0N000_m006 73 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch73))))
    (PackW.allR_split Pm_T4G002q0N000_m006 74 1 2 75 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 74 (leaf_T4G002q0N000_m006 74 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch74))
    (PackW.allR_split Pm_T4G002q0N000_m006 75 1 1 76 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 75 (leaf_T4G002q0N000_m006 75 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch75))
    (PackW.allR_one Pm_T4G002q0N000_m006 76 (leaf_T4G002q0N000_m006 76 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch76))))))
    (PackW.allR_split Pm_T4G002q0N000_m006 77 5 6 82 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 77 2 3 79 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 77 1 1 78 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 77 (leaf_T4G002q0N000_m006 77 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch77))
    (PackW.allR_one Pm_T4G002q0N000_m006 78 (leaf_T4G002q0N000_m006 78 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch78)))
    (PackW.allR_split Pm_T4G002q0N000_m006 79 1 2 80 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 79 (leaf_T4G002q0N000_m006 79 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch79))
    (PackW.allR_split Pm_T4G002q0N000_m006 80 1 1 81 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 80 (leaf_T4G002q0N000_m006 80 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch80))
    (PackW.allR_one Pm_T4G002q0N000_m006 81 (leaf_T4G002q0N000_m006 81 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch81)))))
    (PackW.allR_split Pm_T4G002q0N000_m006 82 3 3 85 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m006 82 1 2 83 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 82 (leaf_T4G002q0N000_m006 82 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch82))
    (PackW.allR_split Pm_T4G002q0N000_m006 83 1 1 84 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 83 (leaf_T4G002q0N000_m006 83 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch83))
    (PackW.allR_one Pm_T4G002q0N000_m006 84 (leaf_T4G002q0N000_m006 84 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch84))))
    (PackW.allR_split Pm_T4G002q0N000_m006 85 1 2 86 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 85 (leaf_T4G002q0N000_m006 85 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch85))
    (PackW.allR_split Pm_T4G002q0N000_m006 86 1 1 87 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m006 86 (leaf_T4G002q0N000_m006 86 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch86))
    (PackW.allR_one Pm_T4G002q0N000_m006 87 (leaf_T4G002q0N000_m006 87 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.ch87))))))))))

def Pm_T4G002q0N000_m007 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.R, 0)).1
theorem leaf_T4G002q0N000_m007 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.okAt j = true) : Pm_T4G002q0N000_m007 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.bx h).2))
theorem root_T4G002q0N000_m007 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 47 kdecide%
    (PackW.allR_split Pm_T4G002q0N000_m007 0 23 24 23 47 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 0 11 12 11 23 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 0 5 6 5 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 0 2 3 2 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 0 1 1 1 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 0 (leaf_T4G002q0N000_m007 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch0))
    (PackW.allR_one Pm_T4G002q0N000_m007 1 (leaf_T4G002q0N000_m007 1 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch1)))
    (PackW.allR_split Pm_T4G002q0N000_m007 2 1 2 3 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 2 (leaf_T4G002q0N000_m007 2 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch2))
    (PackW.allR_split Pm_T4G002q0N000_m007 3 1 1 4 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 3 (leaf_T4G002q0N000_m007 3 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch3))
    (PackW.allR_one Pm_T4G002q0N000_m007 4 (leaf_T4G002q0N000_m007 4 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch4)))))
    (PackW.allR_split Pm_T4G002q0N000_m007 5 3 3 8 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 5 1 2 6 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 5 (leaf_T4G002q0N000_m007 5 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch5))
    (PackW.allR_split Pm_T4G002q0N000_m007 6 1 1 7 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 6 (leaf_T4G002q0N000_m007 6 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch6))
    (PackW.allR_one Pm_T4G002q0N000_m007 7 (leaf_T4G002q0N000_m007 7 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch7))))
    (PackW.allR_split Pm_T4G002q0N000_m007 8 1 2 9 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 8 (leaf_T4G002q0N000_m007 8 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch8))
    (PackW.allR_split Pm_T4G002q0N000_m007 9 1 1 10 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 9 (leaf_T4G002q0N000_m007 9 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch9))
    (PackW.allR_one Pm_T4G002q0N000_m007 10 (leaf_T4G002q0N000_m007 10 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch10))))))
    (PackW.allR_split Pm_T4G002q0N000_m007 11 6 6 17 12 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 11 3 3 14 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 11 1 2 12 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 11 (leaf_T4G002q0N000_m007 11 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch11))
    (PackW.allR_split Pm_T4G002q0N000_m007 12 1 1 13 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 12 (leaf_T4G002q0N000_m007 12 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch12))
    (PackW.allR_one Pm_T4G002q0N000_m007 13 (leaf_T4G002q0N000_m007 13 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch13))))
    (PackW.allR_split Pm_T4G002q0N000_m007 14 1 2 15 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 14 (leaf_T4G002q0N000_m007 14 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch14))
    (PackW.allR_split Pm_T4G002q0N000_m007 15 1 1 16 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 15 (leaf_T4G002q0N000_m007 15 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch15))
    (PackW.allR_one Pm_T4G002q0N000_m007 16 (leaf_T4G002q0N000_m007 16 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch16)))))
    (PackW.allR_split Pm_T4G002q0N000_m007 17 3 3 20 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 17 1 2 18 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 17 (leaf_T4G002q0N000_m007 17 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch17))
    (PackW.allR_split Pm_T4G002q0N000_m007 18 1 1 19 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 18 (leaf_T4G002q0N000_m007 18 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch18))
    (PackW.allR_one Pm_T4G002q0N000_m007 19 (leaf_T4G002q0N000_m007 19 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch19))))
    (PackW.allR_split Pm_T4G002q0N000_m007 20 1 2 21 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 20 (leaf_T4G002q0N000_m007 20 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch20))
    (PackW.allR_split Pm_T4G002q0N000_m007 21 1 1 22 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 21 (leaf_T4G002q0N000_m007 21 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch21))
    (PackW.allR_one Pm_T4G002q0N000_m007 22 (leaf_T4G002q0N000_m007 22 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch22)))))))
    (PackW.allR_split Pm_T4G002q0N000_m007 23 12 12 35 24 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 23 6 6 29 12 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 23 3 3 26 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 23 1 2 24 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 23 (leaf_T4G002q0N000_m007 23 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch23))
    (PackW.allR_split Pm_T4G002q0N000_m007 24 1 1 25 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 24 (leaf_T4G002q0N000_m007 24 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch24))
    (PackW.allR_one Pm_T4G002q0N000_m007 25 (leaf_T4G002q0N000_m007 25 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch25))))
    (PackW.allR_split Pm_T4G002q0N000_m007 26 1 2 27 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 26 (leaf_T4G002q0N000_m007 26 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch26))
    (PackW.allR_split Pm_T4G002q0N000_m007 27 1 1 28 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 27 (leaf_T4G002q0N000_m007 27 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch27))
    (PackW.allR_one Pm_T4G002q0N000_m007 28 (leaf_T4G002q0N000_m007 28 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch28)))))
    (PackW.allR_split Pm_T4G002q0N000_m007 29 3 3 32 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 29 1 2 30 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 29 (leaf_T4G002q0N000_m007 29 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch29))
    (PackW.allR_split Pm_T4G002q0N000_m007 30 1 1 31 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 30 (leaf_T4G002q0N000_m007 30 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch30))
    (PackW.allR_one Pm_T4G002q0N000_m007 31 (leaf_T4G002q0N000_m007 31 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch31))))
    (PackW.allR_split Pm_T4G002q0N000_m007 32 1 2 33 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 32 (leaf_T4G002q0N000_m007 32 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch32))
    (PackW.allR_split Pm_T4G002q0N000_m007 33 1 1 34 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 33 (leaf_T4G002q0N000_m007 33 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch33))
    (PackW.allR_one Pm_T4G002q0N000_m007 34 (leaf_T4G002q0N000_m007 34 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch34))))))
    (PackW.allR_split Pm_T4G002q0N000_m007 35 6 6 41 12 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 35 3 3 38 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 35 1 2 36 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 35 (leaf_T4G002q0N000_m007 35 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch35))
    (PackW.allR_split Pm_T4G002q0N000_m007 36 1 1 37 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 36 (leaf_T4G002q0N000_m007 36 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch36))
    (PackW.allR_one Pm_T4G002q0N000_m007 37 (leaf_T4G002q0N000_m007 37 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch37))))
    (PackW.allR_split Pm_T4G002q0N000_m007 38 1 2 39 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 38 (leaf_T4G002q0N000_m007 38 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch38))
    (PackW.allR_split Pm_T4G002q0N000_m007 39 1 1 40 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 39 (leaf_T4G002q0N000_m007 39 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch39))
    (PackW.allR_one Pm_T4G002q0N000_m007 40 (leaf_T4G002q0N000_m007 40 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch40)))))
    (PackW.allR_split Pm_T4G002q0N000_m007 41 3 3 44 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m007 41 1 2 42 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 41 (leaf_T4G002q0N000_m007 41 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch41))
    (PackW.allR_split Pm_T4G002q0N000_m007 42 1 1 43 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 42 (leaf_T4G002q0N000_m007 42 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch42))
    (PackW.allR_one Pm_T4G002q0N000_m007 43 (leaf_T4G002q0N000_m007 43 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch43))))
    (PackW.allR_split Pm_T4G002q0N000_m007 44 1 2 45 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 44 (leaf_T4G002q0N000_m007 44 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch44))
    (PackW.allR_split Pm_T4G002q0N000_m007 45 1 1 46 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m007 45 (leaf_T4G002q0N000_m007 45 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch45))
    (PackW.allR_one Pm_T4G002q0N000_m007 46 (leaf_T4G002q0N000_m007 46 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.ch46)))))))))

def Pm_T4G002q0N000_m008 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.R, 0)).1
theorem leaf_T4G002q0N000_m008 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.okAt j = true) : Pm_T4G002q0N000_m008 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.bx h).2))
theorem root_T4G002q0N000_m008 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 1 kdecide%
    (PackW.allR_one Pm_T4G002q0N000_m008 0 (leaf_T4G002q0N000_m008 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.ch0)))

def Pm_T4G002q0N000_m009 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.R, 0)).1
theorem leaf_T4G002q0N000_m009 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.okAt j = true) : Pm_T4G002q0N000_m009 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.bx h).2))
theorem root_T4G002q0N000_m009 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 1 kdecide%
    (PackW.allR_one Pm_T4G002q0N000_m009 0 (leaf_T4G002q0N000_m009 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.ch0)))

def Pm_T4G002q0N000_m010 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.R, 0)).1
theorem leaf_T4G002q0N000_m010 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.okAt j = true) : Pm_T4G002q0N000_m010 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.bx h).2))
theorem root_T4G002q0N000_m010 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 62 kdecide%
    (PackW.allR_split Pm_T4G002q0N000_m010 0 31 31 31 62 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 0 15 16 15 31 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 0 7 8 7 15 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 0 3 4 3 7 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 0 1 2 1 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 0 (leaf_T4G002q0N000_m010 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch0))
    (PackW.allR_split Pm_T4G002q0N000_m010 1 1 1 2 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 1 (leaf_T4G002q0N000_m010 1 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch1))
    (PackW.allR_one Pm_T4G002q0N000_m010 2 (leaf_T4G002q0N000_m010 2 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch2))))
    (PackW.allR_split Pm_T4G002q0N000_m010 3 2 2 5 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 3 1 1 4 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 3 (leaf_T4G002q0N000_m010 3 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch3))
    (PackW.allR_one Pm_T4G002q0N000_m010 4 (leaf_T4G002q0N000_m010 4 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch4)))
    (PackW.allR_split Pm_T4G002q0N000_m010 5 1 1 6 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 5 (leaf_T4G002q0N000_m010 5 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch5))
    (PackW.allR_one Pm_T4G002q0N000_m010 6 (leaf_T4G002q0N000_m010 6 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch6)))))
    (PackW.allR_split Pm_T4G002q0N000_m010 7 4 4 11 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 7 2 2 9 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 7 1 1 8 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 7 (leaf_T4G002q0N000_m010 7 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch7))
    (PackW.allR_one Pm_T4G002q0N000_m010 8 (leaf_T4G002q0N000_m010 8 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch8)))
    (PackW.allR_split Pm_T4G002q0N000_m010 9 1 1 10 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 9 (leaf_T4G002q0N000_m010 9 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch9))
    (PackW.allR_one Pm_T4G002q0N000_m010 10 (leaf_T4G002q0N000_m010 10 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch10))))
    (PackW.allR_split Pm_T4G002q0N000_m010 11 2 2 13 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 11 1 1 12 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 11 (leaf_T4G002q0N000_m010 11 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch11))
    (PackW.allR_one Pm_T4G002q0N000_m010 12 (leaf_T4G002q0N000_m010 12 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch12)))
    (PackW.allR_split Pm_T4G002q0N000_m010 13 1 1 14 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 13 (leaf_T4G002q0N000_m010 13 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch13))
    (PackW.allR_one Pm_T4G002q0N000_m010 14 (leaf_T4G002q0N000_m010 14 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch14))))))
    (PackW.allR_split Pm_T4G002q0N000_m010 15 8 8 23 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 15 4 4 19 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 15 2 2 17 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 15 1 1 16 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 15 (leaf_T4G002q0N000_m010 15 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch15))
    (PackW.allR_one Pm_T4G002q0N000_m010 16 (leaf_T4G002q0N000_m010 16 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch16)))
    (PackW.allR_split Pm_T4G002q0N000_m010 17 1 1 18 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 17 (leaf_T4G002q0N000_m010 17 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch17))
    (PackW.allR_one Pm_T4G002q0N000_m010 18 (leaf_T4G002q0N000_m010 18 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch18))))
    (PackW.allR_split Pm_T4G002q0N000_m010 19 2 2 21 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 19 1 1 20 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 19 (leaf_T4G002q0N000_m010 19 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch19))
    (PackW.allR_one Pm_T4G002q0N000_m010 20 (leaf_T4G002q0N000_m010 20 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch20)))
    (PackW.allR_split Pm_T4G002q0N000_m010 21 1 1 22 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 21 (leaf_T4G002q0N000_m010 21 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch21))
    (PackW.allR_one Pm_T4G002q0N000_m010 22 (leaf_T4G002q0N000_m010 22 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch22)))))
    (PackW.allR_split Pm_T4G002q0N000_m010 23 4 4 27 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 23 2 2 25 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 23 1 1 24 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 23 (leaf_T4G002q0N000_m010 23 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch23))
    (PackW.allR_one Pm_T4G002q0N000_m010 24 (leaf_T4G002q0N000_m010 24 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch24)))
    (PackW.allR_split Pm_T4G002q0N000_m010 25 1 1 26 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 25 (leaf_T4G002q0N000_m010 25 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch25))
    (PackW.allR_one Pm_T4G002q0N000_m010 26 (leaf_T4G002q0N000_m010 26 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch26))))
    (PackW.allR_split Pm_T4G002q0N000_m010 27 2 2 29 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 27 1 1 28 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 27 (leaf_T4G002q0N000_m010 27 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch27))
    (PackW.allR_one Pm_T4G002q0N000_m010 28 (leaf_T4G002q0N000_m010 28 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch28)))
    (PackW.allR_split Pm_T4G002q0N000_m010 29 1 1 30 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 29 (leaf_T4G002q0N000_m010 29 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch29))
    (PackW.allR_one Pm_T4G002q0N000_m010 30 (leaf_T4G002q0N000_m010 30 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch30)))))))
    (PackW.allR_split Pm_T4G002q0N000_m010 31 15 16 46 31 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 31 7 8 38 15 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 31 3 4 34 7 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 31 1 2 32 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 31 (leaf_T4G002q0N000_m010 31 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch31))
    (PackW.allR_split Pm_T4G002q0N000_m010 32 1 1 33 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 32 (leaf_T4G002q0N000_m010 32 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch32))
    (PackW.allR_one Pm_T4G002q0N000_m010 33 (leaf_T4G002q0N000_m010 33 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch33))))
    (PackW.allR_split Pm_T4G002q0N000_m010 34 2 2 36 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 34 1 1 35 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 34 (leaf_T4G002q0N000_m010 34 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch34))
    (PackW.allR_one Pm_T4G002q0N000_m010 35 (leaf_T4G002q0N000_m010 35 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch35)))
    (PackW.allR_split Pm_T4G002q0N000_m010 36 1 1 37 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 36 (leaf_T4G002q0N000_m010 36 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch36))
    (PackW.allR_one Pm_T4G002q0N000_m010 37 (leaf_T4G002q0N000_m010 37 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch37)))))
    (PackW.allR_split Pm_T4G002q0N000_m010 38 4 4 42 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 38 2 2 40 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 38 1 1 39 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 38 (leaf_T4G002q0N000_m010 38 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch38))
    (PackW.allR_one Pm_T4G002q0N000_m010 39 (leaf_T4G002q0N000_m010 39 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch39)))
    (PackW.allR_split Pm_T4G002q0N000_m010 40 1 1 41 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 40 (leaf_T4G002q0N000_m010 40 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch40))
    (PackW.allR_one Pm_T4G002q0N000_m010 41 (leaf_T4G002q0N000_m010 41 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch41))))
    (PackW.allR_split Pm_T4G002q0N000_m010 42 2 2 44 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 42 1 1 43 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 42 (leaf_T4G002q0N000_m010 42 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch42))
    (PackW.allR_one Pm_T4G002q0N000_m010 43 (leaf_T4G002q0N000_m010 43 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch43)))
    (PackW.allR_split Pm_T4G002q0N000_m010 44 1 1 45 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 44 (leaf_T4G002q0N000_m010 44 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch44))
    (PackW.allR_one Pm_T4G002q0N000_m010 45 (leaf_T4G002q0N000_m010 45 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch45))))))
    (PackW.allR_split Pm_T4G002q0N000_m010 46 8 8 54 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 46 4 4 50 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 46 2 2 48 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 46 1 1 47 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 46 (leaf_T4G002q0N000_m010 46 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch46))
    (PackW.allR_one Pm_T4G002q0N000_m010 47 (leaf_T4G002q0N000_m010 47 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch47)))
    (PackW.allR_split Pm_T4G002q0N000_m010 48 1 1 49 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 48 (leaf_T4G002q0N000_m010 48 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch48))
    (PackW.allR_one Pm_T4G002q0N000_m010 49 (leaf_T4G002q0N000_m010 49 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch49))))
    (PackW.allR_split Pm_T4G002q0N000_m010 50 2 2 52 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 50 1 1 51 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 50 (leaf_T4G002q0N000_m010 50 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch50))
    (PackW.allR_one Pm_T4G002q0N000_m010 51 (leaf_T4G002q0N000_m010 51 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch51)))
    (PackW.allR_split Pm_T4G002q0N000_m010 52 1 1 53 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 52 (leaf_T4G002q0N000_m010 52 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch52))
    (PackW.allR_one Pm_T4G002q0N000_m010 53 (leaf_T4G002q0N000_m010 53 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch53)))))
    (PackW.allR_split Pm_T4G002q0N000_m010 54 4 4 58 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 54 2 2 56 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 54 1 1 55 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 54 (leaf_T4G002q0N000_m010 54 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch54))
    (PackW.allR_one Pm_T4G002q0N000_m010 55 (leaf_T4G002q0N000_m010 55 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch55)))
    (PackW.allR_split Pm_T4G002q0N000_m010 56 1 1 57 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 56 (leaf_T4G002q0N000_m010 56 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch56))
    (PackW.allR_one Pm_T4G002q0N000_m010 57 (leaf_T4G002q0N000_m010 57 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch57))))
    (PackW.allR_split Pm_T4G002q0N000_m010 58 2 2 60 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m010 58 1 1 59 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 58 (leaf_T4G002q0N000_m010 58 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch58))
    (PackW.allR_one Pm_T4G002q0N000_m010 59 (leaf_T4G002q0N000_m010 59 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch59)))
    (PackW.allR_split Pm_T4G002q0N000_m010 60 1 1 61 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m010 60 (leaf_T4G002q0N000_m010 60 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch60))
    (PackW.allR_one Pm_T4G002q0N000_m010 61 (leaf_T4G002q0N000_m010 61 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.ch61)))))))))

def Pm_T4G002q0N000_m011 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.R, 0)).1
theorem leaf_T4G002q0N000_m011 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.okAt j = true) : Pm_T4G002q0N000_m011 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.bx h).2))
theorem root_T4G002q0N000_m011 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 258 kdecide%
    (PackW.allR_split Pm_T4G002q0N000_m011 0 129 129 129 258 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 0 64 65 64 129 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 0 32 32 32 64 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 0 16 16 16 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 0 8 8 8 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 0 4 4 4 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 0 2 2 2 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 0 1 1 1 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 0 (leaf_T4G002q0N000_m011 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch0))
    (PackW.allR_one Pm_T4G002q0N000_m011 1 (leaf_T4G002q0N000_m011 1 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch1)))
    (PackW.allR_split Pm_T4G002q0N000_m011 2 1 1 3 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 2 (leaf_T4G002q0N000_m011 2 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch2))
    (PackW.allR_one Pm_T4G002q0N000_m011 3 (leaf_T4G002q0N000_m011 3 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch3))))
    (PackW.allR_split Pm_T4G002q0N000_m011 4 2 2 6 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 4 1 1 5 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 4 (leaf_T4G002q0N000_m011 4 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch4))
    (PackW.allR_one Pm_T4G002q0N000_m011 5 (leaf_T4G002q0N000_m011 5 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch5)))
    (PackW.allR_split Pm_T4G002q0N000_m011 6 1 1 7 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 6 (leaf_T4G002q0N000_m011 6 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch6))
    (PackW.allR_one Pm_T4G002q0N000_m011 7 (leaf_T4G002q0N000_m011 7 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch7)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 8 4 4 12 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 8 2 2 10 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 8 1 1 9 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 8 (leaf_T4G002q0N000_m011 8 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch8))
    (PackW.allR_one Pm_T4G002q0N000_m011 9 (leaf_T4G002q0N000_m011 9 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch9)))
    (PackW.allR_split Pm_T4G002q0N000_m011 10 1 1 11 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 10 (leaf_T4G002q0N000_m011 10 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch10))
    (PackW.allR_one Pm_T4G002q0N000_m011 11 (leaf_T4G002q0N000_m011 11 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch11))))
    (PackW.allR_split Pm_T4G002q0N000_m011 12 2 2 14 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 12 1 1 13 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 12 (leaf_T4G002q0N000_m011 12 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch12))
    (PackW.allR_one Pm_T4G002q0N000_m011 13 (leaf_T4G002q0N000_m011 13 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch13)))
    (PackW.allR_split Pm_T4G002q0N000_m011 14 1 1 15 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 14 (leaf_T4G002q0N000_m011 14 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch14))
    (PackW.allR_one Pm_T4G002q0N000_m011 15 (leaf_T4G002q0N000_m011 15 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch15))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 16 8 8 24 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 16 4 4 20 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 16 2 2 18 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 16 1 1 17 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 16 (leaf_T4G002q0N000_m011 16 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch16))
    (PackW.allR_one Pm_T4G002q0N000_m011 17 (leaf_T4G002q0N000_m011 17 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch17)))
    (PackW.allR_split Pm_T4G002q0N000_m011 18 1 1 19 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 18 (leaf_T4G002q0N000_m011 18 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch18))
    (PackW.allR_one Pm_T4G002q0N000_m011 19 (leaf_T4G002q0N000_m011 19 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch19))))
    (PackW.allR_split Pm_T4G002q0N000_m011 20 2 2 22 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 20 1 1 21 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 20 (leaf_T4G002q0N000_m011 20 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch20))
    (PackW.allR_one Pm_T4G002q0N000_m011 21 (leaf_T4G002q0N000_m011 21 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch21)))
    (PackW.allR_split Pm_T4G002q0N000_m011 22 1 1 23 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 22 (leaf_T4G002q0N000_m011 22 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch22))
    (PackW.allR_one Pm_T4G002q0N000_m011 23 (leaf_T4G002q0N000_m011 23 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch23)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 24 4 4 28 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 24 2 2 26 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 24 1 1 25 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 24 (leaf_T4G002q0N000_m011 24 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch24))
    (PackW.allR_one Pm_T4G002q0N000_m011 25 (leaf_T4G002q0N000_m011 25 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch25)))
    (PackW.allR_split Pm_T4G002q0N000_m011 26 1 1 27 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 26 (leaf_T4G002q0N000_m011 26 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch26))
    (PackW.allR_one Pm_T4G002q0N000_m011 27 (leaf_T4G002q0N000_m011 27 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch27))))
    (PackW.allR_split Pm_T4G002q0N000_m011 28 2 2 30 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 28 1 1 29 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 28 (leaf_T4G002q0N000_m011 28 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch28))
    (PackW.allR_one Pm_T4G002q0N000_m011 29 (leaf_T4G002q0N000_m011 29 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch29)))
    (PackW.allR_split Pm_T4G002q0N000_m011 30 1 1 31 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 30 (leaf_T4G002q0N000_m011 30 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch30))
    (PackW.allR_one Pm_T4G002q0N000_m011 31 (leaf_T4G002q0N000_m011 31 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch31)))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 32 16 16 48 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 32 8 8 40 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 32 4 4 36 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 32 2 2 34 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 32 1 1 33 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 32 (leaf_T4G002q0N000_m011 32 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch32))
    (PackW.allR_one Pm_T4G002q0N000_m011 33 (leaf_T4G002q0N000_m011 33 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch33)))
    (PackW.allR_split Pm_T4G002q0N000_m011 34 1 1 35 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 34 (leaf_T4G002q0N000_m011 34 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch34))
    (PackW.allR_one Pm_T4G002q0N000_m011 35 (leaf_T4G002q0N000_m011 35 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch35))))
    (PackW.allR_split Pm_T4G002q0N000_m011 36 2 2 38 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 36 1 1 37 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 36 (leaf_T4G002q0N000_m011 36 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch36))
    (PackW.allR_one Pm_T4G002q0N000_m011 37 (leaf_T4G002q0N000_m011 37 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch37)))
    (PackW.allR_split Pm_T4G002q0N000_m011 38 1 1 39 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 38 (leaf_T4G002q0N000_m011 38 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch38))
    (PackW.allR_one Pm_T4G002q0N000_m011 39 (leaf_T4G002q0N000_m011 39 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch39)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 40 4 4 44 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 40 2 2 42 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 40 1 1 41 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 40 (leaf_T4G002q0N000_m011 40 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch40))
    (PackW.allR_one Pm_T4G002q0N000_m011 41 (leaf_T4G002q0N000_m011 41 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch41)))
    (PackW.allR_split Pm_T4G002q0N000_m011 42 1 1 43 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 42 (leaf_T4G002q0N000_m011 42 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch42))
    (PackW.allR_one Pm_T4G002q0N000_m011 43 (leaf_T4G002q0N000_m011 43 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch43))))
    (PackW.allR_split Pm_T4G002q0N000_m011 44 2 2 46 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 44 1 1 45 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 44 (leaf_T4G002q0N000_m011 44 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch44))
    (PackW.allR_one Pm_T4G002q0N000_m011 45 (leaf_T4G002q0N000_m011 45 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch45)))
    (PackW.allR_split Pm_T4G002q0N000_m011 46 1 1 47 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 46 (leaf_T4G002q0N000_m011 46 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch46))
    (PackW.allR_one Pm_T4G002q0N000_m011 47 (leaf_T4G002q0N000_m011 47 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch47))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 48 8 8 56 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 48 4 4 52 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 48 2 2 50 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 48 1 1 49 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 48 (leaf_T4G002q0N000_m011 48 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch48))
    (PackW.allR_one Pm_T4G002q0N000_m011 49 (leaf_T4G002q0N000_m011 49 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch49)))
    (PackW.allR_split Pm_T4G002q0N000_m011 50 1 1 51 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 50 (leaf_T4G002q0N000_m011 50 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch50))
    (PackW.allR_one Pm_T4G002q0N000_m011 51 (leaf_T4G002q0N000_m011 51 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch51))))
    (PackW.allR_split Pm_T4G002q0N000_m011 52 2 2 54 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 52 1 1 53 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 52 (leaf_T4G002q0N000_m011 52 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch52))
    (PackW.allR_one Pm_T4G002q0N000_m011 53 (leaf_T4G002q0N000_m011 53 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch53)))
    (PackW.allR_split Pm_T4G002q0N000_m011 54 1 1 55 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 54 (leaf_T4G002q0N000_m011 54 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch54))
    (PackW.allR_one Pm_T4G002q0N000_m011 55 (leaf_T4G002q0N000_m011 55 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch55)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 56 4 4 60 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 56 2 2 58 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 56 1 1 57 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 56 (leaf_T4G002q0N000_m011 56 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch56))
    (PackW.allR_one Pm_T4G002q0N000_m011 57 (leaf_T4G002q0N000_m011 57 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch57)))
    (PackW.allR_split Pm_T4G002q0N000_m011 58 1 1 59 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 58 (leaf_T4G002q0N000_m011 58 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch58))
    (PackW.allR_one Pm_T4G002q0N000_m011 59 (leaf_T4G002q0N000_m011 59 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch59))))
    (PackW.allR_split Pm_T4G002q0N000_m011 60 2 2 62 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 60 1 1 61 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 60 (leaf_T4G002q0N000_m011 60 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch60))
    (PackW.allR_one Pm_T4G002q0N000_m011 61 (leaf_T4G002q0N000_m011 61 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch61)))
    (PackW.allR_split Pm_T4G002q0N000_m011 62 1 1 63 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 62 (leaf_T4G002q0N000_m011 62 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch62))
    (PackW.allR_one Pm_T4G002q0N000_m011 63 (leaf_T4G002q0N000_m011 63 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch63))))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 64 32 33 96 65 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 64 16 16 80 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 64 8 8 72 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 64 4 4 68 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 64 2 2 66 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 64 1 1 65 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 64 (leaf_T4G002q0N000_m011 64 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch64))
    (PackW.allR_one Pm_T4G002q0N000_m011 65 (leaf_T4G002q0N000_m011 65 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch65)))
    (PackW.allR_split Pm_T4G002q0N000_m011 66 1 1 67 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 66 (leaf_T4G002q0N000_m011 66 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch66))
    (PackW.allR_one Pm_T4G002q0N000_m011 67 (leaf_T4G002q0N000_m011 67 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch67))))
    (PackW.allR_split Pm_T4G002q0N000_m011 68 2 2 70 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 68 1 1 69 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 68 (leaf_T4G002q0N000_m011 68 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch68))
    (PackW.allR_one Pm_T4G002q0N000_m011 69 (leaf_T4G002q0N000_m011 69 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch69)))
    (PackW.allR_split Pm_T4G002q0N000_m011 70 1 1 71 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 70 (leaf_T4G002q0N000_m011 70 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch70))
    (PackW.allR_one Pm_T4G002q0N000_m011 71 (leaf_T4G002q0N000_m011 71 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch71)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 72 4 4 76 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 72 2 2 74 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 72 1 1 73 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 72 (leaf_T4G002q0N000_m011 72 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch72))
    (PackW.allR_one Pm_T4G002q0N000_m011 73 (leaf_T4G002q0N000_m011 73 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch73)))
    (PackW.allR_split Pm_T4G002q0N000_m011 74 1 1 75 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 74 (leaf_T4G002q0N000_m011 74 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch74))
    (PackW.allR_one Pm_T4G002q0N000_m011 75 (leaf_T4G002q0N000_m011 75 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch75))))
    (PackW.allR_split Pm_T4G002q0N000_m011 76 2 2 78 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 76 1 1 77 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 76 (leaf_T4G002q0N000_m011 76 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch76))
    (PackW.allR_one Pm_T4G002q0N000_m011 77 (leaf_T4G002q0N000_m011 77 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch77)))
    (PackW.allR_split Pm_T4G002q0N000_m011 78 1 1 79 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 78 (leaf_T4G002q0N000_m011 78 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch78))
    (PackW.allR_one Pm_T4G002q0N000_m011 79 (leaf_T4G002q0N000_m011 79 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch79))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 80 8 8 88 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 80 4 4 84 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 80 2 2 82 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 80 1 1 81 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 80 (leaf_T4G002q0N000_m011 80 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch80))
    (PackW.allR_one Pm_T4G002q0N000_m011 81 (leaf_T4G002q0N000_m011 81 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch81)))
    (PackW.allR_split Pm_T4G002q0N000_m011 82 1 1 83 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 82 (leaf_T4G002q0N000_m011 82 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch82))
    (PackW.allR_one Pm_T4G002q0N000_m011 83 (leaf_T4G002q0N000_m011 83 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch83))))
    (PackW.allR_split Pm_T4G002q0N000_m011 84 2 2 86 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 84 1 1 85 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 84 (leaf_T4G002q0N000_m011 84 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch84))
    (PackW.allR_one Pm_T4G002q0N000_m011 85 (leaf_T4G002q0N000_m011 85 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch85)))
    (PackW.allR_split Pm_T4G002q0N000_m011 86 1 1 87 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 86 (leaf_T4G002q0N000_m011 86 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch86))
    (PackW.allR_one Pm_T4G002q0N000_m011 87 (leaf_T4G002q0N000_m011 87 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch87)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 88 4 4 92 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 88 2 2 90 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 88 1 1 89 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 88 (leaf_T4G002q0N000_m011 88 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch88))
    (PackW.allR_one Pm_T4G002q0N000_m011 89 (leaf_T4G002q0N000_m011 89 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch89)))
    (PackW.allR_split Pm_T4G002q0N000_m011 90 1 1 91 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 90 (leaf_T4G002q0N000_m011 90 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch90))
    (PackW.allR_one Pm_T4G002q0N000_m011 91 (leaf_T4G002q0N000_m011 91 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch91))))
    (PackW.allR_split Pm_T4G002q0N000_m011 92 2 2 94 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 92 1 1 93 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 92 (leaf_T4G002q0N000_m011 92 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch92))
    (PackW.allR_one Pm_T4G002q0N000_m011 93 (leaf_T4G002q0N000_m011 93 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch93)))
    (PackW.allR_split Pm_T4G002q0N000_m011 94 1 1 95 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 94 (leaf_T4G002q0N000_m011 94 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch94))
    (PackW.allR_one Pm_T4G002q0N000_m011 95 (leaf_T4G002q0N000_m011 95 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch95)))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 96 16 17 112 33 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 96 8 8 104 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 96 4 4 100 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 96 2 2 98 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 96 1 1 97 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 96 (leaf_T4G002q0N000_m011 96 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch96))
    (PackW.allR_one Pm_T4G002q0N000_m011 97 (leaf_T4G002q0N000_m011 97 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch97)))
    (PackW.allR_split Pm_T4G002q0N000_m011 98 1 1 99 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 98 (leaf_T4G002q0N000_m011 98 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch98))
    (PackW.allR_one Pm_T4G002q0N000_m011 99 (leaf_T4G002q0N000_m011 99 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch99))))
    (PackW.allR_split Pm_T4G002q0N000_m011 100 2 2 102 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 100 1 1 101 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 100 (leaf_T4G002q0N000_m011 100 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch100))
    (PackW.allR_one Pm_T4G002q0N000_m011 101 (leaf_T4G002q0N000_m011 101 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch101)))
    (PackW.allR_split Pm_T4G002q0N000_m011 102 1 1 103 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 102 (leaf_T4G002q0N000_m011 102 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch102))
    (PackW.allR_one Pm_T4G002q0N000_m011 103 (leaf_T4G002q0N000_m011 103 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch103)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 104 4 4 108 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 104 2 2 106 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 104 1 1 105 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 104 (leaf_T4G002q0N000_m011 104 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch104))
    (PackW.allR_one Pm_T4G002q0N000_m011 105 (leaf_T4G002q0N000_m011 105 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch105)))
    (PackW.allR_split Pm_T4G002q0N000_m011 106 1 1 107 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 106 (leaf_T4G002q0N000_m011 106 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch106))
    (PackW.allR_one Pm_T4G002q0N000_m011 107 (leaf_T4G002q0N000_m011 107 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch107))))
    (PackW.allR_split Pm_T4G002q0N000_m011 108 2 2 110 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 108 1 1 109 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 108 (leaf_T4G002q0N000_m011 108 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch108))
    (PackW.allR_one Pm_T4G002q0N000_m011 109 (leaf_T4G002q0N000_m011 109 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch109)))
    (PackW.allR_split Pm_T4G002q0N000_m011 110 1 1 111 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 110 (leaf_T4G002q0N000_m011 110 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch110))
    (PackW.allR_one Pm_T4G002q0N000_m011 111 (leaf_T4G002q0N000_m011 111 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch111))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 112 8 9 120 17 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 112 4 4 116 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 112 2 2 114 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 112 1 1 113 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 112 (leaf_T4G002q0N000_m011 112 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch112))
    (PackW.allR_one Pm_T4G002q0N000_m011 113 (leaf_T4G002q0N000_m011 113 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch113)))
    (PackW.allR_split Pm_T4G002q0N000_m011 114 1 1 115 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 114 (leaf_T4G002q0N000_m011 114 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch114))
    (PackW.allR_one Pm_T4G002q0N000_m011 115 (leaf_T4G002q0N000_m011 115 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch115))))
    (PackW.allR_split Pm_T4G002q0N000_m011 116 2 2 118 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 116 1 1 117 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 116 (leaf_T4G002q0N000_m011 116 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch116))
    (PackW.allR_one Pm_T4G002q0N000_m011 117 (leaf_T4G002q0N000_m011 117 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch117)))
    (PackW.allR_split Pm_T4G002q0N000_m011 118 1 1 119 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 118 (leaf_T4G002q0N000_m011 118 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch118))
    (PackW.allR_one Pm_T4G002q0N000_m011 119 (leaf_T4G002q0N000_m011 119 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch119)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 120 4 5 124 9 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 120 2 2 122 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 120 1 1 121 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 120 (leaf_T4G002q0N000_m011 120 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch120))
    (PackW.allR_one Pm_T4G002q0N000_m011 121 (leaf_T4G002q0N000_m011 121 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch121)))
    (PackW.allR_split Pm_T4G002q0N000_m011 122 1 1 123 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 122 (leaf_T4G002q0N000_m011 122 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch122))
    (PackW.allR_one Pm_T4G002q0N000_m011 123 (leaf_T4G002q0N000_m011 123 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch123))))
    (PackW.allR_split Pm_T4G002q0N000_m011 124 2 3 126 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 124 1 1 125 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 124 (leaf_T4G002q0N000_m011 124 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch124))
    (PackW.allR_one Pm_T4G002q0N000_m011 125 (leaf_T4G002q0N000_m011 125 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch125)))
    (PackW.allR_split Pm_T4G002q0N000_m011 126 1 2 127 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 126 (leaf_T4G002q0N000_m011 126 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch126))
    (PackW.allR_split Pm_T4G002q0N000_m011 127 1 1 128 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 127 (leaf_T4G002q0N000_m011 127 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch127))
    (PackW.allR_one Pm_T4G002q0N000_m011 128 (leaf_T4G002q0N000_m011 128 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch128))))))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 129 64 65 193 129 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 129 32 32 161 64 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 129 16 16 145 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 129 8 8 137 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 129 4 4 133 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 129 2 2 131 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 129 1 1 130 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 129 (leaf_T4G002q0N000_m011 129 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch129))
    (PackW.allR_one Pm_T4G002q0N000_m011 130 (leaf_T4G002q0N000_m011 130 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch130)))
    (PackW.allR_split Pm_T4G002q0N000_m011 131 1 1 132 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 131 (leaf_T4G002q0N000_m011 131 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch131))
    (PackW.allR_one Pm_T4G002q0N000_m011 132 (leaf_T4G002q0N000_m011 132 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch132))))
    (PackW.allR_split Pm_T4G002q0N000_m011 133 2 2 135 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 133 1 1 134 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 133 (leaf_T4G002q0N000_m011 133 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch133))
    (PackW.allR_one Pm_T4G002q0N000_m011 134 (leaf_T4G002q0N000_m011 134 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch134)))
    (PackW.allR_split Pm_T4G002q0N000_m011 135 1 1 136 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 135 (leaf_T4G002q0N000_m011 135 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch135))
    (PackW.allR_one Pm_T4G002q0N000_m011 136 (leaf_T4G002q0N000_m011 136 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch136)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 137 4 4 141 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 137 2 2 139 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 137 1 1 138 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 137 (leaf_T4G002q0N000_m011 137 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch137))
    (PackW.allR_one Pm_T4G002q0N000_m011 138 (leaf_T4G002q0N000_m011 138 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch138)))
    (PackW.allR_split Pm_T4G002q0N000_m011 139 1 1 140 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 139 (leaf_T4G002q0N000_m011 139 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch139))
    (PackW.allR_one Pm_T4G002q0N000_m011 140 (leaf_T4G002q0N000_m011 140 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch140))))
    (PackW.allR_split Pm_T4G002q0N000_m011 141 2 2 143 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 141 1 1 142 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 141 (leaf_T4G002q0N000_m011 141 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch141))
    (PackW.allR_one Pm_T4G002q0N000_m011 142 (leaf_T4G002q0N000_m011 142 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch142)))
    (PackW.allR_split Pm_T4G002q0N000_m011 143 1 1 144 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 143 (leaf_T4G002q0N000_m011 143 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch143))
    (PackW.allR_one Pm_T4G002q0N000_m011 144 (leaf_T4G002q0N000_m011 144 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch144))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 145 8 8 153 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 145 4 4 149 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 145 2 2 147 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 145 1 1 146 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 145 (leaf_T4G002q0N000_m011 145 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch145))
    (PackW.allR_one Pm_T4G002q0N000_m011 146 (leaf_T4G002q0N000_m011 146 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch146)))
    (PackW.allR_split Pm_T4G002q0N000_m011 147 1 1 148 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 147 (leaf_T4G002q0N000_m011 147 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch147))
    (PackW.allR_one Pm_T4G002q0N000_m011 148 (leaf_T4G002q0N000_m011 148 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch148))))
    (PackW.allR_split Pm_T4G002q0N000_m011 149 2 2 151 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 149 1 1 150 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 149 (leaf_T4G002q0N000_m011 149 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch149))
    (PackW.allR_one Pm_T4G002q0N000_m011 150 (leaf_T4G002q0N000_m011 150 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch150)))
    (PackW.allR_split Pm_T4G002q0N000_m011 151 1 1 152 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 151 (leaf_T4G002q0N000_m011 151 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch151))
    (PackW.allR_one Pm_T4G002q0N000_m011 152 (leaf_T4G002q0N000_m011 152 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch152)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 153 4 4 157 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 153 2 2 155 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 153 1 1 154 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 153 (leaf_T4G002q0N000_m011 153 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch153))
    (PackW.allR_one Pm_T4G002q0N000_m011 154 (leaf_T4G002q0N000_m011 154 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch154)))
    (PackW.allR_split Pm_T4G002q0N000_m011 155 1 1 156 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 155 (leaf_T4G002q0N000_m011 155 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch155))
    (PackW.allR_one Pm_T4G002q0N000_m011 156 (leaf_T4G002q0N000_m011 156 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch156))))
    (PackW.allR_split Pm_T4G002q0N000_m011 157 2 2 159 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 157 1 1 158 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 157 (leaf_T4G002q0N000_m011 157 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch157))
    (PackW.allR_one Pm_T4G002q0N000_m011 158 (leaf_T4G002q0N000_m011 158 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch158)))
    (PackW.allR_split Pm_T4G002q0N000_m011 159 1 1 160 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 159 (leaf_T4G002q0N000_m011 159 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch159))
    (PackW.allR_one Pm_T4G002q0N000_m011 160 (leaf_T4G002q0N000_m011 160 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch160)))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 161 16 16 177 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 161 8 8 169 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 161 4 4 165 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 161 2 2 163 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 161 1 1 162 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 161 (leaf_T4G002q0N000_m011 161 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch161))
    (PackW.allR_one Pm_T4G002q0N000_m011 162 (leaf_T4G002q0N000_m011 162 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch162)))
    (PackW.allR_split Pm_T4G002q0N000_m011 163 1 1 164 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 163 (leaf_T4G002q0N000_m011 163 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch163))
    (PackW.allR_one Pm_T4G002q0N000_m011 164 (leaf_T4G002q0N000_m011 164 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch164))))
    (PackW.allR_split Pm_T4G002q0N000_m011 165 2 2 167 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 165 1 1 166 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 165 (leaf_T4G002q0N000_m011 165 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch165))
    (PackW.allR_one Pm_T4G002q0N000_m011 166 (leaf_T4G002q0N000_m011 166 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch166)))
    (PackW.allR_split Pm_T4G002q0N000_m011 167 1 1 168 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 167 (leaf_T4G002q0N000_m011 167 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch167))
    (PackW.allR_one Pm_T4G002q0N000_m011 168 (leaf_T4G002q0N000_m011 168 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch168)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 169 4 4 173 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 169 2 2 171 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 169 1 1 170 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 169 (leaf_T4G002q0N000_m011 169 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch169))
    (PackW.allR_one Pm_T4G002q0N000_m011 170 (leaf_T4G002q0N000_m011 170 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch170)))
    (PackW.allR_split Pm_T4G002q0N000_m011 171 1 1 172 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 171 (leaf_T4G002q0N000_m011 171 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch171))
    (PackW.allR_one Pm_T4G002q0N000_m011 172 (leaf_T4G002q0N000_m011 172 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch172))))
    (PackW.allR_split Pm_T4G002q0N000_m011 173 2 2 175 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 173 1 1 174 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 173 (leaf_T4G002q0N000_m011 173 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch173))
    (PackW.allR_one Pm_T4G002q0N000_m011 174 (leaf_T4G002q0N000_m011 174 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch174)))
    (PackW.allR_split Pm_T4G002q0N000_m011 175 1 1 176 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 175 (leaf_T4G002q0N000_m011 175 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch175))
    (PackW.allR_one Pm_T4G002q0N000_m011 176 (leaf_T4G002q0N000_m011 176 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch176))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 177 8 8 185 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 177 4 4 181 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 177 2 2 179 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 177 1 1 178 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 177 (leaf_T4G002q0N000_m011 177 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch177))
    (PackW.allR_one Pm_T4G002q0N000_m011 178 (leaf_T4G002q0N000_m011 178 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch178)))
    (PackW.allR_split Pm_T4G002q0N000_m011 179 1 1 180 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 179 (leaf_T4G002q0N000_m011 179 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch179))
    (PackW.allR_one Pm_T4G002q0N000_m011 180 (leaf_T4G002q0N000_m011 180 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch180))))
    (PackW.allR_split Pm_T4G002q0N000_m011 181 2 2 183 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 181 1 1 182 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 181 (leaf_T4G002q0N000_m011 181 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch181))
    (PackW.allR_one Pm_T4G002q0N000_m011 182 (leaf_T4G002q0N000_m011 182 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch182)))
    (PackW.allR_split Pm_T4G002q0N000_m011 183 1 1 184 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 183 (leaf_T4G002q0N000_m011 183 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch183))
    (PackW.allR_one Pm_T4G002q0N000_m011 184 (leaf_T4G002q0N000_m011 184 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch184)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 185 4 4 189 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 185 2 2 187 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 185 1 1 186 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 185 (leaf_T4G002q0N000_m011 185 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch185))
    (PackW.allR_one Pm_T4G002q0N000_m011 186 (leaf_T4G002q0N000_m011 186 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch186)))
    (PackW.allR_split Pm_T4G002q0N000_m011 187 1 1 188 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 187 (leaf_T4G002q0N000_m011 187 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch187))
    (PackW.allR_one Pm_T4G002q0N000_m011 188 (leaf_T4G002q0N000_m011 188 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch188))))
    (PackW.allR_split Pm_T4G002q0N000_m011 189 2 2 191 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 189 1 1 190 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 189 (leaf_T4G002q0N000_m011 189 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch189))
    (PackW.allR_one Pm_T4G002q0N000_m011 190 (leaf_T4G002q0N000_m011 190 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch190)))
    (PackW.allR_split Pm_T4G002q0N000_m011 191 1 1 192 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 191 (leaf_T4G002q0N000_m011 191 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch191))
    (PackW.allR_one Pm_T4G002q0N000_m011 192 (leaf_T4G002q0N000_m011 192 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch192))))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 193 32 33 225 65 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 193 16 16 209 32 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 193 8 8 201 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 193 4 4 197 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 193 2 2 195 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 193 1 1 194 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 193 (leaf_T4G002q0N000_m011 193 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch193))
    (PackW.allR_one Pm_T4G002q0N000_m011 194 (leaf_T4G002q0N000_m011 194 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch194)))
    (PackW.allR_split Pm_T4G002q0N000_m011 195 1 1 196 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 195 (leaf_T4G002q0N000_m011 195 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch195))
    (PackW.allR_one Pm_T4G002q0N000_m011 196 (leaf_T4G002q0N000_m011 196 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch196))))
    (PackW.allR_split Pm_T4G002q0N000_m011 197 2 2 199 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 197 1 1 198 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 197 (leaf_T4G002q0N000_m011 197 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch197))
    (PackW.allR_one Pm_T4G002q0N000_m011 198 (leaf_T4G002q0N000_m011 198 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch198)))
    (PackW.allR_split Pm_T4G002q0N000_m011 199 1 1 200 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 199 (leaf_T4G002q0N000_m011 199 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch199))
    (PackW.allR_one Pm_T4G002q0N000_m011 200 (leaf_T4G002q0N000_m011 200 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch200)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 201 4 4 205 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 201 2 2 203 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 201 1 1 202 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 201 (leaf_T4G002q0N000_m011 201 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch201))
    (PackW.allR_one Pm_T4G002q0N000_m011 202 (leaf_T4G002q0N000_m011 202 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch202)))
    (PackW.allR_split Pm_T4G002q0N000_m011 203 1 1 204 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 203 (leaf_T4G002q0N000_m011 203 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch203))
    (PackW.allR_one Pm_T4G002q0N000_m011 204 (leaf_T4G002q0N000_m011 204 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch204))))
    (PackW.allR_split Pm_T4G002q0N000_m011 205 2 2 207 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 205 1 1 206 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 205 (leaf_T4G002q0N000_m011 205 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch205))
    (PackW.allR_one Pm_T4G002q0N000_m011 206 (leaf_T4G002q0N000_m011 206 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch206)))
    (PackW.allR_split Pm_T4G002q0N000_m011 207 1 1 208 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 207 (leaf_T4G002q0N000_m011 207 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch207))
    (PackW.allR_one Pm_T4G002q0N000_m011 208 (leaf_T4G002q0N000_m011 208 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch208))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 209 8 8 217 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 209 4 4 213 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 209 2 2 211 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 209 1 1 210 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 209 (leaf_T4G002q0N000_m011 209 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch209))
    (PackW.allR_one Pm_T4G002q0N000_m011 210 (leaf_T4G002q0N000_m011 210 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch210)))
    (PackW.allR_split Pm_T4G002q0N000_m011 211 1 1 212 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 211 (leaf_T4G002q0N000_m011 211 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch211))
    (PackW.allR_one Pm_T4G002q0N000_m011 212 (leaf_T4G002q0N000_m011 212 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch212))))
    (PackW.allR_split Pm_T4G002q0N000_m011 213 2 2 215 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 213 1 1 214 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 213 (leaf_T4G002q0N000_m011 213 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch213))
    (PackW.allR_one Pm_T4G002q0N000_m011 214 (leaf_T4G002q0N000_m011 214 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch214)))
    (PackW.allR_split Pm_T4G002q0N000_m011 215 1 1 216 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 215 (leaf_T4G002q0N000_m011 215 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch215))
    (PackW.allR_one Pm_T4G002q0N000_m011 216 (leaf_T4G002q0N000_m011 216 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch216)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 217 4 4 221 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 217 2 2 219 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 217 1 1 218 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 217 (leaf_T4G002q0N000_m011 217 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch217))
    (PackW.allR_one Pm_T4G002q0N000_m011 218 (leaf_T4G002q0N000_m011 218 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch218)))
    (PackW.allR_split Pm_T4G002q0N000_m011 219 1 1 220 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 219 (leaf_T4G002q0N000_m011 219 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch219))
    (PackW.allR_one Pm_T4G002q0N000_m011 220 (leaf_T4G002q0N000_m011 220 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch220))))
    (PackW.allR_split Pm_T4G002q0N000_m011 221 2 2 223 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 221 1 1 222 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 221 (leaf_T4G002q0N000_m011 221 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch221))
    (PackW.allR_one Pm_T4G002q0N000_m011 222 (leaf_T4G002q0N000_m011 222 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch222)))
    (PackW.allR_split Pm_T4G002q0N000_m011 223 1 1 224 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 223 (leaf_T4G002q0N000_m011 223 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch223))
    (PackW.allR_one Pm_T4G002q0N000_m011 224 (leaf_T4G002q0N000_m011 224 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch224)))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 225 16 17 241 33 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 225 8 8 233 16 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 225 4 4 229 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 225 2 2 227 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 225 1 1 226 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 225 (leaf_T4G002q0N000_m011 225 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch225))
    (PackW.allR_one Pm_T4G002q0N000_m011 226 (leaf_T4G002q0N000_m011 226 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch226)))
    (PackW.allR_split Pm_T4G002q0N000_m011 227 1 1 228 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 227 (leaf_T4G002q0N000_m011 227 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch227))
    (PackW.allR_one Pm_T4G002q0N000_m011 228 (leaf_T4G002q0N000_m011 228 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch228))))
    (PackW.allR_split Pm_T4G002q0N000_m011 229 2 2 231 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 229 1 1 230 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 229 (leaf_T4G002q0N000_m011 229 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch229))
    (PackW.allR_one Pm_T4G002q0N000_m011 230 (leaf_T4G002q0N000_m011 230 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch230)))
    (PackW.allR_split Pm_T4G002q0N000_m011 231 1 1 232 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 231 (leaf_T4G002q0N000_m011 231 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch231))
    (PackW.allR_one Pm_T4G002q0N000_m011 232 (leaf_T4G002q0N000_m011 232 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch232)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 233 4 4 237 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 233 2 2 235 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 233 1 1 234 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 233 (leaf_T4G002q0N000_m011 233 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch233))
    (PackW.allR_one Pm_T4G002q0N000_m011 234 (leaf_T4G002q0N000_m011 234 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch234)))
    (PackW.allR_split Pm_T4G002q0N000_m011 235 1 1 236 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 235 (leaf_T4G002q0N000_m011 235 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch235))
    (PackW.allR_one Pm_T4G002q0N000_m011 236 (leaf_T4G002q0N000_m011 236 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch236))))
    (PackW.allR_split Pm_T4G002q0N000_m011 237 2 2 239 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 237 1 1 238 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 237 (leaf_T4G002q0N000_m011 237 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch237))
    (PackW.allR_one Pm_T4G002q0N000_m011 238 (leaf_T4G002q0N000_m011 238 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch238)))
    (PackW.allR_split Pm_T4G002q0N000_m011 239 1 1 240 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 239 (leaf_T4G002q0N000_m011 239 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch239))
    (PackW.allR_one Pm_T4G002q0N000_m011 240 (leaf_T4G002q0N000_m011 240 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch240))))))
    (PackW.allR_split Pm_T4G002q0N000_m011 241 8 9 249 17 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 241 4 4 245 8 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 241 2 2 243 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 241 1 1 242 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 241 (leaf_T4G002q0N000_m011 241 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch241))
    (PackW.allR_one Pm_T4G002q0N000_m011 242 (leaf_T4G002q0N000_m011 242 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch242)))
    (PackW.allR_split Pm_T4G002q0N000_m011 243 1 1 244 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 243 (leaf_T4G002q0N000_m011 243 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch243))
    (PackW.allR_one Pm_T4G002q0N000_m011 244 (leaf_T4G002q0N000_m011 244 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch244))))
    (PackW.allR_split Pm_T4G002q0N000_m011 245 2 2 247 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 245 1 1 246 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 245 (leaf_T4G002q0N000_m011 245 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch245))
    (PackW.allR_one Pm_T4G002q0N000_m011 246 (leaf_T4G002q0N000_m011 246 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch246)))
    (PackW.allR_split Pm_T4G002q0N000_m011 247 1 1 248 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 247 (leaf_T4G002q0N000_m011 247 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch247))
    (PackW.allR_one Pm_T4G002q0N000_m011 248 (leaf_T4G002q0N000_m011 248 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch248)))))
    (PackW.allR_split Pm_T4G002q0N000_m011 249 4 5 253 9 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 249 2 2 251 4 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 249 1 1 250 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 249 (leaf_T4G002q0N000_m011 249 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch249))
    (PackW.allR_one Pm_T4G002q0N000_m011 250 (leaf_T4G002q0N000_m011 250 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch250)))
    (PackW.allR_split Pm_T4G002q0N000_m011 251 1 1 252 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 251 (leaf_T4G002q0N000_m011 251 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch251))
    (PackW.allR_one Pm_T4G002q0N000_m011 252 (leaf_T4G002q0N000_m011 252 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch252))))
    (PackW.allR_split Pm_T4G002q0N000_m011 253 2 3 255 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m011 253 1 1 254 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 253 (leaf_T4G002q0N000_m011 253 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch253))
    (PackW.allR_one Pm_T4G002q0N000_m011 254 (leaf_T4G002q0N000_m011 254 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch254)))
    (PackW.allR_split Pm_T4G002q0N000_m011 255 1 2 256 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 255 (leaf_T4G002q0N000_m011 255 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch255))
    (PackW.allR_split Pm_T4G002q0N000_m011 256 1 1 257 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m011 256 (leaf_T4G002q0N000_m011 256 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch256))
    (PackW.allR_one Pm_T4G002q0N000_m011 257 (leaf_T4G002q0N000_m011 257 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.ch257))))))))))))

def Pm_T4G002q0N000_m012 (j : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.EL.getD j (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.R, 0)).1
theorem leaf_T4G002q0N000_m012 (j : Nat) (h : Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.okAt j = true) : Pm_T4G002q0N000_m012 j :=
  PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.bx h).1 (Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.rootG _ _ (PackW.eq_of_okB _ (Smale6AllMasses.CaseIpB2.NSNF.leafB Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.EL Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.BN _ j _ Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.bx h).2))
theorem root_T4G002q0N000_m012 : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.R :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.R Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.T0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.EL kdecide%
    (PackW.mem_of_allR Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.EL (Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.R, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 11 kdecide%
    (PackW.allR_split Pm_T4G002q0N000_m012 0 5 6 5 11 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m012 0 2 3 2 5 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m012 0 1 1 1 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m012 0 (leaf_T4G002q0N000_m012 0 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch0))
    (PackW.allR_one Pm_T4G002q0N000_m012 1 (leaf_T4G002q0N000_m012 1 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch1)))
    (PackW.allR_split Pm_T4G002q0N000_m012 2 1 2 3 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m012 2 (leaf_T4G002q0N000_m012 2 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch2))
    (PackW.allR_split Pm_T4G002q0N000_m012 3 1 1 4 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m012 3 (leaf_T4G002q0N000_m012 3 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch3))
    (PackW.allR_one Pm_T4G002q0N000_m012 4 (leaf_T4G002q0N000_m012 4 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch4)))))
    (PackW.allR_split Pm_T4G002q0N000_m012 5 3 3 8 6 rfl rfl
    (PackW.allR_split Pm_T4G002q0N000_m012 5 1 2 6 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m012 5 (leaf_T4G002q0N000_m012 5 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch5))
    (PackW.allR_split Pm_T4G002q0N000_m012 6 1 1 7 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m012 6 (leaf_T4G002q0N000_m012 6 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch6))
    (PackW.allR_one Pm_T4G002q0N000_m012 7 (leaf_T4G002q0N000_m012 7 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch7))))
    (PackW.allR_split Pm_T4G002q0N000_m012 8 1 2 9 3 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m012 8 (leaf_T4G002q0N000_m012 8 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch8))
    (PackW.allR_split Pm_T4G002q0N000_m012 9 1 1 10 2 rfl rfl
    (PackW.allR_one Pm_T4G002q0N000_m012 9 (leaf_T4G002q0N000_m012 9 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch9))
    (PackW.allR_one Pm_T4G002q0N000_m012 10 (leaf_T4G002q0N000_m012 10 Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.ch10)))))))

noncomputable def U : Box := (Box.mk 549755813888 687194767360 824633720832 962072674304 4317772065445 4749549271994 0 158054796492 0 158054796492)
noncomputable def T : NSTree := unpackT (nat_lit 0x8883088888484083838383004)
noncomputable def ELu : List (Prod Box Nat) := (Smale6AllMasses.CaseIpB2.NSWV.T4Q3.treeCheckG 0 U 255 T).2
def PU (k : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT (ELu.getD k (U, 0)).1
theorem uroot : Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT U :=
  Smale6AllMasses.CaseIpB2.NSVPol.T4Q3.chunkG U T ELu kdecide%
    (PackW.mem_of_allR ELu (U, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT x.1) 13 kdecide%
    (PackW.allR_split PU 0 6 7 6 13 rfl rfl
    (PackW.allR_split PU 0 3 3 3 6 rfl rfl
    (PackW.allR_split PU 0 1 2 1 3 rfl rfl
    (PackW.allR_one PU 0 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 0 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m000.R) root_T4G002q0N000_m000))
    (PackW.allR_split PU 1 1 1 2 2 rfl rfl
    (PackW.allR_one PU 1 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 1 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m001.R) root_T4G002q0N000_m001))
    (PackW.allR_one PU 2 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 2 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m002.R) root_T4G002q0N000_m002))))
    (PackW.allR_split PU 3 1 2 4 3 rfl rfl
    (PackW.allR_one PU 3 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 3 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m003.R) root_T4G002q0N000_m003))
    (PackW.allR_split PU 4 1 1 5 2 rfl rfl
    (PackW.allR_one PU 4 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 4 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m004.R) root_T4G002q0N000_m004))
    (PackW.allR_one PU 5 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 5 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m005.R) root_T4G002q0N000_m005)))))
    (PackW.allR_split PU 6 3 4 9 7 rfl rfl
    (PackW.allR_split PU 6 1 2 7 3 rfl rfl
    (PackW.allR_one PU 6 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 6 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m006.R) root_T4G002q0N000_m006))
    (PackW.allR_split PU 7 1 1 8 2 rfl rfl
    (PackW.allR_one PU 7 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 7 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m007.R) root_T4G002q0N000_m007))
    (PackW.allR_one PU 8 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 8 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m008.R) root_T4G002q0N000_m008))))
    (PackW.allR_split PU 9 2 2 11 4 rfl rfl
    (PackW.allR_split PU 9 1 1 10 2 rfl rfl
    (PackW.allR_one PU 9 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 9 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m009.R) root_T4G002q0N000_m009))
    (PackW.allR_one PU 10 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 10 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m010.R) root_T4G002q0N000_m010)))
    (PackW.allR_split PU 11 1 1 12 2 rfl rfl
    (PackW.allR_one PU 11 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 11 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m011.R) root_T4G002q0N000_m011))
    (PackW.allR_one PU 12 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.T4Q.KT B) _ _ (kdecide% : (ELu.getD 12 (U, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000_m012.R) root_T4G002q0N000_m012)))))))

end Smale6AllMasses.CaseIpB2.NSO2.Cert.T4G002q0N000G

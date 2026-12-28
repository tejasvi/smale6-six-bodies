/- B3X3a1735c10: the statement for the whole box pbox, from the 47 files that it imports. -/
import NSVRegRBWQh0KDCFG_v3
import NSO2WPackGlue_v3
import KDecide_v3
import B3X3a1735c10N000G
import B3X3a1735c10N001G
import B3X3a1735c10N002G
import B3X3a1735c10N003G
import B3X3a1735c10N004G
import B3X3a1735c10N005G
import B3X3a1735c10N006G
import B3X3a1735c10N007G
import B3X3a1735c10N008G
import B3X3a1735c10N009G
import B3X3a1735c10N010G
import B3X3a1735c10N011G
import B3X3a1735c10N012G
import B3X3a1735c10N013G
import B3X3a1735c10N014G
import B3X3a1735c10N015G
import B3X3a1735c10N016G
import B3X3a1735c10N017G
import B3X3a1735c10N018G
import B3X3a1735c10N019G
import B3X3a1735c10N020G
import B3X3a1735c10N021G
import B3X3a1735c10N022G
import B3X3a1735c10N023G
import B3X3a1735c10N024G
import B3X3a1735c10N025G
import B3X3a1735c10N026G
import B3X3a1735c10N027G
import B3X3a1735c10N028G
import B3X3a1735c10N029G
import B3X3a1735c10N030G
import B3X3a1735c10N031G
import B3X3a1735c10N032G
import B3X3a1735c10N033G
import B3X3a1735c10N034G
import B3X3a1735c10N035G
import B3X3a1735c10N036G
import B3X3a1735c10N037G
import B3X3a1735c10N038G
import B3X3a1735c10N039G
import B3X3a1735c10N040G
import B3X3a1735c10N041G
import B3X3a1735c10N042G
import B3X3a1735c10N043G
import B3X3a1735c10N044G
import B3X3a1735c10N045G
import B3X3a1735c10N046G

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3X3a1735c10

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 1030792151040, b0 := 1099511627776, a1 := 962072674304, b1 := 1030792151040, a2 := 4749549271992, b2 := 5181326478537, a3 := -879609302221, b3 := -659706976666, a4 := -879609302221, b4 := -439804651111 }
noncomputable def T1 : NSTree := unpackT (nat_lit 0x883828848208844884848483488828208883844833888338888888384838438483843848348348334834848438384)
noncomputable def E1 : List (Prod Box Nat) := (Smale6AllMasses.CaseIpB2.NSWV.RBWQh0KDCF.ChkG.treeCheck 0 pbox 255 T1).2
def PT (k : Nat) : Prop := Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 (E1.getD k (pbox, 0)).1

theorem pilot_B3X3a1735c10 : KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 pbox :=
  Smale6AllMasses.CaseIpB2.NSVPol.RegRBWQh0KDCFGv3.treeChunk 0 pbox 255 (by decide) T1 E1 kdecide%
    (PackW.mem_of_allR E1 (pbox, 0) (fun x => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 x.1) 47 kdecide%
    (PackW.allR_split PT 0 23 24 23 47 rfl rfl
    (PackW.allR_split PT 0 11 12 11 23 rfl rfl
    (PackW.allR_split PT 0 5 6 5 11 rfl rfl
    (PackW.allR_split PT 0 2 3 2 5 rfl rfl
    (PackW.allR_split PT 0 1 1 1 2 rfl rfl
    (PackW.allR_one PT 0 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 0 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N000G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N000G.uroot))
    (PackW.allR_one PT 1 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 1 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N001G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N001G.uroot)))
    (PackW.allR_split PT 2 1 2 3 3 rfl rfl
    (PackW.allR_one PT 2 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 2 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N002G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N002G.uroot))
    (PackW.allR_split PT 3 1 1 4 2 rfl rfl
    (PackW.allR_one PT 3 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 3 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N003G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N003G.uroot))
    (PackW.allR_one PT 4 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 4 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N004G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N004G.uroot)))))
    (PackW.allR_split PT 5 3 3 8 6 rfl rfl
    (PackW.allR_split PT 5 1 2 6 3 rfl rfl
    (PackW.allR_one PT 5 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 5 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N005G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N005G.uroot))
    (PackW.allR_split PT 6 1 1 7 2 rfl rfl
    (PackW.allR_one PT 6 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 6 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N006G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N006G.uroot))
    (PackW.allR_one PT 7 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 7 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N007G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N007G.uroot))))
    (PackW.allR_split PT 8 1 2 9 3 rfl rfl
    (PackW.allR_one PT 8 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 8 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N008G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N008G.uroot))
    (PackW.allR_split PT 9 1 1 10 2 rfl rfl
    (PackW.allR_one PT 9 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 9 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N009G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N009G.uroot))
    (PackW.allR_one PT 10 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 10 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N010G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N010G.uroot))))))
    (PackW.allR_split PT 11 6 6 17 12 rfl rfl
    (PackW.allR_split PT 11 3 3 14 6 rfl rfl
    (PackW.allR_split PT 11 1 2 12 3 rfl rfl
    (PackW.allR_one PT 11 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 11 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N011G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N011G.uroot))
    (PackW.allR_split PT 12 1 1 13 2 rfl rfl
    (PackW.allR_one PT 12 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 12 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N012G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N012G.uroot))
    (PackW.allR_one PT 13 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 13 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N013G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N013G.uroot))))
    (PackW.allR_split PT 14 1 2 15 3 rfl rfl
    (PackW.allR_one PT 14 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 14 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N014G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N014G.uroot))
    (PackW.allR_split PT 15 1 1 16 2 rfl rfl
    (PackW.allR_one PT 15 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 15 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N015G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N015G.uroot))
    (PackW.allR_one PT 16 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 16 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N016G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N016G.uroot)))))
    (PackW.allR_split PT 17 3 3 20 6 rfl rfl
    (PackW.allR_split PT 17 1 2 18 3 rfl rfl
    (PackW.allR_one PT 17 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 17 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N017G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N017G.uroot))
    (PackW.allR_split PT 18 1 1 19 2 rfl rfl
    (PackW.allR_one PT 18 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 18 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N018G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N018G.uroot))
    (PackW.allR_one PT 19 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 19 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N019G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N019G.uroot))))
    (PackW.allR_split PT 20 1 2 21 3 rfl rfl
    (PackW.allR_one PT 20 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 20 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N020G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N020G.uroot))
    (PackW.allR_split PT 21 1 1 22 2 rfl rfl
    (PackW.allR_one PT 21 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 21 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N021G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N021G.uroot))
    (PackW.allR_one PT 22 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 22 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N022G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N022G.uroot)))))))
    (PackW.allR_split PT 23 12 12 35 24 rfl rfl
    (PackW.allR_split PT 23 6 6 29 12 rfl rfl
    (PackW.allR_split PT 23 3 3 26 6 rfl rfl
    (PackW.allR_split PT 23 1 2 24 3 rfl rfl
    (PackW.allR_one PT 23 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 23 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N023G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N023G.uroot))
    (PackW.allR_split PT 24 1 1 25 2 rfl rfl
    (PackW.allR_one PT 24 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 24 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N024G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N024G.uroot))
    (PackW.allR_one PT 25 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 25 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N025G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N025G.uroot))))
    (PackW.allR_split PT 26 1 2 27 3 rfl rfl
    (PackW.allR_one PT 26 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 26 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N026G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N026G.uroot))
    (PackW.allR_split PT 27 1 1 28 2 rfl rfl
    (PackW.allR_one PT 27 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 27 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N027G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N027G.uroot))
    (PackW.allR_one PT 28 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 28 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N028G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N028G.uroot)))))
    (PackW.allR_split PT 29 3 3 32 6 rfl rfl
    (PackW.allR_split PT 29 1 2 30 3 rfl rfl
    (PackW.allR_one PT 29 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 29 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N029G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N029G.uroot))
    (PackW.allR_split PT 30 1 1 31 2 rfl rfl
    (PackW.allR_one PT 30 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 30 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N030G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N030G.uroot))
    (PackW.allR_one PT 31 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 31 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N031G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N031G.uroot))))
    (PackW.allR_split PT 32 1 2 33 3 rfl rfl
    (PackW.allR_one PT 32 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 32 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N032G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N032G.uroot))
    (PackW.allR_split PT 33 1 1 34 2 rfl rfl
    (PackW.allR_one PT 33 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 33 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N033G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N033G.uroot))
    (PackW.allR_one PT 34 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 34 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N034G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N034G.uroot))))))
    (PackW.allR_split PT 35 6 6 41 12 rfl rfl
    (PackW.allR_split PT 35 3 3 38 6 rfl rfl
    (PackW.allR_split PT 35 1 2 36 3 rfl rfl
    (PackW.allR_one PT 35 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 35 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N035G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N035G.uroot))
    (PackW.allR_split PT 36 1 1 37 2 rfl rfl
    (PackW.allR_one PT 36 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 36 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N036G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N036G.uroot))
    (PackW.allR_one PT 37 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 37 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N037G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N037G.uroot))))
    (PackW.allR_split PT 38 1 2 39 3 rfl rfl
    (PackW.allR_one PT 38 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 38 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N038G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N038G.uroot))
    (PackW.allR_split PT 39 1 1 40 2 rfl rfl
    (PackW.allR_one PT 39 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 39 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N039G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N039G.uroot))
    (PackW.allR_one PT 40 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 40 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N040G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N040G.uroot)))))
    (PackW.allR_split PT 41 3 3 44 6 rfl rfl
    (PackW.allR_split PT 41 1 2 42 3 rfl rfl
    (PackW.allR_one PT 41 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 41 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N041G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N041G.uroot))
    (PackW.allR_split PT 42 1 1 43 2 rfl rfl
    (PackW.allR_one PT 42 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 42 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N042G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N042G.uroot))
    (PackW.allR_one PT 43 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 43 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N043G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N043G.uroot))))
    (PackW.allR_split PT 44 1 2 45 3 rfl rfl
    (PackW.allR_one PT 44 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 44 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N044G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N044G.uroot))
    (PackW.allR_split PT 45 1 1 46 2 rfl rfl
    (PackW.allR_one PT 45 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 45 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N045G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N045G.uroot))
    (PackW.allR_one PT 46 (PackW.subst_box (fun B => Smale6AllMasses.CaseIpB2.NSVPol.KillOKPol (Smale6AllMasses.CaseIpB2.NSVPol.W0aAt 1) Smale6AllMasses.CaseIpB2.NSVPol.FibQh Smale6AllMasses.CaseIpB2.NSVPol.G47DomB3K.RegW0aQB3 B) _ _ (kdecide% : (E1.getD 46 (pbox, 0)).1 = Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N046G.U) Smale6AllMasses.CaseIpB2.NSO2.Cert.B3X3a1735c10N046G.uroot)))))))))

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3X3a1735c10

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3X3a1735c10.pilot_B3X3a1735c10

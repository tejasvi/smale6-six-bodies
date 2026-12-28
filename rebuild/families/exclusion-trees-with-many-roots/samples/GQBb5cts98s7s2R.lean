/- GQBb5cts98s7s2R: from the statements about its 1 parts to the statement about the whole box. -/
import NSVGZTop_v1
import NSVZQhWIface2gb_v1
import PQBb5cts98s7s2F0Glue

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSVGZ.Prod.GQBb5cts98s7s2R

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSVZQxGB

def gbox : Box := { a0 := 1030792151040, b0 := 1099511627776, a1 := -618475290624, b1 := -549755813888, a2 := 2061584302080, b2 := 2130303778816, a3 := -714682558055, b3 := -659706976666, a4 := 0, b4 := 109951162777 }

def gtree : NSTree := .ext

theorem ok (Dom : NSDFormPoint -> Prop) (Reg : NSDFormPoint -> Prop) (hReg : forall q : NSDFormPoint, HandQZ2 q -> Reg q) : KillOKZQ Dom 2 (4 / 5) Reg gbox :=
  Smale6AllMasses.CaseIpB2.NSVGZ.Top.top_sound_list (fun B => KillOKZQ Dom 2 (4 / 5) Reg B)
    (fun B ax hl hu => killOKZQ_split Dom 2 (4 / 5) Reg B ax hl hu) gtree gbox
    [Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PQBb5cts98s7s2F0.rootBoxR 0]
    (by decide +kernel)
    (And.intro (Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PQBb5cts98s7s2F0.rootsOK_PQBb5cts98s7s2F0 Dom Reg hReg 0 (by decide))
      (True.intro))

end Smale6AllMasses.CaseIpB2.NSVGZ.Prod.GQBb5cts98s7s2R

#print axioms Smale6AllMasses.CaseIpB2.NSVGZ.Prod.GQBb5cts98s7s2R.ok

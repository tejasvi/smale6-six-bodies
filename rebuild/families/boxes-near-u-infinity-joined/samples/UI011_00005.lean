/- INLINE glue module UI011_00005 of slab 011 (2 inline units, one theorem each) -/
import NSVUVTree_v4
import NSVUPPack6_v1
import NSO2WPackGlue_v2
import NSO2WPackGlue_v3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.UI011_00005

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def U_b01f80d6 : Box6 := ({ a0 := 137438953472, b0 := 154618822656, a1 := 4047910847169, b1 := 4101883021119, a2 := 0, b2 := 21990232556, a3 := 779536564224, b3 := 781684047872, a4 := (-274877906944), b4 := (-240518168576), a5 := (-481036337152), b5 := (-412316860416) } : Box6)
theorem uroot_b01f80d6 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 U_b01f80d6 :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.treeRootAll4 0 U_b01f80d6 (unpackT6 (nat_lit 0x217)) (by decide +kernel : Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 U_b01f80d6 255 (unpackT6 (nat_lit 0x217)) = (true, []))

noncomputable def U_b01f80d7 : Box6 := ({ a0 := 137438953472, b0 := 154618822656, a1 := 4047910847169, b1 := 4101883021119, a2 := 0, b2 := 21990232556, a3 := 779536564224, b3 := 781684047872, a4 := (-240518168576), b4 := (-206158430208), a5 := (-481036337152), b5 := (-412316860416) } : Box6)
theorem uroot_b01f80d7 : Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.KillUP4 U_b01f80d7 :=
  Smale6AllMasses.CaseIpB2.NSVUT.TreeUV4.treeRootAll4 0 U_b01f80d7 (unpackT6 (nat_lit 0x117)) (by decide +kernel : Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 U_b01f80d7 255 (unpackT6 (nat_lit 0x117)) = (true, []))

end Smale6AllMasses.CaseIpB2.NSO2.Cert.UI011_00005


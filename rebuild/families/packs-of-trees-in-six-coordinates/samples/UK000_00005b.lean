/- UK000_00005b: certificates of 16 trees of boxes,
   each in a namespace of its own. -/
import NSO2GbUVDFChkB_v2
import NSVUPPack6_v1
import NSO2WPackGlue_v2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m038

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 962072674304, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 549755813888, b3 := 566935683072, a4 := (-549755813888), b4 := (-274877906944), a5 := 549755813888, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217217a217217a4217217a217217a41217217a217217a4217217a217217a413217217a217217a4217217a217217a41217217a217217a4217217a217217a4130317217317a4317217317a41317217317a4317217317a413217317a217317a4217317a217317a41217317a2173172170a4217317a2173173172173172174130a4130a]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m038

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m039

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 962072674304, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 549755813888, b3 := 566935683072, a4 := (-274877906944), b4 := 0, a5 := 549755813888, b5 := 824633720832 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x317]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m039

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m040

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 893353197568, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 549755813888, b3 := 558345748480, a4 := (-274877906944), b4 := 0, a5 := 824633720832, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217217a21721742172174a4217217a6ff256ff25a41]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m040

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m041

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 893353197568, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 558345748480, b3 := 566935683072, a4 := (-274877906944), b4 := 0, a5 := 824633720832, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217217a21721742172174a4217217a6ff256ff25a41]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m041

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m042

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 893353197568, b0 := 962072674304, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 549755813888, b3 := 566935683072, a4 := (-274877906944), b4 := 0, a5 := 824633720832, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217217a2172172174a4217217a217217a41217217a2172172174a4217217a2176ff25a413]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m042

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m043

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 962072674304, a1 := 4317771716916, b1 := 4749549108510, a2 := 0, b2 := 21990232556, a3 := 566935683072, b3 := 584115552256, a4 := (-549755813888), b4 := (-274877906944), a5 := 549755813888, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217217a217217a4217217a217217a41217217a217217a4217217a217217a413217217a217217a4217217a217217a41217217a217217a4217217a217217a41303173173172170317a431731721721730317a413172172170317a4317217217321721730317a4130a]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m043

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m044

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 962072674304, a1 := 4317771716916, b1 := 4749549108510, a2 := 0, b2 := 21990232556, a3 := 566935683072, b3 := 584115552256, a4 := (-274877906944), b4 := 0, a5 := 549755813888, b5 := 824633720832 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x317]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m044

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m045

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 893353197568, a1 := 4317771716916, b1 := 4749549108510, a2 := 0, b2 := 21990232556, a3 := 566935683072, b3 := 575525617664, a4 := (-274877906944), b4 := 0, a5 := 824633720832, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x2176ff25a217217a46ff256ff25a217217a41]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m045

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m046

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 893353197568, a1 := 4317771716916, b1 := 4749549108510, a2 := 0, b2 := 21990232556, a3 := 575525617664, b3 := 584115552256, a4 := (-274877906944), b4 := 0, a5 := 824633720832, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x2176ff25a217217a42176ff25a217217a41]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m046

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m047

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 893353197568, b0 := 962072674304, a1 := 4317771716916, b1 := 4749549108510, a2 := 0, b2 := 21990232556, a3 := 566935683072, b3 := 584115552256, a4 := (-274877906944), b4 := 0, a5 := 824633720832, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217317a217317a4217317a217317a41217317a217317a4217317a217317a413]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m047

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m048

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 962072674304, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 566935683072, b3 := 584115552256, a4 := (-549755813888), b4 := (-274877906944), a5 := 549755813888, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217217a217217a4217217a217217a41217217a217217a4217217a217217a413217217a217217a4217217a217217a41217217a217217a4217217a217217a4130317317217317a4317217317a41317217317a4317217317a4130a]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m048

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m049

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 962072674304, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 566935683072, b3 := 584115552256, a4 := (-274877906944), b4 := 0, a5 := 549755813888, b5 := 824633720832 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x317]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m049

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m050

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 893353197568, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 566935683072, b3 := 575525617664, a4 := (-274877906944), b4 := 0, a5 := 824633720832, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217217a2172172174a4217217a6ff256ff25a41]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m050

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m051

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 824633720832, b0 := 893353197568, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 575525617664, b3 := 584115552256, a4 := (-274877906944), b4 := 0, a5 := 824633720832, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217217a2172172174a4217217a6ff256ff25a41]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m051

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m052

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 893353197568, b0 := 962072674304, a1 := 4749549108510, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 566935683072, b3 := 584115552256, a4 := (-274877906944), b4 := 0, a5 := 824633720832, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x217317a217317a4217317a217317a41217317a217317a4217317a217317a413]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m052

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m053

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2W
open Smale6AllMasses.CaseIpB2.NSVUP.Pack6

noncomputable def R : Box6 := ({ a0 := 962072674304, b0 := 1099511627776, a1 := 4317771716916, b1 := 5181326500104, a2 := 0, b2 := 21990232556, a3 := 549755813888, b3 := 584115552256, a4 := (-549755813888), b4 := 0, a5 := 549755813888, b5 := 1099511627776 } : Box6)
noncomputable def T0 : NSTree := unpackT6 (nat_lit 0x8)
noncomputable def EL : List (Prod Box6 Nat) := (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 R 255 T0).2
noncomputable def TR : List Nat := [nat_lit 0x317317217317a4317217317a41217317a217317a4217317a217317a4130317a317217317a4317217317a41217317a217317a4217317a217317a413217317a217317a4217317a217317a41217317a217217a4217317a217217a4130317a4317317217317a4317217317a41217317a217317a4217317a217317a4130317a317217317a4317217317a41217317a217317a4217317a217317a413217317a217317a4217317a217317a41217317a217217a4217317a217217a4130317a41317217317a4317217317a41217317a217317a4217317a217317a413217317a217317a4217317a217317a41217317a217317a4217317a217317a4130317a217317a217317a4217317a217317a41217317a217217a4217317a217217a413217217a217217a4217217a217217a41217217a217217a4217217a217217a4130317a4317217317a4317217317a41217317a217317a4217317a217317a413217317a217317a4217317a217317a41217317a217317a4217317a217317a4130317a217317a217317a4217317a217317a41217317a217217a4217317a217217a413217217a217217a4217217a217217a41217217a217217a4217217a217217a4130317a413]
noncomputable def ok (j : Nat) : Bool := PackW.okB (Smale6AllMasses.CaseIpB2.NSWV.GbUVDF.ChkB2.treeCheck 0 (EL.getD j (R, 0)).1 255 (unpackT6 (TR.getD j 0)))

theorem c0 : ok 0 = true := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.U000_113_m053

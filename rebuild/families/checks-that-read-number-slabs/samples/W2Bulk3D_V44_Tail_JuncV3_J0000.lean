import RouteA.GrAPMOpsV1
import GrAPoly9NestedJuncV2
import GrAPoly9NestedJuncV3
import NatLitMod
import KCheckMod
import W2Bulk3D_V44_Tail_C0000
import W2Bulk3D_V44_Tail_C0001
import W2Bulk3D_V44_Tail_C0002
import W2Bulk3D_V44_Tail_C0003
import W2Bulk3D_V44_Tail_C0004
import W2Bulk3D_V44_Tail_C0005
set_option Elab.async false
namespace RouteA.Poly9JuncV3.W2Bulk3D_V44_Tail_JuncV3.J0000
open RouteA.GrAPoly9NestedJuncV2
open RouteA.GrAPoly9NestedJuncV3
noncomputable def rawSlab : Nat := natfile% "././d62//62860.bin"
noncomputable def slab : Nat := rawSlab >>> 64
kcheck chk_0 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0000.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0000.slab 14 slab 0 6
theorem blk_ok_0 : ∀ j, 0 ≤ j → j < 6 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0000.slab d.idxA) (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0000.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0000.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0000.slab 14 slab 0 6 chk_0 j h1 h2
kcheck chk_1 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0000.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab 14 slab 6 5
theorem blk_ok_1 : ∀ j, 6 ≤ j → j < 11 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0000.slab d.idxA) (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0000.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab 14 slab 6 5 chk_1 j h1 h2
kcheck chk_2 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab 14 slab 11 8
theorem blk_ok_2 : ∀ j, 11 ≤ j → j < 19 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab d.idxA) (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab 14 slab 11 8 chk_2 j h1 h2
kcheck chk_3 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab 14 slab 19 7
theorem blk_ok_3 : ∀ j, 19 ≤ j → j < 26 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab d.idxA) (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0001.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab 14 slab 19 7 chk_3 j h1 h2
kcheck chk_4 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab 14 slab 26 8
theorem blk_ok_4 : ∀ j, 26 ≤ j → j < 34 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab d.idxA) (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab 14 slab 26 8 chk_4 j h1 h2
kcheck chk_5 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 slab 34 5
theorem blk_ok_5 : ∀ j, 34 ≤ j → j < 39 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab d.idxA) (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0002.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 slab 34 5 chk_5 j h1 h2
kcheck chk_6 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 slab 39 8
theorem blk_ok_6 : ∀ j, 39 ≤ j → j < 47 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab d.idxA) (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 slab 39 8 chk_6 j h1 h2
kcheck chk_7 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0004.slab 14 slab 47 9
theorem blk_ok_7 : ∀ j, 47 ≤ j → j < 56 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab d.idxA) (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0004.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0004.slab 14 slab 47 9 chk_7 j h1 h2
kcheck chk_8 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0005.slab 14 slab 56 2
theorem blk_ok_8 : ∀ j, 56 ≤ j → j < 58 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab d.idxA) (unpackJuncCertV3 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0005.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0003.slab 14 RouteA.Poly9ProdV44.W2Bulk3D_V44_Tail.C0005.slab 14 slab 56 2 chk_8 j h1 h2
end RouteA.Poly9JuncV3.W2Bulk3D_V44_Tail_JuncV3.J0000

import RouteA.GrAPMOpsV1
import GrAPoly9NestedJuncV2
import GrAPoly9NestedJuncV3
import NatLitMod
import KCheckMod
import S1_64_WaypointSupp_V44_C0000
import S1_64_WaypointSupp_V44_C0001
import S1_64_WaypointSupp_V44_C0002
import S1_64_WaypointSupp_V44_C0003
import S1_64_WaypointSupp_V44_C0004
import S1_64_WaypointSupp_V44_C0005
import S1_64_WaypointSupp_V44_C0006
import S1_64_WaypointSupp_V44_C0007
set_option Elab.async false
namespace RouteA.Poly9JuncV3.S1_64_WaypointSupp_V44_JuncV3.J0000
open RouteA.GrAPoly9NestedJuncV2 RouteA.GrAPoly9NestedJuncV3
noncomputable def rawJSlab : Nat := natfile% "./././././././././././data//S1_64_WaypointSupp_V44/jslab_0000.bin"
noncomputable def jslab : Nat := rawJSlab >>> 64
kcheck chk_0 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0000.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0000.slab 12 jslab 0 6
theorem blk_ok_0 : ∀ j, 0 ≤ j → j < 0 + 6 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0000.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0000.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0000.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0000.slab 12 jslab 0 6 chk_0
kcheck chk_1 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0001.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0001.slab 12 jslab 6 9
theorem blk_ok_1 : ∀ j, 6 ≤ j → j < 6 + 9 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0001.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0001.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0001.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0001.slab 12 jslab 6 9 chk_1
kcheck chk_2 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0001.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab 12 jslab 15 3
theorem blk_ok_2 : ∀ j, 15 ≤ j → j < 15 + 3 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0001.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0001.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab 12 jslab 15 3 chk_2
kcheck chk_3 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab 12 jslab 18 10
theorem blk_ok_3 : ∀ j, 18 ≤ j → j < 18 + 10 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab 12 jslab 18 10 chk_3
kcheck chk_4 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0003.slab 12 jslab 28 7
theorem blk_ok_4 : ∀ j, 28 ≤ j → j < 28 + 7 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0003.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0002.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0003.slab 12 jslab 28 7 chk_4
kcheck chk_5 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0003.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0003.slab 12 jslab 35 13
theorem blk_ok_5 : ∀ j, 35 ≤ j → j < 35 + 13 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0003.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0003.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0003.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0003.slab 12 jslab 35 13 chk_5
kcheck chk_6 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0004.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0004.slab 12 jslab 48 12
theorem blk_ok_6 : ∀ j, 48 ≤ j → j < 48 + 12 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0004.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0004.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0004.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0004.slab 12 jslab 48 12 chk_6
kcheck chk_7 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0004.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0005.slab 12 jslab 60 4
theorem blk_ok_7 : ∀ j, 60 ≤ j → j < 60 + 4 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0004.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0005.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0004.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0005.slab 12 jslab 60 4 chk_7
kcheck chk_8 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0005.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0005.slab 12 jslab 64 12
theorem blk_ok_8 : ∀ j, 64 ≤ j → j < 64 + 12 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0005.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0005.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0005.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0005.slab 12 jslab 64 12 chk_8
kcheck chk_9 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0006.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0006.slab 12 jslab 76 13
theorem blk_ok_9 : ∀ j, 76 ≤ j → j < 76 + 13 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0006.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0006.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0006.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0006.slab 12 jslab 76 13 chk_9
kcheck chk_10 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0006.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0007.slab 12 jslab 89 6
theorem blk_ok_10 : ∀ j, 89 ≤ j → j < 89 + 6 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0006.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0007.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0006.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0007.slab 12 jslab 89 6 chk_10
kcheck chk_11 : checkNestedJuncRangeV3 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0007.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0007.slab 12 jslab 95 10
theorem blk_ok_11 : ∀ j, 95 ≤ j → j < 95 + 10 → let d := unpackNestedJuncDesc jslab j; checkPoly9NestedJuncV3 d (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0007.slab d.idxA) (unpackJuncCertV3 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0007.slab d.idxB) = true :=
  checkNestedJuncRangeV3_elim RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0007.slab 12 RouteA.Poly9ProdV44.S1_64_WaypointSupp_V44.C0007.slab 12 jslab 95 10 chk_11
end RouteA.Poly9JuncV3.S1_64_WaypointSupp_V44_JuncV3.J0000

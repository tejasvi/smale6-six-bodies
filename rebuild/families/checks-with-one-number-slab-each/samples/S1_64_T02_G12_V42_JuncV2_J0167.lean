import RouteA.GrAPMOpsV1
import GrAPoly9NestedJuncV2
import NatLitMod
import KCheckMod
import S1_64_T02_G12_V42_C0456
import S1_64_T02_G12_V42_C0460
import S1_64_T02_G12_V42_C0461
import S1_64_T02_G12_V42_C0463
import S1_64_T02_G12_V42_C0464
import S1_64_T02_G12_V42_C0465
import S1_64_T02_G12_V42_C0466
import S1_64_T02_G12_V42_C0467
import S1_64_T02_G12_V42_C0468
import S1_64_T02_G12_V42_C0469
set_option Elab.async false
namespace RouteA.Poly9JuncV2.S1_64_T02_G12_V42_JuncV2.J0167
open RouteA.GrAPoly9NestedJuncV2
noncomputable def rawSlab : Nat := natfile% "junc_slab_0167.bin"
noncomputable def slab : Nat := rawSlab >>> 64
kcheck chk_0 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0464.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 slab 0 2
theorem blk_ok_0 : ∀ j, 0 ≤ j → j < 2 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0464.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0464.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 slab 0 2 chk_0 j h1 h2
kcheck chk_1 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab 5 slab 2 23
theorem blk_ok_1 : ∀ j, 2 ≤ j → j < 25 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab 5 slab 2 23 chk_1 j h1 h2
kcheck chk_2 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab 5 slab 25 9
theorem blk_ok_2 : ∀ j, 25 ≤ j → j < 34 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab 5 slab 25 9 chk_2 j h1 h2
kcheck chk_3 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 slab 34 1
theorem blk_ok_3 : ∀ j, 34 ≤ j → j < 35 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0465.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 slab 34 1 chk_3 j h1 h2
kcheck chk_4 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab 5 slab 35 27
theorem blk_ok_4 : ∀ j, 35 ≤ j → j < 62 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab 5 slab 35 27 chk_4 j h1 h2
kcheck chk_5 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 slab 62 6
theorem blk_ok_5 : ∀ j, 62 ≤ j → j < 68 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0466.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 slab 62 6 chk_5 j h1 h2
kcheck chk_6 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0456.slab 5 slab 68 2
theorem blk_ok_6 : ∀ j, 68 ≤ j → j < 70 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0456.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0456.slab 5 slab 68 2 chk_6 j h1 h2
kcheck chk_7 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0460.slab 5 slab 70 1
theorem blk_ok_7 : ∀ j, 70 ≤ j → j < 71 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0460.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0460.slab 5 slab 70 1 chk_7 j h1 h2
kcheck chk_8 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0461.slab 5 slab 71 2
theorem blk_ok_8 : ∀ j, 71 ≤ j → j < 73 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0461.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0461.slab 5 slab 71 2 chk_8 j h1 h2
kcheck chk_9 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0463.slab 5 slab 73 8
theorem blk_ok_9 : ∀ j, 73 ≤ j → j < 81 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0463.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0463.slab 5 slab 73 8 chk_9 j h1 h2
kcheck chk_10 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0464.slab 5 slab 81 3
theorem blk_ok_10 : ∀ j, 81 ≤ j → j < 84 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0464.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0464.slab 5 slab 81 3 chk_10 j h1 h2
kcheck chk_11 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 slab 84 9
theorem blk_ok_11 : ∀ j, 84 ≤ j → j < 93 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 slab 84 9 chk_11 j h1 h2
kcheck chk_12 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0468.slab 5 slab 93 9
theorem blk_ok_12 : ∀ j, 93 ≤ j → j < 102 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0468.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0468.slab 5 slab 93 9 chk_12 j h1 h2
kcheck chk_13 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0469.slab 5 slab 102 2
theorem blk_ok_13 : ∀ j, 102 ≤ j → j < 104 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0469.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0467.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0469.slab 5 slab 102 2 chk_13 j h1 h2
kcheck chk_14 : checkNestedJuncRangeV2 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0468.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0468.slab 5 slab 104 22
theorem blk_ok_14 : ∀ j, 104 ≤ j → j < 126 → let d := unpackNestedJuncDesc slab j; checkPoly9NestedJuncV2 d (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0468.slab d.idxA) (unpackJuncCertV2 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0468.slab d.idxB) = true :=
  fun j h1 h2 => checkNestedJuncRangeV2_elim RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0468.slab 5 RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0468.slab 5 slab 104 22 chk_14 j h1 h2
end RouteA.Poly9JuncV2.S1_64_T02_G12_V42_JuncV2.J0167

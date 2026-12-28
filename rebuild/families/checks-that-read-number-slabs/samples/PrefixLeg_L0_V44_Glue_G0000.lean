import FamsP.GlueBatchV1
import NatLitMod
import KCheckMod
import PrefixLeg_L0_V44_C0000
import PrefixLeg_L0_V44_C0001
import PrefixLeg_L0_V44_C0002
import PrefixLeg_L0_V44_C0003
import PrefixLeg_L0_V44_C0004
import PrefixLeg_L0_V44_C0005
import PrefixLeg_L0_V44_C0006
import PrefixLeg_L0_V44_C0007
import PrefixLeg_L0_V44_C0008
import PrefixLeg_L0_V44_C0009
import PrefixLeg_L0_V44_C0010
import PrefixLeg_L0_V44_C0011
import PrefixLeg_L0_V44_C0012
import PrefixLeg_L0_V44_C0013
import PrefixLeg_L0_V44_C0014
import PrefixLeg_L0_V44_C0015
import PrefixLeg_L0_V44_C0016
import PrefixLeg_L0_V44_JuncV3_J0000
import PrefixLeg_L0_V44_JuncV3_J0001
set_option autoImplicit false
set_option Elab.async false
namespace FamsP.L0V44.G0000
open FamsP.GlueV1 GBC127A1.TP
noncomputable def rawG : Nat := natfile% "d25//25578.bin"
noncomputable def gslab : Nat := rawG >>> 64
noncomputable def rawE : Nat := natfile% "d25//25579.bin"
noncomputable def eslab : Nat := rawE >>> 64
noncomputable def isExitHi (c j : Nat) (l : Fin 4) : Bool := exitBit eslab c j l.val false
noncomputable def isExitLo (c j : Nat) (l : Fin 4) : Bool := exitBit eslab c j l.val true
noncomputable def slabs : Nat -> Nat
  | 0 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0000.slab
  | 1 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0001.slab
  | 2 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0002.slab
  | 3 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0003.slab
  | 4 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0004.slab
  | 5 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0005.slab
  | 6 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0006.slab
  | 7 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0007.slab
  | 8 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0008.slab
  | 9 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0009.slab
  | 10 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0010.slab
  | 11 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0011.slab
  | 12 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0012.slab
  | 13 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0013.slab
  | 14 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0014.slab
  | 15 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0015.slab
  | 16 => RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0016.slab
  | _ => 0
def cnts : Nat -> Nat
  | 0 => 16
  | 1 => 16
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | 5 => 16
  | 6 => 16
  | 7 => 16
  | 8 => 16
  | 9 => 16
  | 10 => 16
  | 11 => 16
  | 12 => 16
  | 13 => 16
  | 14 => 16
  | 15 => 16
  | 16 => 16
  | _ => 0
noncomputable def jSlabs : Nat -> Nat
  | 0 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 1 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 2 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 3 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 4 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 5 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 6 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 7 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 8 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 9 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 10 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 11 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 12 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 13 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 14 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 15 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.slab
  | 16 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 17 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 18 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 19 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 20 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 21 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 22 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 23 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 24 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 25 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 26 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 27 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 28 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 29 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 30 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | 31 => RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.slab
  | _ => 0
def jLo : Nat -> Nat
  | 0 => 0
  | 1 => 15
  | 2 => 16
  | 3 => 31
  | 4 => 32
  | 5 => 47
  | 6 => 48
  | 7 => 63
  | 8 => 64
  | 9 => 79
  | 10 => 80
  | 11 => 95
  | 12 => 96
  | 13 => 111
  | 14 => 112
  | 15 => 127
  | 16 => 0
  | 17 => 15
  | 18 => 16
  | 19 => 31
  | 20 => 32
  | 21 => 47
  | 22 => 48
  | 23 => 63
  | 24 => 64
  | 25 => 79
  | 26 => 80
  | 27 => 95
  | 28 => 96
  | 29 => 111
  | 30 => 112
  | 31 => 127
  | _ => 0
def jCnt : Nat -> Nat
  | 0 => 15
  | 1 => 1
  | 2 => 15
  | 3 => 1
  | 4 => 15
  | 5 => 1
  | 6 => 15
  | 7 => 1
  | 8 => 15
  | 9 => 1
  | 10 => 15
  | 11 => 1
  | 12 => 15
  | 13 => 1
  | 14 => 15
  | 15 => 1
  | 16 => 15
  | 17 => 1
  | 18 => 15
  | 19 => 1
  | 20 => 15
  | 21 => 1
  | 22 => 15
  | 23 => 1
  | 24 => 15
  | 25 => 1
  | 26 => 15
  | 27 => 1
  | 28 => 15
  | 29 => 1
  | 30 => 15
  | 31 => 1
  | _ => 0
def jA : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | 7 => 3
  | 8 => 4
  | 9 => 4
  | 10 => 5
  | 11 => 5
  | 12 => 6
  | 13 => 6
  | 14 => 7
  | 15 => 7
  | 16 => 8
  | 17 => 8
  | 18 => 9
  | 19 => 9
  | 20 => 10
  | 21 => 10
  | 22 => 11
  | 23 => 11
  | 24 => 12
  | 25 => 12
  | 26 => 13
  | 27 => 13
  | 28 => 14
  | 29 => 14
  | 30 => 15
  | 31 => 15
  | _ => 0
def jB : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | 7 => 4
  | 8 => 4
  | 9 => 5
  | 10 => 5
  | 11 => 6
  | 12 => 6
  | 13 => 7
  | 14 => 7
  | 15 => 8
  | 16 => 8
  | 17 => 9
  | 18 => 9
  | 19 => 10
  | 20 => 10
  | 21 => 11
  | 22 => 11
  | 23 => 12
  | 24 => 12
  | 25 => 13
  | 26 => 13
  | 27 => 14
  | 28 => 14
  | 29 => 15
  | 30 => 15
  | 31 => 16
  | _ => 0
kcheck chk : checkGroupGlue RouteA.GrAPoly9D6V4_4.SLOT_BITS_P9D4_WIDE 0 17 32 16 slabs cnts jSlabs jLo jCnt jA jB gslab eslab
private theorem hTubeOk : forall c, c < 17 -> forall j, j < cnts c -> RouteA.GrAPoly9D6V4_4.checkPoly9V4 RouteA.GrAPoly9D6V4_4.swarMasksV4 (RouteA.GrAPoly9D6V4_4.unpackPoly9D4WideSlot (slabs c) j) = true := by
  intro c hc j hj; match c, hc with
  | 0, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0000.chunk_ok j hj
  | 1, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0001.chunk_ok j hj
  | 2, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0002.chunk_ok j hj
  | 3, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0003.chunk_ok j hj
  | 4, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0004.chunk_ok j hj
  | 5, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0005.chunk_ok j hj
  | 6, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0006.chunk_ok j hj
  | 7, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0007.chunk_ok j hj
  | 8, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0008.chunk_ok j hj
  | 9, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0009.chunk_ok j hj
  | 10, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0010.chunk_ok j hj
  | 11, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0011.chunk_ok j hj
  | 12, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0012.chunk_ok j hj
  | 13, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0013.chunk_ok j hj
  | 14, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0014.chunk_ok j hj
  | 15, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0015.chunk_ok j hj
  | 16, _ => exact RouteA.Poly9ProdV44.PrefixLeg_L0_V44.C0016.chunk_ok j hj
  | _ + 17, hc => omega
private theorem hJuncOk : forall b, b < 32 -> forall pos, jLo b <= pos -> pos < jLo b + jCnt b -> let d := RouteA.GrAPoly9NestedJuncV2.unpackNestedJuncDesc (jSlabs b) pos; RouteA.GrAPoly9NestedJuncV3.checkPoly9NestedJuncV3 d (RouteA.GrAPoly9NestedJuncV3.unpackJuncCertV3 15 (slabs (jA b)) d.idxA) (RouteA.GrAPoly9NestedJuncV3.unpackJuncCertV3 15 (slabs (jB b)) d.idxB) = true := by
  intro b hb pos h1 h2; match b, hb with
  | 0, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_0 pos h1 h2
  | 1, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_1 pos h1 h2
  | 2, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_2 pos h1 h2
  | 3, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_3 pos h1 h2
  | 4, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_4 pos h1 h2
  | 5, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_5 pos h1 h2
  | 6, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_6 pos h1 h2
  | 7, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_7 pos h1 h2
  | 8, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_8 pos h1 h2
  | 9, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_9 pos h1 h2
  | 10, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_10 pos h1 h2
  | 11, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_11 pos h1 h2
  | 12, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_12 pos h1 h2
  | 13, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_13 pos h1 h2
  | 14, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_14 pos h1 h2
  | 15, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0000.blk_ok_15 pos h1 h2
  | 16, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_0 pos h1 h2
  | 17, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_1 pos h1 h2
  | 18, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_2 pos h1 h2
  | 19, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_3 pos h1 h2
  | 20, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_4 pos h1 h2
  | 21, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_5 pos h1 h2
  | 22, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_6 pos h1 h2
  | 23, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_7 pos h1 h2
  | 24, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_8 pos h1 h2
  | 25, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_9 pos h1 h2
  | 26, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_10 pos h1 h2
  | 27, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_11 pos h1 h2
  | 28, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_12 pos h1 h2
  | 29, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_13 pos h1 h2
  | 30, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_14 pos h1 h2
  | 31, _ => exact RouteA.Poly9JuncV3.PrefixLeg_L0_V44_JuncV3.J0001.blk_ok_15 pos h1 h2
  | _ + 32, hb => omega
theorem grp_sound (numChunks : Nat) (chunkSlab chunkCnt : Nat -> Nat) (gids : Nat -> Fin numChunks)
    (hSlab : forall c, c < 17 -> chunkSlab (gids c).val = slabs c)
    (hCnt : forall c, c < 17 -> chunkCnt (gids c).val = cnts c)
    (c : Nat) (hc : c < 16) (j : Fin (chunkCnt (gids c).val)) (l : Fin 4) :
    let cf : Fin numChunks -> TubeFamG LegS := fun cid => boxFam (NKTube.Y9F.famD4W (chunkSlab cid.val) 0 (chunkCnt cid.val) 1)
    (isExitHi c j.val l = false -> JuncHi cf (legL l) (gids c) j) /\
    (isExitLo c j.val l = false -> JuncLo cf (legL l) (gids c) j) :=
  FamsP.GlueV1.groupGlue_sound_v44 numChunks 0 17 32 16 (by decide) chunkSlab chunkCnt gids slabs cnts jSlabs jLo jCnt jA jB gslab eslab hSlab hCnt hTubeOk hJuncOk chk c hc j l
end FamsP.L0V44.G0000

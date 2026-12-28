import HpureTM5R3_v2
import AM1F_b12c0r51bb_S000
import AM1F_b12c0r51bb_S001
import AM1F_b12c0r51bb_S002
import AM1F_b12c0r51bb_S003
import AM1F_b12c0r51bb_S004
import AM1F_b12c0r51bb_S005
import AM1F_b12c0r51bb_S006
import AM1F_b12c0r51bb_S007
import AM1F_b12c0r51bb_S008
import AM1F_b12c0r51bb_S009
import AM1F_b12c0r51bb_S010
import AM1F_b12c0r51bb_S011
import AM1F_b12c0r51bb_S012
import AM1F_b12c0r51bb_S013
import AM1F_b12c0r51bb_S014
import AM1F_b12c0r51bb_S015
import AM1F_b12c0r51bb_S016
import AM1F_b12c0r51bb_S017
import AM1F_b12c0r51bb_S018
import AM1F_b12c0r51bb_S019
import AM1F_b12c0r51bb_S020
import AM1F_b12c0r51bb_S021
import AM1F_b12c0r51bb_S022
import AM1F_b12c0r51bb_S023
import AM1F_b12c0r51bb_S024
import AM1F_b12c0r51bb_S025
import AM1F_b12c0r51bb_S026
import AM1F_b12c0r51bb_S027
import AM1F_b12c0r51bb_S028
import AM1F_b12c0r51bb_S029
import AM1F_b12c0r51bb_S030
import AM1F_b12c0r51bb_S031
import AM1F_b12c0r51bb_S032
import AM1F_b12c0r51bb_S033

set_option Elab.async false
set_option autoImplicit false

/-! # AM1F_b12c0r51bb_Tree (hpH1x1L reemit_tree_hxl_v1): Layer-1 sheet trees of box [0, 1/256] x [143/128, 9/8]; heavy sheets (> 16 tiles) with
per-node seam theorems. Exports xLo xHi yLo yHi regSheets symSheets all_reg_ok all_sym_ok (same statements as gen_cell_hxl_v1). -/

namespace AM1F_b12c0r51bb_Tree
open HpureTM3ProtoV3 HpureTM3ChainV1 HpureTM5ResV2 HpureTM5R3V2

def xLo : Int := 0
def xHi : Int := 4722366482869645213696
def yLo : Int := 1350596814100718531117056
def yHi : Int := 1360041547066457821544448

private theorem tiles_leaf_f {T : TileCert} (h : checkTileHybR3 T = true) :
    checkAllTilesHybR3 (SheetTree.leaf T) false = true := by
  simp only [checkAllTilesHybR3, h, Bool.not_false, Bool.true_or, Bool.and_true]
private theorem tiles_leaf_t {T : TileCert} (h1 : checkTileHybR3 T = true) (h2 : checkD0D1Nz T = true) :
    checkAllTilesHybR3 (SheetTree.leaf T) true = true := by
  simp only [checkAllTilesHybR3, h1, h2, Bool.or_true, Bool.and_true]
private theorem tiles_sx {m : Int} {L R : SheetTree} {ns : Bool}
    (hL : checkAllTilesHybR3 L ns = true) (hR : checkAllTilesHybR3 R ns = true) :
    checkAllTilesHybR3 (SheetTree.splitX m L R) ns = true := by
  simp only [checkAllTilesHybR3, hL, hR, Bool.and_true]
private theorem tiles_sy {m : Int} {B U : SheetTree} {ns : Bool}
    (hB : checkAllTilesHybR3 B ns = true) (hU : checkAllTilesHybR3 U ns = true) :
    checkAllTilesHybR3 (SheetTree.splitY m B U) ns = true := by
  simp only [checkAllTilesHybR3, hB, hU, Bool.and_true]
private theorem seams_leaf {T : TileCert} {a b c d : Int} : checkSeamsFuel (SheetTree.leaf T) a b c d = true := rfl
private theorem seams_sx {xm xLo xHi yLo yHi : Int} {L R : SheetTree}
    (hL : checkSeamsFuel L xLo xm yLo yHi = true) (hR : checkSeamsFuel R xm xHi yLo yHi = true)
    (hS : checkSeamStripXFuel (L.rightEdge.length + R.leftEdge.length + 1) L.rightEdge R.leftEdge yLo yHi = true) :
    checkSeamsFuel (SheetTree.splitX xm L R) xLo xHi yLo yHi = true := by
  rw [show checkSeamsFuel (SheetTree.splitX xm L R) xLo xHi yLo yHi =
      (checkSeamsFuel L xLo xm yLo yHi && checkSeamsFuel R xm xHi yLo yHi &&
        checkSeamStripXFuel (L.rightEdge.length + R.leftEdge.length + 1) L.rightEdge R.leftEdge yLo yHi) from rfl, hL, hR, hS]
  rfl
private theorem seams_sy {ym xLo xHi yLo yHi : Int} {B U : SheetTree}
    (hB : checkSeamsFuel B xLo xHi yLo ym = true) (hU : checkSeamsFuel U xLo xHi ym yHi = true)
    (hS : checkSeamStripYFuel (B.topEdge.length + U.botEdge.length + 1) B.topEdge U.botEdge xLo xHi = true) :
    checkSeamsFuel (SheetTree.splitY ym B U) xLo xHi yLo yHi = true := by
  rw [show checkSeamsFuel (SheetTree.splitY ym B U) xLo xHi yLo yHi =
      (checkSeamsFuel B xLo xHi yLo ym && checkSeamsFuel U xLo xHi ym yHi &&
        checkSeamStripYFuel (B.topEdge.length + U.botEdge.length + 1) B.topEdge U.botEdge xLo xHi) from rfl, hB, hU, hS]
  rfl
private theorem cover_mk {tr : SheetTree} {ns : Bool}
    (hb : tr.checkBox xLo xHi yLo yHi = true)
    (ht : checkAllTilesHybR3 tr ns = true)
    (hs : checkSeamsFuel tr xLo xHi yLo yHi = true) :
    checkCoverFuelHybR3 tr xLo xHi yLo yHi ns = true := by
  simp only [checkCoverFuelHybR3, hb, ht, hs, Bool.and_true]
private theorem mem_nil_f {a : Type} {P : a -> Prop} :
    forall x, Membership.mem ([] : List a) x -> P x := fun _ h => False.elim (List.not_mem_nil h)
private theorem mem_cons_f {a : Type} {P : a -> Prop} {hd : a} {tl : List a}
    (h1 : P hd) (h2 : forall x, Membership.mem tl x -> P x) :
    forall x, Membership.mem (hd :: tl) x -> P x := by
  intro x h; cases List.mem_cons.mp h with | inl e => rw [e]; exact h1 | inr ht => exact h2 x ht

noncomputable def reg_0 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t0)
theorem reg_0_seams : checkSeamsFuel reg_0 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_0_box : reg_0.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_0_tiles : checkAllTilesHybR3 reg_0 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t0_ok)
theorem reg_0_ok : checkCoverFuelHybR3 reg_0 xLo xHi yLo yHi false = true := cover_mk reg_0_box reg_0_tiles reg_0_seams

noncomputable def reg_1 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t1)
theorem reg_1_seams : checkSeamsFuel reg_1 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_1_box : reg_1.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_1_tiles : checkAllTilesHybR3 reg_1 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t1_ok)
theorem reg_1_ok : checkCoverFuelHybR3 reg_1 xLo xHi yLo yHi false = true := cover_mk reg_1_box reg_1_tiles reg_1_seams

noncomputable def reg_2 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t2)
theorem reg_2_seams : checkSeamsFuel reg_2 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_2_box : reg_2.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_2_tiles : checkAllTilesHybR3 reg_2 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t2_ok)
theorem reg_2_ok : checkCoverFuelHybR3 reg_2 xLo xHi yLo yHi false = true := cover_mk reg_2_box reg_2_tiles reg_2_seams

noncomputable def reg_3 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t3)
theorem reg_3_seams : checkSeamsFuel reg_3 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_3_box : reg_3.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_3_tiles : checkAllTilesHybR3 reg_3 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t3_ok)
theorem reg_3_ok : checkCoverFuelHybR3 reg_3 xLo xHi yLo yHi false = true := cover_mk reg_3_box reg_3_tiles reg_3_seams

noncomputable def reg_4 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t4)
theorem reg_4_seams : checkSeamsFuel reg_4 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_4_box : reg_4.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_4_tiles : checkAllTilesHybR3 reg_4 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t4_ok)
theorem reg_4_ok : checkCoverFuelHybR3 reg_4 xLo xHi yLo yHi false = true := cover_mk reg_4_box reg_4_tiles reg_4_seams

noncomputable def reg_5 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t5)
theorem reg_5_seams : checkSeamsFuel reg_5 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_5_box : reg_5.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_5_tiles : checkAllTilesHybR3 reg_5 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t5_ok)
theorem reg_5_ok : checkCoverFuelHybR3 reg_5 xLo xHi yLo yHi false = true := cover_mk reg_5_box reg_5_tiles reg_5_seams

noncomputable def reg_6 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t6)
theorem reg_6_seams : checkSeamsFuel reg_6 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_6_box : reg_6.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_6_tiles : checkAllTilesHybR3 reg_6 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t6_ok)
theorem reg_6_ok : checkCoverFuelHybR3 reg_6 xLo xHi yLo yHi false = true := cover_mk reg_6_box reg_6_tiles reg_6_seams

noncomputable def reg_7 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t7)
theorem reg_7_seams : checkSeamsFuel reg_7 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_7_box : reg_7.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_7_tiles : checkAllTilesHybR3 reg_7 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t7_ok)
theorem reg_7_ok : checkCoverFuelHybR3 reg_7 xLo xHi yLo yHi false = true := cover_mk reg_7_box reg_7_tiles reg_7_seams

noncomputable def reg_8 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t8)
theorem reg_8_seams : checkSeamsFuel reg_8 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_8_box : reg_8.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_8_tiles : checkAllTilesHybR3 reg_8 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t8_ok)
theorem reg_8_ok : checkCoverFuelHybR3 reg_8 xLo xHi yLo yHi false = true := cover_mk reg_8_box reg_8_tiles reg_8_seams

noncomputable def reg_9 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t9)
theorem reg_9_seams : checkSeamsFuel reg_9 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_9_box : reg_9.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_9_tiles : checkAllTilesHybR3 reg_9 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t9_ok)
theorem reg_9_ok : checkCoverFuelHybR3 reg_9 xLo xHi yLo yHi false = true := cover_mk reg_9_box reg_9_tiles reg_9_seams

noncomputable def reg_10 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t10)
theorem reg_10_seams : checkSeamsFuel reg_10 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_10_box : reg_10.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_10_tiles : checkAllTilesHybR3 reg_10 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t10_ok)
theorem reg_10_ok : checkCoverFuelHybR3 reg_10 xLo xHi yLo yHi false = true := cover_mk reg_10_box reg_10_tiles reg_10_seams

noncomputable def reg_11 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S000.t11)
theorem reg_11_seams : checkSeamsFuel reg_11 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_11_box : reg_11.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_11_tiles : checkAllTilesHybR3 reg_11 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S000.t11_ok)
theorem reg_11_ok : checkCoverFuelHybR3 reg_11 xLo xHi yLo yHi false = true := cover_mk reg_11_box reg_11_tiles reg_11_seams

noncomputable def reg_12 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t0)
theorem reg_12_seams : checkSeamsFuel reg_12 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_12_box : reg_12.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_12_tiles : checkAllTilesHybR3 reg_12 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t0_ok)
theorem reg_12_ok : checkCoverFuelHybR3 reg_12 xLo xHi yLo yHi false = true := cover_mk reg_12_box reg_12_tiles reg_12_seams

noncomputable def reg_13 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t1)
theorem reg_13_seams : checkSeamsFuel reg_13 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_13_box : reg_13.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_13_tiles : checkAllTilesHybR3 reg_13 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t1_ok)
theorem reg_13_ok : checkCoverFuelHybR3 reg_13 xLo xHi yLo yHi false = true := cover_mk reg_13_box reg_13_tiles reg_13_seams

noncomputable def reg_14 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t2)
theorem reg_14_seams : checkSeamsFuel reg_14 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_14_box : reg_14.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_14_tiles : checkAllTilesHybR3 reg_14 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t2_ok)
theorem reg_14_ok : checkCoverFuelHybR3 reg_14 xLo xHi yLo yHi false = true := cover_mk reg_14_box reg_14_tiles reg_14_seams

noncomputable def reg_15 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t3)
theorem reg_15_seams : checkSeamsFuel reg_15 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_15_box : reg_15.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_15_tiles : checkAllTilesHybR3 reg_15 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t3_ok)
theorem reg_15_ok : checkCoverFuelHybR3 reg_15 xLo xHi yLo yHi false = true := cover_mk reg_15_box reg_15_tiles reg_15_seams

noncomputable def reg_16 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t4)
theorem reg_16_seams : checkSeamsFuel reg_16 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_16_box : reg_16.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_16_tiles : checkAllTilesHybR3 reg_16 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t4_ok)
theorem reg_16_ok : checkCoverFuelHybR3 reg_16 xLo xHi yLo yHi false = true := cover_mk reg_16_box reg_16_tiles reg_16_seams

noncomputable def reg_17 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t5)
theorem reg_17_seams : checkSeamsFuel reg_17 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_17_box : reg_17.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_17_tiles : checkAllTilesHybR3 reg_17 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t5_ok)
theorem reg_17_ok : checkCoverFuelHybR3 reg_17 xLo xHi yLo yHi false = true := cover_mk reg_17_box reg_17_tiles reg_17_seams

noncomputable def reg_18 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t6)
theorem reg_18_seams : checkSeamsFuel reg_18 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_18_box : reg_18.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_18_tiles : checkAllTilesHybR3 reg_18 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t6_ok)
theorem reg_18_ok : checkCoverFuelHybR3 reg_18 xLo xHi yLo yHi false = true := cover_mk reg_18_box reg_18_tiles reg_18_seams

noncomputable def reg_19 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t7)
theorem reg_19_seams : checkSeamsFuel reg_19 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_19_box : reg_19.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_19_tiles : checkAllTilesHybR3 reg_19 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t7_ok)
theorem reg_19_ok : checkCoverFuelHybR3 reg_19 xLo xHi yLo yHi false = true := cover_mk reg_19_box reg_19_tiles reg_19_seams

noncomputable def reg_20 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t8)
theorem reg_20_seams : checkSeamsFuel reg_20 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_20_box : reg_20.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_20_tiles : checkAllTilesHybR3 reg_20 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t8_ok)
theorem reg_20_ok : checkCoverFuelHybR3 reg_20 xLo xHi yLo yHi false = true := cover_mk reg_20_box reg_20_tiles reg_20_seams

noncomputable def reg_21 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t9)
theorem reg_21_seams : checkSeamsFuel reg_21 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_21_box : reg_21.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_21_tiles : checkAllTilesHybR3 reg_21 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t9_ok)
theorem reg_21_ok : checkCoverFuelHybR3 reg_21 xLo xHi yLo yHi false = true := cover_mk reg_21_box reg_21_tiles reg_21_seams

noncomputable def reg_22 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t10)
theorem reg_22_seams : checkSeamsFuel reg_22 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_22_box : reg_22.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_22_tiles : checkAllTilesHybR3 reg_22 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t10_ok)
theorem reg_22_ok : checkCoverFuelHybR3 reg_22 xLo xHi yLo yHi false = true := cover_mk reg_22_box reg_22_tiles reg_22_seams

noncomputable def reg_23 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S001.t11)
theorem reg_23_seams : checkSeamsFuel reg_23 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_23_box : reg_23.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_23_tiles : checkAllTilesHybR3 reg_23 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S001.t11_ok)
theorem reg_23_ok : checkCoverFuelHybR3 reg_23 xLo xHi yLo yHi false = true := cover_mk reg_23_box reg_23_tiles reg_23_seams

noncomputable def reg_24 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t0)
theorem reg_24_seams : checkSeamsFuel reg_24 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_24_box : reg_24.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_24_tiles : checkAllTilesHybR3 reg_24 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t0_ok)
theorem reg_24_ok : checkCoverFuelHybR3 reg_24 xLo xHi yLo yHi false = true := cover_mk reg_24_box reg_24_tiles reg_24_seams

noncomputable def reg_25 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t1)
theorem reg_25_seams : checkSeamsFuel reg_25 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_25_box : reg_25.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_25_tiles : checkAllTilesHybR3 reg_25 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t1_ok)
theorem reg_25_ok : checkCoverFuelHybR3 reg_25 xLo xHi yLo yHi false = true := cover_mk reg_25_box reg_25_tiles reg_25_seams

noncomputable def reg_26 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t2)
theorem reg_26_seams : checkSeamsFuel reg_26 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_26_box : reg_26.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_26_tiles : checkAllTilesHybR3 reg_26 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t2_ok)
theorem reg_26_ok : checkCoverFuelHybR3 reg_26 xLo xHi yLo yHi false = true := cover_mk reg_26_box reg_26_tiles reg_26_seams

noncomputable def reg_27 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t3)
theorem reg_27_seams : checkSeamsFuel reg_27 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_27_box : reg_27.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_27_tiles : checkAllTilesHybR3 reg_27 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t3_ok)
theorem reg_27_ok : checkCoverFuelHybR3 reg_27 xLo xHi yLo yHi false = true := cover_mk reg_27_box reg_27_tiles reg_27_seams

noncomputable def reg_28 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t4)
theorem reg_28_seams : checkSeamsFuel reg_28 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_28_box : reg_28.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_28_tiles : checkAllTilesHybR3 reg_28 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t4_ok)
theorem reg_28_ok : checkCoverFuelHybR3 reg_28 xLo xHi yLo yHi false = true := cover_mk reg_28_box reg_28_tiles reg_28_seams

noncomputable def reg_29 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t5)
theorem reg_29_seams : checkSeamsFuel reg_29 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_29_box : reg_29.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_29_tiles : checkAllTilesHybR3 reg_29 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t5_ok)
theorem reg_29_ok : checkCoverFuelHybR3 reg_29 xLo xHi yLo yHi false = true := cover_mk reg_29_box reg_29_tiles reg_29_seams

noncomputable def reg_30 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t6)
theorem reg_30_seams : checkSeamsFuel reg_30 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_30_box : reg_30.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_30_tiles : checkAllTilesHybR3 reg_30 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t6_ok)
theorem reg_30_ok : checkCoverFuelHybR3 reg_30 xLo xHi yLo yHi false = true := cover_mk reg_30_box reg_30_tiles reg_30_seams

noncomputable def reg_31 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t7)
theorem reg_31_seams : checkSeamsFuel reg_31 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_31_box : reg_31.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_31_tiles : checkAllTilesHybR3 reg_31 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t7_ok)
theorem reg_31_ok : checkCoverFuelHybR3 reg_31 xLo xHi yLo yHi false = true := cover_mk reg_31_box reg_31_tiles reg_31_seams

noncomputable def reg_32 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t8)
theorem reg_32_seams : checkSeamsFuel reg_32 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_32_box : reg_32.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_32_tiles : checkAllTilesHybR3 reg_32 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t8_ok)
theorem reg_32_ok : checkCoverFuelHybR3 reg_32 xLo xHi yLo yHi false = true := cover_mk reg_32_box reg_32_tiles reg_32_seams

noncomputable def reg_33 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t9)
theorem reg_33_seams : checkSeamsFuel reg_33 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_33_box : reg_33.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_33_tiles : checkAllTilesHybR3 reg_33 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t9_ok)
theorem reg_33_ok : checkCoverFuelHybR3 reg_33 xLo xHi yLo yHi false = true := cover_mk reg_33_box reg_33_tiles reg_33_seams

noncomputable def reg_34 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t10)
theorem reg_34_seams : checkSeamsFuel reg_34 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_34_box : reg_34.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_34_tiles : checkAllTilesHybR3 reg_34 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t10_ok)
theorem reg_34_ok : checkCoverFuelHybR3 reg_34 xLo xHi yLo yHi false = true := cover_mk reg_34_box reg_34_tiles reg_34_seams

noncomputable def reg_35 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S002.t11)
theorem reg_35_seams : checkSeamsFuel reg_35 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_35_box : reg_35.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_35_tiles : checkAllTilesHybR3 reg_35 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S002.t11_ok)
theorem reg_35_ok : checkCoverFuelHybR3 reg_35 xLo xHi yLo yHi false = true := cover_mk reg_35_box reg_35_tiles reg_35_seams

noncomputable def reg_36 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t0)
theorem reg_36_seams : checkSeamsFuel reg_36 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_36_box : reg_36.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_36_tiles : checkAllTilesHybR3 reg_36 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t0_ok)
theorem reg_36_ok : checkCoverFuelHybR3 reg_36 xLo xHi yLo yHi false = true := cover_mk reg_36_box reg_36_tiles reg_36_seams

noncomputable def reg_37 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t1)
theorem reg_37_seams : checkSeamsFuel reg_37 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_37_box : reg_37.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_37_tiles : checkAllTilesHybR3 reg_37 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t1_ok)
theorem reg_37_ok : checkCoverFuelHybR3 reg_37 xLo xHi yLo yHi false = true := cover_mk reg_37_box reg_37_tiles reg_37_seams

noncomputable def reg_38 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t2)
theorem reg_38_seams : checkSeamsFuel reg_38 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_38_box : reg_38.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_38_tiles : checkAllTilesHybR3 reg_38 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t2_ok)
theorem reg_38_ok : checkCoverFuelHybR3 reg_38 xLo xHi yLo yHi false = true := cover_mk reg_38_box reg_38_tiles reg_38_seams

noncomputable def reg_39 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t3)
theorem reg_39_seams : checkSeamsFuel reg_39 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_39_box : reg_39.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_39_tiles : checkAllTilesHybR3 reg_39 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t3_ok)
theorem reg_39_ok : checkCoverFuelHybR3 reg_39 xLo xHi yLo yHi false = true := cover_mk reg_39_box reg_39_tiles reg_39_seams

noncomputable def reg_40 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t4)
theorem reg_40_seams : checkSeamsFuel reg_40 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_40_box : reg_40.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_40_tiles : checkAllTilesHybR3 reg_40 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t4_ok)
theorem reg_40_ok : checkCoverFuelHybR3 reg_40 xLo xHi yLo yHi false = true := cover_mk reg_40_box reg_40_tiles reg_40_seams

noncomputable def reg_41 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t5)
theorem reg_41_seams : checkSeamsFuel reg_41 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_41_box : reg_41.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_41_tiles : checkAllTilesHybR3 reg_41 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t5_ok)
theorem reg_41_ok : checkCoverFuelHybR3 reg_41 xLo xHi yLo yHi false = true := cover_mk reg_41_box reg_41_tiles reg_41_seams

noncomputable def reg_42 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t6)
theorem reg_42_seams : checkSeamsFuel reg_42 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_42_box : reg_42.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_42_tiles : checkAllTilesHybR3 reg_42 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t6_ok)
theorem reg_42_ok : checkCoverFuelHybR3 reg_42 xLo xHi yLo yHi false = true := cover_mk reg_42_box reg_42_tiles reg_42_seams

noncomputable def reg_43 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t7)
theorem reg_43_seams : checkSeamsFuel reg_43 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_43_box : reg_43.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_43_tiles : checkAllTilesHybR3 reg_43 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t7_ok)
theorem reg_43_ok : checkCoverFuelHybR3 reg_43 xLo xHi yLo yHi false = true := cover_mk reg_43_box reg_43_tiles reg_43_seams

noncomputable def reg_44 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t8)
theorem reg_44_seams : checkSeamsFuel reg_44 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_44_box : reg_44.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_44_tiles : checkAllTilesHybR3 reg_44 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t8_ok)
theorem reg_44_ok : checkCoverFuelHybR3 reg_44 xLo xHi yLo yHi false = true := cover_mk reg_44_box reg_44_tiles reg_44_seams

noncomputable def reg_45 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t9)
theorem reg_45_seams : checkSeamsFuel reg_45 xLo xHi yLo yHi = true := by decide +kernel
theorem reg_45_box : reg_45.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem reg_45_tiles : checkAllTilesHybR3 reg_45 false = true := (tiles_leaf_f AM1F_b12c0r51bb_S003.t9_ok)
theorem reg_45_ok : checkCoverFuelHybR3 reg_45 xLo xHi yLo yHi false = true := cover_mk reg_45_box reg_45_tiles reg_45_seams

noncomputable def sym_0 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t10)
theorem sym_0_seams : checkSeamsFuel sym_0 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_0_box : sym_0.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_0_tiles : checkAllTilesHybR3 sym_0 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S003.t10_ok AM1F_b12c0r51bb_S003.t10_nz)
theorem sym_0_ok : checkCoverFuelHybR3 sym_0 xLo xHi yLo yHi true = true := cover_mk sym_0_box sym_0_tiles sym_0_seams

noncomputable def sym_1 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S003.t11)
theorem sym_1_seams : checkSeamsFuel sym_1 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_1_box : sym_1.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_1_tiles : checkAllTilesHybR3 sym_1 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S003.t11_ok AM1F_b12c0r51bb_S003.t11_nz)
theorem sym_1_ok : checkCoverFuelHybR3 sym_1 xLo xHi yLo yHi true = true := cover_mk sym_1_box sym_1_tiles sym_1_seams

noncomputable def sym_2 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t0)
theorem sym_2_seams : checkSeamsFuel sym_2 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_2_box : sym_2.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_2_tiles : checkAllTilesHybR3 sym_2 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t0_ok AM1F_b12c0r51bb_S004.t0_nz)
theorem sym_2_ok : checkCoverFuelHybR3 sym_2 xLo xHi yLo yHi true = true := cover_mk sym_2_box sym_2_tiles sym_2_seams

noncomputable def sym_3 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t1)
theorem sym_3_seams : checkSeamsFuel sym_3 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_3_box : sym_3.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_3_tiles : checkAllTilesHybR3 sym_3 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t1_ok AM1F_b12c0r51bb_S004.t1_nz)
theorem sym_3_ok : checkCoverFuelHybR3 sym_3 xLo xHi yLo yHi true = true := cover_mk sym_3_box sym_3_tiles sym_3_seams

noncomputable def sym_4 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t2)
theorem sym_4_seams : checkSeamsFuel sym_4 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_4_box : sym_4.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_4_tiles : checkAllTilesHybR3 sym_4 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t2_ok AM1F_b12c0r51bb_S004.t2_nz)
theorem sym_4_ok : checkCoverFuelHybR3 sym_4 xLo xHi yLo yHi true = true := cover_mk sym_4_box sym_4_tiles sym_4_seams

noncomputable def sym_5 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t3)
theorem sym_5_seams : checkSeamsFuel sym_5 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_5_box : sym_5.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_5_tiles : checkAllTilesHybR3 sym_5 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t3_ok AM1F_b12c0r51bb_S004.t3_nz)
theorem sym_5_ok : checkCoverFuelHybR3 sym_5 xLo xHi yLo yHi true = true := cover_mk sym_5_box sym_5_tiles sym_5_seams

noncomputable def sym_6 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t4)
theorem sym_6_seams : checkSeamsFuel sym_6 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_6_box : sym_6.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_6_tiles : checkAllTilesHybR3 sym_6 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t4_ok AM1F_b12c0r51bb_S004.t4_nz)
theorem sym_6_ok : checkCoverFuelHybR3 sym_6 xLo xHi yLo yHi true = true := cover_mk sym_6_box sym_6_tiles sym_6_seams

noncomputable def sym_7 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t5)
theorem sym_7_seams : checkSeamsFuel sym_7 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_7_box : sym_7.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_7_tiles : checkAllTilesHybR3 sym_7 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t5_ok AM1F_b12c0r51bb_S004.t5_nz)
theorem sym_7_ok : checkCoverFuelHybR3 sym_7 xLo xHi yLo yHi true = true := cover_mk sym_7_box sym_7_tiles sym_7_seams

noncomputable def sym_8 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t6)
theorem sym_8_seams : checkSeamsFuel sym_8 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_8_box : sym_8.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_8_tiles : checkAllTilesHybR3 sym_8 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t6_ok AM1F_b12c0r51bb_S004.t6_nz)
theorem sym_8_ok : checkCoverFuelHybR3 sym_8 xLo xHi yLo yHi true = true := cover_mk sym_8_box sym_8_tiles sym_8_seams

noncomputable def sym_9 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t7)
theorem sym_9_seams : checkSeamsFuel sym_9 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_9_box : sym_9.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_9_tiles : checkAllTilesHybR3 sym_9 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t7_ok AM1F_b12c0r51bb_S004.t7_nz)
theorem sym_9_ok : checkCoverFuelHybR3 sym_9 xLo xHi yLo yHi true = true := cover_mk sym_9_box sym_9_tiles sym_9_seams

noncomputable def sym_10 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t8)
theorem sym_10_seams : checkSeamsFuel sym_10 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_10_box : sym_10.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_10_tiles : checkAllTilesHybR3 sym_10 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t8_ok AM1F_b12c0r51bb_S004.t8_nz)
theorem sym_10_ok : checkCoverFuelHybR3 sym_10 xLo xHi yLo yHi true = true := cover_mk sym_10_box sym_10_tiles sym_10_seams

noncomputable def sym_11 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t9)
theorem sym_11_seams : checkSeamsFuel sym_11 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_11_box : sym_11.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_11_tiles : checkAllTilesHybR3 sym_11 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t9_ok AM1F_b12c0r51bb_S004.t9_nz)
theorem sym_11_ok : checkCoverFuelHybR3 sym_11 xLo xHi yLo yHi true = true := cover_mk sym_11_box sym_11_tiles sym_11_seams

noncomputable def sym_12 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t10)
theorem sym_12_seams : checkSeamsFuel sym_12 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_12_box : sym_12.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_12_tiles : checkAllTilesHybR3 sym_12 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t10_ok AM1F_b12c0r51bb_S004.t10_nz)
theorem sym_12_ok : checkCoverFuelHybR3 sym_12 xLo xHi yLo yHi true = true := cover_mk sym_12_box sym_12_tiles sym_12_seams

noncomputable def sym_13 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S004.t11)
theorem sym_13_seams : checkSeamsFuel sym_13 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_13_box : sym_13.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_13_tiles : checkAllTilesHybR3 sym_13 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S004.t11_ok AM1F_b12c0r51bb_S004.t11_nz)
theorem sym_13_ok : checkCoverFuelHybR3 sym_13 xLo xHi yLo yHi true = true := cover_mk sym_13_box sym_13_tiles sym_13_seams

noncomputable def sym_14 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S005.t0)
theorem sym_14_seams : checkSeamsFuel sym_14 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_14_box : sym_14.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_14_tiles : checkAllTilesHybR3 sym_14 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S005.t0_ok AM1F_b12c0r51bb_S005.t0_nz)
theorem sym_14_ok : checkCoverFuelHybR3 sym_14 xLo xHi yLo yHi true = true := cover_mk sym_14_box sym_14_tiles sym_14_seams

noncomputable def sym_15 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.leaf AM1F_b12c0r51bb_S005.t1) (SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S005.t2) (SheetTree.leaf AM1F_b12c0r51bb_S005.t3)))
theorem sym_15_seams : checkSeamsFuel sym_15 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_15_box : sym_15.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_15_tiles : checkAllTilesHybR3 sym_15 true = true := (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S005.t1_ok AM1F_b12c0r51bb_S005.t1_nz) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S005.t2_ok AM1F_b12c0r51bb_S005.t2_nz) (tiles_leaf_t AM1F_b12c0r51bb_S005.t3_ok AM1F_b12c0r51bb_S005.t3_nz)))
theorem sym_15_ok : checkCoverFuelHybR3 sym_15 xLo xHi yLo yHi true = true := cover_mk sym_15_box sym_15_tiles sym_15_seams

noncomputable def sym_16 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S005.t4)
theorem sym_16_seams : checkSeamsFuel sym_16 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_16_box : sym_16.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_16_tiles : checkAllTilesHybR3 sym_16 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S005.t4_ok AM1F_b12c0r51bb_S005.t4_nz)
theorem sym_16_ok : checkCoverFuelHybR3 sym_16 xLo xHi yLo yHi true = true := cover_mk sym_16_box sym_16_tiles sym_16_seams

noncomputable def sym_17 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S005.t5)
theorem sym_17_seams : checkSeamsFuel sym_17 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_17_box : sym_17.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_17_tiles : checkAllTilesHybR3 sym_17 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S005.t5_ok AM1F_b12c0r51bb_S005.t5_nz)
theorem sym_17_ok : checkCoverFuelHybR3 sym_17 xLo xHi yLo yHi true = true := cover_mk sym_17_box sym_17_tiles sym_17_seams

noncomputable def sym_18 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S005.t6)
theorem sym_18_seams : checkSeamsFuel sym_18 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_18_box : sym_18.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_18_tiles : checkAllTilesHybR3 sym_18 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S005.t6_ok AM1F_b12c0r51bb_S005.t6_nz)
theorem sym_18_ok : checkCoverFuelHybR3 sym_18 xLo xHi yLo yHi true = true := cover_mk sym_18_box sym_18_tiles sym_18_seams

noncomputable def sym_19 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S005.t7)
theorem sym_19_seams : checkSeamsFuel sym_19 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_19_box : sym_19.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_19_tiles : checkAllTilesHybR3 sym_19 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S005.t7_ok AM1F_b12c0r51bb_S005.t7_nz)
theorem sym_19_ok : checkCoverFuelHybR3 sym_19 xLo xHi yLo yHi true = true := cover_mk sym_19_box sym_19_tiles sym_19_seams

noncomputable def sym_20 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S005.t8)
theorem sym_20_seams : checkSeamsFuel sym_20 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_20_box : sym_20.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_20_tiles : checkAllTilesHybR3 sym_20 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S005.t8_ok AM1F_b12c0r51bb_S005.t8_nz)
theorem sym_20_ok : checkCoverFuelHybR3 sym_20 xLo xHi yLo yHi true = true := cover_mk sym_20_box sym_20_tiles sym_20_seams

noncomputable def sym_21 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S005.t9)
theorem sym_21_seams : checkSeamsFuel sym_21 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_21_box : sym_21.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_21_tiles : checkAllTilesHybR3 sym_21 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S005.t9_ok AM1F_b12c0r51bb_S005.t9_nz)
theorem sym_21_ok : checkCoverFuelHybR3 sym_21 xLo xHi yLo yHi true = true := cover_mk sym_21_box sym_21_tiles sym_21_seams

noncomputable def sym_22 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S005.t10)
theorem sym_22_seams : checkSeamsFuel sym_22 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_22_box : sym_22.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_22_tiles : checkAllTilesHybR3 sym_22 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S005.t10_ok AM1F_b12c0r51bb_S005.t10_nz)
theorem sym_22_ok : checkCoverFuelHybR3 sym_22 xLo xHi yLo yHi true = true := cover_mk sym_22_box sym_22_tiles sym_22_seams

noncomputable def sym_23 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S005.t11)
theorem sym_23_seams : checkSeamsFuel sym_23 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_23_box : sym_23.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_23_tiles : checkAllTilesHybR3 sym_23 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S005.t11_ok AM1F_b12c0r51bb_S005.t11_nz)
theorem sym_23_ok : checkCoverFuelHybR3 sym_23 xLo xHi yLo yHi true = true := cover_mk sym_23_box sym_23_tiles sym_23_seams

noncomputable def sym_24 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t0)
theorem sym_24_seams : checkSeamsFuel sym_24 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_24_box : sym_24.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_24_tiles : checkAllTilesHybR3 sym_24 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t0_ok AM1F_b12c0r51bb_S006.t0_nz)
theorem sym_24_ok : checkCoverFuelHybR3 sym_24 xLo xHi yLo yHi true = true := cover_mk sym_24_box sym_24_tiles sym_24_seams

noncomputable def sym_25 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t1)
theorem sym_25_seams : checkSeamsFuel sym_25 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_25_box : sym_25.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_25_tiles : checkAllTilesHybR3 sym_25 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t1_ok AM1F_b12c0r51bb_S006.t1_nz)
theorem sym_25_ok : checkCoverFuelHybR3 sym_25 xLo xHi yLo yHi true = true := cover_mk sym_25_box sym_25_tiles sym_25_seams

noncomputable def sym_26 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t2)
theorem sym_26_seams : checkSeamsFuel sym_26 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_26_box : sym_26.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_26_tiles : checkAllTilesHybR3 sym_26 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t2_ok AM1F_b12c0r51bb_S006.t2_nz)
theorem sym_26_ok : checkCoverFuelHybR3 sym_26 xLo xHi yLo yHi true = true := cover_mk sym_26_box sym_26_tiles sym_26_seams

noncomputable def sym_27 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t3)
theorem sym_27_seams : checkSeamsFuel sym_27 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_27_box : sym_27.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_27_tiles : checkAllTilesHybR3 sym_27 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t3_ok AM1F_b12c0r51bb_S006.t3_nz)
theorem sym_27_ok : checkCoverFuelHybR3 sym_27 xLo xHi yLo yHi true = true := cover_mk sym_27_box sym_27_tiles sym_27_seams

noncomputable def sym_28 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t4)
theorem sym_28_seams : checkSeamsFuel sym_28 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_28_box : sym_28.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_28_tiles : checkAllTilesHybR3 sym_28 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t4_ok AM1F_b12c0r51bb_S006.t4_nz)
theorem sym_28_ok : checkCoverFuelHybR3 sym_28 xLo xHi yLo yHi true = true := cover_mk sym_28_box sym_28_tiles sym_28_seams

noncomputable def sym_29 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t5)
theorem sym_29_seams : checkSeamsFuel sym_29 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_29_box : sym_29.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_29_tiles : checkAllTilesHybR3 sym_29 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t5_ok AM1F_b12c0r51bb_S006.t5_nz)
theorem sym_29_ok : checkCoverFuelHybR3 sym_29 xLo xHi yLo yHi true = true := cover_mk sym_29_box sym_29_tiles sym_29_seams

noncomputable def sym_30 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t6)
theorem sym_30_seams : checkSeamsFuel sym_30 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_30_box : sym_30.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_30_tiles : checkAllTilesHybR3 sym_30 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t6_ok AM1F_b12c0r51bb_S006.t6_nz)
theorem sym_30_ok : checkCoverFuelHybR3 sym_30 xLo xHi yLo yHi true = true := cover_mk sym_30_box sym_30_tiles sym_30_seams

noncomputable def sym_31 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t7)
theorem sym_31_seams : checkSeamsFuel sym_31 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_31_box : sym_31.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_31_tiles : checkAllTilesHybR3 sym_31 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t7_ok AM1F_b12c0r51bb_S006.t7_nz)
theorem sym_31_ok : checkCoverFuelHybR3 sym_31 xLo xHi yLo yHi true = true := cover_mk sym_31_box sym_31_tiles sym_31_seams

noncomputable def sym_32 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t8)
theorem sym_32_seams : checkSeamsFuel sym_32 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_32_box : sym_32.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_32_tiles : checkAllTilesHybR3 sym_32 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t8_ok AM1F_b12c0r51bb_S006.t8_nz)
theorem sym_32_ok : checkCoverFuelHybR3 sym_32 xLo xHi yLo yHi true = true := cover_mk sym_32_box sym_32_tiles sym_32_seams

noncomputable def sym_33 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t9)
theorem sym_33_seams : checkSeamsFuel sym_33 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_33_box : sym_33.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_33_tiles : checkAllTilesHybR3 sym_33 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t9_ok AM1F_b12c0r51bb_S006.t9_nz)
theorem sym_33_ok : checkCoverFuelHybR3 sym_33 xLo xHi yLo yHi true = true := cover_mk sym_33_box sym_33_tiles sym_33_seams

noncomputable def sym_34 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t10)
theorem sym_34_seams : checkSeamsFuel sym_34 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_34_box : sym_34.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_34_tiles : checkAllTilesHybR3 sym_34 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t10_ok AM1F_b12c0r51bb_S006.t10_nz)
theorem sym_34_ok : checkCoverFuelHybR3 sym_34 xLo xHi yLo yHi true = true := cover_mk sym_34_box sym_34_tiles sym_34_seams

noncomputable def sym_35 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S006.t11)
theorem sym_35_seams : checkSeamsFuel sym_35 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_35_box : sym_35.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_35_tiles : checkAllTilesHybR3 sym_35 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S006.t11_ok AM1F_b12c0r51bb_S006.t11_nz)
theorem sym_35_ok : checkCoverFuelHybR3 sym_35 xLo xHi yLo yHi true = true := cover_mk sym_35_box sym_35_tiles sym_35_seams

noncomputable def sym_36 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S007.t0)
theorem sym_36_seams : checkSeamsFuel sym_36 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_36_box : sym_36.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_36_tiles : checkAllTilesHybR3 sym_36 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S007.t0_ok AM1F_b12c0r51bb_S007.t0_nz)
theorem sym_36_ok : checkCoverFuelHybR3 sym_36 xLo xHi yLo yHi true = true := cover_mk sym_36_box sym_36_tiles sym_36_seams

noncomputable def sym_37 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S007.t1)
theorem sym_37_seams : checkSeamsFuel sym_37 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_37_box : sym_37.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_37_tiles : checkAllTilesHybR3 sym_37 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S007.t1_ok AM1F_b12c0r51bb_S007.t1_nz)
theorem sym_37_ok : checkCoverFuelHybR3 sym_37 xLo xHi yLo yHi true = true := cover_mk sym_37_box sym_37_tiles sym_37_seams

noncomputable def sym_38 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S007.t2)
theorem sym_38_seams : checkSeamsFuel sym_38 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_38_box : sym_38.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_38_tiles : checkAllTilesHybR3 sym_38 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S007.t2_ok AM1F_b12c0r51bb_S007.t2_nz)
theorem sym_38_ok : checkCoverFuelHybR3 sym_38 xLo xHi yLo yHi true = true := cover_mk sym_38_box sym_38_tiles sym_38_seams

noncomputable def sym_39 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S007.t3)
theorem sym_39_seams : checkSeamsFuel sym_39 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_39_box : sym_39.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_39_tiles : checkAllTilesHybR3 sym_39 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S007.t3_ok AM1F_b12c0r51bb_S007.t3_nz)
theorem sym_39_ok : checkCoverFuelHybR3 sym_39 xLo xHi yLo yHi true = true := cover_mk sym_39_box sym_39_tiles sym_39_seams

noncomputable def sym_40 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S007.t4) (SheetTree.leaf AM1F_b12c0r51bb_S007.t5)) (SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S007.t6) (SheetTree.leaf AM1F_b12c0r51bb_S007.t7))) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S007.t8) (SheetTree.leaf AM1F_b12c0r51bb_S007.t9)) (SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S007.t10) (SheetTree.leaf AM1F_b12c0r51bb_S007.t11))))
theorem sym_40_seams : checkSeamsFuel sym_40 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_40_box : sym_40.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_40_tiles : checkAllTilesHybR3 sym_40 true = true := (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S007.t4_ok AM1F_b12c0r51bb_S007.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S007.t5_ok AM1F_b12c0r51bb_S007.t5_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S007.t6_ok AM1F_b12c0r51bb_S007.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S007.t7_ok AM1F_b12c0r51bb_S007.t7_nz))) (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S007.t8_ok AM1F_b12c0r51bb_S007.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S007.t9_ok AM1F_b12c0r51bb_S007.t9_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S007.t10_ok AM1F_b12c0r51bb_S007.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S007.t11_ok AM1F_b12c0r51bb_S007.t11_nz))))
theorem sym_40_ok : checkCoverFuelHybR3 sym_40 xLo xHi yLo yHi true = true := cover_mk sym_40_box sym_40_tiles sym_40_seams

noncomputable def sym_41 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S008.t0)
theorem sym_41_seams : checkSeamsFuel sym_41 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_41_box : sym_41.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_41_tiles : checkAllTilesHybR3 sym_41 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S008.t0_ok AM1F_b12c0r51bb_S008.t0_nz)
theorem sym_41_ok : checkCoverFuelHybR3 sym_41 xLo xHi yLo yHi true = true := cover_mk sym_41_box sym_41_tiles sym_41_seams

noncomputable def sym_42 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S008.t1)
theorem sym_42_seams : checkSeamsFuel sym_42 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_42_box : sym_42.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_42_tiles : checkAllTilesHybR3 sym_42 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S008.t1_ok AM1F_b12c0r51bb_S008.t1_nz)
theorem sym_42_ok : checkCoverFuelHybR3 sym_42 xLo xHi yLo yHi true = true := cover_mk sym_42_box sym_42_tiles sym_42_seams

noncomputable def sym_43 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S008.t2) (SheetTree.leaf AM1F_b12c0r51bb_S008.t3)) (SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S008.t4) (SheetTree.leaf AM1F_b12c0r51bb_S008.t5))) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S008.t6) (SheetTree.leaf AM1F_b12c0r51bb_S008.t7)) (SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S008.t8) (SheetTree.leaf AM1F_b12c0r51bb_S008.t9))))
theorem sym_43_seams : checkSeamsFuel sym_43 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_43_box : sym_43.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_43_tiles : checkAllTilesHybR3 sym_43 true = true := (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S008.t2_ok AM1F_b12c0r51bb_S008.t2_nz) (tiles_leaf_t AM1F_b12c0r51bb_S008.t3_ok AM1F_b12c0r51bb_S008.t3_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S008.t4_ok AM1F_b12c0r51bb_S008.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S008.t5_ok AM1F_b12c0r51bb_S008.t5_nz))) (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S008.t6_ok AM1F_b12c0r51bb_S008.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S008.t7_ok AM1F_b12c0r51bb_S008.t7_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S008.t8_ok AM1F_b12c0r51bb_S008.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S008.t9_ok AM1F_b12c0r51bb_S008.t9_nz))))
theorem sym_43_ok : checkCoverFuelHybR3 sym_43 xLo xHi yLo yHi true = true := cover_mk sym_43_box sym_43_tiles sym_43_seams

noncomputable def sym_44 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S008.t10) (SheetTree.leaf AM1F_b12c0r51bb_S008.t11)) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S009.t0) (SheetTree.leaf AM1F_b12c0r51bb_S009.t1)))
theorem sym_44_seams : checkSeamsFuel sym_44 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_44_box : sym_44.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_44_tiles : checkAllTilesHybR3 sym_44 true = true := (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S008.t10_ok AM1F_b12c0r51bb_S008.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S008.t11_ok AM1F_b12c0r51bb_S008.t11_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S009.t0_ok AM1F_b12c0r51bb_S009.t0_nz) (tiles_leaf_t AM1F_b12c0r51bb_S009.t1_ok AM1F_b12c0r51bb_S009.t1_nz)))
theorem sym_44_ok : checkCoverFuelHybR3 sym_44 xLo xHi yLo yHi true = true := cover_mk sym_44_box sym_44_tiles sym_44_seams

noncomputable def sym_45 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S009.t2)
theorem sym_45_seams : checkSeamsFuel sym_45 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_45_box : sym_45.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_45_tiles : checkAllTilesHybR3 sym_45 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S009.t2_ok AM1F_b12c0r51bb_S009.t2_nz)
theorem sym_45_ok : checkCoverFuelHybR3 sym_45 xLo xHi yLo yHi true = true := cover_mk sym_45_box sym_45_tiles sym_45_seams

noncomputable def sym_46 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S009.t3)
theorem sym_46_seams : checkSeamsFuel sym_46 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_46_box : sym_46.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_46_tiles : checkAllTilesHybR3 sym_46 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S009.t3_ok AM1F_b12c0r51bb_S009.t3_nz)
theorem sym_46_ok : checkCoverFuelHybR3 sym_46 xLo xHi yLo yHi true = true := cover_mk sym_46_box sym_46_tiles sym_46_seams

noncomputable def sym_47 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S009.t4)
theorem sym_47_seams : checkSeamsFuel sym_47 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_47_box : sym_47.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_47_tiles : checkAllTilesHybR3 sym_47 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S009.t4_ok AM1F_b12c0r51bb_S009.t4_nz)
theorem sym_47_ok : checkCoverFuelHybR3 sym_47 xLo xHi yLo yHi true = true := cover_mk sym_47_box sym_47_tiles sym_47_seams

noncomputable def sym_48 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S009.t5)
theorem sym_48_seams : checkSeamsFuel sym_48 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_48_box : sym_48.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_48_tiles : checkAllTilesHybR3 sym_48 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S009.t5_ok AM1F_b12c0r51bb_S009.t5_nz)
theorem sym_48_ok : checkCoverFuelHybR3 sym_48 xLo xHi yLo yHi true = true := cover_mk sym_48_box sym_48_tiles sym_48_seams

noncomputable def sym_49 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S009.t6)
theorem sym_49_seams : checkSeamsFuel sym_49 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_49_box : sym_49.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_49_tiles : checkAllTilesHybR3 sym_49 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S009.t6_ok AM1F_b12c0r51bb_S009.t6_nz)
theorem sym_49_ok : checkCoverFuelHybR3 sym_49 xLo xHi yLo yHi true = true := cover_mk sym_49_box sym_49_tiles sym_49_seams

noncomputable def sym_50 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.splitY (1352957997342153353723904) (SheetTree.splitY (1351777405721435942420480) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S009.t7) (SheetTree.leaf AM1F_b12c0r51bb_S009.t8)) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S009.t9) (SheetTree.leaf AM1F_b12c0r51bb_S009.t10))) (SheetTree.splitY (1354138588962870765027328) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S009.t11) (SheetTree.leaf AM1F_b12c0r51bb_S010.t0)) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S010.t1) (SheetTree.leaf AM1F_b12c0r51bb_S010.t2)))) (SheetTree.splitY (1357680363825022998937600) (SheetTree.splitY (1356499772204305587634176) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S010.t3) (SheetTree.leaf AM1F_b12c0r51bb_S010.t4)) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S010.t5) (SheetTree.leaf AM1F_b12c0r51bb_S010.t6))) (SheetTree.splitY (1358860955445740410241024) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S010.t7) (SheetTree.leaf AM1F_b12c0r51bb_S010.t8)) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S010.t9) (SheetTree.leaf AM1F_b12c0r51bb_S010.t10)))))
theorem sym_50_seams : checkSeamsFuel sym_50 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_50_box : sym_50.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_50_tiles : checkAllTilesHybR3 sym_50 true = true := (tiles_sy (tiles_sy (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S009.t7_ok AM1F_b12c0r51bb_S009.t7_nz) (tiles_leaf_t AM1F_b12c0r51bb_S009.t8_ok AM1F_b12c0r51bb_S009.t8_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S009.t9_ok AM1F_b12c0r51bb_S009.t9_nz) (tiles_leaf_t AM1F_b12c0r51bb_S009.t10_ok AM1F_b12c0r51bb_S009.t10_nz))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S009.t11_ok AM1F_b12c0r51bb_S009.t11_nz) (tiles_leaf_t AM1F_b12c0r51bb_S010.t0_ok AM1F_b12c0r51bb_S010.t0_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S010.t1_ok AM1F_b12c0r51bb_S010.t1_nz) (tiles_leaf_t AM1F_b12c0r51bb_S010.t2_ok AM1F_b12c0r51bb_S010.t2_nz)))) (tiles_sy (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S010.t3_ok AM1F_b12c0r51bb_S010.t3_nz) (tiles_leaf_t AM1F_b12c0r51bb_S010.t4_ok AM1F_b12c0r51bb_S010.t4_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S010.t5_ok AM1F_b12c0r51bb_S010.t5_nz) (tiles_leaf_t AM1F_b12c0r51bb_S010.t6_ok AM1F_b12c0r51bb_S010.t6_nz))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S010.t7_ok AM1F_b12c0r51bb_S010.t7_nz) (tiles_leaf_t AM1F_b12c0r51bb_S010.t8_ok AM1F_b12c0r51bb_S010.t8_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S010.t9_ok AM1F_b12c0r51bb_S010.t9_nz) (tiles_leaf_t AM1F_b12c0r51bb_S010.t10_ok AM1F_b12c0r51bb_S010.t10_nz)))))
theorem sym_50_ok : checkCoverFuelHybR3 sym_50 xLo xHi yLo yHi true = true := cover_mk sym_50_box sym_50_tiles sym_50_seams

noncomputable def sym_51 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S010.t11)
theorem sym_51_seams : checkSeamsFuel sym_51 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_51_box : sym_51.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_51_tiles : checkAllTilesHybR3 sym_51 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S010.t11_ok AM1F_b12c0r51bb_S010.t11_nz)
theorem sym_51_ok : checkCoverFuelHybR3 sym_51 xLo xHi yLo yHi true = true := cover_mk sym_51_box sym_51_tiles sym_51_seams

noncomputable def sym_52 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t0)
theorem sym_52_seams : checkSeamsFuel sym_52 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_52_box : sym_52.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_52_tiles : checkAllTilesHybR3 sym_52 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t0_ok AM1F_b12c0r51bb_S011.t0_nz)
theorem sym_52_ok : checkCoverFuelHybR3 sym_52 xLo xHi yLo yHi true = true := cover_mk sym_52_box sym_52_tiles sym_52_seams

noncomputable def sym_53 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t1)
theorem sym_53_seams : checkSeamsFuel sym_53 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_53_box : sym_53.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_53_tiles : checkAllTilesHybR3 sym_53 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t1_ok AM1F_b12c0r51bb_S011.t1_nz)
theorem sym_53_ok : checkCoverFuelHybR3 sym_53 xLo xHi yLo yHi true = true := cover_mk sym_53_box sym_53_tiles sym_53_seams

noncomputable def sym_54 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t2)
theorem sym_54_seams : checkSeamsFuel sym_54 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_54_box : sym_54.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_54_tiles : checkAllTilesHybR3 sym_54 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t2_ok AM1F_b12c0r51bb_S011.t2_nz)
theorem sym_54_ok : checkCoverFuelHybR3 sym_54 xLo xHi yLo yHi true = true := cover_mk sym_54_box sym_54_tiles sym_54_seams

noncomputable def sym_55 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t3)
theorem sym_55_seams : checkSeamsFuel sym_55 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_55_box : sym_55.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_55_tiles : checkAllTilesHybR3 sym_55 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t3_ok AM1F_b12c0r51bb_S011.t3_nz)
theorem sym_55_ok : checkCoverFuelHybR3 sym_55 xLo xHi yLo yHi true = true := cover_mk sym_55_box sym_55_tiles sym_55_seams

noncomputable def sym_56 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t4)
theorem sym_56_seams : checkSeamsFuel sym_56 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_56_box : sym_56.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_56_tiles : checkAllTilesHybR3 sym_56 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t4_ok AM1F_b12c0r51bb_S011.t4_nz)
theorem sym_56_ok : checkCoverFuelHybR3 sym_56 xLo xHi yLo yHi true = true := cover_mk sym_56_box sym_56_tiles sym_56_seams

noncomputable def sym_57 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t5)
theorem sym_57_seams : checkSeamsFuel sym_57 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_57_box : sym_57.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_57_tiles : checkAllTilesHybR3 sym_57 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t5_ok AM1F_b12c0r51bb_S011.t5_nz)
theorem sym_57_ok : checkCoverFuelHybR3 sym_57 xLo xHi yLo yHi true = true := cover_mk sym_57_box sym_57_tiles sym_57_seams

noncomputable def sym_58 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t6)
theorem sym_58_seams : checkSeamsFuel sym_58 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_58_box : sym_58.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_58_tiles : checkAllTilesHybR3 sym_58 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t6_ok AM1F_b12c0r51bb_S011.t6_nz)
theorem sym_58_ok : checkCoverFuelHybR3 sym_58 xLo xHi yLo yHi true = true := cover_mk sym_58_box sym_58_tiles sym_58_seams

noncomputable def sym_59 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t7)
theorem sym_59_seams : checkSeamsFuel sym_59 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_59_box : sym_59.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_59_tiles : checkAllTilesHybR3 sym_59 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t7_ok AM1F_b12c0r51bb_S011.t7_nz)
theorem sym_59_ok : checkCoverFuelHybR3 sym_59 xLo xHi yLo yHi true = true := cover_mk sym_59_box sym_59_tiles sym_59_seams

noncomputable def sym_60 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t8)
theorem sym_60_seams : checkSeamsFuel sym_60 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_60_box : sym_60.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_60_tiles : checkAllTilesHybR3 sym_60 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t8_ok AM1F_b12c0r51bb_S011.t8_nz)
theorem sym_60_ok : checkCoverFuelHybR3 sym_60 xLo xHi yLo yHi true = true := cover_mk sym_60_box sym_60_tiles sym_60_seams

noncomputable def sym_61 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t9)
theorem sym_61_seams : checkSeamsFuel sym_61 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_61_box : sym_61.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_61_tiles : checkAllTilesHybR3 sym_61 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t9_ok AM1F_b12c0r51bb_S011.t9_nz)
theorem sym_61_ok : checkCoverFuelHybR3 sym_61 xLo xHi yLo yHi true = true := cover_mk sym_61_box sym_61_tiles sym_61_seams

noncomputable def sym_62 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t10)
theorem sym_62_seams : checkSeamsFuel sym_62 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_62_box : sym_62.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_62_tiles : checkAllTilesHybR3 sym_62 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t10_ok AM1F_b12c0r51bb_S011.t10_nz)
theorem sym_62_ok : checkCoverFuelHybR3 sym_62 xLo xHi yLo yHi true = true := cover_mk sym_62_box sym_62_tiles sym_62_seams

noncomputable def sym_63 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S011.t11)
theorem sym_63_seams : checkSeamsFuel sym_63 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_63_box : sym_63.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_63_tiles : checkAllTilesHybR3 sym_63 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S011.t11_ok AM1F_b12c0r51bb_S011.t11_nz)
theorem sym_63_ok : checkCoverFuelHybR3 sym_63 xLo xHi yLo yHi true = true := cover_mk sym_63_box sym_63_tiles sym_63_seams

noncomputable def sym_64 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S012.t0)
theorem sym_64_seams : checkSeamsFuel sym_64 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_64_box : sym_64.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_64_tiles : checkAllTilesHybR3 sym_64 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S012.t0_ok AM1F_b12c0r51bb_S012.t0_nz)
theorem sym_64_ok : checkCoverFuelHybR3 sym_64 xLo xHi yLo yHi true = true := cover_mk sym_64_box sym_64_tiles sym_64_seams

noncomputable def sym_65 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S012.t1)
theorem sym_65_seams : checkSeamsFuel sym_65 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_65_box : sym_65.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_65_tiles : checkAllTilesHybR3 sym_65 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S012.t1_ok AM1F_b12c0r51bb_S012.t1_nz)
theorem sym_65_ok : checkCoverFuelHybR3 sym_65 xLo xHi yLo yHi true = true := cover_mk sym_65_box sym_65_tiles sym_65_seams

noncomputable def sym_66 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S012.t2)
theorem sym_66_seams : checkSeamsFuel sym_66 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_66_box : sym_66.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_66_tiles : checkAllTilesHybR3 sym_66 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S012.t2_ok AM1F_b12c0r51bb_S012.t2_nz)
theorem sym_66_ok : checkCoverFuelHybR3 sym_66 xLo xHi yLo yHi true = true := cover_mk sym_66_box sym_66_tiles sym_66_seams

noncomputable def sym_67 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S012.t3)
theorem sym_67_seams : checkSeamsFuel sym_67 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_67_box : sym_67.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_67_tiles : checkAllTilesHybR3 sym_67 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S012.t3_ok AM1F_b12c0r51bb_S012.t3_nz)
theorem sym_67_ok : checkCoverFuelHybR3 sym_67 xLo xHi yLo yHi true = true := cover_mk sym_67_box sym_67_tiles sym_67_seams

noncomputable def sym_68 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S012.t4)
theorem sym_68_seams : checkSeamsFuel sym_68 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_68_box : sym_68.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_68_tiles : checkAllTilesHybR3 sym_68 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S012.t4_ok AM1F_b12c0r51bb_S012.t4_nz)
theorem sym_68_ok : checkCoverFuelHybR3 sym_68 xLo xHi yLo yHi true = true := cover_mk sym_68_box sym_68_tiles sym_68_seams

noncomputable def sym_69 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S012.t5)
theorem sym_69_seams : checkSeamsFuel sym_69 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_69_box : sym_69.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_69_tiles : checkAllTilesHybR3 sym_69 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S012.t5_ok AM1F_b12c0r51bb_S012.t5_nz)
theorem sym_69_ok : checkCoverFuelHybR3 sym_69 xLo xHi yLo yHi true = true := cover_mk sym_69_box sym_69_tiles sym_69_seams

noncomputable def sym_70_n6 : SheetTree := SheetTree.splitX (73786976294838206464) (SheetTree.leaf AM1F_b12c0r51bb_S012.t6) (SheetTree.leaf AM1F_b12c0r51bb_S012.t7)
theorem sym_70_n6_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S012.t6)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S012.t7)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S012.t6)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S012.t7)).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_70_n7 : SheetTree := SheetTree.splitX (73786976294838206464) (SheetTree.leaf AM1F_b12c0r51bb_S012.t8) (SheetTree.leaf AM1F_b12c0r51bb_S012.t9)
theorem sym_70_n7_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S012.t8)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S012.t9)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S012.t8)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S012.t9)).leftEdge (1355319180583588176330752) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n5 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_70_n6 sym_70_n7
theorem sym_70_n5_s : checkSeamStripYFuel ((sym_70_n6).topEdge.length + (sym_70_n7).botEdge.length + 1) (sym_70_n6).topEdge (sym_70_n7).botEdge (0) (147573952589676412928) = true := by decide +kernel
noncomputable def sym_70_n10 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S012.t11) (SheetTree.leaf AM1F_b12c0r51bb_S013.t0)
theorem sym_70_n10_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S012.t11)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S013.t0)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S012.t11)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S013.t0)).botEdge (221360928884514619392) (295147905179352825856) = true := by decide +kernel
noncomputable def sym_70_n9 : SheetTree := SheetTree.splitX (221360928884514619392) (SheetTree.leaf AM1F_b12c0r51bb_S012.t10) sym_70_n10
theorem sym_70_n9_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S012.t10)).rightEdge.length + (sym_70_n10).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S012.t10)).rightEdge (sym_70_n10).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_70_n12 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S013.t2) (SheetTree.leaf AM1F_b12c0r51bb_S013.t3)
theorem sym_70_n12_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S013.t2)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S013.t3)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S013.t2)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S013.t3)).botEdge (221360928884514619392) (295147905179352825856) = true := by decide +kernel
noncomputable def sym_70_n11 : SheetTree := SheetTree.splitX (221360928884514619392) (SheetTree.leaf AM1F_b12c0r51bb_S013.t1) sym_70_n12
theorem sym_70_n11_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S013.t1)).rightEdge.length + (sym_70_n12).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S013.t1)).rightEdge (sym_70_n12).leftEdge (1355319180583588176330752) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n8 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_70_n9 sym_70_n11
theorem sym_70_n8_s : checkSeamStripYFuel ((sym_70_n9).topEdge.length + (sym_70_n11).botEdge.length + 1) (sym_70_n9).topEdge (sym_70_n11).botEdge (147573952589676412928) (295147905179352825856) = true := by decide +kernel
noncomputable def sym_70_n4 : SheetTree := SheetTree.splitX (147573952589676412928) sym_70_n5 sym_70_n8
theorem sym_70_n4_s : checkSeamStripXFuel ((sym_70_n5).rightEdge.length + (sym_70_n8).leftEdge.length + 1) (sym_70_n5).rightEdge (sym_70_n8).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n16 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S013.t4) (SheetTree.leaf AM1F_b12c0r51bb_S013.t5)
theorem sym_70_n16_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S013.t4)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S013.t5)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S013.t4)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S013.t5)).botEdge (295147905179352825856) (368934881474191032320) = true := by decide +kernel
noncomputable def sym_70_n17 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S013.t6) (SheetTree.leaf AM1F_b12c0r51bb_S013.t7)
theorem sym_70_n17_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S013.t6)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S013.t7)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S013.t6)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S013.t7)).botEdge (368934881474191032320) (442721857769029238784) = true := by decide +kernel
noncomputable def sym_70_n15 : SheetTree := SheetTree.splitX (368934881474191032320) sym_70_n16 sym_70_n17
theorem sym_70_n15_s : checkSeamStripXFuel ((sym_70_n16).rightEdge.length + (sym_70_n17).leftEdge.length + 1) (sym_70_n16).rightEdge (sym_70_n17).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_70_n19 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S013.t8) (SheetTree.leaf AM1F_b12c0r51bb_S013.t9)
theorem sym_70_n19_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S013.t8)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S013.t9)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S013.t8)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S013.t9)).botEdge (295147905179352825856) (368934881474191032320) = true := by decide +kernel
noncomputable def sym_70_n21 : SheetTree := SheetTree.splitX (405828369621610135552) (SheetTree.leaf AM1F_b12c0r51bb_S013.t11) (SheetTree.leaf AM1F_b12c0r51bb_S014.t0)
theorem sym_70_n21_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S013.t11)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S014.t0)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S013.t11)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S014.t0)).leftEdge (1357680363825022998937600) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n20 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S013.t10) sym_70_n21
theorem sym_70_n20_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S013.t10)).topEdge.length + (sym_70_n21).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S013.t10)).topEdge (sym_70_n21).botEdge (368934881474191032320) (442721857769029238784) = true := by decide +kernel
noncomputable def sym_70_n18 : SheetTree := SheetTree.splitX (368934881474191032320) sym_70_n19 sym_70_n20
theorem sym_70_n18_s : checkSeamStripXFuel ((sym_70_n19).rightEdge.length + (sym_70_n20).leftEdge.length + 1) (sym_70_n19).rightEdge (sym_70_n20).leftEdge (1355319180583588176330752) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n14 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_70_n15 sym_70_n18
theorem sym_70_n14_s : checkSeamStripYFuel ((sym_70_n15).topEdge.length + (sym_70_n18).botEdge.length + 1) (sym_70_n15).topEdge (sym_70_n18).botEdge (295147905179352825856) (442721857769029238784) = true := by decide +kernel
noncomputable def sym_70_n24 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S014.t1) (SheetTree.leaf AM1F_b12c0r51bb_S014.t2)
theorem sym_70_n24_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S014.t1)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S014.t2)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S014.t1)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S014.t2)).botEdge (442721857769029238784) (516508834063867445248) = true := by decide +kernel
noncomputable def sym_70_n25 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S014.t3) (SheetTree.leaf AM1F_b12c0r51bb_S014.t4)
theorem sym_70_n25_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S014.t3)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S014.t4)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S014.t3)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S014.t4)).botEdge (516508834063867445248) (590295810358705651712) = true := by decide +kernel
noncomputable def sym_70_n23 : SheetTree := SheetTree.splitX (516508834063867445248) sym_70_n24 sym_70_n25
theorem sym_70_n23_s : checkSeamStripXFuel ((sym_70_n24).rightEdge.length + (sym_70_n25).leftEdge.length + 1) (sym_70_n24).rightEdge (sym_70_n25).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_70_n28 : SheetTree := SheetTree.splitX (479615345916448342016) (SheetTree.leaf AM1F_b12c0r51bb_S014.t6) (SheetTree.leaf AM1F_b12c0r51bb_S014.t7)
theorem sym_70_n28_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S014.t6)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S014.t7)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S014.t6)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S014.t7)).leftEdge (1357680363825022998937600) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n27 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S014.t5) sym_70_n28
theorem sym_70_n27_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S014.t5)).topEdge.length + (sym_70_n28).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S014.t5)).topEdge (sym_70_n28).botEdge (442721857769029238784) (516508834063867445248) = true := by decide +kernel
noncomputable def sym_70_n30 : SheetTree := SheetTree.splitX (553402322211286548480) (SheetTree.leaf AM1F_b12c0r51bb_S014.t9) (SheetTree.leaf AM1F_b12c0r51bb_S014.t10)
theorem sym_70_n30_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S014.t9)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S014.t10)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S014.t9)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S014.t10)).leftEdge (1357680363825022998937600) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n29 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S014.t8) sym_70_n30
theorem sym_70_n29_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S014.t8)).topEdge.length + (sym_70_n30).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S014.t8)).topEdge (sym_70_n30).botEdge (516508834063867445248) (590295810358705651712) = true := by decide +kernel
noncomputable def sym_70_n26 : SheetTree := SheetTree.splitX (516508834063867445248) sym_70_n27 sym_70_n29
theorem sym_70_n26_s : checkSeamStripXFuel ((sym_70_n27).rightEdge.length + (sym_70_n29).leftEdge.length + 1) (sym_70_n27).rightEdge (sym_70_n29).leftEdge (1355319180583588176330752) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n22 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_70_n23 sym_70_n26
theorem sym_70_n22_s : checkSeamStripYFuel ((sym_70_n23).topEdge.length + (sym_70_n26).botEdge.length + 1) (sym_70_n23).topEdge (sym_70_n26).botEdge (442721857769029238784) (590295810358705651712) = true := by decide +kernel
noncomputable def sym_70_n13 : SheetTree := SheetTree.splitX (442721857769029238784) sym_70_n14 sym_70_n22
theorem sym_70_n13_s : checkSeamStripXFuel ((sym_70_n14).rightEdge.length + (sym_70_n22).leftEdge.length + 1) (sym_70_n14).rightEdge (sym_70_n22).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n3 : SheetTree := SheetTree.splitX (295147905179352825856) sym_70_n4 sym_70_n13
theorem sym_70_n3_s : checkSeamStripXFuel ((sym_70_n4).rightEdge.length + (sym_70_n13).leftEdge.length + 1) (sym_70_n4).rightEdge (sym_70_n13).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n34 : SheetTree := SheetTree.splitX (664082786653543858176) (SheetTree.leaf AM1F_b12c0r51bb_S014.t11) (SheetTree.leaf AM1F_b12c0r51bb_S015.t0)
theorem sym_70_n34_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S014.t11)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S015.t0)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S014.t11)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S015.t0)).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_70_n36 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S015.t1) (SheetTree.leaf AM1F_b12c0r51bb_S015.t2)
theorem sym_70_n36_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S015.t1)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S015.t2)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S015.t1)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S015.t2)).botEdge (590295810358705651712) (664082786653543858176) = true := by decide +kernel
noncomputable def sym_70_n37 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S015.t3) (SheetTree.leaf AM1F_b12c0r51bb_S015.t4)
theorem sym_70_n37_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S015.t3)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S015.t4)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S015.t3)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S015.t4)).botEdge (664082786653543858176) (737869762948382064640) = true := by decide +kernel
noncomputable def sym_70_n35 : SheetTree := SheetTree.splitX (664082786653543858176) sym_70_n36 sym_70_n37
theorem sym_70_n35_s : checkSeamStripXFuel ((sym_70_n36).rightEdge.length + (sym_70_n37).leftEdge.length + 1) (sym_70_n36).rightEdge (sym_70_n37).leftEdge (1355319180583588176330752) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n33 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_70_n34 sym_70_n35
theorem sym_70_n33_s : checkSeamStripYFuel ((sym_70_n34).topEdge.length + (sym_70_n35).botEdge.length + 1) (sym_70_n34).topEdge (sym_70_n35).botEdge (590295810358705651712) (737869762948382064640) = true := by decide +kernel
noncomputable def sym_70_n39 : SheetTree := SheetTree.splitX (811656739243220271104) (SheetTree.leaf AM1F_b12c0r51bb_S015.t5) (SheetTree.leaf AM1F_b12c0r51bb_S015.t6)
theorem sym_70_n39_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S015.t5)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S015.t6)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S015.t5)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S015.t6)).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_70_n40 : SheetTree := SheetTree.splitX (811656739243220271104) (SheetTree.leaf AM1F_b12c0r51bb_S015.t7) (SheetTree.leaf AM1F_b12c0r51bb_S015.t8)
theorem sym_70_n40_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S015.t7)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S015.t8)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S015.t7)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S015.t8)).leftEdge (1355319180583588176330752) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n38 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_70_n39 sym_70_n40
theorem sym_70_n38_s : checkSeamStripYFuel ((sym_70_n39).topEdge.length + (sym_70_n40).botEdge.length + 1) (sym_70_n39).topEdge (sym_70_n40).botEdge (737869762948382064640) (885443715538058477568) = true := by decide +kernel
noncomputable def sym_70_n32 : SheetTree := SheetTree.splitX (737869762948382064640) sym_70_n33 sym_70_n38
theorem sym_70_n32_s : checkSeamStripXFuel ((sym_70_n33).rightEdge.length + (sym_70_n38).leftEdge.length + 1) (sym_70_n33).rightEdge (sym_70_n38).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n42 : SheetTree := SheetTree.splitY (1355319180583588176330752) (SheetTree.leaf AM1F_b12c0r51bb_S015.t9) (SheetTree.leaf AM1F_b12c0r51bb_S015.t10)
theorem sym_70_n42_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S015.t9)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S015.t10)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S015.t9)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S015.t10)).botEdge (885443715538058477568) (1033017668127734890496) = true := by decide +kernel
noncomputable def sym_70_n43 : SheetTree := SheetTree.splitY (1355319180583588176330752) (SheetTree.leaf AM1F_b12c0r51bb_S015.t11) (SheetTree.leaf AM1F_b12c0r51bb_S016.t0)
theorem sym_70_n43_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S015.t11)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S016.t0)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S015.t11)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S016.t0)).botEdge (1033017668127734890496) (1180591620717411303424) = true := by decide +kernel
noncomputable def sym_70_n41 : SheetTree := SheetTree.splitX (1033017668127734890496) sym_70_n42 sym_70_n43
theorem sym_70_n41_s : checkSeamStripXFuel ((sym_70_n42).rightEdge.length + (sym_70_n43).leftEdge.length + 1) (sym_70_n42).rightEdge (sym_70_n43).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n31 : SheetTree := SheetTree.splitX (885443715538058477568) sym_70_n32 sym_70_n41
theorem sym_70_n31_s : checkSeamStripXFuel ((sym_70_n32).rightEdge.length + (sym_70_n41).leftEdge.length + 1) (sym_70_n32).rightEdge (sym_70_n41).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n2 : SheetTree := SheetTree.splitX (590295810358705651712) sym_70_n3 sym_70_n31
theorem sym_70_n2_s : checkSeamStripXFuel ((sym_70_n3).rightEdge.length + (sym_70_n31).leftEdge.length + 1) (sym_70_n3).rightEdge (sym_70_n31).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n46 : SheetTree := SheetTree.splitX (1328165573307087716352) (SheetTree.leaf AM1F_b12c0r51bb_S016.t1) (SheetTree.leaf AM1F_b12c0r51bb_S016.t2)
theorem sym_70_n46_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S016.t1)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S016.t2)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S016.t1)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S016.t2)).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n45 : SheetTree := SheetTree.splitX (1475739525896764129280) sym_70_n46 (SheetTree.leaf AM1F_b12c0r51bb_S016.t3)
theorem sym_70_n45_s : checkSeamStripXFuel ((sym_70_n46).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S016.t3)).leftEdge.length + 1) (sym_70_n46).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S016.t3)).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n47 : SheetTree := SheetTree.splitX (2066035336255469780992) (SheetTree.leaf AM1F_b12c0r51bb_S016.t4) (SheetTree.leaf AM1F_b12c0r51bb_S016.t5)
theorem sym_70_n47_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S016.t4)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S016.t5)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S016.t4)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S016.t5)).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n44 : SheetTree := SheetTree.splitX (1770887431076116955136) sym_70_n45 sym_70_n47
theorem sym_70_n44_s : checkSeamStripXFuel ((sym_70_n45).rightEdge.length + (sym_70_n47).leftEdge.length + 1) (sym_70_n45).rightEdge (sym_70_n47).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n1 : SheetTree := SheetTree.splitX (1180591620717411303424) sym_70_n2 sym_70_n44
theorem sym_70_n1_s : checkSeamStripXFuel ((sym_70_n2).rightEdge.length + (sym_70_n44).leftEdge.length + 1) (sym_70_n2).rightEdge (sym_70_n44).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n49 : SheetTree := SheetTree.splitX (2951479051793528258560) (SheetTree.leaf AM1F_b12c0r51bb_S016.t6) (SheetTree.leaf AM1F_b12c0r51bb_S016.t7)
theorem sym_70_n49_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S016.t6)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S016.t7)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S016.t6)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S016.t7)).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70_n48 : SheetTree := SheetTree.splitX (3541774862152233910272) sym_70_n49 (SheetTree.leaf AM1F_b12c0r51bb_S016.t8)
theorem sym_70_n48_s : checkSeamStripXFuel ((sym_70_n49).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S016.t8)).leftEdge.length + 1) (sym_70_n49).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S016.t8)).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_70 : SheetTree := SheetTree.splitX (2361183241434822606848) sym_70_n1 sym_70_n48
theorem sym_70_s : checkSeamStripXFuel ((sym_70_n1).rightEdge.length + (sym_70_n48).leftEdge.length + 1) (sym_70_n1).rightEdge (sym_70_n48).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
theorem sym_70_seams : checkSeamsFuel sym_70 xLo xHi yLo yHi = true := (seams_sx (xm := 2361183241434822606848) (L := sym_70_n1) (R := sym_70_n48) (seams_sx (xm := 1180591620717411303424) (L := sym_70_n2) (R := sym_70_n44) (seams_sx (xm := 590295810358705651712) (L := sym_70_n3) (R := sym_70_n31) (seams_sx (xm := 295147905179352825856) (L := sym_70_n4) (R := sym_70_n13) (seams_sx (xm := 147573952589676412928) (L := sym_70_n5) (R := sym_70_n8) (seams_sy (ym := 1355319180583588176330752) (B := sym_70_n6) (U := sym_70_n7) (seams_sx (xm := 73786976294838206464) (L := (SheetTree.leaf AM1F_b12c0r51bb_S012.t6)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S012.t7)) seams_leaf seams_leaf sym_70_n6_s) (seams_sx (xm := 73786976294838206464) (L := (SheetTree.leaf AM1F_b12c0r51bb_S012.t8)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S012.t9)) seams_leaf seams_leaf sym_70_n7_s) sym_70_n5_s) (seams_sy (ym := 1355319180583588176330752) (B := sym_70_n9) (U := sym_70_n11) (seams_sx (xm := 221360928884514619392) (L := (SheetTree.leaf AM1F_b12c0r51bb_S012.t10)) (R := sym_70_n10) seams_leaf (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S012.t11)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S013.t0)) seams_leaf seams_leaf sym_70_n10_s) sym_70_n9_s) (seams_sx (xm := 221360928884514619392) (L := (SheetTree.leaf AM1F_b12c0r51bb_S013.t1)) (R := sym_70_n12) seams_leaf (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S013.t2)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S013.t3)) seams_leaf seams_leaf sym_70_n12_s) sym_70_n11_s) sym_70_n8_s) sym_70_n4_s) (seams_sx (xm := 442721857769029238784) (L := sym_70_n14) (R := sym_70_n22) (seams_sy (ym := 1355319180583588176330752) (B := sym_70_n15) (U := sym_70_n18) (seams_sx (xm := 368934881474191032320) (L := sym_70_n16) (R := sym_70_n17) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S013.t4)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S013.t5)) seams_leaf seams_leaf sym_70_n16_s) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S013.t6)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S013.t7)) seams_leaf seams_leaf sym_70_n17_s) sym_70_n15_s) (seams_sx (xm := 368934881474191032320) (L := sym_70_n19) (R := sym_70_n20) (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S013.t8)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S013.t9)) seams_leaf seams_leaf sym_70_n19_s) (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S013.t10)) (U := sym_70_n21) seams_leaf (seams_sx (xm := 405828369621610135552) (L := (SheetTree.leaf AM1F_b12c0r51bb_S013.t11)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S014.t0)) seams_leaf seams_leaf sym_70_n21_s) sym_70_n20_s) sym_70_n18_s) sym_70_n14_s) (seams_sy (ym := 1355319180583588176330752) (B := sym_70_n23) (U := sym_70_n26) (seams_sx (xm := 516508834063867445248) (L := sym_70_n24) (R := sym_70_n25) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S014.t1)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S014.t2)) seams_leaf seams_leaf sym_70_n24_s) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S014.t3)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S014.t4)) seams_leaf seams_leaf sym_70_n25_s) sym_70_n23_s) (seams_sx (xm := 516508834063867445248) (L := sym_70_n27) (R := sym_70_n29) (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S014.t5)) (U := sym_70_n28) seams_leaf (seams_sx (xm := 479615345916448342016) (L := (SheetTree.leaf AM1F_b12c0r51bb_S014.t6)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S014.t7)) seams_leaf seams_leaf sym_70_n28_s) sym_70_n27_s) (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S014.t8)) (U := sym_70_n30) seams_leaf (seams_sx (xm := 553402322211286548480) (L := (SheetTree.leaf AM1F_b12c0r51bb_S014.t9)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S014.t10)) seams_leaf seams_leaf sym_70_n30_s) sym_70_n29_s) sym_70_n26_s) sym_70_n22_s) sym_70_n13_s) sym_70_n3_s) (seams_sx (xm := 885443715538058477568) (L := sym_70_n32) (R := sym_70_n41) (seams_sx (xm := 737869762948382064640) (L := sym_70_n33) (R := sym_70_n38) (seams_sy (ym := 1355319180583588176330752) (B := sym_70_n34) (U := sym_70_n35) (seams_sx (xm := 664082786653543858176) (L := (SheetTree.leaf AM1F_b12c0r51bb_S014.t11)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S015.t0)) seams_leaf seams_leaf sym_70_n34_s) (seams_sx (xm := 664082786653543858176) (L := sym_70_n36) (R := sym_70_n37) (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S015.t1)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S015.t2)) seams_leaf seams_leaf sym_70_n36_s) (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S015.t3)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S015.t4)) seams_leaf seams_leaf sym_70_n37_s) sym_70_n35_s) sym_70_n33_s) (seams_sy (ym := 1355319180583588176330752) (B := sym_70_n39) (U := sym_70_n40) (seams_sx (xm := 811656739243220271104) (L := (SheetTree.leaf AM1F_b12c0r51bb_S015.t5)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S015.t6)) seams_leaf seams_leaf sym_70_n39_s) (seams_sx (xm := 811656739243220271104) (L := (SheetTree.leaf AM1F_b12c0r51bb_S015.t7)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S015.t8)) seams_leaf seams_leaf sym_70_n40_s) sym_70_n38_s) sym_70_n32_s) (seams_sx (xm := 1033017668127734890496) (L := sym_70_n42) (R := sym_70_n43) (seams_sy (ym := 1355319180583588176330752) (B := (SheetTree.leaf AM1F_b12c0r51bb_S015.t9)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S015.t10)) seams_leaf seams_leaf sym_70_n42_s) (seams_sy (ym := 1355319180583588176330752) (B := (SheetTree.leaf AM1F_b12c0r51bb_S015.t11)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S016.t0)) seams_leaf seams_leaf sym_70_n43_s) sym_70_n41_s) sym_70_n31_s) sym_70_n2_s) (seams_sx (xm := 1770887431076116955136) (L := sym_70_n45) (R := sym_70_n47) (seams_sx (xm := 1475739525896764129280) (L := sym_70_n46) (R := (SheetTree.leaf AM1F_b12c0r51bb_S016.t3)) (seams_sx (xm := 1328165573307087716352) (L := (SheetTree.leaf AM1F_b12c0r51bb_S016.t1)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S016.t2)) seams_leaf seams_leaf sym_70_n46_s) seams_leaf sym_70_n45_s) (seams_sx (xm := 2066035336255469780992) (L := (SheetTree.leaf AM1F_b12c0r51bb_S016.t4)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S016.t5)) seams_leaf seams_leaf sym_70_n47_s) sym_70_n44_s) sym_70_n1_s) (seams_sx (xm := 3541774862152233910272) (L := sym_70_n49) (R := (SheetTree.leaf AM1F_b12c0r51bb_S016.t8)) (seams_sx (xm := 2951479051793528258560) (L := (SheetTree.leaf AM1F_b12c0r51bb_S016.t6)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S016.t7)) seams_leaf seams_leaf sym_70_n49_s) seams_leaf sym_70_n48_s) sym_70_s)
theorem sym_70_box : sym_70.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_70_tiles : checkAllTilesHybR3 sym_70 true = true := (tiles_sx (tiles_sx (tiles_sx (tiles_sx (tiles_sx (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S012.t6_ok AM1F_b12c0r51bb_S012.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S012.t7_ok AM1F_b12c0r51bb_S012.t7_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S012.t8_ok AM1F_b12c0r51bb_S012.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S012.t9_ok AM1F_b12c0r51bb_S012.t9_nz))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S012.t10_ok AM1F_b12c0r51bb_S012.t10_nz) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S012.t11_ok AM1F_b12c0r51bb_S012.t11_nz) (tiles_leaf_t AM1F_b12c0r51bb_S013.t0_ok AM1F_b12c0r51bb_S013.t0_nz))) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S013.t1_ok AM1F_b12c0r51bb_S013.t1_nz) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S013.t2_ok AM1F_b12c0r51bb_S013.t2_nz) (tiles_leaf_t AM1F_b12c0r51bb_S013.t3_ok AM1F_b12c0r51bb_S013.t3_nz))))) (tiles_sx (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S013.t4_ok AM1F_b12c0r51bb_S013.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S013.t5_ok AM1F_b12c0r51bb_S013.t5_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S013.t6_ok AM1F_b12c0r51bb_S013.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S013.t7_ok AM1F_b12c0r51bb_S013.t7_nz))) (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S013.t8_ok AM1F_b12c0r51bb_S013.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S013.t9_ok AM1F_b12c0r51bb_S013.t9_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S013.t10_ok AM1F_b12c0r51bb_S013.t10_nz) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S013.t11_ok AM1F_b12c0r51bb_S013.t11_nz) (tiles_leaf_t AM1F_b12c0r51bb_S014.t0_ok AM1F_b12c0r51bb_S014.t0_nz))))) (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S014.t1_ok AM1F_b12c0r51bb_S014.t1_nz) (tiles_leaf_t AM1F_b12c0r51bb_S014.t2_ok AM1F_b12c0r51bb_S014.t2_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S014.t3_ok AM1F_b12c0r51bb_S014.t3_nz) (tiles_leaf_t AM1F_b12c0r51bb_S014.t4_ok AM1F_b12c0r51bb_S014.t4_nz))) (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S014.t5_ok AM1F_b12c0r51bb_S014.t5_nz) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S014.t6_ok AM1F_b12c0r51bb_S014.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S014.t7_ok AM1F_b12c0r51bb_S014.t7_nz))) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S014.t8_ok AM1F_b12c0r51bb_S014.t8_nz) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S014.t9_ok AM1F_b12c0r51bb_S014.t9_nz) (tiles_leaf_t AM1F_b12c0r51bb_S014.t10_ok AM1F_b12c0r51bb_S014.t10_nz))))))) (tiles_sx (tiles_sx (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S014.t11_ok AM1F_b12c0r51bb_S014.t11_nz) (tiles_leaf_t AM1F_b12c0r51bb_S015.t0_ok AM1F_b12c0r51bb_S015.t0_nz)) (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S015.t1_ok AM1F_b12c0r51bb_S015.t1_nz) (tiles_leaf_t AM1F_b12c0r51bb_S015.t2_ok AM1F_b12c0r51bb_S015.t2_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S015.t3_ok AM1F_b12c0r51bb_S015.t3_nz) (tiles_leaf_t AM1F_b12c0r51bb_S015.t4_ok AM1F_b12c0r51bb_S015.t4_nz)))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S015.t5_ok AM1F_b12c0r51bb_S015.t5_nz) (tiles_leaf_t AM1F_b12c0r51bb_S015.t6_ok AM1F_b12c0r51bb_S015.t6_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S015.t7_ok AM1F_b12c0r51bb_S015.t7_nz) (tiles_leaf_t AM1F_b12c0r51bb_S015.t8_ok AM1F_b12c0r51bb_S015.t8_nz)))) (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S015.t9_ok AM1F_b12c0r51bb_S015.t9_nz) (tiles_leaf_t AM1F_b12c0r51bb_S015.t10_ok AM1F_b12c0r51bb_S015.t10_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S015.t11_ok AM1F_b12c0r51bb_S015.t11_nz) (tiles_leaf_t AM1F_b12c0r51bb_S016.t0_ok AM1F_b12c0r51bb_S016.t0_nz))))) (tiles_sx (tiles_sx (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S016.t1_ok AM1F_b12c0r51bb_S016.t1_nz) (tiles_leaf_t AM1F_b12c0r51bb_S016.t2_ok AM1F_b12c0r51bb_S016.t2_nz)) (tiles_leaf_t AM1F_b12c0r51bb_S016.t3_ok AM1F_b12c0r51bb_S016.t3_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S016.t4_ok AM1F_b12c0r51bb_S016.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S016.t5_ok AM1F_b12c0r51bb_S016.t5_nz)))) (tiles_sx (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S016.t6_ok AM1F_b12c0r51bb_S016.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S016.t7_ok AM1F_b12c0r51bb_S016.t7_nz)) (tiles_leaf_t AM1F_b12c0r51bb_S016.t8_ok AM1F_b12c0r51bb_S016.t8_nz)))
theorem sym_70_ok : checkCoverFuelHybR3 sym_70 xLo xHi yLo yHi true = true := cover_mk sym_70_box sym_70_tiles sym_70_seams

noncomputable def sym_71 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S016.t9)
theorem sym_71_seams : checkSeamsFuel sym_71 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_71_box : sym_71.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_71_tiles : checkAllTilesHybR3 sym_71 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S016.t9_ok AM1F_b12c0r51bb_S016.t9_nz)
theorem sym_71_ok : checkCoverFuelHybR3 sym_71 xLo xHi yLo yHi true = true := cover_mk sym_71_box sym_71_tiles sym_71_seams

noncomputable def sym_72 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1352957997342153353723904) (SheetTree.splitX (1180591620717411303424) (SheetTree.leaf AM1F_b12c0r51bb_S016.t10) (SheetTree.leaf AM1F_b12c0r51bb_S016.t11)) (SheetTree.splitX (1180591620717411303424) (SheetTree.leaf AM1F_b12c0r51bb_S017.t0) (SheetTree.leaf AM1F_b12c0r51bb_S017.t1))) (SheetTree.splitY (1352957997342153353723904) (SheetTree.splitX (3541774862152233910272) (SheetTree.leaf AM1F_b12c0r51bb_S017.t2) (SheetTree.leaf AM1F_b12c0r51bb_S017.t3)) (SheetTree.splitX (3541774862152233910272) (SheetTree.leaf AM1F_b12c0r51bb_S017.t4) (SheetTree.leaf AM1F_b12c0r51bb_S017.t5)))) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1357680363825022998937600) (SheetTree.splitX (1180591620717411303424) (SheetTree.leaf AM1F_b12c0r51bb_S017.t6) (SheetTree.leaf AM1F_b12c0r51bb_S017.t7)) (SheetTree.splitX (1180591620717411303424) (SheetTree.leaf AM1F_b12c0r51bb_S017.t8) (SheetTree.leaf AM1F_b12c0r51bb_S017.t9))) (SheetTree.splitY (1357680363825022998937600) (SheetTree.splitX (3541774862152233910272) (SheetTree.leaf AM1F_b12c0r51bb_S017.t10) (SheetTree.leaf AM1F_b12c0r51bb_S017.t11)) (SheetTree.splitX (3541774862152233910272) (SheetTree.leaf AM1F_b12c0r51bb_S018.t0) (SheetTree.leaf AM1F_b12c0r51bb_S018.t1)))))
theorem sym_72_seams : checkSeamsFuel sym_72 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_72_box : sym_72.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_72_tiles : checkAllTilesHybR3 sym_72 true = true := (tiles_sy (tiles_sx (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S016.t10_ok AM1F_b12c0r51bb_S016.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S016.t11_ok AM1F_b12c0r51bb_S016.t11_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S017.t0_ok AM1F_b12c0r51bb_S017.t0_nz) (tiles_leaf_t AM1F_b12c0r51bb_S017.t1_ok AM1F_b12c0r51bb_S017.t1_nz))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S017.t2_ok AM1F_b12c0r51bb_S017.t2_nz) (tiles_leaf_t AM1F_b12c0r51bb_S017.t3_ok AM1F_b12c0r51bb_S017.t3_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S017.t4_ok AM1F_b12c0r51bb_S017.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S017.t5_ok AM1F_b12c0r51bb_S017.t5_nz)))) (tiles_sx (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S017.t6_ok AM1F_b12c0r51bb_S017.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S017.t7_ok AM1F_b12c0r51bb_S017.t7_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S017.t8_ok AM1F_b12c0r51bb_S017.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S017.t9_ok AM1F_b12c0r51bb_S017.t9_nz))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S017.t10_ok AM1F_b12c0r51bb_S017.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S017.t11_ok AM1F_b12c0r51bb_S017.t11_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S018.t0_ok AM1F_b12c0r51bb_S018.t0_nz) (tiles_leaf_t AM1F_b12c0r51bb_S018.t1_ok AM1F_b12c0r51bb_S018.t1_nz)))))
theorem sym_72_ok : checkCoverFuelHybR3 sym_72 xLo xHi yLo yHi true = true := cover_mk sym_72_box sym_72_tiles sym_72_seams

noncomputable def sym_73 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S018.t2)
theorem sym_73_seams : checkSeamsFuel sym_73 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_73_box : sym_73.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_73_tiles : checkAllTilesHybR3 sym_73 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S018.t2_ok AM1F_b12c0r51bb_S018.t2_nz)
theorem sym_73_ok : checkCoverFuelHybR3 sym_73 xLo xHi yLo yHi true = true := cover_mk sym_73_box sym_73_tiles sym_73_seams

noncomputable def sym_74 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S018.t3)
theorem sym_74_seams : checkSeamsFuel sym_74 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_74_box : sym_74.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_74_tiles : checkAllTilesHybR3 sym_74 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S018.t3_ok AM1F_b12c0r51bb_S018.t3_nz)
theorem sym_74_ok : checkCoverFuelHybR3 sym_74 xLo xHi yLo yHi true = true := cover_mk sym_74_box sym_74_tiles sym_74_seams

noncomputable def sym_75 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S018.t4)
theorem sym_75_seams : checkSeamsFuel sym_75 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_75_box : sym_75.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_75_tiles : checkAllTilesHybR3 sym_75 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S018.t4_ok AM1F_b12c0r51bb_S018.t4_nz)
theorem sym_75_ok : checkCoverFuelHybR3 sym_75 xLo xHi yLo yHi true = true := cover_mk sym_75_box sym_75_tiles sym_75_seams

noncomputable def sym_76 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S018.t5)
theorem sym_76_seams : checkSeamsFuel sym_76 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_76_box : sym_76.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_76_tiles : checkAllTilesHybR3 sym_76 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S018.t5_ok AM1F_b12c0r51bb_S018.t5_nz)
theorem sym_76_ok : checkCoverFuelHybR3 sym_76 xLo xHi yLo yHi true = true := cover_mk sym_76_box sym_76_tiles sym_76_seams

noncomputable def sym_77 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S018.t6)
theorem sym_77_seams : checkSeamsFuel sym_77 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_77_box : sym_77.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_77_tiles : checkAllTilesHybR3 sym_77 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S018.t6_ok AM1F_b12c0r51bb_S018.t6_nz)
theorem sym_77_ok : checkCoverFuelHybR3 sym_77 xLo xHi yLo yHi true = true := cover_mk sym_77_box sym_77_tiles sym_77_seams

noncomputable def sym_78 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S018.t7)
theorem sym_78_seams : checkSeamsFuel sym_78 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_78_box : sym_78.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_78_tiles : checkAllTilesHybR3 sym_78 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S018.t7_ok AM1F_b12c0r51bb_S018.t7_nz)
theorem sym_78_ok : checkCoverFuelHybR3 sym_78 xLo xHi yLo yHi true = true := cover_mk sym_78_box sym_78_tiles sym_78_seams

noncomputable def sym_79 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S018.t8)
theorem sym_79_seams : checkSeamsFuel sym_79 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_79_box : sym_79.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_79_tiles : checkAllTilesHybR3 sym_79 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S018.t8_ok AM1F_b12c0r51bb_S018.t8_nz)
theorem sym_79_ok : checkCoverFuelHybR3 sym_79 xLo xHi yLo yHi true = true := cover_mk sym_79_box sym_79_tiles sym_79_seams

noncomputable def sym_80 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S018.t9)
theorem sym_80_seams : checkSeamsFuel sym_80 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_80_box : sym_80.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_80_tiles : checkAllTilesHybR3 sym_80 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S018.t9_ok AM1F_b12c0r51bb_S018.t9_nz)
theorem sym_80_ok : checkCoverFuelHybR3 sym_80 xLo xHi yLo yHi true = true := cover_mk sym_80_box sym_80_tiles sym_80_seams

noncomputable def sym_81 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1352957997342153353723904) (SheetTree.splitX (1180591620717411303424) (SheetTree.leaf AM1F_b12c0r51bb_S018.t10) (SheetTree.leaf AM1F_b12c0r51bb_S018.t11)) (SheetTree.splitX (1180591620717411303424) (SheetTree.leaf AM1F_b12c0r51bb_S019.t0) (SheetTree.leaf AM1F_b12c0r51bb_S019.t1))) (SheetTree.splitY (1352957997342153353723904) (SheetTree.splitX (3541774862152233910272) (SheetTree.leaf AM1F_b12c0r51bb_S019.t2) (SheetTree.leaf AM1F_b12c0r51bb_S019.t3)) (SheetTree.splitX (3541774862152233910272) (SheetTree.leaf AM1F_b12c0r51bb_S019.t4) (SheetTree.leaf AM1F_b12c0r51bb_S019.t5)))) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1357680363825022998937600) (SheetTree.splitX (1180591620717411303424) (SheetTree.leaf AM1F_b12c0r51bb_S019.t6) (SheetTree.leaf AM1F_b12c0r51bb_S019.t7)) (SheetTree.splitX (1180591620717411303424) (SheetTree.leaf AM1F_b12c0r51bb_S019.t8) (SheetTree.leaf AM1F_b12c0r51bb_S019.t9))) (SheetTree.splitY (1357680363825022998937600) (SheetTree.splitX (3541774862152233910272) (SheetTree.leaf AM1F_b12c0r51bb_S019.t10) (SheetTree.leaf AM1F_b12c0r51bb_S019.t11)) (SheetTree.splitX (3541774862152233910272) (SheetTree.leaf AM1F_b12c0r51bb_S020.t0) (SheetTree.leaf AM1F_b12c0r51bb_S020.t1)))))
theorem sym_81_seams : checkSeamsFuel sym_81 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_81_box : sym_81.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_81_tiles : checkAllTilesHybR3 sym_81 true = true := (tiles_sy (tiles_sx (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S018.t10_ok AM1F_b12c0r51bb_S018.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S018.t11_ok AM1F_b12c0r51bb_S018.t11_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S019.t0_ok AM1F_b12c0r51bb_S019.t0_nz) (tiles_leaf_t AM1F_b12c0r51bb_S019.t1_ok AM1F_b12c0r51bb_S019.t1_nz))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S019.t2_ok AM1F_b12c0r51bb_S019.t2_nz) (tiles_leaf_t AM1F_b12c0r51bb_S019.t3_ok AM1F_b12c0r51bb_S019.t3_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S019.t4_ok AM1F_b12c0r51bb_S019.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S019.t5_ok AM1F_b12c0r51bb_S019.t5_nz)))) (tiles_sx (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S019.t6_ok AM1F_b12c0r51bb_S019.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S019.t7_ok AM1F_b12c0r51bb_S019.t7_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S019.t8_ok AM1F_b12c0r51bb_S019.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S019.t9_ok AM1F_b12c0r51bb_S019.t9_nz))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S019.t10_ok AM1F_b12c0r51bb_S019.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S019.t11_ok AM1F_b12c0r51bb_S019.t11_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S020.t0_ok AM1F_b12c0r51bb_S020.t0_nz) (tiles_leaf_t AM1F_b12c0r51bb_S020.t1_ok AM1F_b12c0r51bb_S020.t1_nz)))))
theorem sym_81_ok : checkCoverFuelHybR3 sym_81 xLo xHi yLo yHi true = true := cover_mk sym_81_box sym_81_tiles sym_81_seams

noncomputable def sym_82 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t2)
theorem sym_82_seams : checkSeamsFuel sym_82 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_82_box : sym_82.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_82_tiles : checkAllTilesHybR3 sym_82 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t2_ok AM1F_b12c0r51bb_S020.t2_nz)
theorem sym_82_ok : checkCoverFuelHybR3 sym_82 xLo xHi yLo yHi true = true := cover_mk sym_82_box sym_82_tiles sym_82_seams

noncomputable def sym_83 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t3)
theorem sym_83_seams : checkSeamsFuel sym_83 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_83_box : sym_83.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_83_tiles : checkAllTilesHybR3 sym_83 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t3_ok AM1F_b12c0r51bb_S020.t3_nz)
theorem sym_83_ok : checkCoverFuelHybR3 sym_83 xLo xHi yLo yHi true = true := cover_mk sym_83_box sym_83_tiles sym_83_seams

noncomputable def sym_84 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t4)
theorem sym_84_seams : checkSeamsFuel sym_84 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_84_box : sym_84.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_84_tiles : checkAllTilesHybR3 sym_84 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t4_ok AM1F_b12c0r51bb_S020.t4_nz)
theorem sym_84_ok : checkCoverFuelHybR3 sym_84 xLo xHi yLo yHi true = true := cover_mk sym_84_box sym_84_tiles sym_84_seams

noncomputable def sym_85 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t5)
theorem sym_85_seams : checkSeamsFuel sym_85 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_85_box : sym_85.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_85_tiles : checkAllTilesHybR3 sym_85 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t5_ok AM1F_b12c0r51bb_S020.t5_nz)
theorem sym_85_ok : checkCoverFuelHybR3 sym_85 xLo xHi yLo yHi true = true := cover_mk sym_85_box sym_85_tiles sym_85_seams

noncomputable def sym_86 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t6)
theorem sym_86_seams : checkSeamsFuel sym_86 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_86_box : sym_86.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_86_tiles : checkAllTilesHybR3 sym_86 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t6_ok AM1F_b12c0r51bb_S020.t6_nz)
theorem sym_86_ok : checkCoverFuelHybR3 sym_86 xLo xHi yLo yHi true = true := cover_mk sym_86_box sym_86_tiles sym_86_seams

noncomputable def sym_87 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t7)
theorem sym_87_seams : checkSeamsFuel sym_87 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_87_box : sym_87.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_87_tiles : checkAllTilesHybR3 sym_87 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t7_ok AM1F_b12c0r51bb_S020.t7_nz)
theorem sym_87_ok : checkCoverFuelHybR3 sym_87 xLo xHi yLo yHi true = true := cover_mk sym_87_box sym_87_tiles sym_87_seams

noncomputable def sym_88 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t8)
theorem sym_88_seams : checkSeamsFuel sym_88 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_88_box : sym_88.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_88_tiles : checkAllTilesHybR3 sym_88 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t8_ok AM1F_b12c0r51bb_S020.t8_nz)
theorem sym_88_ok : checkCoverFuelHybR3 sym_88 xLo xHi yLo yHi true = true := cover_mk sym_88_box sym_88_tiles sym_88_seams

noncomputable def sym_89 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t9)
theorem sym_89_seams : checkSeamsFuel sym_89 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_89_box : sym_89.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_89_tiles : checkAllTilesHybR3 sym_89 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t9_ok AM1F_b12c0r51bb_S020.t9_nz)
theorem sym_89_ok : checkCoverFuelHybR3 sym_89 xLo xHi yLo yHi true = true := cover_mk sym_89_box sym_89_tiles sym_89_seams

noncomputable def sym_90 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t10)
theorem sym_90_seams : checkSeamsFuel sym_90 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_90_box : sym_90.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_90_tiles : checkAllTilesHybR3 sym_90 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t10_ok AM1F_b12c0r51bb_S020.t10_nz)
theorem sym_90_ok : checkCoverFuelHybR3 sym_90 xLo xHi yLo yHi true = true := cover_mk sym_90_box sym_90_tiles sym_90_seams

noncomputable def sym_91 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S020.t11)
theorem sym_91_seams : checkSeamsFuel sym_91 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_91_box : sym_91.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_91_tiles : checkAllTilesHybR3 sym_91 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S020.t11_ok AM1F_b12c0r51bb_S020.t11_nz)
theorem sym_91_ok : checkCoverFuelHybR3 sym_91 xLo xHi yLo yHi true = true := cover_mk sym_91_box sym_91_tiles sym_91_seams

noncomputable def sym_92 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S021.t0)
theorem sym_92_seams : checkSeamsFuel sym_92 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_92_box : sym_92.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_92_tiles : checkAllTilesHybR3 sym_92 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S021.t0_ok AM1F_b12c0r51bb_S021.t0_nz)
theorem sym_92_ok : checkCoverFuelHybR3 sym_92 xLo xHi yLo yHi true = true := cover_mk sym_92_box sym_92_tiles sym_92_seams

noncomputable def sym_93 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S021.t1)
theorem sym_93_seams : checkSeamsFuel sym_93 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_93_box : sym_93.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_93_tiles : checkAllTilesHybR3 sym_93 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S021.t1_ok AM1F_b12c0r51bb_S021.t1_nz)
theorem sym_93_ok : checkCoverFuelHybR3 sym_93 xLo xHi yLo yHi true = true := cover_mk sym_93_box sym_93_tiles sym_93_seams

noncomputable def sym_94 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S021.t2)
theorem sym_94_seams : checkSeamsFuel sym_94 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_94_box : sym_94.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_94_tiles : checkAllTilesHybR3 sym_94 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S021.t2_ok AM1F_b12c0r51bb_S021.t2_nz)
theorem sym_94_ok : checkCoverFuelHybR3 sym_94 xLo xHi yLo yHi true = true := cover_mk sym_94_box sym_94_tiles sym_94_seams

noncomputable def sym_95 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S021.t3)
theorem sym_95_seams : checkSeamsFuel sym_95 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_95_box : sym_95.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_95_tiles : checkAllTilesHybR3 sym_95 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S021.t3_ok AM1F_b12c0r51bb_S021.t3_nz)
theorem sym_95_ok : checkCoverFuelHybR3 sym_95 xLo xHi yLo yHi true = true := cover_mk sym_95_box sym_95_tiles sym_95_seams

noncomputable def sym_96 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S021.t4)
theorem sym_96_seams : checkSeamsFuel sym_96 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_96_box : sym_96.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_96_tiles : checkAllTilesHybR3 sym_96 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S021.t4_ok AM1F_b12c0r51bb_S021.t4_nz)
theorem sym_96_ok : checkCoverFuelHybR3 sym_96 xLo xHi yLo yHi true = true := cover_mk sym_96_box sym_96_tiles sym_96_seams

noncomputable def sym_97 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S021.t5)
theorem sym_97_seams : checkSeamsFuel sym_97 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_97_box : sym_97.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_97_tiles : checkAllTilesHybR3 sym_97 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S021.t5_ok AM1F_b12c0r51bb_S021.t5_nz)
theorem sym_97_ok : checkCoverFuelHybR3 sym_97 xLo xHi yLo yHi true = true := cover_mk sym_97_box sym_97_tiles sym_97_seams

noncomputable def sym_98 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.splitY (1352957997342153353723904) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1351777405721435942420480) (SheetTree.leaf AM1F_b12c0r51bb_S021.t6) (SheetTree.leaf AM1F_b12c0r51bb_S021.t7)) (SheetTree.splitY (1351777405721435942420480) (SheetTree.leaf AM1F_b12c0r51bb_S021.t8) (SheetTree.leaf AM1F_b12c0r51bb_S021.t9))) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1354138588962870765027328) (SheetTree.leaf AM1F_b12c0r51bb_S021.t10) (SheetTree.leaf AM1F_b12c0r51bb_S021.t11)) (SheetTree.splitY (1354138588962870765027328) (SheetTree.leaf AM1F_b12c0r51bb_S022.t0) (SheetTree.leaf AM1F_b12c0r51bb_S022.t1)))) (SheetTree.splitY (1357680363825022998937600) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1356499772204305587634176) (SheetTree.leaf AM1F_b12c0r51bb_S022.t2) (SheetTree.leaf AM1F_b12c0r51bb_S022.t3)) (SheetTree.splitY (1356499772204305587634176) (SheetTree.leaf AM1F_b12c0r51bb_S022.t4) (SheetTree.leaf AM1F_b12c0r51bb_S022.t5))) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1358860955445740410241024) (SheetTree.leaf AM1F_b12c0r51bb_S022.t6) (SheetTree.leaf AM1F_b12c0r51bb_S022.t7)) (SheetTree.splitY (1358860955445740410241024) (SheetTree.leaf AM1F_b12c0r51bb_S022.t8) (SheetTree.leaf AM1F_b12c0r51bb_S022.t9)))))
theorem sym_98_seams : checkSeamsFuel sym_98 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_98_box : sym_98.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_98_tiles : checkAllTilesHybR3 sym_98 true = true := (tiles_sy (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S021.t6_ok AM1F_b12c0r51bb_S021.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S021.t7_ok AM1F_b12c0r51bb_S021.t7_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S021.t8_ok AM1F_b12c0r51bb_S021.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S021.t9_ok AM1F_b12c0r51bb_S021.t9_nz))) (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S021.t10_ok AM1F_b12c0r51bb_S021.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S021.t11_ok AM1F_b12c0r51bb_S021.t11_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S022.t0_ok AM1F_b12c0r51bb_S022.t0_nz) (tiles_leaf_t AM1F_b12c0r51bb_S022.t1_ok AM1F_b12c0r51bb_S022.t1_nz)))) (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S022.t2_ok AM1F_b12c0r51bb_S022.t2_nz) (tiles_leaf_t AM1F_b12c0r51bb_S022.t3_ok AM1F_b12c0r51bb_S022.t3_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S022.t4_ok AM1F_b12c0r51bb_S022.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S022.t5_ok AM1F_b12c0r51bb_S022.t5_nz))) (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S022.t6_ok AM1F_b12c0r51bb_S022.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S022.t7_ok AM1F_b12c0r51bb_S022.t7_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S022.t8_ok AM1F_b12c0r51bb_S022.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S022.t9_ok AM1F_b12c0r51bb_S022.t9_nz)))))
theorem sym_98_ok : checkCoverFuelHybR3 sym_98 xLo xHi yLo yHi true = true := cover_mk sym_98_box sym_98_tiles sym_98_seams

noncomputable def sym_99 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S022.t10)
theorem sym_99_seams : checkSeamsFuel sym_99 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_99_box : sym_99.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_99_tiles : checkAllTilesHybR3 sym_99 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S022.t10_ok AM1F_b12c0r51bb_S022.t10_nz)
theorem sym_99_ok : checkCoverFuelHybR3 sym_99 xLo xHi yLo yHi true = true := cover_mk sym_99_box sym_99_tiles sym_99_seams

noncomputable def sym_100 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S022.t11)
theorem sym_100_seams : checkSeamsFuel sym_100 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_100_box : sym_100.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_100_tiles : checkAllTilesHybR3 sym_100 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S022.t11_ok AM1F_b12c0r51bb_S022.t11_nz)
theorem sym_100_ok : checkCoverFuelHybR3 sym_100 xLo xHi yLo yHi true = true := cover_mk sym_100_box sym_100_tiles sym_100_seams

noncomputable def sym_101 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S023.t0)
theorem sym_101_seams : checkSeamsFuel sym_101 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_101_box : sym_101.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_101_tiles : checkAllTilesHybR3 sym_101 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S023.t0_ok AM1F_b12c0r51bb_S023.t0_nz)
theorem sym_101_ok : checkCoverFuelHybR3 sym_101 xLo xHi yLo yHi true = true := cover_mk sym_101_box sym_101_tiles sym_101_seams

noncomputable def sym_102 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S023.t1)
theorem sym_102_seams : checkSeamsFuel sym_102 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_102_box : sym_102.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_102_tiles : checkAllTilesHybR3 sym_102 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S023.t1_ok AM1F_b12c0r51bb_S023.t1_nz)
theorem sym_102_ok : checkCoverFuelHybR3 sym_102 xLo xHi yLo yHi true = true := cover_mk sym_102_box sym_102_tiles sym_102_seams

noncomputable def sym_103 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S023.t2)
theorem sym_103_seams : checkSeamsFuel sym_103 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_103_box : sym_103.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_103_tiles : checkAllTilesHybR3 sym_103 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S023.t2_ok AM1F_b12c0r51bb_S023.t2_nz)
theorem sym_103_ok : checkCoverFuelHybR3 sym_103 xLo xHi yLo yHi true = true := cover_mk sym_103_box sym_103_tiles sym_103_seams

noncomputable def sym_104 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S023.t3)
theorem sym_104_seams : checkSeamsFuel sym_104 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_104_box : sym_104.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_104_tiles : checkAllTilesHybR3 sym_104 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S023.t3_ok AM1F_b12c0r51bb_S023.t3_nz)
theorem sym_104_ok : checkCoverFuelHybR3 sym_104 xLo xHi yLo yHi true = true := cover_mk sym_104_box sym_104_tiles sym_104_seams

noncomputable def sym_105_n7 : SheetTree := SheetTree.splitX (73786976294838206464) (SheetTree.leaf AM1F_b12c0r51bb_S023.t4) (SheetTree.leaf AM1F_b12c0r51bb_S023.t5)
theorem sym_105_n7_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S023.t4)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S023.t5)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S023.t4)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S023.t5)).leftEdge (1350596814100718531117056) (1352957997342153353723904) = true := by decide +kernel
noncomputable def sym_105_n8 : SheetTree := SheetTree.splitX (73786976294838206464) (SheetTree.leaf AM1F_b12c0r51bb_S023.t6) (SheetTree.leaf AM1F_b12c0r51bb_S023.t7)
theorem sym_105_n8_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S023.t6)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S023.t7)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S023.t6)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S023.t7)).leftEdge (1352957997342153353723904) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_105_n6 : SheetTree := SheetTree.splitY (1352957997342153353723904) sym_105_n7 sym_105_n8
theorem sym_105_n6_s : checkSeamStripYFuel ((sym_105_n7).topEdge.length + (sym_105_n8).botEdge.length + 1) (sym_105_n7).topEdge (sym_105_n8).botEdge (0) (147573952589676412928) = true := by decide +kernel
noncomputable def sym_105_n9 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S023.t8) (SheetTree.leaf AM1F_b12c0r51bb_S023.t9)
theorem sym_105_n9_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S023.t8)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S023.t9)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S023.t8)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S023.t9)).botEdge (0) (147573952589676412928) = true := by decide +kernel
noncomputable def sym_105_n5 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_105_n6 sym_105_n9
theorem sym_105_n5_s : checkSeamStripYFuel ((sym_105_n6).topEdge.length + (sym_105_n9).botEdge.length + 1) (sym_105_n6).topEdge (sym_105_n9).botEdge (0) (147573952589676412928) = true := by decide +kernel
noncomputable def sym_105_n12 : SheetTree := SheetTree.splitX (221360928884514619392) (SheetTree.leaf AM1F_b12c0r51bb_S023.t10) (SheetTree.leaf AM1F_b12c0r51bb_S023.t11)
theorem sym_105_n12_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S023.t10)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S023.t11)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S023.t10)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S023.t11)).leftEdge (1350596814100718531117056) (1352957997342153353723904) = true := by decide +kernel
noncomputable def sym_105_n13 : SheetTree := SheetTree.splitX (221360928884514619392) (SheetTree.leaf AM1F_b12c0r51bb_S024.t0) (SheetTree.leaf AM1F_b12c0r51bb_S024.t1)
theorem sym_105_n13_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S024.t0)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S024.t1)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S024.t0)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S024.t1)).leftEdge (1352957997342153353723904) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_105_n11 : SheetTree := SheetTree.splitY (1352957997342153353723904) sym_105_n12 sym_105_n13
theorem sym_105_n11_s : checkSeamStripYFuel ((sym_105_n12).topEdge.length + (sym_105_n13).botEdge.length + 1) (sym_105_n12).topEdge (sym_105_n13).botEdge (147573952589676412928) (295147905179352825856) = true := by decide +kernel
noncomputable def sym_105_n15 : SheetTree := SheetTree.splitX (221360928884514619392) (SheetTree.leaf AM1F_b12c0r51bb_S024.t2) (SheetTree.leaf AM1F_b12c0r51bb_S024.t3)
theorem sym_105_n15_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S024.t2)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S024.t3)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S024.t2)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S024.t3)).leftEdge (1355319180583588176330752) (1357680363825022998937600) = true := by decide +kernel
noncomputable def sym_105_n16 : SheetTree := SheetTree.splitX (221360928884514619392) (SheetTree.leaf AM1F_b12c0r51bb_S024.t4) (SheetTree.leaf AM1F_b12c0r51bb_S024.t5)
theorem sym_105_n16_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S024.t4)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S024.t5)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S024.t4)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S024.t5)).leftEdge (1357680363825022998937600) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n14 : SheetTree := SheetTree.splitY (1357680363825022998937600) sym_105_n15 sym_105_n16
theorem sym_105_n14_s : checkSeamStripYFuel ((sym_105_n15).topEdge.length + (sym_105_n16).botEdge.length + 1) (sym_105_n15).topEdge (sym_105_n16).botEdge (147573952589676412928) (295147905179352825856) = true := by decide +kernel
noncomputable def sym_105_n10 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_105_n11 sym_105_n14
theorem sym_105_n10_s : checkSeamStripYFuel ((sym_105_n11).topEdge.length + (sym_105_n14).botEdge.length + 1) (sym_105_n11).topEdge (sym_105_n14).botEdge (147573952589676412928) (295147905179352825856) = true := by decide +kernel
noncomputable def sym_105_n4 : SheetTree := SheetTree.splitX (147573952589676412928) sym_105_n5 sym_105_n10
theorem sym_105_n4_s : checkSeamStripXFuel ((sym_105_n5).rightEdge.length + (sym_105_n10).leftEdge.length + 1) (sym_105_n5).rightEdge (sym_105_n10).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n20 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S024.t6) (SheetTree.leaf AM1F_b12c0r51bb_S024.t7)
theorem sym_105_n20_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S024.t6)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S024.t7)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S024.t6)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S024.t7)).botEdge (295147905179352825856) (368934881474191032320) = true := by decide +kernel
noncomputable def sym_105_n21 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S024.t8) (SheetTree.leaf AM1F_b12c0r51bb_S024.t9)
theorem sym_105_n21_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S024.t8)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S024.t9)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S024.t8)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S024.t9)).botEdge (368934881474191032320) (442721857769029238784) = true := by decide +kernel
noncomputable def sym_105_n19 : SheetTree := SheetTree.splitX (368934881474191032320) sym_105_n20 sym_105_n21
theorem sym_105_n19_s : checkSeamStripXFuel ((sym_105_n20).rightEdge.length + (sym_105_n21).leftEdge.length + 1) (sym_105_n20).rightEdge (sym_105_n21).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_105_n24 : SheetTree := SheetTree.splitY (1356499772204305587634176) (SheetTree.leaf AM1F_b12c0r51bb_S024.t11) (SheetTree.leaf AM1F_b12c0r51bb_S025.t0)
theorem sym_105_n24_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S024.t11)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S025.t0)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S024.t11)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S025.t0)).botEdge (368934881474191032320) (442721857769029238784) = true := by decide +kernel
noncomputable def sym_105_n23 : SheetTree := SheetTree.splitX (368934881474191032320) (SheetTree.leaf AM1F_b12c0r51bb_S024.t10) sym_105_n24
theorem sym_105_n23_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S024.t10)).rightEdge.length + (sym_105_n24).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S024.t10)).rightEdge (sym_105_n24).leftEdge (1355319180583588176330752) (1357680363825022998937600) = true := by decide +kernel
noncomputable def sym_105_n26 : SheetTree := SheetTree.splitY (1358860955445740410241024) (SheetTree.leaf AM1F_b12c0r51bb_S025.t2) (SheetTree.leaf AM1F_b12c0r51bb_S025.t3)
theorem sym_105_n26_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S025.t2)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S025.t3)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S025.t2)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S025.t3)).botEdge (368934881474191032320) (442721857769029238784) = true := by decide +kernel
noncomputable def sym_105_n25 : SheetTree := SheetTree.splitX (368934881474191032320) (SheetTree.leaf AM1F_b12c0r51bb_S025.t1) sym_105_n26
theorem sym_105_n25_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S025.t1)).rightEdge.length + (sym_105_n26).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S025.t1)).rightEdge (sym_105_n26).leftEdge (1357680363825022998937600) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n22 : SheetTree := SheetTree.splitY (1357680363825022998937600) sym_105_n23 sym_105_n25
theorem sym_105_n22_s : checkSeamStripYFuel ((sym_105_n23).topEdge.length + (sym_105_n25).botEdge.length + 1) (sym_105_n23).topEdge (sym_105_n25).botEdge (295147905179352825856) (442721857769029238784) = true := by decide +kernel
noncomputable def sym_105_n18 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_105_n19 sym_105_n22
theorem sym_105_n18_s : checkSeamStripYFuel ((sym_105_n19).topEdge.length + (sym_105_n22).botEdge.length + 1) (sym_105_n19).topEdge (sym_105_n22).botEdge (295147905179352825856) (442721857769029238784) = true := by decide +kernel
noncomputable def sym_105_n29 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S025.t4) (SheetTree.leaf AM1F_b12c0r51bb_S025.t5)
theorem sym_105_n29_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S025.t4)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S025.t5)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S025.t4)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S025.t5)).botEdge (442721857769029238784) (516508834063867445248) = true := by decide +kernel
noncomputable def sym_105_n30 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S025.t6) (SheetTree.leaf AM1F_b12c0r51bb_S025.t7)
theorem sym_105_n30_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S025.t6)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S025.t7)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S025.t6)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S025.t7)).botEdge (516508834063867445248) (590295810358705651712) = true := by decide +kernel
noncomputable def sym_105_n28 : SheetTree := SheetTree.splitX (516508834063867445248) sym_105_n29 sym_105_n30
theorem sym_105_n28_s : checkSeamStripXFuel ((sym_105_n29).rightEdge.length + (sym_105_n30).leftEdge.length + 1) (sym_105_n29).rightEdge (sym_105_n30).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_105_n33 : SheetTree := SheetTree.splitY (1356499772204305587634176) (SheetTree.leaf AM1F_b12c0r51bb_S025.t8) (SheetTree.leaf AM1F_b12c0r51bb_S025.t9)
theorem sym_105_n33_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S025.t8)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S025.t9)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S025.t8)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S025.t9)).botEdge (442721857769029238784) (516508834063867445248) = true := by decide +kernel
noncomputable def sym_105_n34 : SheetTree := SheetTree.splitY (1358860955445740410241024) (SheetTree.leaf AM1F_b12c0r51bb_S025.t10) (SheetTree.leaf AM1F_b12c0r51bb_S025.t11)
theorem sym_105_n34_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S025.t10)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S025.t11)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S025.t10)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S025.t11)).botEdge (442721857769029238784) (516508834063867445248) = true := by decide +kernel
noncomputable def sym_105_n32 : SheetTree := SheetTree.splitY (1357680363825022998937600) sym_105_n33 sym_105_n34
theorem sym_105_n32_s : checkSeamStripYFuel ((sym_105_n33).topEdge.length + (sym_105_n34).botEdge.length + 1) (sym_105_n33).topEdge (sym_105_n34).botEdge (442721857769029238784) (516508834063867445248) = true := by decide +kernel
noncomputable def sym_105_n36 : SheetTree := SheetTree.splitY (1358860955445740410241024) (SheetTree.leaf AM1F_b12c0r51bb_S026.t1) (SheetTree.leaf AM1F_b12c0r51bb_S026.t2)
theorem sym_105_n36_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S026.t1)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S026.t2)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S026.t1)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S026.t2)).botEdge (516508834063867445248) (590295810358705651712) = true := by decide +kernel
noncomputable def sym_105_n35 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S026.t0) sym_105_n36
theorem sym_105_n35_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S026.t0)).topEdge.length + (sym_105_n36).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S026.t0)).topEdge (sym_105_n36).botEdge (516508834063867445248) (590295810358705651712) = true := by decide +kernel
noncomputable def sym_105_n31 : SheetTree := SheetTree.splitX (516508834063867445248) sym_105_n32 sym_105_n35
theorem sym_105_n31_s : checkSeamStripXFuel ((sym_105_n32).rightEdge.length + (sym_105_n35).leftEdge.length + 1) (sym_105_n32).rightEdge (sym_105_n35).leftEdge (1355319180583588176330752) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n27 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_105_n28 sym_105_n31
theorem sym_105_n27_s : checkSeamStripYFuel ((sym_105_n28).topEdge.length + (sym_105_n31).botEdge.length + 1) (sym_105_n28).topEdge (sym_105_n31).botEdge (442721857769029238784) (590295810358705651712) = true := by decide +kernel
noncomputable def sym_105_n17 : SheetTree := SheetTree.splitX (442721857769029238784) sym_105_n18 sym_105_n27
theorem sym_105_n17_s : checkSeamStripXFuel ((sym_105_n18).rightEdge.length + (sym_105_n27).leftEdge.length + 1) (sym_105_n18).rightEdge (sym_105_n27).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n3 : SheetTree := SheetTree.splitX (295147905179352825856) sym_105_n4 sym_105_n17
theorem sym_105_n3_s : checkSeamStripXFuel ((sym_105_n4).rightEdge.length + (sym_105_n17).leftEdge.length + 1) (sym_105_n4).rightEdge (sym_105_n17).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n41 : SheetTree := SheetTree.splitX (664082786653543858176) (SheetTree.leaf AM1F_b12c0r51bb_S026.t4) (SheetTree.leaf AM1F_b12c0r51bb_S026.t5)
theorem sym_105_n41_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S026.t4)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S026.t5)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S026.t4)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S026.t5)).leftEdge (1352957997342153353723904) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_105_n40 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S026.t3) sym_105_n41
theorem sym_105_n40_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S026.t3)).topEdge.length + (sym_105_n41).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S026.t3)).topEdge (sym_105_n41).botEdge (590295810358705651712) (737869762948382064640) = true := by decide +kernel
noncomputable def sym_105_n42 : SheetTree := SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S026.t6) (SheetTree.leaf AM1F_b12c0r51bb_S026.t7)
theorem sym_105_n42_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S026.t6)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S026.t7)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S026.t6)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S026.t7)).botEdge (737869762948382064640) (885443715538058477568) = true := by decide +kernel
noncomputable def sym_105_n39 : SheetTree := SheetTree.splitX (737869762948382064640) sym_105_n40 sym_105_n42
theorem sym_105_n39_s : checkSeamStripXFuel ((sym_105_n40).rightEdge.length + (sym_105_n42).leftEdge.length + 1) (sym_105_n40).rightEdge (sym_105_n42).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_105_n45 : SheetTree := SheetTree.splitX (664082786653543858176) (SheetTree.leaf AM1F_b12c0r51bb_S026.t8) (SheetTree.leaf AM1F_b12c0r51bb_S026.t9)
theorem sym_105_n45_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S026.t8)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S026.t9)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S026.t8)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S026.t9)).leftEdge (1355319180583588176330752) (1357680363825022998937600) = true := by decide +kernel
noncomputable def sym_105_n46 : SheetTree := SheetTree.splitX (664082786653543858176) (SheetTree.leaf AM1F_b12c0r51bb_S026.t10) (SheetTree.leaf AM1F_b12c0r51bb_S026.t11)
theorem sym_105_n46_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S026.t10)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S026.t11)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S026.t10)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S026.t11)).leftEdge (1357680363825022998937600) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n44 : SheetTree := SheetTree.splitY (1357680363825022998937600) sym_105_n45 sym_105_n46
theorem sym_105_n44_s : checkSeamStripYFuel ((sym_105_n45).topEdge.length + (sym_105_n46).botEdge.length + 1) (sym_105_n45).topEdge (sym_105_n46).botEdge (590295810358705651712) (737869762948382064640) = true := by decide +kernel
noncomputable def sym_105_n48 : SheetTree := SheetTree.splitX (811656739243220271104) (SheetTree.leaf AM1F_b12c0r51bb_S027.t1) (SheetTree.leaf AM1F_b12c0r51bb_S027.t2)
theorem sym_105_n48_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S027.t1)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S027.t2)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S027.t1)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S027.t2)).leftEdge (1357680363825022998937600) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n47 : SheetTree := SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S027.t0) sym_105_n48
theorem sym_105_n47_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S027.t0)).topEdge.length + (sym_105_n48).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S027.t0)).topEdge (sym_105_n48).botEdge (737869762948382064640) (885443715538058477568) = true := by decide +kernel
noncomputable def sym_105_n43 : SheetTree := SheetTree.splitX (737869762948382064640) sym_105_n44 sym_105_n47
theorem sym_105_n43_s : checkSeamStripXFuel ((sym_105_n44).rightEdge.length + (sym_105_n47).leftEdge.length + 1) (sym_105_n44).rightEdge (sym_105_n47).leftEdge (1355319180583588176330752) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n38 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_105_n39 sym_105_n43
theorem sym_105_n38_s : checkSeamStripYFuel ((sym_105_n39).topEdge.length + (sym_105_n43).botEdge.length + 1) (sym_105_n39).topEdge (sym_105_n43).botEdge (590295810358705651712) (885443715538058477568) = true := by decide +kernel
noncomputable def sym_105_n50 : SheetTree := SheetTree.splitX (1033017668127734890496) (SheetTree.leaf AM1F_b12c0r51bb_S027.t3) (SheetTree.leaf AM1F_b12c0r51bb_S027.t4)
theorem sym_105_n50_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S027.t3)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S027.t4)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S027.t3)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S027.t4)).leftEdge (1350596814100718531117056) (1355319180583588176330752) = true := by decide +kernel
noncomputable def sym_105_n51 : SheetTree := SheetTree.splitX (1033017668127734890496) (SheetTree.leaf AM1F_b12c0r51bb_S027.t5) (SheetTree.leaf AM1F_b12c0r51bb_S027.t6)
theorem sym_105_n51_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S027.t5)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S027.t6)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S027.t5)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S027.t6)).leftEdge (1355319180583588176330752) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n49 : SheetTree := SheetTree.splitY (1355319180583588176330752) sym_105_n50 sym_105_n51
theorem sym_105_n49_s : checkSeamStripYFuel ((sym_105_n50).topEdge.length + (sym_105_n51).botEdge.length + 1) (sym_105_n50).topEdge (sym_105_n51).botEdge (885443715538058477568) (1180591620717411303424) = true := by decide +kernel
noncomputable def sym_105_n37 : SheetTree := SheetTree.splitX (885443715538058477568) sym_105_n38 sym_105_n49
theorem sym_105_n37_s : checkSeamStripXFuel ((sym_105_n38).rightEdge.length + (sym_105_n49).leftEdge.length + 1) (sym_105_n38).rightEdge (sym_105_n49).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n2 : SheetTree := SheetTree.splitX (590295810358705651712) sym_105_n3 sym_105_n37
theorem sym_105_n2_s : checkSeamStripXFuel ((sym_105_n3).rightEdge.length + (sym_105_n37).leftEdge.length + 1) (sym_105_n3).rightEdge (sym_105_n37).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n54 : SheetTree := SheetTree.splitY (1355319180583588176330752) (SheetTree.leaf AM1F_b12c0r51bb_S027.t7) (SheetTree.leaf AM1F_b12c0r51bb_S027.t8)
theorem sym_105_n54_s : checkSeamStripYFuel (((SheetTree.leaf AM1F_b12c0r51bb_S027.t7)).topEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S027.t8)).botEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S027.t7)).topEdge ((SheetTree.leaf AM1F_b12c0r51bb_S027.t8)).botEdge (1180591620717411303424) (1475739525896764129280) = true := by decide +kernel
noncomputable def sym_105_n53 : SheetTree := SheetTree.splitX (1475739525896764129280) sym_105_n54 (SheetTree.leaf AM1F_b12c0r51bb_S027.t9)
theorem sym_105_n53_s : checkSeamStripXFuel ((sym_105_n54).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S027.t9)).leftEdge.length + 1) (sym_105_n54).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S027.t9)).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n55 : SheetTree := SheetTree.splitX (2066035336255469780992) (SheetTree.leaf AM1F_b12c0r51bb_S027.t10) (SheetTree.leaf AM1F_b12c0r51bb_S027.t11)
theorem sym_105_n55_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S027.t10)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S027.t11)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S027.t10)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S027.t11)).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n52 : SheetTree := SheetTree.splitX (1770887431076116955136) sym_105_n53 sym_105_n55
theorem sym_105_n52_s : checkSeamStripXFuel ((sym_105_n53).rightEdge.length + (sym_105_n55).leftEdge.length + 1) (sym_105_n53).rightEdge (sym_105_n55).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n1 : SheetTree := SheetTree.splitX (1180591620717411303424) sym_105_n2 sym_105_n52
theorem sym_105_n1_s : checkSeamStripXFuel ((sym_105_n2).rightEdge.length + (sym_105_n52).leftEdge.length + 1) (sym_105_n2).rightEdge (sym_105_n52).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n57 : SheetTree := SheetTree.splitX (2951479051793528258560) (SheetTree.leaf AM1F_b12c0r51bb_S028.t0) (SheetTree.leaf AM1F_b12c0r51bb_S028.t1)
theorem sym_105_n57_s : checkSeamStripXFuel (((SheetTree.leaf AM1F_b12c0r51bb_S028.t0)).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S028.t1)).leftEdge.length + 1) ((SheetTree.leaf AM1F_b12c0r51bb_S028.t0)).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S028.t1)).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105_n56 : SheetTree := SheetTree.splitX (3541774862152233910272) sym_105_n57 (SheetTree.leaf AM1F_b12c0r51bb_S028.t2)
theorem sym_105_n56_s : checkSeamStripXFuel ((sym_105_n57).rightEdge.length + ((SheetTree.leaf AM1F_b12c0r51bb_S028.t2)).leftEdge.length + 1) (sym_105_n57).rightEdge ((SheetTree.leaf AM1F_b12c0r51bb_S028.t2)).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
noncomputable def sym_105 : SheetTree := SheetTree.splitX (2361183241434822606848) sym_105_n1 sym_105_n56
theorem sym_105_s : checkSeamStripXFuel ((sym_105_n1).rightEdge.length + (sym_105_n56).leftEdge.length + 1) (sym_105_n1).rightEdge (sym_105_n56).leftEdge (1350596814100718531117056) (1360041547066457821544448) = true := by decide +kernel
theorem sym_105_seams : checkSeamsFuel sym_105 xLo xHi yLo yHi = true := (seams_sx (xm := 2361183241434822606848) (L := sym_105_n1) (R := sym_105_n56) (seams_sx (xm := 1180591620717411303424) (L := sym_105_n2) (R := sym_105_n52) (seams_sx (xm := 590295810358705651712) (L := sym_105_n3) (R := sym_105_n37) (seams_sx (xm := 295147905179352825856) (L := sym_105_n4) (R := sym_105_n17) (seams_sx (xm := 147573952589676412928) (L := sym_105_n5) (R := sym_105_n10) (seams_sy (ym := 1355319180583588176330752) (B := sym_105_n6) (U := sym_105_n9) (seams_sy (ym := 1352957997342153353723904) (B := sym_105_n7) (U := sym_105_n8) (seams_sx (xm := 73786976294838206464) (L := (SheetTree.leaf AM1F_b12c0r51bb_S023.t4)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S023.t5)) seams_leaf seams_leaf sym_105_n7_s) (seams_sx (xm := 73786976294838206464) (L := (SheetTree.leaf AM1F_b12c0r51bb_S023.t6)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S023.t7)) seams_leaf seams_leaf sym_105_n8_s) sym_105_n6_s) (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S023.t8)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S023.t9)) seams_leaf seams_leaf sym_105_n9_s) sym_105_n5_s) (seams_sy (ym := 1355319180583588176330752) (B := sym_105_n11) (U := sym_105_n14) (seams_sy (ym := 1352957997342153353723904) (B := sym_105_n12) (U := sym_105_n13) (seams_sx (xm := 221360928884514619392) (L := (SheetTree.leaf AM1F_b12c0r51bb_S023.t10)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S023.t11)) seams_leaf seams_leaf sym_105_n12_s) (seams_sx (xm := 221360928884514619392) (L := (SheetTree.leaf AM1F_b12c0r51bb_S024.t0)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S024.t1)) seams_leaf seams_leaf sym_105_n13_s) sym_105_n11_s) (seams_sy (ym := 1357680363825022998937600) (B := sym_105_n15) (U := sym_105_n16) (seams_sx (xm := 221360928884514619392) (L := (SheetTree.leaf AM1F_b12c0r51bb_S024.t2)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S024.t3)) seams_leaf seams_leaf sym_105_n15_s) (seams_sx (xm := 221360928884514619392) (L := (SheetTree.leaf AM1F_b12c0r51bb_S024.t4)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S024.t5)) seams_leaf seams_leaf sym_105_n16_s) sym_105_n14_s) sym_105_n10_s) sym_105_n4_s) (seams_sx (xm := 442721857769029238784) (L := sym_105_n18) (R := sym_105_n27) (seams_sy (ym := 1355319180583588176330752) (B := sym_105_n19) (U := sym_105_n22) (seams_sx (xm := 368934881474191032320) (L := sym_105_n20) (R := sym_105_n21) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S024.t6)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S024.t7)) seams_leaf seams_leaf sym_105_n20_s) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S024.t8)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S024.t9)) seams_leaf seams_leaf sym_105_n21_s) sym_105_n19_s) (seams_sy (ym := 1357680363825022998937600) (B := sym_105_n23) (U := sym_105_n25) (seams_sx (xm := 368934881474191032320) (L := (SheetTree.leaf AM1F_b12c0r51bb_S024.t10)) (R := sym_105_n24) seams_leaf (seams_sy (ym := 1356499772204305587634176) (B := (SheetTree.leaf AM1F_b12c0r51bb_S024.t11)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S025.t0)) seams_leaf seams_leaf sym_105_n24_s) sym_105_n23_s) (seams_sx (xm := 368934881474191032320) (L := (SheetTree.leaf AM1F_b12c0r51bb_S025.t1)) (R := sym_105_n26) seams_leaf (seams_sy (ym := 1358860955445740410241024) (B := (SheetTree.leaf AM1F_b12c0r51bb_S025.t2)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S025.t3)) seams_leaf seams_leaf sym_105_n26_s) sym_105_n25_s) sym_105_n22_s) sym_105_n18_s) (seams_sy (ym := 1355319180583588176330752) (B := sym_105_n28) (U := sym_105_n31) (seams_sx (xm := 516508834063867445248) (L := sym_105_n29) (R := sym_105_n30) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S025.t4)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S025.t5)) seams_leaf seams_leaf sym_105_n29_s) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S025.t6)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S025.t7)) seams_leaf seams_leaf sym_105_n30_s) sym_105_n28_s) (seams_sx (xm := 516508834063867445248) (L := sym_105_n32) (R := sym_105_n35) (seams_sy (ym := 1357680363825022998937600) (B := sym_105_n33) (U := sym_105_n34) (seams_sy (ym := 1356499772204305587634176) (B := (SheetTree.leaf AM1F_b12c0r51bb_S025.t8)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S025.t9)) seams_leaf seams_leaf sym_105_n33_s) (seams_sy (ym := 1358860955445740410241024) (B := (SheetTree.leaf AM1F_b12c0r51bb_S025.t10)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S025.t11)) seams_leaf seams_leaf sym_105_n34_s) sym_105_n32_s) (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S026.t0)) (U := sym_105_n36) seams_leaf (seams_sy (ym := 1358860955445740410241024) (B := (SheetTree.leaf AM1F_b12c0r51bb_S026.t1)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S026.t2)) seams_leaf seams_leaf sym_105_n36_s) sym_105_n35_s) sym_105_n31_s) sym_105_n27_s) sym_105_n17_s) sym_105_n3_s) (seams_sx (xm := 885443715538058477568) (L := sym_105_n38) (R := sym_105_n49) (seams_sy (ym := 1355319180583588176330752) (B := sym_105_n39) (U := sym_105_n43) (seams_sx (xm := 737869762948382064640) (L := sym_105_n40) (R := sym_105_n42) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S026.t3)) (U := sym_105_n41) seams_leaf (seams_sx (xm := 664082786653543858176) (L := (SheetTree.leaf AM1F_b12c0r51bb_S026.t4)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S026.t5)) seams_leaf seams_leaf sym_105_n41_s) sym_105_n40_s) (seams_sy (ym := 1352957997342153353723904) (B := (SheetTree.leaf AM1F_b12c0r51bb_S026.t6)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S026.t7)) seams_leaf seams_leaf sym_105_n42_s) sym_105_n39_s) (seams_sx (xm := 737869762948382064640) (L := sym_105_n44) (R := sym_105_n47) (seams_sy (ym := 1357680363825022998937600) (B := sym_105_n45) (U := sym_105_n46) (seams_sx (xm := 664082786653543858176) (L := (SheetTree.leaf AM1F_b12c0r51bb_S026.t8)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S026.t9)) seams_leaf seams_leaf sym_105_n45_s) (seams_sx (xm := 664082786653543858176) (L := (SheetTree.leaf AM1F_b12c0r51bb_S026.t10)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S026.t11)) seams_leaf seams_leaf sym_105_n46_s) sym_105_n44_s) (seams_sy (ym := 1357680363825022998937600) (B := (SheetTree.leaf AM1F_b12c0r51bb_S027.t0)) (U := sym_105_n48) seams_leaf (seams_sx (xm := 811656739243220271104) (L := (SheetTree.leaf AM1F_b12c0r51bb_S027.t1)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S027.t2)) seams_leaf seams_leaf sym_105_n48_s) sym_105_n47_s) sym_105_n43_s) sym_105_n38_s) (seams_sy (ym := 1355319180583588176330752) (B := sym_105_n50) (U := sym_105_n51) (seams_sx (xm := 1033017668127734890496) (L := (SheetTree.leaf AM1F_b12c0r51bb_S027.t3)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S027.t4)) seams_leaf seams_leaf sym_105_n50_s) (seams_sx (xm := 1033017668127734890496) (L := (SheetTree.leaf AM1F_b12c0r51bb_S027.t5)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S027.t6)) seams_leaf seams_leaf sym_105_n51_s) sym_105_n49_s) sym_105_n37_s) sym_105_n2_s) (seams_sx (xm := 1770887431076116955136) (L := sym_105_n53) (R := sym_105_n55) (seams_sx (xm := 1475739525896764129280) (L := sym_105_n54) (R := (SheetTree.leaf AM1F_b12c0r51bb_S027.t9)) (seams_sy (ym := 1355319180583588176330752) (B := (SheetTree.leaf AM1F_b12c0r51bb_S027.t7)) (U := (SheetTree.leaf AM1F_b12c0r51bb_S027.t8)) seams_leaf seams_leaf sym_105_n54_s) seams_leaf sym_105_n53_s) (seams_sx (xm := 2066035336255469780992) (L := (SheetTree.leaf AM1F_b12c0r51bb_S027.t10)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S027.t11)) seams_leaf seams_leaf sym_105_n55_s) sym_105_n52_s) sym_105_n1_s) (seams_sx (xm := 3541774862152233910272) (L := sym_105_n57) (R := (SheetTree.leaf AM1F_b12c0r51bb_S028.t2)) (seams_sx (xm := 2951479051793528258560) (L := (SheetTree.leaf AM1F_b12c0r51bb_S028.t0)) (R := (SheetTree.leaf AM1F_b12c0r51bb_S028.t1)) seams_leaf seams_leaf sym_105_n57_s) seams_leaf sym_105_n56_s) sym_105_s)
theorem sym_105_box : sym_105.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_105_tiles : checkAllTilesHybR3 sym_105 true = true := (tiles_sx (tiles_sx (tiles_sx (tiles_sx (tiles_sx (tiles_sy (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S023.t4_ok AM1F_b12c0r51bb_S023.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S023.t5_ok AM1F_b12c0r51bb_S023.t5_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S023.t6_ok AM1F_b12c0r51bb_S023.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S023.t7_ok AM1F_b12c0r51bb_S023.t7_nz))) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S023.t8_ok AM1F_b12c0r51bb_S023.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S023.t9_ok AM1F_b12c0r51bb_S023.t9_nz))) (tiles_sy (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S023.t10_ok AM1F_b12c0r51bb_S023.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S023.t11_ok AM1F_b12c0r51bb_S023.t11_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S024.t0_ok AM1F_b12c0r51bb_S024.t0_nz) (tiles_leaf_t AM1F_b12c0r51bb_S024.t1_ok AM1F_b12c0r51bb_S024.t1_nz))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S024.t2_ok AM1F_b12c0r51bb_S024.t2_nz) (tiles_leaf_t AM1F_b12c0r51bb_S024.t3_ok AM1F_b12c0r51bb_S024.t3_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S024.t4_ok AM1F_b12c0r51bb_S024.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S024.t5_ok AM1F_b12c0r51bb_S024.t5_nz))))) (tiles_sx (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S024.t6_ok AM1F_b12c0r51bb_S024.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S024.t7_ok AM1F_b12c0r51bb_S024.t7_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S024.t8_ok AM1F_b12c0r51bb_S024.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S024.t9_ok AM1F_b12c0r51bb_S024.t9_nz))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S024.t10_ok AM1F_b12c0r51bb_S024.t10_nz) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S024.t11_ok AM1F_b12c0r51bb_S024.t11_nz) (tiles_leaf_t AM1F_b12c0r51bb_S025.t0_ok AM1F_b12c0r51bb_S025.t0_nz))) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S025.t1_ok AM1F_b12c0r51bb_S025.t1_nz) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S025.t2_ok AM1F_b12c0r51bb_S025.t2_nz) (tiles_leaf_t AM1F_b12c0r51bb_S025.t3_ok AM1F_b12c0r51bb_S025.t3_nz))))) (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S025.t4_ok AM1F_b12c0r51bb_S025.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S025.t5_ok AM1F_b12c0r51bb_S025.t5_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S025.t6_ok AM1F_b12c0r51bb_S025.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S025.t7_ok AM1F_b12c0r51bb_S025.t7_nz))) (tiles_sx (tiles_sy (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S025.t8_ok AM1F_b12c0r51bb_S025.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S025.t9_ok AM1F_b12c0r51bb_S025.t9_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S025.t10_ok AM1F_b12c0r51bb_S025.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S025.t11_ok AM1F_b12c0r51bb_S025.t11_nz))) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S026.t0_ok AM1F_b12c0r51bb_S026.t0_nz) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S026.t1_ok AM1F_b12c0r51bb_S026.t1_nz) (tiles_leaf_t AM1F_b12c0r51bb_S026.t2_ok AM1F_b12c0r51bb_S026.t2_nz))))))) (tiles_sx (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S026.t3_ok AM1F_b12c0r51bb_S026.t3_nz) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S026.t4_ok AM1F_b12c0r51bb_S026.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S026.t5_ok AM1F_b12c0r51bb_S026.t5_nz))) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S026.t6_ok AM1F_b12c0r51bb_S026.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S026.t7_ok AM1F_b12c0r51bb_S026.t7_nz))) (tiles_sx (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S026.t8_ok AM1F_b12c0r51bb_S026.t8_nz) (tiles_leaf_t AM1F_b12c0r51bb_S026.t9_ok AM1F_b12c0r51bb_S026.t9_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S026.t10_ok AM1F_b12c0r51bb_S026.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S026.t11_ok AM1F_b12c0r51bb_S026.t11_nz))) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S027.t0_ok AM1F_b12c0r51bb_S027.t0_nz) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S027.t1_ok AM1F_b12c0r51bb_S027.t1_nz) (tiles_leaf_t AM1F_b12c0r51bb_S027.t2_ok AM1F_b12c0r51bb_S027.t2_nz))))) (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S027.t3_ok AM1F_b12c0r51bb_S027.t3_nz) (tiles_leaf_t AM1F_b12c0r51bb_S027.t4_ok AM1F_b12c0r51bb_S027.t4_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S027.t5_ok AM1F_b12c0r51bb_S027.t5_nz) (tiles_leaf_t AM1F_b12c0r51bb_S027.t6_ok AM1F_b12c0r51bb_S027.t6_nz))))) (tiles_sx (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S027.t7_ok AM1F_b12c0r51bb_S027.t7_nz) (tiles_leaf_t AM1F_b12c0r51bb_S027.t8_ok AM1F_b12c0r51bb_S027.t8_nz)) (tiles_leaf_t AM1F_b12c0r51bb_S027.t9_ok AM1F_b12c0r51bb_S027.t9_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S027.t10_ok AM1F_b12c0r51bb_S027.t10_nz) (tiles_leaf_t AM1F_b12c0r51bb_S027.t11_ok AM1F_b12c0r51bb_S027.t11_nz)))) (tiles_sx (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S028.t0_ok AM1F_b12c0r51bb_S028.t0_nz) (tiles_leaf_t AM1F_b12c0r51bb_S028.t1_ok AM1F_b12c0r51bb_S028.t1_nz)) (tiles_leaf_t AM1F_b12c0r51bb_S028.t2_ok AM1F_b12c0r51bb_S028.t2_nz)))
theorem sym_105_ok : checkCoverFuelHybR3 sym_105 xLo xHi yLo yHi true = true := cover_mk sym_105_box sym_105_tiles sym_105_seams

noncomputable def sym_106 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S028.t3)
theorem sym_106_seams : checkSeamsFuel sym_106 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_106_box : sym_106.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_106_tiles : checkAllTilesHybR3 sym_106 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S028.t3_ok AM1F_b12c0r51bb_S028.t3_nz)
theorem sym_106_ok : checkCoverFuelHybR3 sym_106 xLo xHi yLo yHi true = true := cover_mk sym_106_box sym_106_tiles sym_106_seams

noncomputable def sym_107 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S028.t4)
theorem sym_107_seams : checkSeamsFuel sym_107 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_107_box : sym_107.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_107_tiles : checkAllTilesHybR3 sym_107 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S028.t4_ok AM1F_b12c0r51bb_S028.t4_nz)
theorem sym_107_ok : checkCoverFuelHybR3 sym_107 xLo xHi yLo yHi true = true := cover_mk sym_107_box sym_107_tiles sym_107_seams

noncomputable def sym_108 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S028.t5)
theorem sym_108_seams : checkSeamsFuel sym_108 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_108_box : sym_108.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_108_tiles : checkAllTilesHybR3 sym_108 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S028.t5_ok AM1F_b12c0r51bb_S028.t5_nz)
theorem sym_108_ok : checkCoverFuelHybR3 sym_108 xLo xHi yLo yHi true = true := cover_mk sym_108_box sym_108_tiles sym_108_seams

noncomputable def sym_109 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S028.t6)
theorem sym_109_seams : checkSeamsFuel sym_109 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_109_box : sym_109.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_109_tiles : checkAllTilesHybR3 sym_109 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S028.t6_ok AM1F_b12c0r51bb_S028.t6_nz)
theorem sym_109_ok : checkCoverFuelHybR3 sym_109 xLo xHi yLo yHi true = true := cover_mk sym_109_box sym_109_tiles sym_109_seams

noncomputable def sym_110 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S028.t7)
theorem sym_110_seams : checkSeamsFuel sym_110 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_110_box : sym_110.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_110_tiles : checkAllTilesHybR3 sym_110 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S028.t7_ok AM1F_b12c0r51bb_S028.t7_nz)
theorem sym_110_ok : checkCoverFuelHybR3 sym_110 xLo xHi yLo yHi true = true := cover_mk sym_110_box sym_110_tiles sym_110_seams

noncomputable def sym_111 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S028.t8)
theorem sym_111_seams : checkSeamsFuel sym_111 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_111_box : sym_111.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_111_tiles : checkAllTilesHybR3 sym_111 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S028.t8_ok AM1F_b12c0r51bb_S028.t8_nz)
theorem sym_111_ok : checkCoverFuelHybR3 sym_111 xLo xHi yLo yHi true = true := cover_mk sym_111_box sym_111_tiles sym_111_seams

noncomputable def sym_112 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S028.t9)
theorem sym_112_seams : checkSeamsFuel sym_112 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_112_box : sym_112.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_112_tiles : checkAllTilesHybR3 sym_112 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S028.t9_ok AM1F_b12c0r51bb_S028.t9_nz)
theorem sym_112_ok : checkCoverFuelHybR3 sym_112 xLo xHi yLo yHi true = true := cover_mk sym_112_box sym_112_tiles sym_112_seams

noncomputable def sym_113 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S028.t10)
theorem sym_113_seams : checkSeamsFuel sym_113 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_113_box : sym_113.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_113_tiles : checkAllTilesHybR3 sym_113 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S028.t10_ok AM1F_b12c0r51bb_S028.t10_nz)
theorem sym_113_ok : checkCoverFuelHybR3 sym_113 xLo xHi yLo yHi true = true := cover_mk sym_113_box sym_113_tiles sym_113_seams

noncomputable def sym_114 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S028.t11)
theorem sym_114_seams : checkSeamsFuel sym_114 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_114_box : sym_114.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_114_tiles : checkAllTilesHybR3 sym_114 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S028.t11_ok AM1F_b12c0r51bb_S028.t11_nz)
theorem sym_114_ok : checkCoverFuelHybR3 sym_114 xLo xHi yLo yHi true = true := cover_mk sym_114_box sym_114_tiles sym_114_seams

noncomputable def sym_115 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t0)
theorem sym_115_seams : checkSeamsFuel sym_115 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_115_box : sym_115.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_115_tiles : checkAllTilesHybR3 sym_115 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t0_ok AM1F_b12c0r51bb_S029.t0_nz)
theorem sym_115_ok : checkCoverFuelHybR3 sym_115 xLo xHi yLo yHi true = true := cover_mk sym_115_box sym_115_tiles sym_115_seams

noncomputable def sym_116 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t1)
theorem sym_116_seams : checkSeamsFuel sym_116 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_116_box : sym_116.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_116_tiles : checkAllTilesHybR3 sym_116 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t1_ok AM1F_b12c0r51bb_S029.t1_nz)
theorem sym_116_ok : checkCoverFuelHybR3 sym_116 xLo xHi yLo yHi true = true := cover_mk sym_116_box sym_116_tiles sym_116_seams

noncomputable def sym_117 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t2)
theorem sym_117_seams : checkSeamsFuel sym_117 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_117_box : sym_117.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_117_tiles : checkAllTilesHybR3 sym_117 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t2_ok AM1F_b12c0r51bb_S029.t2_nz)
theorem sym_117_ok : checkCoverFuelHybR3 sym_117 xLo xHi yLo yHi true = true := cover_mk sym_117_box sym_117_tiles sym_117_seams

noncomputable def sym_118 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t3)
theorem sym_118_seams : checkSeamsFuel sym_118 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_118_box : sym_118.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_118_tiles : checkAllTilesHybR3 sym_118 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t3_ok AM1F_b12c0r51bb_S029.t3_nz)
theorem sym_118_ok : checkCoverFuelHybR3 sym_118 xLo xHi yLo yHi true = true := cover_mk sym_118_box sym_118_tiles sym_118_seams

noncomputable def sym_119 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t4)
theorem sym_119_seams : checkSeamsFuel sym_119 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_119_box : sym_119.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_119_tiles : checkAllTilesHybR3 sym_119 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t4_ok AM1F_b12c0r51bb_S029.t4_nz)
theorem sym_119_ok : checkCoverFuelHybR3 sym_119 xLo xHi yLo yHi true = true := cover_mk sym_119_box sym_119_tiles sym_119_seams

noncomputable def sym_120 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t5)
theorem sym_120_seams : checkSeamsFuel sym_120 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_120_box : sym_120.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_120_tiles : checkAllTilesHybR3 sym_120 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t5_ok AM1F_b12c0r51bb_S029.t5_nz)
theorem sym_120_ok : checkCoverFuelHybR3 sym_120 xLo xHi yLo yHi true = true := cover_mk sym_120_box sym_120_tiles sym_120_seams

noncomputable def sym_121 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t6)
theorem sym_121_seams : checkSeamsFuel sym_121 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_121_box : sym_121.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_121_tiles : checkAllTilesHybR3 sym_121 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t6_ok AM1F_b12c0r51bb_S029.t6_nz)
theorem sym_121_ok : checkCoverFuelHybR3 sym_121 xLo xHi yLo yHi true = true := cover_mk sym_121_box sym_121_tiles sym_121_seams

noncomputable def sym_122 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t7)
theorem sym_122_seams : checkSeamsFuel sym_122 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_122_box : sym_122.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_122_tiles : checkAllTilesHybR3 sym_122 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t7_ok AM1F_b12c0r51bb_S029.t7_nz)
theorem sym_122_ok : checkCoverFuelHybR3 sym_122 xLo xHi yLo yHi true = true := cover_mk sym_122_box sym_122_tiles sym_122_seams

noncomputable def sym_123 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t8)
theorem sym_123_seams : checkSeamsFuel sym_123 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_123_box : sym_123.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_123_tiles : checkAllTilesHybR3 sym_123 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t8_ok AM1F_b12c0r51bb_S029.t8_nz)
theorem sym_123_ok : checkCoverFuelHybR3 sym_123 xLo xHi yLo yHi true = true := cover_mk sym_123_box sym_123_tiles sym_123_seams

noncomputable def sym_124 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t9)
theorem sym_124_seams : checkSeamsFuel sym_124 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_124_box : sym_124.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_124_tiles : checkAllTilesHybR3 sym_124 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t9_ok AM1F_b12c0r51bb_S029.t9_nz)
theorem sym_124_ok : checkCoverFuelHybR3 sym_124 xLo xHi yLo yHi true = true := cover_mk sym_124_box sym_124_tiles sym_124_seams

noncomputable def sym_125 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t10)
theorem sym_125_seams : checkSeamsFuel sym_125 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_125_box : sym_125.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_125_tiles : checkAllTilesHybR3 sym_125 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t10_ok AM1F_b12c0r51bb_S029.t10_nz)
theorem sym_125_ok : checkCoverFuelHybR3 sym_125 xLo xHi yLo yHi true = true := cover_mk sym_125_box sym_125_tiles sym_125_seams

noncomputable def sym_126 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S029.t11)
theorem sym_126_seams : checkSeamsFuel sym_126 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_126_box : sym_126.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_126_tiles : checkAllTilesHybR3 sym_126 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S029.t11_ok AM1F_b12c0r51bb_S029.t11_nz)
theorem sym_126_ok : checkCoverFuelHybR3 sym_126 xLo xHi yLo yHi true = true := cover_mk sym_126_box sym_126_tiles sym_126_seams

noncomputable def sym_127 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S030.t0)
theorem sym_127_seams : checkSeamsFuel sym_127 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_127_box : sym_127.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_127_tiles : checkAllTilesHybR3 sym_127 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S030.t0_ok AM1F_b12c0r51bb_S030.t0_nz)
theorem sym_127_ok : checkCoverFuelHybR3 sym_127 xLo xHi yLo yHi true = true := cover_mk sym_127_box sym_127_tiles sym_127_seams

noncomputable def sym_128 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S030.t1)
theorem sym_128_seams : checkSeamsFuel sym_128 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_128_box : sym_128.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_128_tiles : checkAllTilesHybR3 sym_128 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S030.t1_ok AM1F_b12c0r51bb_S030.t1_nz)
theorem sym_128_ok : checkCoverFuelHybR3 sym_128 xLo xHi yLo yHi true = true := cover_mk sym_128_box sym_128_tiles sym_128_seams

noncomputable def sym_129 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S030.t2)
theorem sym_129_seams : checkSeamsFuel sym_129 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_129_box : sym_129.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_129_tiles : checkAllTilesHybR3 sym_129 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S030.t2_ok AM1F_b12c0r51bb_S030.t2_nz)
theorem sym_129_ok : checkCoverFuelHybR3 sym_129 xLo xHi yLo yHi true = true := cover_mk sym_129_box sym_129_tiles sym_129_seams

noncomputable def sym_130 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S030.t3)
theorem sym_130_seams : checkSeamsFuel sym_130 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_130_box : sym_130.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_130_tiles : checkAllTilesHybR3 sym_130 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S030.t3_ok AM1F_b12c0r51bb_S030.t3_nz)
theorem sym_130_ok : checkCoverFuelHybR3 sym_130 xLo xHi yLo yHi true = true := cover_mk sym_130_box sym_130_tiles sym_130_seams

noncomputable def sym_131 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S030.t4)
theorem sym_131_seams : checkSeamsFuel sym_131 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_131_box : sym_131.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_131_tiles : checkAllTilesHybR3 sym_131 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S030.t4_ok AM1F_b12c0r51bb_S030.t4_nz)
theorem sym_131_ok : checkCoverFuelHybR3 sym_131 xLo xHi yLo yHi true = true := cover_mk sym_131_box sym_131_tiles sym_131_seams

noncomputable def sym_132 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S030.t5)
theorem sym_132_seams : checkSeamsFuel sym_132 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_132_box : sym_132.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_132_tiles : checkAllTilesHybR3 sym_132 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S030.t5_ok AM1F_b12c0r51bb_S030.t5_nz)
theorem sym_132_ok : checkCoverFuelHybR3 sym_132 xLo xHi yLo yHi true = true := cover_mk sym_132_box sym_132_tiles sym_132_seams

noncomputable def sym_133 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S030.t6)
theorem sym_133_seams : checkSeamsFuel sym_133 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_133_box : sym_133.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_133_tiles : checkAllTilesHybR3 sym_133 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S030.t6_ok AM1F_b12c0r51bb_S030.t6_nz)
theorem sym_133_ok : checkCoverFuelHybR3 sym_133 xLo xHi yLo yHi true = true := cover_mk sym_133_box sym_133_tiles sym_133_seams

noncomputable def sym_134 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S030.t7)
theorem sym_134_seams : checkSeamsFuel sym_134 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_134_box : sym_134.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_134_tiles : checkAllTilesHybR3 sym_134 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S030.t7_ok AM1F_b12c0r51bb_S030.t7_nz)
theorem sym_134_ok : checkCoverFuelHybR3 sym_134 xLo xHi yLo yHi true = true := cover_mk sym_134_box sym_134_tiles sym_134_seams

noncomputable def sym_135 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S030.t8)
theorem sym_135_seams : checkSeamsFuel sym_135 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_135_box : sym_135.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_135_tiles : checkAllTilesHybR3 sym_135 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S030.t8_ok AM1F_b12c0r51bb_S030.t8_nz)
theorem sym_135_ok : checkCoverFuelHybR3 sym_135 xLo xHi yLo yHi true = true := cover_mk sym_135_box sym_135_tiles sym_135_seams

noncomputable def sym_136 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S030.t9) (SheetTree.leaf AM1F_b12c0r51bb_S030.t10)) (SheetTree.splitY (1352957997342153353723904) (SheetTree.leaf AM1F_b12c0r51bb_S030.t11) (SheetTree.leaf AM1F_b12c0r51bb_S031.t0))) (SheetTree.splitX (2361183241434822606848) (SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S031.t1) (SheetTree.leaf AM1F_b12c0r51bb_S031.t2)) (SheetTree.splitY (1357680363825022998937600) (SheetTree.leaf AM1F_b12c0r51bb_S031.t3) (SheetTree.leaf AM1F_b12c0r51bb_S031.t4))))
theorem sym_136_seams : checkSeamsFuel sym_136 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_136_box : sym_136.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_136_tiles : checkAllTilesHybR3 sym_136 true = true := (tiles_sy (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S030.t9_ok AM1F_b12c0r51bb_S030.t9_nz) (tiles_leaf_t AM1F_b12c0r51bb_S030.t10_ok AM1F_b12c0r51bb_S030.t10_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S030.t11_ok AM1F_b12c0r51bb_S030.t11_nz) (tiles_leaf_t AM1F_b12c0r51bb_S031.t0_ok AM1F_b12c0r51bb_S031.t0_nz))) (tiles_sx (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S031.t1_ok AM1F_b12c0r51bb_S031.t1_nz) (tiles_leaf_t AM1F_b12c0r51bb_S031.t2_ok AM1F_b12c0r51bb_S031.t2_nz)) (tiles_sy (tiles_leaf_t AM1F_b12c0r51bb_S031.t3_ok AM1F_b12c0r51bb_S031.t3_nz) (tiles_leaf_t AM1F_b12c0r51bb_S031.t4_ok AM1F_b12c0r51bb_S031.t4_nz))))
theorem sym_136_ok : checkCoverFuelHybR3 sym_136 xLo xHi yLo yHi true = true := cover_mk sym_136_box sym_136_tiles sym_136_seams

noncomputable def sym_137 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S031.t5)
theorem sym_137_seams : checkSeamsFuel sym_137 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_137_box : sym_137.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_137_tiles : checkAllTilesHybR3 sym_137 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S031.t5_ok AM1F_b12c0r51bb_S031.t5_nz)
theorem sym_137_ok : checkCoverFuelHybR3 sym_137 xLo xHi yLo yHi true = true := cover_mk sym_137_box sym_137_tiles sym_137_seams

noncomputable def sym_138 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S031.t6)
theorem sym_138_seams : checkSeamsFuel sym_138 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_138_box : sym_138.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_138_tiles : checkAllTilesHybR3 sym_138 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S031.t6_ok AM1F_b12c0r51bb_S031.t6_nz)
theorem sym_138_ok : checkCoverFuelHybR3 sym_138 xLo xHi yLo yHi true = true := cover_mk sym_138_box sym_138_tiles sym_138_seams

noncomputable def sym_139 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S031.t7)
theorem sym_139_seams : checkSeamsFuel sym_139 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_139_box : sym_139.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_139_tiles : checkAllTilesHybR3 sym_139 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S031.t7_ok AM1F_b12c0r51bb_S031.t7_nz)
theorem sym_139_ok : checkCoverFuelHybR3 sym_139 xLo xHi yLo yHi true = true := cover_mk sym_139_box sym_139_tiles sym_139_seams

noncomputable def sym_140 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S031.t8)
theorem sym_140_seams : checkSeamsFuel sym_140 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_140_box : sym_140.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_140_tiles : checkAllTilesHybR3 sym_140 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S031.t8_ok AM1F_b12c0r51bb_S031.t8_nz)
theorem sym_140_ok : checkCoverFuelHybR3 sym_140 xLo xHi yLo yHi true = true := cover_mk sym_140_box sym_140_tiles sym_140_seams

noncomputable def sym_141 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S031.t9)
theorem sym_141_seams : checkSeamsFuel sym_141 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_141_box : sym_141.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_141_tiles : checkAllTilesHybR3 sym_141 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S031.t9_ok AM1F_b12c0r51bb_S031.t9_nz)
theorem sym_141_ok : checkCoverFuelHybR3 sym_141 xLo xHi yLo yHi true = true := cover_mk sym_141_box sym_141_tiles sym_141_seams

noncomputable def sym_142 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S031.t10)
theorem sym_142_seams : checkSeamsFuel sym_142 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_142_box : sym_142.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_142_tiles : checkAllTilesHybR3 sym_142 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S031.t10_ok AM1F_b12c0r51bb_S031.t10_nz)
theorem sym_142_ok : checkCoverFuelHybR3 sym_142 xLo xHi yLo yHi true = true := cover_mk sym_142_box sym_142_tiles sym_142_seams

noncomputable def sym_143 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S031.t11)
theorem sym_143_seams : checkSeamsFuel sym_143 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_143_box : sym_143.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_143_tiles : checkAllTilesHybR3 sym_143 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S031.t11_ok AM1F_b12c0r51bb_S031.t11_nz)
theorem sym_143_ok : checkCoverFuelHybR3 sym_143 xLo xHi yLo yHi true = true := cover_mk sym_143_box sym_143_tiles sym_143_seams

noncomputable def sym_144 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S032.t0)
theorem sym_144_seams : checkSeamsFuel sym_144 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_144_box : sym_144.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_144_tiles : checkAllTilesHybR3 sym_144 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S032.t0_ok AM1F_b12c0r51bb_S032.t0_nz)
theorem sym_144_ok : checkCoverFuelHybR3 sym_144 xLo xHi yLo yHi true = true := cover_mk sym_144_box sym_144_tiles sym_144_seams

noncomputable def sym_145 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S032.t1)
theorem sym_145_seams : checkSeamsFuel sym_145 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_145_box : sym_145.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_145_tiles : checkAllTilesHybR3 sym_145 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S032.t1_ok AM1F_b12c0r51bb_S032.t1_nz)
theorem sym_145_ok : checkCoverFuelHybR3 sym_145 xLo xHi yLo yHi true = true := cover_mk sym_145_box sym_145_tiles sym_145_seams

noncomputable def sym_146 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S032.t2)
theorem sym_146_seams : checkSeamsFuel sym_146 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_146_box : sym_146.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_146_tiles : checkAllTilesHybR3 sym_146 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S032.t2_ok AM1F_b12c0r51bb_S032.t2_nz)
theorem sym_146_ok : checkCoverFuelHybR3 sym_146 xLo xHi yLo yHi true = true := cover_mk sym_146_box sym_146_tiles sym_146_seams

noncomputable def sym_147 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S032.t3)
theorem sym_147_seams : checkSeamsFuel sym_147 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_147_box : sym_147.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_147_tiles : checkAllTilesHybR3 sym_147 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S032.t3_ok AM1F_b12c0r51bb_S032.t3_nz)
theorem sym_147_ok : checkCoverFuelHybR3 sym_147 xLo xHi yLo yHi true = true := cover_mk sym_147_box sym_147_tiles sym_147_seams

noncomputable def sym_148 : SheetTree := (SheetTree.splitY (1355319180583588176330752) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S032.t4) (SheetTree.leaf AM1F_b12c0r51bb_S032.t5)) (SheetTree.splitX (2361183241434822606848) (SheetTree.leaf AM1F_b12c0r51bb_S032.t6) (SheetTree.leaf AM1F_b12c0r51bb_S032.t7)))
theorem sym_148_seams : checkSeamsFuel sym_148 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_148_box : sym_148.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_148_tiles : checkAllTilesHybR3 sym_148 true = true := (tiles_sy (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S032.t4_ok AM1F_b12c0r51bb_S032.t4_nz) (tiles_leaf_t AM1F_b12c0r51bb_S032.t5_ok AM1F_b12c0r51bb_S032.t5_nz)) (tiles_sx (tiles_leaf_t AM1F_b12c0r51bb_S032.t6_ok AM1F_b12c0r51bb_S032.t6_nz) (tiles_leaf_t AM1F_b12c0r51bb_S032.t7_ok AM1F_b12c0r51bb_S032.t7_nz)))
theorem sym_148_ok : checkCoverFuelHybR3 sym_148 xLo xHi yLo yHi true = true := cover_mk sym_148_box sym_148_tiles sym_148_seams

noncomputable def sym_149 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S032.t8)
theorem sym_149_seams : checkSeamsFuel sym_149 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_149_box : sym_149.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_149_tiles : checkAllTilesHybR3 sym_149 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S032.t8_ok AM1F_b12c0r51bb_S032.t8_nz)
theorem sym_149_ok : checkCoverFuelHybR3 sym_149 xLo xHi yLo yHi true = true := cover_mk sym_149_box sym_149_tiles sym_149_seams

noncomputable def sym_150 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S032.t9)
theorem sym_150_seams : checkSeamsFuel sym_150 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_150_box : sym_150.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_150_tiles : checkAllTilesHybR3 sym_150 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S032.t9_ok AM1F_b12c0r51bb_S032.t9_nz)
theorem sym_150_ok : checkCoverFuelHybR3 sym_150 xLo xHi yLo yHi true = true := cover_mk sym_150_box sym_150_tiles sym_150_seams

noncomputable def sym_151 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S032.t10)
theorem sym_151_seams : checkSeamsFuel sym_151 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_151_box : sym_151.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_151_tiles : checkAllTilesHybR3 sym_151 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S032.t10_ok AM1F_b12c0r51bb_S032.t10_nz)
theorem sym_151_ok : checkCoverFuelHybR3 sym_151 xLo xHi yLo yHi true = true := cover_mk sym_151_box sym_151_tiles sym_151_seams

noncomputable def sym_152 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S032.t11)
theorem sym_152_seams : checkSeamsFuel sym_152 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_152_box : sym_152.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_152_tiles : checkAllTilesHybR3 sym_152 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S032.t11_ok AM1F_b12c0r51bb_S032.t11_nz)
theorem sym_152_ok : checkCoverFuelHybR3 sym_152 xLo xHi yLo yHi true = true := cover_mk sym_152_box sym_152_tiles sym_152_seams

noncomputable def sym_153 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S033.t0)
theorem sym_153_seams : checkSeamsFuel sym_153 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_153_box : sym_153.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_153_tiles : checkAllTilesHybR3 sym_153 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S033.t0_ok AM1F_b12c0r51bb_S033.t0_nz)
theorem sym_153_ok : checkCoverFuelHybR3 sym_153 xLo xHi yLo yHi true = true := cover_mk sym_153_box sym_153_tiles sym_153_seams

noncomputable def sym_154 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S033.t1)
theorem sym_154_seams : checkSeamsFuel sym_154 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_154_box : sym_154.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_154_tiles : checkAllTilesHybR3 sym_154 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S033.t1_ok AM1F_b12c0r51bb_S033.t1_nz)
theorem sym_154_ok : checkCoverFuelHybR3 sym_154 xLo xHi yLo yHi true = true := cover_mk sym_154_box sym_154_tiles sym_154_seams

noncomputable def sym_155 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S033.t2)
theorem sym_155_seams : checkSeamsFuel sym_155 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_155_box : sym_155.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_155_tiles : checkAllTilesHybR3 sym_155 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S033.t2_ok AM1F_b12c0r51bb_S033.t2_nz)
theorem sym_155_ok : checkCoverFuelHybR3 sym_155 xLo xHi yLo yHi true = true := cover_mk sym_155_box sym_155_tiles sym_155_seams

noncomputable def sym_156 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S033.t3)
theorem sym_156_seams : checkSeamsFuel sym_156 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_156_box : sym_156.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_156_tiles : checkAllTilesHybR3 sym_156 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S033.t3_ok AM1F_b12c0r51bb_S033.t3_nz)
theorem sym_156_ok : checkCoverFuelHybR3 sym_156 xLo xHi yLo yHi true = true := cover_mk sym_156_box sym_156_tiles sym_156_seams

noncomputable def sym_157 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S033.t4)
theorem sym_157_seams : checkSeamsFuel sym_157 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_157_box : sym_157.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_157_tiles : checkAllTilesHybR3 sym_157 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S033.t4_ok AM1F_b12c0r51bb_S033.t4_nz)
theorem sym_157_ok : checkCoverFuelHybR3 sym_157 xLo xHi yLo yHi true = true := cover_mk sym_157_box sym_157_tiles sym_157_seams

noncomputable def sym_158 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S033.t5)
theorem sym_158_seams : checkSeamsFuel sym_158 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_158_box : sym_158.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_158_tiles : checkAllTilesHybR3 sym_158 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S033.t5_ok AM1F_b12c0r51bb_S033.t5_nz)
theorem sym_158_ok : checkCoverFuelHybR3 sym_158 xLo xHi yLo yHi true = true := cover_mk sym_158_box sym_158_tiles sym_158_seams

noncomputable def sym_159 : SheetTree := (SheetTree.leaf AM1F_b12c0r51bb_S033.t6)
theorem sym_159_seams : checkSeamsFuel sym_159 xLo xHi yLo yHi = true := by decide +kernel
theorem sym_159_box : sym_159.checkBox xLo xHi yLo yHi = true := by decide +kernel
theorem sym_159_tiles : checkAllTilesHybR3 sym_159 true = true := (tiles_leaf_t AM1F_b12c0r51bb_S033.t6_ok AM1F_b12c0r51bb_S033.t6_nz)
theorem sym_159_ok : checkCoverFuelHybR3 sym_159 xLo xHi yLo yHi true = true := cover_mk sym_159_box sym_159_tiles sym_159_seams

noncomputable def regSheets : List SheetTree := [reg_0, reg_1, reg_2, reg_3, reg_4, reg_5, reg_6, reg_7, reg_8, reg_9, reg_10, reg_11, reg_12, reg_13, reg_14, reg_15, reg_16, reg_17, reg_18, reg_19, reg_20, reg_21, reg_22, reg_23, reg_24, reg_25, reg_26, reg_27, reg_28, reg_29, reg_30, reg_31, reg_32, reg_33, reg_34, reg_35, reg_36, reg_37, reg_38, reg_39, reg_40, reg_41, reg_42, reg_43, reg_44, reg_45]
noncomputable def symSheets : List SheetTree := [sym_0, sym_1, sym_2, sym_3, sym_4, sym_5, sym_6, sym_7, sym_8, sym_9, sym_10, sym_11, sym_12, sym_13, sym_14, sym_15, sym_16, sym_17, sym_18, sym_19, sym_20, sym_21, sym_22, sym_23, sym_24, sym_25, sym_26, sym_27, sym_28, sym_29, sym_30, sym_31, sym_32, sym_33, sym_34, sym_35, sym_36, sym_37, sym_38, sym_39, sym_40, sym_41, sym_42, sym_43, sym_44, sym_45, sym_46, sym_47, sym_48, sym_49, sym_50, sym_51, sym_52, sym_53, sym_54, sym_55, sym_56, sym_57, sym_58, sym_59, sym_60, sym_61, sym_62, sym_63, sym_64, sym_65, sym_66, sym_67, sym_68, sym_69, sym_70, sym_71, sym_72, sym_73, sym_74, sym_75, sym_76, sym_77, sym_78, sym_79, sym_80, sym_81, sym_82, sym_83, sym_84, sym_85, sym_86, sym_87, sym_88, sym_89, sym_90, sym_91, sym_92, sym_93, sym_94, sym_95, sym_96, sym_97, sym_98, sym_99, sym_100, sym_101, sym_102, sym_103, sym_104, sym_105, sym_106, sym_107, sym_108, sym_109, sym_110, sym_111, sym_112, sym_113, sym_114, sym_115, sym_116, sym_117, sym_118, sym_119, sym_120, sym_121, sym_122, sym_123, sym_124, sym_125, sym_126, sym_127, sym_128, sym_129, sym_130, sym_131, sym_132, sym_133, sym_134, sym_135, sym_136, sym_137, sym_138, sym_139, sym_140, sym_141, sym_142, sym_143, sym_144, sym_145, sym_146, sym_147, sym_148, sym_149, sym_150, sym_151, sym_152, sym_153, sym_154, sym_155, sym_156, sym_157, sym_158, sym_159]

theorem all_reg_ok : forall tr, Membership.mem regSheets tr -> checkCoverFuelHybR3 tr xLo xHi yLo yHi false = true := mem_cons_f reg_0_ok (mem_cons_f reg_1_ok (mem_cons_f reg_2_ok (mem_cons_f reg_3_ok (mem_cons_f reg_4_ok (mem_cons_f reg_5_ok (mem_cons_f reg_6_ok (mem_cons_f reg_7_ok (mem_cons_f reg_8_ok (mem_cons_f reg_9_ok (mem_cons_f reg_10_ok (mem_cons_f reg_11_ok (mem_cons_f reg_12_ok (mem_cons_f reg_13_ok (mem_cons_f reg_14_ok (mem_cons_f reg_15_ok (mem_cons_f reg_16_ok (mem_cons_f reg_17_ok (mem_cons_f reg_18_ok (mem_cons_f reg_19_ok (mem_cons_f reg_20_ok (mem_cons_f reg_21_ok (mem_cons_f reg_22_ok (mem_cons_f reg_23_ok (mem_cons_f reg_24_ok (mem_cons_f reg_25_ok (mem_cons_f reg_26_ok (mem_cons_f reg_27_ok (mem_cons_f reg_28_ok (mem_cons_f reg_29_ok (mem_cons_f reg_30_ok (mem_cons_f reg_31_ok (mem_cons_f reg_32_ok (mem_cons_f reg_33_ok (mem_cons_f reg_34_ok (mem_cons_f reg_35_ok (mem_cons_f reg_36_ok (mem_cons_f reg_37_ok (mem_cons_f reg_38_ok (mem_cons_f reg_39_ok (mem_cons_f reg_40_ok (mem_cons_f reg_41_ok (mem_cons_f reg_42_ok (mem_cons_f reg_43_ok (mem_cons_f reg_44_ok (mem_cons_f reg_45_ok (mem_nil_f))))))))))))))))))))))))))))))))))))))))))))))
theorem all_sym_ok : forall tr, Membership.mem symSheets tr -> checkCoverFuelHybR3 tr xLo xHi yLo yHi true = true := mem_cons_f sym_0_ok (mem_cons_f sym_1_ok (mem_cons_f sym_2_ok (mem_cons_f sym_3_ok (mem_cons_f sym_4_ok (mem_cons_f sym_5_ok (mem_cons_f sym_6_ok (mem_cons_f sym_7_ok (mem_cons_f sym_8_ok (mem_cons_f sym_9_ok (mem_cons_f sym_10_ok (mem_cons_f sym_11_ok (mem_cons_f sym_12_ok (mem_cons_f sym_13_ok (mem_cons_f sym_14_ok (mem_cons_f sym_15_ok (mem_cons_f sym_16_ok (mem_cons_f sym_17_ok (mem_cons_f sym_18_ok (mem_cons_f sym_19_ok (mem_cons_f sym_20_ok (mem_cons_f sym_21_ok (mem_cons_f sym_22_ok (mem_cons_f sym_23_ok (mem_cons_f sym_24_ok (mem_cons_f sym_25_ok (mem_cons_f sym_26_ok (mem_cons_f sym_27_ok (mem_cons_f sym_28_ok (mem_cons_f sym_29_ok (mem_cons_f sym_30_ok (mem_cons_f sym_31_ok (mem_cons_f sym_32_ok (mem_cons_f sym_33_ok (mem_cons_f sym_34_ok (mem_cons_f sym_35_ok (mem_cons_f sym_36_ok (mem_cons_f sym_37_ok (mem_cons_f sym_38_ok (mem_cons_f sym_39_ok (mem_cons_f sym_40_ok (mem_cons_f sym_41_ok (mem_cons_f sym_42_ok (mem_cons_f sym_43_ok (mem_cons_f sym_44_ok (mem_cons_f sym_45_ok (mem_cons_f sym_46_ok (mem_cons_f sym_47_ok (mem_cons_f sym_48_ok (mem_cons_f sym_49_ok (mem_cons_f sym_50_ok (mem_cons_f sym_51_ok (mem_cons_f sym_52_ok (mem_cons_f sym_53_ok (mem_cons_f sym_54_ok (mem_cons_f sym_55_ok (mem_cons_f sym_56_ok (mem_cons_f sym_57_ok (mem_cons_f sym_58_ok (mem_cons_f sym_59_ok (mem_cons_f sym_60_ok (mem_cons_f sym_61_ok (mem_cons_f sym_62_ok (mem_cons_f sym_63_ok (mem_cons_f sym_64_ok (mem_cons_f sym_65_ok (mem_cons_f sym_66_ok (mem_cons_f sym_67_ok (mem_cons_f sym_68_ok (mem_cons_f sym_69_ok (mem_cons_f sym_70_ok (mem_cons_f sym_71_ok (mem_cons_f sym_72_ok (mem_cons_f sym_73_ok (mem_cons_f sym_74_ok (mem_cons_f sym_75_ok (mem_cons_f sym_76_ok (mem_cons_f sym_77_ok (mem_cons_f sym_78_ok (mem_cons_f sym_79_ok (mem_cons_f sym_80_ok (mem_cons_f sym_81_ok (mem_cons_f sym_82_ok (mem_cons_f sym_83_ok (mem_cons_f sym_84_ok (mem_cons_f sym_85_ok (mem_cons_f sym_86_ok (mem_cons_f sym_87_ok (mem_cons_f sym_88_ok (mem_cons_f sym_89_ok (mem_cons_f sym_90_ok (mem_cons_f sym_91_ok (mem_cons_f sym_92_ok (mem_cons_f sym_93_ok (mem_cons_f sym_94_ok (mem_cons_f sym_95_ok (mem_cons_f sym_96_ok (mem_cons_f sym_97_ok (mem_cons_f sym_98_ok (mem_cons_f sym_99_ok (mem_cons_f sym_100_ok (mem_cons_f sym_101_ok (mem_cons_f sym_102_ok (mem_cons_f sym_103_ok (mem_cons_f sym_104_ok (mem_cons_f sym_105_ok (mem_cons_f sym_106_ok (mem_cons_f sym_107_ok (mem_cons_f sym_108_ok (mem_cons_f sym_109_ok (mem_cons_f sym_110_ok (mem_cons_f sym_111_ok (mem_cons_f sym_112_ok (mem_cons_f sym_113_ok (mem_cons_f sym_114_ok (mem_cons_f sym_115_ok (mem_cons_f sym_116_ok (mem_cons_f sym_117_ok (mem_cons_f sym_118_ok (mem_cons_f sym_119_ok (mem_cons_f sym_120_ok (mem_cons_f sym_121_ok (mem_cons_f sym_122_ok (mem_cons_f sym_123_ok (mem_cons_f sym_124_ok (mem_cons_f sym_125_ok (mem_cons_f sym_126_ok (mem_cons_f sym_127_ok (mem_cons_f sym_128_ok (mem_cons_f sym_129_ok (mem_cons_f sym_130_ok (mem_cons_f sym_131_ok (mem_cons_f sym_132_ok (mem_cons_f sym_133_ok (mem_cons_f sym_134_ok (mem_cons_f sym_135_ok (mem_cons_f sym_136_ok (mem_cons_f sym_137_ok (mem_cons_f sym_138_ok (mem_cons_f sym_139_ok (mem_cons_f sym_140_ok (mem_cons_f sym_141_ok (mem_cons_f sym_142_ok (mem_cons_f sym_143_ok (mem_cons_f sym_144_ok (mem_cons_f sym_145_ok (mem_cons_f sym_146_ok (mem_cons_f sym_147_ok (mem_cons_f sym_148_ok (mem_cons_f sym_149_ok (mem_cons_f sym_150_ok (mem_cons_f sym_151_ok (mem_cons_f sym_152_ok (mem_cons_f sym_153_ok (mem_cons_f sym_154_ok (mem_cons_f sym_155_ok (mem_cons_f sym_156_ok (mem_cons_f sym_157_ok (mem_cons_f sym_158_ok (mem_cons_f sym_159_ok (mem_nil_f))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end AM1F_b12c0r51bb_Tree

import HRA1C.FKCmu0R0a1o16Leaf

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000
set_option Elab.async false

/-! # HRA1C.FKCmu0R0a1o16.T0M0: the far-corner record piece of leaf FKCmu0R0a1o16 on cell(s) [['0', '1/16', '0', '1/16']] (hpAL1RA1 emit_cor_v1) -/

namespace HRA1C.FKCmu0R0a1o16.T0M0

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1 HAL1.FAR HRA2.Far HRA2.RA HRA1.RA HRA1.PPN1 HRA1.LP1C
open HRA1C.FKCmu0R0a1o16

noncomputable section

def idxL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ++ ([12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] ++ ([24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] ++ ([36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] ++ ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] ++ ([60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] ++ ([72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] ++ ([84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] ++ ([96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107]))))))))
def idx : Nat → Nat := fun n => idxL.getD n 0
def tagN : Nat → Fin 7 := fun n => grpOf (idx n)
def kcN : Nat → Nat := fun n => kcL (idx n)
def dat : Nat → RecD := fun n => leafD (idx n)
def cenK : Fin 7 → Nat → Int := fun a t => ([[.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568]].getD a.val []).getD t 0
def widK : Fin 7 → Nat → Int := fun a t => ([[.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568], [.ofNat 37778931862957161709568, .ofNat 37778931862957161709568]].getD a.val []).getD t 0

theorem ckIdx : allB 108 (fun n => decide (idx n < 108)) = true := by
  decide +kernel

theorem ckS : allB 108 (fun n => shapeOK (mkTK (famG (tagN n)) (dat n)).toKDataA 2 (cenK (tagN n)) (widK (tagN n))) = true := by
  decide +kernel

theorem ckMono : allB 108 (fun i => !decide (i + 1 < 108) || decide (idx i < idx (i + 1))) = true := by
  decide +kernel

theorem ckCompat : allB 108 (fun i => allB 108 (fun j => !decide (i < j) || compat (idx i) (idx j))) = true := by
  decide +kernel

theorem ckRmu : allB 108 (fun n => rmuBoxOK (cenK (tagN n)) (widK (tagN n)) (rloG (tagN n)) (rhiG (tagN n)) (mloG (tagN n)) (mhiG (tagN n))) = true := by
  decide +kernel

theorem idx_lt (n : Nat) (hn : n < 108) : idx n < 108 := by
  have e := allB_spec 108 _ ckIdx n hn
  simpa using e

theorem ckPr_all : ∀ i < 108, allB 108 (fun j => !decide (i < j) || pairL (idx i) (idx j)) = true :=
  pairs_of_leaf pairL compat idx leafPr idx_lt (mono_of_check idx 108 ckMono) (compat_of_check compat idx 108 ckCompat)

/-- **the far-corner piece** -/
def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=
  pieceCorUD famG cenK widK rloG rhiG mloG mhiG 108 tagN kcN dat udat cenU widU
    (fun n hn => leafT (idx n) (idx_lt n hn))
    (fun n hn => allB_spec 108 _ ckS n hn) ckU ckUs
    (fun n hn => leafIn (idx n) (idx_lt n hn))
    (fun n hn => leafNz (idx n) (idx_lt n hn))
    (fun n hn => leafP (idx n) (idx_lt n hn))
    (fun n hn => allB_spec 108 _ ckRmu n hn)
    ckPr_all (by norm_num)

example : RGK1.D3G.PieceC (LeadCoreS 1) := piece

end

end HRA1C.FKCmu0R0a1o16.T0M0

#print axioms HRA1C.FKCmu0R0a1o16.T0M0.piece

import E5PFC.Lc2126R00F0_D00
import E5PFC.Lc2126R00F0_D01
import E5PFC.Lc2126R00F0_D02

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! E5PFC.Lc2126R00F0 (e5pf1 generated, tools/e5pf_emit_v2.py): bdd of any E5 piece over the cell of Lc2126R00F0,
`[75557863725914323419136, 78527789521781561229312] x [10729216649079833925517312, 10733939015562703570731008] / 2^80` (25 leaves: 0 EXCL, 16 EXCL3, 9 WALL3). -/

namespace E5PFC.Lc2126R00F0

open HpZ1.E5LimitCertV1 E5PF.LimitCertV2 E5PF.BddV1 E5PF.BddV2 HpureE3Zone2 WallE1 WallGen

noncomputable def T : BT3 :=
  (.splitX (77042826623847942324224) (.splitY (10731577832321268748124160) (.splitX (76300345174881132871680) (.splitY (10730397240700551336820736) (.splitX (75929104450397728145408) (.leaf (BLeaf3.excl3 X0)) (.splitY (10729806944890192631169024) (.splitX (76114724812639430508544) (.leaf (BLeaf3.wall3 X1 S1)) (.leaf (BLeaf3.excl3 X2))) (.splitX (76114724812639430508544) (.leaf (BLeaf3.wall3 X3 S3)) (.leaf (BLeaf3.excl3 X4))))) (.splitX (75929104450397728145408) (.splitY (10730987536510910042472448) (.splitX (75743484088156025782272) (.leaf (BLeaf3.excl3 X5)) (.leaf (BLeaf3.wall3 X6 S6))) (.splitX (75743484088156025782272) (.leaf (BLeaf3.excl3 X7)) (.leaf (BLeaf3.wall3 X8 S8)))) (.splitY (10730987536510910042472448) (.splitX (76114724812639430508544) (.leaf (BLeaf3.wall3 X9 S9)) (.leaf (BLeaf3.excl3 X10))) (.leaf (BLeaf3.excl3 X11))))) (.leaf (BLeaf3.excl3 X12))) (.splitX (76300345174881132871680) (.splitY (10732758423941986159427584) (.splitX (75929104450397728145408) (.splitY (10732168128131627453775872) (.splitX (75743484088156025782272) (.leaf (BLeaf3.excl3 X13)) (.leaf (BLeaf3.wall3 X14 S14))) (.splitX (75743484088156025782272) (.leaf (BLeaf3.excl3 X15)) (.leaf (BLeaf3.wall3 X16 S16)))) (.leaf (BLeaf3.excl3 X17))) (.splitX (75929104450397728145408) (.splitY (10733348719752344865079296) (.splitX (75743484088156025782272) (.leaf (BLeaf3.excl3 X18)) (.leaf (BLeaf3.wall3 X19 S19))) (.splitX (75743484088156025782272) (.leaf (BLeaf3.excl3 X20)) (.leaf (BLeaf3.wall3 X21 S21)))) (.leaf (BLeaf3.excl3 X22)))) (.leaf (BLeaf3.excl3 X23)))) (.leaf (BLeaf3.excl3 X24)))

theorem cover : CoverOK3 T (75557863725914323419136) (78527789521781561229312) (10729216649079833925517312) (10733939015562703570731008) :=
  ⟨⟨⟨⟨⟨P0, ⟨⟨P1, P2⟩, ⟨P3, P4⟩⟩⟩, ⟨⟨⟨P5, P6⟩, ⟨P7, P8⟩⟩, ⟨⟨P9, P10⟩, P11⟩⟩⟩, P12⟩, ⟨⟨⟨⟨⟨P13, P14⟩, ⟨P15, P16⟩⟩, P17⟩, ⟨⟨⟨P18, P19⟩, ⟨P20, P21⟩⟩, P22⟩⟩, P23⟩⟩, P24⟩

theorem bdd (B : HpZ1.E5PieceV1.E5Box) :
    ∀ x ∈ Set.Icc (((75557863725914323419136 : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)) (((78527789521781561229312 : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)),
      ∀ y ∈ Set.Icc (((10729216649079833925517312 : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)) (((10733939015562703570731008 : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)),
        Bornology.IsBounded {z : Fin 7 → ℂ | L8B.Persist.IsZero2 HpureF7PersistBridge.F7_poly (x : ℂ) (y : ℂ) z ∧
          (((x, y), z) : (ℝ × ℝ) × (Fin 7 → ℂ)) ∈ HpZ1.E5PieceV1.E5Piece [B]} :=
  bdd_cell3 B T (75557863725914323419136) (78527789521781561229312) (10729216649079833925517312) (10733939015562703570731008) cover

end E5PFC.Lc2126R00F0

#print axioms E5PFC.Lc2126R00F0.bdd

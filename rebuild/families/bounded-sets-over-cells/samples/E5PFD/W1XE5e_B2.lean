import E5PFD.W1XE5e_B2_D00

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! E5PFD.W1XE5e_B2 (e5pf1 generated, tools/e5pf_emit_v3.py): bdd of the E5 piece of any E5 box with W3 square W3sq over the cell of W1XE5e_B2,
`[173681283600746159276032, 176450601054811805712384] x [844847619978594485272576, 853519895536247188226048] / 2^80` (4 leaves: 0 EXCL, 0 EXCL3, 4 WALL3). -/

namespace E5PFD.W1XE5e_B2

open HpZ1.E5LimitCertV1 E5PF.LimitCertV2 E5PF.BddV1 E5PF.BddV2 E5PF.BddV3 HpureE3Zone2 WallE1 WallGen

noncomputable def T : BT4 :=
  (.splitX (175065942327778982494208) (.splitY (849183757757420836749312) (.leaf (BLeaf4.wall4 X0 S0)) (.leaf (BLeaf4.wall4 X1 S1))) (.splitY (849183757757420836749312) (.leaf (BLeaf4.wall4 X2 S2)) (.leaf (BLeaf4.wall4 X3 S3))))

theorem cover : CoverOK4 (-2015238273097278257364992) (0) (60446290966657709899776) T (173681283600746159276032) (176450601054811805712384) (844847619978594485272576) (853519895536247188226048) :=
  ⟨⟨P0, P1⟩, ⟨P2, P3⟩⟩

theorem bdd (B : HpZ1.E5PieceV1.E5Box)
    (hB : B.W3c = HA1.GK.cval (-2015238273097278257364992) (0) ∧ B.rW3 = (((60446290966657709899776 : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ))) :
    ∀ x ∈ Set.Icc (((173681283600746159276032 : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)) (((176450601054811805712384 : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)),
      ∀ y ∈ Set.Icc (((844847619978594485272576 : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)) (((853519895536247188226048 : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)),
        Bornology.IsBounded {z : Fin 7 → ℂ | L8B.Persist.IsZero2 HpureF7PersistBridge.F7_poly (x : ℂ) (y : ℂ) z ∧
          (((x, y), z) : (ℝ × ℝ) × (Fin 7 → ℂ)) ∈ HpZ1.E5PieceV1.E5Piece [B]} :=
  bdd_cell4 B (-2015238273097278257364992) (0) (60446290966657709899776) hB T (173681283600746159276032) (176450601054811805712384) (844847619978594485272576) (853519895536247188226048) cover

end E5PFD.W1XE5e_B2

#print axioms E5PFD.W1XE5e_B2.bdd

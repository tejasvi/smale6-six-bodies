import FarWall1V5.PRUNp1bL000
import FarCornQ1L.V5BridgeV1

set_option autoImplicit false

/-! # FarWall1V5.PRUNp1bE000 (farWall1, py/prod_v5_v1.py): TubeFacts of the V5 record of each leaf of FarWall1V5.PRUNp1bL000 (`FarCornQ1L.V5B.tubeFacts_V5_of_leaf`,
the statement of farCornL1s pilot `FarCornQ1L.PilotV5E2E.D0_tubeFacts`).  Standard axioms only. -/

namespace FarWall1V5.PRUNp1bE000

open U1H2.TGen

/-- list row 0: ST:RUNp1:77:c0w0b1:P leaf {"t1": [0.0, 0.1575], "t2": [0.0, 0.14625], "p": [0.0, 0.0, 0.0025]} depth 0 -/
noncomputable def D0 : LeafD :=
  ⟨32, 1321206, 1321207, 1226834, 1226835, 0, 0, 41945, FarWall1V5.PRUNp1bL000.zN0, FarWall1V5.PRUNp1bL000.yN0,
    [112, 1040, 24, 656, 656, 656, 232, 16, 256], [25, 227, 13, 130, 133, 139, 53, 6, 53]⟩

theorem D0_tubeFacts (σ : Equiv.Perm (Fin 4)) (δ : ℝ) (hδ : 0 < δ)
    (hq1 : ∀ ρ, GBC127A1.TP.mSg ρ σ 3 = 1) (M : Set (Fin 3 → ℝ)) (hM : IsClosed M)
    (hbox : ∀ ρ ∈ M, FarCornQ1L.V5Param.bOf σ δ ρ ∈ tBox D0 ×ˢ Metric.closedBall (pcD D0) (prD D0))
    (hM0 : ∀ ρ ∈ M, δ ≤ GBC127A1.TP.mSg ρ σ 0) (hMu : ∀ ρ ∈ M, 0 ≤ FarCornQ1L.V5Param.uOf σ δ ρ) :
    GBC127A1.TP.TubeFacts ((FarCornQ1L.MPKind.box σ (FarCornQ1L.V5Param.bOf σ δ)
      (FarCornQ1L.V5Param.wC σ δ FarCornQ1L.V5FvEq.scV5) (fun b => ZcD 9 D0 (φD D0 b)) (rD 9 D0)
      (FarCornQ1L.MPKind.Kof (FarCornQ1L.MPKind.isCompact_leafBox D0) (fun b => ZcD 9 D0 (φD D0 b)) (cen_cont D0) (rD 9 D0)
        (FarCornQ1L.V5Param.lk FarCornQ1L.V5FvEq.scV5) (FarCornQ1L.V5Param.continuous_lk FarCornQ1L.V5FvEq.scV5))).tubeM M) M :=
  FarCornQ1L.V5B.tubeFacts_V5_of_leaf σ δ D0 15 16 0 1 FarWall1V5.PRUNp1bL000.leaf0_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) hδ hq1 M hM hbox hM0 hMu

/-- list row 1: ST:RUNp1:77:c0w0b1:P leaf {"t1": [0.0, 0.1575], "t2": [0.0, 0.14625], "p": [0.00375, 0.0, 0.00125]} depth 0 -/
noncomputable def D1 : LeafD :=
  ⟨32, 1321206, 1321207, 1226834, 1226835, 62915, 0, 20973, FarWall1V5.PRUNp1bL000.zN1, FarWall1V5.PRUNp1bL000.yN1,
    [96, 824, 24, 536, 544, 560, 184, 16, 216], [23, 177, 12, 104, 106, 115, 41, 6, 44]⟩

theorem D1_tubeFacts (σ : Equiv.Perm (Fin 4)) (δ : ℝ) (hδ : 0 < δ)
    (hq1 : ∀ ρ, GBC127A1.TP.mSg ρ σ 3 = 1) (M : Set (Fin 3 → ℝ)) (hM : IsClosed M)
    (hbox : ∀ ρ ∈ M, FarCornQ1L.V5Param.bOf σ δ ρ ∈ tBox D1 ×ˢ Metric.closedBall (pcD D1) (prD D1))
    (hM0 : ∀ ρ ∈ M, δ ≤ GBC127A1.TP.mSg ρ σ 0) (hMu : ∀ ρ ∈ M, 0 ≤ FarCornQ1L.V5Param.uOf σ δ ρ) :
    GBC127A1.TP.TubeFacts ((FarCornQ1L.MPKind.box σ (FarCornQ1L.V5Param.bOf σ δ)
      (FarCornQ1L.V5Param.wC σ δ FarCornQ1L.V5FvEq.scV5) (fun b => ZcD 9 D1 (φD D1 b)) (rD 9 D1)
      (FarCornQ1L.MPKind.Kof (FarCornQ1L.MPKind.isCompact_leafBox D1) (fun b => ZcD 9 D1 (φD D1 b)) (cen_cont D1) (rD 9 D1)
        (FarCornQ1L.V5Param.lk FarCornQ1L.V5FvEq.scV5) (FarCornQ1L.V5Param.continuous_lk FarCornQ1L.V5FvEq.scV5))).tubeM M) M :=
  FarCornQ1L.V5B.tubeFacts_V5_of_leaf σ δ D1 15 16 0 1 FarWall1V5.PRUNp1bL000.leaf1_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) hδ hq1 M hM hbox hM0 hMu

/-- list row 2: ST:RUNp1:77:c0w0b1:P leaf {"t1": [0.0, 0.1575], "t2": [0.0, 0.14625], "p": [0.0075, 0.0, 0.0025]} depth 0 -/
noncomputable def D2 : LeafD :=
  ⟨32, 1321206, 1321207, 1226834, 1226835, 125829, 0, 41945, FarWall1V5.PRUNp1bL000.zN2, FarWall1V5.PRUNp1bL000.yN2,
    [648, 5608, 72, 3528, 3544, 4032, 1016, 32, 1408], [213, 1883, 54, 1070, 1081, 1351, 371, 15, 417]⟩

theorem D2_tubeFacts (σ : Equiv.Perm (Fin 4)) (δ : ℝ) (hδ : 0 < δ)
    (hq1 : ∀ ρ, GBC127A1.TP.mSg ρ σ 3 = 1) (M : Set (Fin 3 → ℝ)) (hM : IsClosed M)
    (hbox : ∀ ρ ∈ M, FarCornQ1L.V5Param.bOf σ δ ρ ∈ tBox D2 ×ˢ Metric.closedBall (pcD D2) (prD D2))
    (hM0 : ∀ ρ ∈ M, δ ≤ GBC127A1.TP.mSg ρ σ 0) (hMu : ∀ ρ ∈ M, 0 ≤ FarCornQ1L.V5Param.uOf σ δ ρ) :
    GBC127A1.TP.TubeFacts ((FarCornQ1L.MPKind.box σ (FarCornQ1L.V5Param.bOf σ δ)
      (FarCornQ1L.V5Param.wC σ δ FarCornQ1L.V5FvEq.scV5) (fun b => ZcD 9 D2 (φD D2 b)) (rD 9 D2)
      (FarCornQ1L.MPKind.Kof (FarCornQ1L.MPKind.isCompact_leafBox D2) (fun b => ZcD 9 D2 (φD D2 b)) (cen_cont D2) (rD 9 D2)
        (FarCornQ1L.V5Param.lk FarCornQ1L.V5FvEq.scV5) (FarCornQ1L.V5Param.continuous_lk FarCornQ1L.V5FvEq.scV5))).tubeM M) M :=
  FarCornQ1L.V5B.tubeFacts_V5_of_leaf σ δ D2 15 16 0 1 FarWall1V5.PRUNp1bL000.leaf2_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) hδ hq1 M hM hbox hM0 hMu

/-- list row 3: ST:RUNp1:77:c0w0b1:P leaf {"t1": [0.0, 0.1575], "t2": [0.0, 0.01828125], "p": [0.01125, 0.0, 0.00125]} depth 4 -/
noncomputable def D3 : LeafD :=
  ⟨32, 1321206, 1321207, 153354, 153356, 188744, 0, 20973, FarWall1V5.PRUNp1bL000.zN3, FarWall1V5.PRUNp1bL000.yN3,
    [392, 3312, 40, 2152, 2160, 2592, 592, 24, 848], [119, 1007, 33, 590, 598, 778, 192, 14, 230]⟩

theorem D3_tubeFacts (σ : Equiv.Perm (Fin 4)) (δ : ℝ) (hδ : 0 < δ)
    (hq1 : ∀ ρ, GBC127A1.TP.mSg ρ σ 3 = 1) (M : Set (Fin 3 → ℝ)) (hM : IsClosed M)
    (hbox : ∀ ρ ∈ M, FarCornQ1L.V5Param.bOf σ δ ρ ∈ tBox D3 ×ˢ Metric.closedBall (pcD D3) (prD D3))
    (hM0 : ∀ ρ ∈ M, δ ≤ GBC127A1.TP.mSg ρ σ 0) (hMu : ∀ ρ ∈ M, 0 ≤ FarCornQ1L.V5Param.uOf σ δ ρ) :
    GBC127A1.TP.TubeFacts ((FarCornQ1L.MPKind.box σ (FarCornQ1L.V5Param.bOf σ δ)
      (FarCornQ1L.V5Param.wC σ δ FarCornQ1L.V5FvEq.scV5) (fun b => ZcD 9 D3 (φD D3 b)) (rD 9 D3)
      (FarCornQ1L.MPKind.Kof (FarCornQ1L.MPKind.isCompact_leafBox D3) (fun b => ZcD 9 D3 (φD D3 b)) (cen_cont D3) (rD 9 D3)
        (FarCornQ1L.V5Param.lk FarCornQ1L.V5FvEq.scV5) (FarCornQ1L.V5Param.continuous_lk FarCornQ1L.V5FvEq.scV5))).tubeM M) M :=
  FarCornQ1L.V5B.tubeFacts_V5_of_leaf σ δ D3 15 16 0 1 FarWall1V5.PRUNp1bL000.leaf3_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) hδ hq1 M hM hbox hM0 hMu

/-- list row 4: ST:RUNp1:77:c0w0b1:P leaf {"t1": [0.0, 0.1575], "t2": [0.0, 0.01828125], "p": [0.013124999999999998, 0.0, 0.000625]} depth 5 -/
noncomputable def D4 : LeafD :=
  ⟨32, 1321206, 1321207, 153354, 153356, 220201, 0, 10487, FarWall1V5.PRUNp1bL000.zN4, FarWall1V5.PRUNp1bL000.yN4,
    [360, 2928, 40, 1928, 1944, 2416, 512, 16, 760], [109, 899, 26, 537, 546, 731, 168, 10, 210]⟩

theorem D4_tubeFacts (σ : Equiv.Perm (Fin 4)) (δ : ℝ) (hδ : 0 < δ)
    (hq1 : ∀ ρ, GBC127A1.TP.mSg ρ σ 3 = 1) (M : Set (Fin 3 → ℝ)) (hM : IsClosed M)
    (hbox : ∀ ρ ∈ M, FarCornQ1L.V5Param.bOf σ δ ρ ∈ tBox D4 ×ˢ Metric.closedBall (pcD D4) (prD D4))
    (hM0 : ∀ ρ ∈ M, δ ≤ GBC127A1.TP.mSg ρ σ 0) (hMu : ∀ ρ ∈ M, 0 ≤ FarCornQ1L.V5Param.uOf σ δ ρ) :
    GBC127A1.TP.TubeFacts ((FarCornQ1L.MPKind.box σ (FarCornQ1L.V5Param.bOf σ δ)
      (FarCornQ1L.V5Param.wC σ δ FarCornQ1L.V5FvEq.scV5) (fun b => ZcD 9 D4 (φD D4 b)) (rD 9 D4)
      (FarCornQ1L.MPKind.Kof (FarCornQ1L.MPKind.isCompact_leafBox D4) (fun b => ZcD 9 D4 (φD D4 b)) (cen_cont D4) (rD 9 D4)
        (FarCornQ1L.V5Param.lk FarCornQ1L.V5FvEq.scV5) (FarCornQ1L.V5Param.continuous_lk FarCornQ1L.V5FvEq.scV5))).tubeM M) M :=
  FarCornQ1L.V5B.tubeFacts_V5_of_leaf σ δ D4 15 16 0 1 FarWall1V5.PRUNp1bL000.leaf4_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) hδ hq1 M hM hbox hM0 hMu

/-- list row 5: ST:RUNp1:77:c0w0b1:P leaf {"t1": [0.0, 0.1575], "t2": [0.0, 0.01828125], "p": [0.014374999999999999, 0.0, 0.000625]} depth 5 -/
noncomputable def D5 : LeafD :=
  ⟨32, 1321206, 1321207, 153354, 153356, 241172, 0, 10487, FarWall1V5.PRUNp1bL000.zN5, FarWall1V5.PRUNp1bL000.yN5,
    [1440, 11712, 104, 7752, 7792, 10688, 1856, 40, 3048], [780, 6643, 103, 4133, 4175, 5813, 1146, 39, 1566]⟩

theorem D5_tubeFacts (σ : Equiv.Perm (Fin 4)) (δ : ℝ) (hδ : 0 < δ)
    (hq1 : ∀ ρ, GBC127A1.TP.mSg ρ σ 3 = 1) (M : Set (Fin 3 → ℝ)) (hM : IsClosed M)
    (hbox : ∀ ρ ∈ M, FarCornQ1L.V5Param.bOf σ δ ρ ∈ tBox D5 ×ˢ Metric.closedBall (pcD D5) (prD D5))
    (hM0 : ∀ ρ ∈ M, δ ≤ GBC127A1.TP.mSg ρ σ 0) (hMu : ∀ ρ ∈ M, 0 ≤ FarCornQ1L.V5Param.uOf σ δ ρ) :
    GBC127A1.TP.TubeFacts ((FarCornQ1L.MPKind.box σ (FarCornQ1L.V5Param.bOf σ δ)
      (FarCornQ1L.V5Param.wC σ δ FarCornQ1L.V5FvEq.scV5) (fun b => ZcD 9 D5 (φD D5 b)) (rD 9 D5)
      (FarCornQ1L.MPKind.Kof (FarCornQ1L.MPKind.isCompact_leafBox D5) (fun b => ZcD 9 D5 (φD D5 b)) (cen_cont D5) (rD 9 D5)
        (FarCornQ1L.V5Param.lk FarCornQ1L.V5FvEq.scV5) (FarCornQ1L.V5Param.continuous_lk FarCornQ1L.V5FvEq.scV5))).tubeM M) M :=
  FarCornQ1L.V5B.tubeFacts_V5_of_leaf σ δ D5 15 16 0 1 FarWall1V5.PRUNp1bL000.leaf5_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) hδ hq1 M hM hbox hM0 hMu

/-- list row 6: ST:RUNp1:77:c0w0b1:P leaf {"t1": [0.0, 0.1575], "t2": [0.01828125, 0.0365625], "p": [0.01125, 0.0, 0.00125]} depth 4 -/
noncomputable def D6 : LeafD :=
  ⟨32, 1321206, 1321207, 460063, 153356, 188744, 0, 20973, FarWall1V5.PRUNp1bL000.zN6, FarWall1V5.PRUNp1bL000.yN6,
    [400, 3360, 40, 2184, 2200, 2632, 600, 24, 864], [121, 1026, 34, 601, 612, 793, 196, 14, 235]⟩

theorem D6_tubeFacts (σ : Equiv.Perm (Fin 4)) (δ : ℝ) (hδ : 0 < δ)
    (hq1 : ∀ ρ, GBC127A1.TP.mSg ρ σ 3 = 1) (M : Set (Fin 3 → ℝ)) (hM : IsClosed M)
    (hbox : ∀ ρ ∈ M, FarCornQ1L.V5Param.bOf σ δ ρ ∈ tBox D6 ×ˢ Metric.closedBall (pcD D6) (prD D6))
    (hM0 : ∀ ρ ∈ M, δ ≤ GBC127A1.TP.mSg ρ σ 0) (hMu : ∀ ρ ∈ M, 0 ≤ FarCornQ1L.V5Param.uOf σ δ ρ) :
    GBC127A1.TP.TubeFacts ((FarCornQ1L.MPKind.box σ (FarCornQ1L.V5Param.bOf σ δ)
      (FarCornQ1L.V5Param.wC σ δ FarCornQ1L.V5FvEq.scV5) (fun b => ZcD 9 D6 (φD D6 b)) (rD 9 D6)
      (FarCornQ1L.MPKind.Kof (FarCornQ1L.MPKind.isCompact_leafBox D6) (fun b => ZcD 9 D6 (φD D6 b)) (cen_cont D6) (rD 9 D6)
        (FarCornQ1L.V5Param.lk FarCornQ1L.V5FvEq.scV5) (FarCornQ1L.V5Param.continuous_lk FarCornQ1L.V5FvEq.scV5))).tubeM M) M :=
  FarCornQ1L.V5B.tubeFacts_V5_of_leaf σ δ D6 15 16 0 1 FarWall1V5.PRUNp1bL000.leaf6_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) hδ hq1 M hM hbox hM0 hMu

/-- list row 7: ST:RUNp1:77:c0w0b1:P leaf {"t1": [0.0, 0.1575], "t2": [0.01828125, 0.0365625], "p": [0.013124999999999998, 0.0, 0.000625]} depth 5 -/
noncomputable def D7 : LeafD :=
  ⟨32, 1321206, 1321207, 460063, 153356, 220201, 0, 10487, FarWall1V5.PRUNp1bL000.zN7, FarWall1V5.PRUNp1bL000.yN7,
    [368, 3000, 40, 1984, 1992, 2488, 528, 24, 784], [112, 925, 26, 554, 565, 755, 174, 12, 217]⟩

theorem D7_tubeFacts (σ : Equiv.Perm (Fin 4)) (δ : ℝ) (hδ : 0 < δ)
    (hq1 : ∀ ρ, GBC127A1.TP.mSg ρ σ 3 = 1) (M : Set (Fin 3 → ℝ)) (hM : IsClosed M)
    (hbox : ∀ ρ ∈ M, FarCornQ1L.V5Param.bOf σ δ ρ ∈ tBox D7 ×ˢ Metric.closedBall (pcD D7) (prD D7))
    (hM0 : ∀ ρ ∈ M, δ ≤ GBC127A1.TP.mSg ρ σ 0) (hMu : ∀ ρ ∈ M, 0 ≤ FarCornQ1L.V5Param.uOf σ δ ρ) :
    GBC127A1.TP.TubeFacts ((FarCornQ1L.MPKind.box σ (FarCornQ1L.V5Param.bOf σ δ)
      (FarCornQ1L.V5Param.wC σ δ FarCornQ1L.V5FvEq.scV5) (fun b => ZcD 9 D7 (φD D7 b)) (rD 9 D7)
      (FarCornQ1L.MPKind.Kof (FarCornQ1L.MPKind.isCompact_leafBox D7) (fun b => ZcD 9 D7 (φD D7 b)) (cen_cont D7) (rD 9 D7)
        (FarCornQ1L.V5Param.lk FarCornQ1L.V5FvEq.scV5) (FarCornQ1L.V5Param.continuous_lk FarCornQ1L.V5FvEq.scV5))).tubeM M) M :=
  FarCornQ1L.V5B.tubeFacts_V5_of_leaf σ δ D7 15 16 0 1 FarWall1V5.PRUNp1bL000.leaf7_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) hδ hq1 M hM hbox hM0 hMu

end FarWall1V5.PRUNp1bE000

#print axioms FarWall1V5.PRUNp1bE000.D0_tubeFacts
#print axioms FarWall1V5.PRUNp1bE000.D1_tubeFacts
#print axioms FarWall1V5.PRUNp1bE000.D2_tubeFacts
#print axioms FarWall1V5.PRUNp1bE000.D3_tubeFacts
#print axioms FarWall1V5.PRUNp1bE000.D4_tubeFacts
#print axioms FarWall1V5.PRUNp1bE000.D5_tubeFacts
#print axioms FarWall1V5.PRUNp1bE000.D6_tubeFacts
#print axioms FarWall1V5.PRUNp1bE000.D7_tubeFacts

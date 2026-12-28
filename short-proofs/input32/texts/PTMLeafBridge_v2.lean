import PTMSemIface2_v1
import PTMLeafDefs_v2
noncomputable section

set_option autoImplicit false

/-!
# PTM leaf format v2: from kernel leaves to the tube theorem (`PTMLeafBridge_v2.lean`)

A leaf of format v2 proves `tubeCheck` with the Jacobian written as `diffP` of the function program, plus the Bool
side conditions `progWFb` and `outsInb` once per system. `tube_of_leaf` turns these into the conclusion of
`TubeSoundOKSpec`.
-/

namespace PTM

theorem progWF_of_b {n : ℕ} {prog : List Node} (h : progWFb n prog = true) : ProgWF n prog := by
  intro nd hnd i hi
  have h1 := List.all_eq_true.mp h nd hnd
  rw [hi] at h1
  simpa [Nat.blt_eq] using h1

theorem outsIn_of_b {Fo : List ℕ} {prog : List Node} (h : outsInb Fo prog = true) :
    ∀ k ∈ Fo, k < prog.length := by
  intro k hk
  have h1 := List.all_eq_true.mp h k hk
  simpa [Nat.blt_eq] using h1

/-- a v2 leaf gives a unique zero in its tube, given the tube theorem -/
theorem tube_of_leaf (hT : TubeSoundOKSpec) {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}
    (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (Fp : List Node) (Fo : List ℕ)
    (cenD : List (Int × Int)) (rad : List ℕ) (YD : List (List (Int × Int))) (pins : List CM)
    (pinsF : (ℕ → ℂ) → List ℂ) (hwf : progWFb n Fp = true) (hin : outsInb Fo Fp = true)
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hleaf : tubeCheck ly Fp Fo (diffP (Int.ofNat ly.ONE) cenD.length Fp).1
      (jacOut (diffP (Int.ofNat ly.ONE) cenD.length Fp).2 Fo cenD.length) cenD rad YD pins [] = true) :
    ∃ cenF : (ℕ → ℂ) → List ℂ,
      (∀ j, Holds L P ((mkAll ly cenD).1.getD j zero) (fun b => (cenF b).getD j 0)) ∧
      TubeZero L.SC P (sysF L.SC Fp Fo pinsF) cenD.length cenF rad :=
  hT D hP Fp Fo cenD rad YD pins [] pinsF (progWF_of_b hwf) (outsIn_of_b hin) hpins hleaf

end PTM

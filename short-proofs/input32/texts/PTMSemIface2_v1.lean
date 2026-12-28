import PTMSemIface_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM soundness interface, part 2 (`PTMSemIface2_v1.lean`)

Statements added for T1 on top of the frozen `PTMSemIface_v1`.
* `DiffPSoundSpec` (S8): `diffP` computes the node values and the fibre partial derivatives. The reciprocal hypothesis
  is `RcpNZ`, the form S7 delivers.
* `DiffPWFSpec`, `DiffPRcpSpec`: `diffP` keeps base-variable references in range and copies every reciprocal with an
  argument of the same value.
* `TubeSoundOKSpec`: `TubeSoundSpec` with output indices inside the program, the form the leaves satisfy.
-/

namespace PTM

/-- S8: the values and the fibre partial derivatives computed by `diffP` -/
def DiffPSoundSpec : Prop :=
  ∀ (SC : ℕ) (one : ℤ), (one : ℂ) = 2 ^ SC →
    ∀ (nf : ℕ) (prog : List Node) (b : ℕ → ℂ) (pins : List ℂ) (z : Fin nf → ℂ),
      RcpNZ SC b (List.ofFn z) pins prog → ∀ k < prog.length,
        semAt SC b (List.ofFn z) pins (diffP one nf prog).1 ((diffP one nf prog).2.getD k ⟨1, []⟩).v =
            semAt SC b (List.ofFn z) pins prog k ∧
          HasFDerivAt (fun z' : Fin nf → ℂ => semAt SC b (List.ofFn z') pins prog k)
            (∑ j : Fin nf, semAt SC b (List.ofFn z) pins (diffP one nf prog).1
                ((((diffP one nf prog).2.getD k ⟨1, []⟩).d.getD j none).getD 1) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin nf => ℂ) j) z

/-- `diffP` keeps base-variable references below `n` -/
def DiffPWFSpec : Prop :=
  ∀ (one : ℤ) (nf n : ℕ) (prog : List Node), ProgWF n prog → ProgWF n (diffP one nf prog).1

/-- every reciprocal of `prog` reappears in `diffP` with an argument of the same value -/
def DiffPRcpSpec : Prop :=
  ∀ (SC : ℕ) (one : ℤ) (nf : ℕ) (prog : List Node) (b : ℕ → ℂ) (fins pins : List ℂ),
    RcpNZ SC b fins pins (diffP one nf prog).1 → RcpNZ SC b fins pins prog

/-- T1 target: `TubeSoundSpec` for output indices inside the function program -/
def TubeSoundOKSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n →
    ∀ (Fp : List Node) (Fo : List ℕ) (cenD : List (Int × Int)) (rad : List ℕ) (YD : List (List (Int × Int)))
      (pins : List CM) (seedD : List (Int × Int)) (pinsF : (ℕ → ℂ) → List ℂ),
      ProgWF n Fp → (∀ k ∈ Fo, k < Fp.length) →
      (∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0)) →
      tubeCheck ly Fp Fo (diffP (Int.ofNat ly.ONE) cenD.length Fp).1
        (jacOut (diffP (Int.ofNat ly.ONE) cenD.length Fp).2 Fo cenD.length) cenD rad YD pins seedD = true →
      ∃ cenF : (ℕ → ℂ) → List ℂ,
        (∀ j, Holds L P ((mkAll ly cenD).1.getD j zero) (fun b => (cenF b).getD j 0)) ∧
        TubeZero L.SC P (sysF L.SC Fp Fo pinsF) cenD.length cenF rad

end PTM

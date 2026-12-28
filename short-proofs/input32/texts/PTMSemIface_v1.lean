import PTMSem_v1
import PTMDiff_v1
import PTMKill_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM soundness interface (`PTMSemIface_v1.lean`)

Frozen statements for the parallel soundness work on top of `Holds` (`PTMSem_v1`).
* `DigitFacts ly L R`: the digit lemmas of one layout as hypotheses. Every model lemma is proved against it, and one
  lemma per layout proves it from `MaskFacts` (`PTMDigits_v1`) and `layOK`.
* One `def ...Spec : Prop` per soundness item. Consumers take a `Spec` as a hypothesis, the owner proves it once.
* Kill operations come in two families. `RB` (real base) statements take `hreal`, so they apply only where every base
  coordinate is real. `CS` (complex safe) statements hold on the whole complex polydisc.
-/

namespace PTM

open Finset

/-- the convolution of two coefficient functions on `K` -/
def conv {n : ℕ} (K : Finset (Fin n → ℕ)) (p q : (Fin n → ℕ) → ℤ) (g : Fin n → ℕ) : ℤ :=
  ∑ a ∈ K, ∑ c ∈ K, if a + c = g then p a * q c else 0

/-- the digit facts of one layout, for the semantic layout `L` and the data range `R` -/
structure DigitFacts {n : ℕ} (ly : Lay) (L : SL n) (R : Finset (Fin n → ℕ)) : Prop where
  hSC : ly.SC = L.SC
  hSCs : L.SC + 10 < L.s
  hONE : ly.ONE = 2 ^ L.SC
  hHALF : ly.HALF = 2 ^ (L.s - 1)
  hNK : ly.NK = L.K.card
  hK : ∀ a ∈ L.K, ∀ i, 2 * a i < L.Dv i
  hKR : L.K ⊆ R
  h0 : (0 : Fin n → ℕ) ∈ L.K
  hE : ∀ i : Fin n, (Pi.single i 1 : Fin n → ℕ) ∈ L.K
  hVSH : ∀ i : Fin n, ly.VSH.getD (i : ℕ) 0 = L.s * idx L.Dv (Pi.single i 1)
  part_spec : ∀ c : (Fin n → ℕ) → ℤ,
    (∀ g ∈ Gbox L.Dv, -(2 : ℤ) ^ (L.s - 1) ≤ c g ∧ c g < 2 ^ (L.s - 1)) →
    ∑ g ∈ Gbox L.Dv, (c g).natAbs < 2 ^ L.s - 1 →
    (part ly (kron L.s L.Dv (Gbox L.Dv) c)).P = kron L.s L.Dv L.K (fun g => c g / 2 ^ L.SC) ∧
    (part ly (kron L.s L.Dv (Gbox L.Dv) c)).ks = ∑ g ∈ L.K, (c g).natAbs ∧
    (part ly (kron L.s L.Dv (Gbox L.Dv) c)).drop = ∑ g ∈ Gbox L.Dv \ L.K, (c g).natAbs
  l1N_spec : ∀ c : (Fin n → ℕ) → ℤ,
    (∀ g ∈ R, -(2 : ℤ) ^ (L.s - 1) ≤ c g ∧ c g < 2 ^ (L.s - 1)) →
    ∑ g ∈ R, (c g).natAbs < 2 ^ L.s - 1 →
    l1N ly (kron L.s L.Dv R c) = ∑ g ∈ R, (c g).natAbs
  mkOk1_spec : ∀ P : ℤ, mkOk1 ly P = true →
    ∃ c : (Fin n → ℕ) → ℤ, P = kron L.s L.Dv L.K c ∧ l1N ly P = ∑ g ∈ L.K, (c g).natAbs
  dig0_spec : ∀ c : (Fin n → ℕ) → ℤ,
    (∀ g ∈ R, -(2 : ℤ) ^ (L.s - 1) ≤ c g ∧ c g < 2 ^ (L.s - 1)) →
    dig0 ly (kron L.s L.Dv R c) = c 0

/-! ## Model operations (S4, S5) -/

/-- S4 -/
def HoldsMulSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n → ∀ {A B : CM} {f g : (ℕ → ℂ) → ℂ}, Holds L P A f → Holds L P B g →
      (mul ly A B).2 = true → Holds L P (mul ly A B).1 (fun b => f b * g b)

/-- S5: `norm` keeps the function -/
def HoldsNormSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)} {M : CM} {f : (ℕ → ℂ) → ℂ}, Holds L P M f → (norm ly M).2 = true →
      Holds L P (norm ly M).1 f

/-- S5: a checked data model holds its own polynomial -/
def HoldsMkSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ (P : Set (ℕ → ℂ)) {re im : ℤ}, (mk ly re im).2 = true →
      ∃ cr ci : (Fin n → ℕ) → ℤ, Holds L P (mk ly re im).1 (fun b => pval L.SC L.K cr ci b)

/-- S5: constants -/
def HoldsCstSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ (P : Set (ℕ → ℂ)) (a c : ℤ), Holds L P (PTM.cst a c) (fun _ => ((a : ℂ) + (c : ℂ) * Complex.I) / 2 ^ L.SC)

/-- S5: base variables -/
def HoldsBvarSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ (P : Set (ℕ → ℂ)) (i : Fin n), Holds L P (bvar ly i) (fun b => b i)

/-- S5: reciprocals, with any seed that holds some function exactly -/
def HoldsRcpSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n → ∀ {A S : CM} {f ρ : (ℕ → ℂ) → ℂ}, Holds L P A f → Holds L P S ρ →
      (rcp ly A S).2 = true → Holds L P (rcp ly A S).1 (fun b => (f b)⁻¹)

/-- S5: a passing reciprocal guard makes the argument nonzero on `P` -/
def RcpNonzeroSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n → ∀ {A S : CM} {f ρ : (ℕ → ℂ) → ℂ}, Holds L P A f → Holds L P S ρ →
      (rcp ly A S).2 = true → ∀ b ∈ P, f b ≠ 0

/-! ## Term programs (S7) -/

/-- every reciprocal node of `prog` has a nonzero argument at the base point `b` -/
def RcpNZ (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (prog : List Node) : Prop :=
  ∀ m < prog.length, ∀ x r : ℕ, prog.getD m (.cst 0 0) = .rcp x r →
    (semP SC b fins pins (prog.take m)).getD (x - 1) 0 ≠ 0

/-- base-variable references stay below `n` -/
def ProgWF (n : ℕ) (prog : List Node) : Prop := ∀ nd ∈ prog, ∀ i : ℕ, nd = .bv i → i < n

/-- S7: every node of a program whose guards pass holds its complex value, and every reciprocal is defined -/
def EvalPSoundSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n → ∀ (prog : List Node), ProgWF n prog →
    ∀ (fins pins seeds : List CM) (finsF pinsF : (ℕ → ℂ) → List ℂ),
      (∀ j, Holds L P (fins.getD j zero) (fun b => (finsF b).getD j 0)) →
      (∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0)) →
      (∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ) →
      (evalP ly prog fins pins seeds).2 = true →
      (∀ k, Holds L P (nodeAt (evalP ly prog fins pins seeds).1 k)
          (fun b => semAt L.SC b (finsF b) (pinsF b) prog k)) ∧
        ∀ b ∈ P, RcpNZ L.SC b (finsF b) (pinsF b) prog

/-! ## Tubes (T1) and disjointness (T3) -/

/-- the fibre system of a term program: component `i` is output node `Fo i` -/
noncomputable def sysF (SC : ℕ) (Fp : List Node) (Fo : List ℕ) (pinsF : (ℕ → ℂ) → List ℂ) (b : ℕ → ℂ)
    (z : List ℂ) (i : ℕ) : ℂ :=
  semAt SC b z (pinsF b) Fp (Fo.getD i 0)

/-- a unique zero of `F b` in the closed tube of radii `rad / 2 ^ SC` around `cenF b`, at every base point -/
def TubeZero (SC : ℕ) (P : Set (ℕ → ℂ)) (F : (ℕ → ℂ) → List ℂ → ℕ → ℂ) (m : ℕ) (cenF : (ℕ → ℂ) → List ℂ)
    (rad : List ℕ) : Prop :=
  ∀ b ∈ P, ∃! z : List ℂ, z.length = m ∧
    (∀ j < m, ‖z.getD j 0 - (cenF b).getD j 0‖ ≤ (rad.getD j 0 : ℝ) / 2 ^ SC) ∧ ∀ i < m, F b z i = 0

/-- T1: a passing tube check with the Jacobian program from `diffP` gives a unique zero in the tube -/
def TubeSoundSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n →
    ∀ (Fp : List Node) (Fo : List ℕ) (cenD : List (Int × Int)) (rad : List ℕ) (YD : List (List (Int × Int)))
      (pins : List CM) (seedD : List (Int × Int)) (pinsF : (ℕ → ℂ) → List ℂ),
      ProgWF n Fp →
      (∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0)) →
      tubeCheck ly Fp Fo (diffP (Int.ofNat ly.ONE) cenD.length Fp).1
        (jacOut (diffP (Int.ofNat ly.ONE) cenD.length Fp).2 Fo cenD.length) cenD rad YD pins seedD = true →
      ∃ cenF : (ℕ → ℂ) → List ℂ,
        (∀ j, Holds L P ((mkAll ly cenD).1.getD j zero) (fun b => (cenF b).getD j 0)) ∧
        TubeZero L.SC P (sysF L.SC Fp Fo pinsF) cenD.length cenF rad

/-! ## Kill operations -/

/-- CS: the certified lower bound `loOk` -/
def LoOkCSSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n → ∀ {M : CM} {f : (ℕ → ℂ) → ℂ} {l : ℕ}, Holds L P M f →
      loOk ly M l = true → ∀ b ∈ P, (l : ℝ) / 2 ^ L.SC ≤ ‖f b‖

/-- CS: the exact upper bound `hiV` -/
def HiVCSSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n → ∀ {M : CM} {f : (ℕ → ℂ) → ℂ}, Holds L P M f → M.L < ly.HALF →
      ∀ b ∈ P, ‖f b‖ ≤ (hiV ly M : ℝ) / 2 ^ L.SC

/-- RB: `imGt` bounds the imaginary part at real base points only -/
def ImGtRBSpec : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n → (∀ b ∈ P, ∀ i < n, (b i).im = 0) →
    ∀ {M : CM} {f : (ℕ → ℂ) → ℂ} {T : ℕ}, Holds L P M f → imGt ly M T = true →
      ∀ b ∈ P, (T : ℝ) / 2 ^ L.SC < |(f b).im|

/-- RB: coefficient-wise conjugation is the conjugate function at real base points only -/
def ConjRRBSpec : Prop :=
  ∀ {n : ℕ} {L : SL n} {P : Set (ℕ → ℂ)}, (∀ b ∈ P, ∀ i < n, (b i).im = 0) →
    ∀ {M : CM} {f : (ℕ → ℂ) → ℂ}, Holds L P M f → Holds L P (conjR M) (fun b => (starRingEnd ℂ) (f b))

end PTM

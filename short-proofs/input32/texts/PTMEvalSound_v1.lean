import PTMSemIface_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM: soundness of the program evaluator (`PTMEvalSound_v1.lean`, S7)

`evalPSoundSpec_proof`: the operation statements of `PTMSemIface_v1` (`HoldsMulSpec`, `HoldsNormSpec`, `HoldsCstSpec`,
`HoldsBvarSpec`, `HoldsRcpSpec`, `RcpNonzeroSpec`) give `EvalPSoundSpec`. `evalP_sound` and `evalP_rcpNZ` are the two
halves of `EvalPSoundSpec` with every hypothesis written out.

Fold invariant (`evalP_inv`), for every prefix `pre` of the program whose guards pass:
* `∀ i, Holds L P ((evalP ly pre ..).1.getD i zero) (fun b => (semP L.SC b (finsF b) (pinsF b) pre).getD i 0)`
  (both lists are newest first, and an index past the end reads `zero` and `0`, which `holds_zero` covers),
* `RcpNZ` of the prefix at every base point of `P`.
The two lists have the length of the prefix (`evalP_length`, `semP_length`), which turns `nodeAt` and `semAt` into the
same `getD` index.
-/

namespace PTM

/-! ## Fold lemmas -/

theorem evalP_nil (ly : Lay) (fins pins seeds : List CM) : evalP ly [] fins pins seeds = ([], true) := rfl

theorem evalP_snoc (ly : Lay) (pre : List Node) (nd : Node) (fins pins seeds : List CM) :
    evalP ly (pre ++ [nd]) fins pins seeds = step ly fins pins seeds (evalP ly pre fins pins seeds) nd := by
  unfold evalP
  rw [List.foldl_append]
  rfl

theorem semP_nil (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) : semP SC b fins pins [] = [] := rfl

theorem semP_snoc (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (pre : List Node) (nd : Node) :
    semP SC b fins pins (pre ++ [nd]) = semStep SC b fins pins (semP SC b fins pins pre) nd := by
  unfold semP
  rw [List.foldl_append]
  rfl

theorem step_length (ly : Lay) (fins pins seeds : List CM) (acc : List CM × Bool) (nd : Node) :
    (step ly fins pins seeds acc nd).1.length = acc.1.length + 1 := by
  cases nd <;> rfl

theorem semStep_length (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (acc : List ℂ) (nd : Node) :
    (semStep SC b fins pins acc nd).length = acc.length + 1 := by
  cases nd <;> rfl

theorem evalP_length (ly : Lay) (prog : List Node) (fins pins seeds : List CM) :
    (evalP ly prog fins pins seeds).1.length = prog.length := by
  induction prog using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre nd ih => rw [evalP_snoc, step_length, ih, List.length_append, List.length_singleton]

theorem semP_length (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (prog : List Node) :
    (semP SC b fins pins prog).length = prog.length := by
  induction prog using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre nd ih => rw [semP_snoc, semStep_length, ih, List.length_append, List.length_singleton]

/-- the guard of a step is the AND of the old guard and the guard of the operation -/
theorem step_guard (ly : Lay) (fins pins seeds : List CM) (acc : List CM × Bool) (nd : Node)
    (h : (step ly fins pins seeds acc nd).2 = true) : acc.2 = true := by
  cases nd with
  | bv i => exact h
  | fv j => exact h
  | pv k => exact h
  | cst a c => exact h
  | add x y => exact h
  | sub x y => exact h
  | neg x => exact h
  | mul x y =>
    have h' : (acc.2 && (PTM.mul ly (getB acc.1 x) (getB acc.1 y)).2) = true := h
    exact (Bool.and_eq_true_iff.mp h').1
  | smul k x => exact h
  | rcp x r =>
    have h' : (acc.2 && (PTM.rcp ly (getB acc.1 x) (seeds.getD r zero)).2) = true := h
    exact (Bool.and_eq_true_iff.mp h').1
  | norm x =>
    have h' : (acc.2 && (PTM.norm ly (getB acc.1 x)).2) = true := h
    exact (Bool.and_eq_true_iff.mp h').1

/-- a passing program has passing prefixes -/
theorem evalP_guard_prefix (ly : Lay) (pre suf : List Node) (fins pins seeds : List CM)
    (h : (evalP ly (pre ++ suf) fins pins seeds).2 = true) : (evalP ly pre fins pins seeds).2 = true := by
  induction suf using List.reverseRecOn with
  | nil => rwa [List.append_nil] at h
  | append_singleton suf nd ih =>
    rw [← List.append_assoc, evalP_snoc] at h
    exact ih (step_guard ly fins pins seeds _ nd h)

theorem getD_snoc_lt {α : Type} (l : List α) (a d : α) {m : ℕ} (h : m < l.length) :
    (l ++ [a]).getD m d = l.getD m d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_length {α : Type} (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]

/-! ## One step -/

section Step

variable {n : ℕ} {L : SL n} {P : Set (ℕ → ℂ)}

/-- a new head on both lists keeps the index-wise invariant -/
theorem holds_getD_cons {m : CM} {l : List CM} {v : (ℕ → ℂ) → ℂ} {sem : (ℕ → ℂ) → List ℂ} (hm : Holds L P m v)
    (hl : ∀ i, Holds L P (l.getD i zero) (fun b => (sem b).getD i 0)) (i : ℕ) :
    Holds L P ((m :: l).getD i zero) (fun b => (v b :: sem b).getD i 0) := by
  cases i with
  | zero => simpa only [List.getD_cons_zero] using hm
  | succ j => simpa only [List.getD_cons_succ] using hl j

/-- one evaluator step keeps the index-wise invariant -/
theorem step_sound {ly : Lay} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) (hP : P ⊆ PD n)
    (hMul : HoldsMulSpec) (hNorm : HoldsNormSpec) (hCst : HoldsCstSpec) (hBvar : HoldsBvarSpec)
    (hRcp : HoldsRcpSpec) {fins pins seeds : List CM} {finsF pinsF : (ℕ → ℂ) → List ℂ}
    (hfins : ∀ j, Holds L P (fins.getD j zero) (fun b => (finsF b).getD j 0))
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hseeds : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    {acc : List CM × Bool} {sem : (ℕ → ℂ) → List ℂ}
    (hacc : ∀ i, Holds L P (acc.1.getD i zero) (fun b => (sem b).getD i 0))
    (nd : Node) (hwf : ∀ i : ℕ, nd = .bv i → i < n)
    (hok : (step ly fins pins seeds acc nd).2 = true) (i : ℕ) :
    Holds L P ((step ly fins pins seeds acc nd).1.getD i zero)
      (fun b => (semStep L.SC b (finsF b) (pinsF b) (sem b) nd).getD i 0) := by
  cases nd with
  | bv k =>
    have hk : k < n := hwf k rfl
    exact holds_getD_cons (hBvar D P ⟨k, hk⟩) hacc i
  | fv j => exact holds_getD_cons (hfins j) hacc i
  | pv k => exact holds_getD_cons (hpins k) hacc i
  | cst a c => exact holds_getD_cons (hCst D P a c) hacc i
  | add x y => exact holds_getD_cons (holds_add (hacc (x - 1)) (hacc (y - 1))) hacc i
  | sub x y => exact holds_getD_cons (holds_sub (hacc (x - 1)) (hacc (y - 1))) hacc i
  | neg x => exact holds_getD_cons (holds_neg (hacc (x - 1))) hacc i
  | mul x y =>
    have hok' : (acc.2 && (PTM.mul ly (getB acc.1 x) (getB acc.1 y)).2) = true := hok
    have hg : (PTM.mul ly (getB acc.1 x) (getB acc.1 y)).2 = true := (Bool.and_eq_true_iff.mp hok').2
    exact holds_getD_cons (hMul D hP (hacc (x - 1)) (hacc (y - 1)) hg) hacc i
  | smul k x => exact holds_getD_cons (holds_smul k (hacc (x - 1))) hacc i
  | rcp x r =>
    obtain ⟨ρ, hρ⟩ := hseeds r
    have hok' : (acc.2 && (PTM.rcp ly (getB acc.1 x) (seeds.getD r zero)).2) = true := hok
    have hg : (PTM.rcp ly (getB acc.1 x) (seeds.getD r zero)).2 = true := (Bool.and_eq_true_iff.mp hok').2
    exact holds_getD_cons (hRcp D hP (hacc (x - 1)) hρ hg) hacc i
  | norm x =>
    have hok' : (acc.2 && (PTM.norm ly (getB acc.1 x)).2) = true := hok
    have hg : (PTM.norm ly (getB acc.1 x)).2 = true := (Bool.and_eq_true_iff.mp hok').2
    exact holds_getD_cons (hNorm D (hacc (x - 1)) hg) hacc i

end Step

/-! ## The fold invariant -/

/-- the invariant of the evaluator fold: index-wise `Holds` between the model list and the value list, and
nonzero reciprocal arguments -/
theorem evalP_inv {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n)
    (hMul : HoldsMulSpec) (hNorm : HoldsNormSpec) (hCst : HoldsCstSpec) (hBvar : HoldsBvarSpec)
    (hRcp : HoldsRcpSpec) (hRnz : RcpNonzeroSpec) (fins pins seeds : List CM) (finsF pinsF : (ℕ → ℂ) → List ℂ)
    (hfins : ∀ j, Holds L P (fins.getD j zero) (fun b => (finsF b).getD j 0))
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hseeds : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ) (prog : List Node) :
    ProgWF n prog → (evalP ly prog fins pins seeds).2 = true →
      (∀ i, Holds L P ((evalP ly prog fins pins seeds).1.getD i zero)
          (fun b => (semP L.SC b (finsF b) (pinsF b) prog).getD i 0)) ∧
        ∀ b ∈ P, RcpNZ L.SC b (finsF b) (pinsF b) prog := by
  induction prog using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨fun i => ?_, ?_⟩
    · have h0 := holds_zero L P
      have e1 : (evalP ly [] fins pins seeds).1.getD i zero = zero := by
        rw [evalP_nil]; exact List.getD_nil
      have e2 : (fun b => (semP L.SC b (finsF b) (pinsF b) []).getD i 0) = fun _ => (0 : ℂ) := by
        funext b; rw [semP_nil]; exact List.getD_nil
      rw [e1, e2]
      exact h0
    · intro b _ m hm
      exact absurd hm (Nat.not_lt_zero m)
  | append_singleton pre nd ih =>
    intro hwf hok
    rw [evalP_snoc] at hok
    have hok' : (evalP ly pre fins pins seeds).2 = true := step_guard ly fins pins seeds _ nd hok
    have hwf' : ProgWF n pre := fun nd' hnd' => hwf nd' (List.mem_append_left _ hnd')
    have hwfnd : ∀ i : ℕ, nd = .bv i → i < n :=
      hwf nd (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨ih1, ih2⟩ := ih hwf' hok'
    refine ⟨fun i => ?_, ?_⟩
    · have h := step_sound D hP hMul hNorm hCst hBvar hRcp hfins hpins hseeds
        (acc := evalP ly pre fins pins seeds) (sem := fun b => semP L.SC b (finsF b) (pinsF b) pre) ih1 nd hwfnd
        hok i
      have e2 : (fun b => (semP L.SC b (finsF b) (pinsF b) (pre ++ [nd])).getD i 0) =
          fun b => (semStep L.SC b (finsF b) (pinsF b) (semP L.SC b (finsF b) (pinsF b) pre) nd).getD i 0 := by
        funext b; rw [semP_snoc]
      rw [evalP_snoc, e2]
      exact h
    · intro b hb m hm x r hmr
      rcases Nat.lt_or_ge m pre.length with hlt | hge
      · rw [getD_snoc_lt pre nd _ hlt] at hmr
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact ih2 b hb m hlt x r hmr
      · have hm' : m = pre.length := by
          rw [List.length_append, List.length_singleton] at hm
          omega
        subst hm'
        rw [getD_snoc_length] at hmr
        subst hmr
        have e3 : List.take pre.length (pre ++ [Node.rcp x r]) = pre := by simp
        rw [e3]
        obtain ⟨ρ, hρ⟩ := hseeds r
        have hok2 : ((evalP ly pre fins pins seeds).2 &&
            (PTM.rcp ly (getB (evalP ly pre fins pins seeds).1 x) (seeds.getD r zero)).2) = true := hok
        have hg : (PTM.rcp ly (getB (evalP ly pre fins pins seeds).1 x) (seeds.getD r zero)).2 = true :=
          (Bool.and_eq_true_iff.mp hok2).2
        exact hRnz D hP (ih1 (x - 1)) hρ hg b hb

/-! ## S7 -/

/-- S7: the operation statements give the soundness of the program evaluator -/
theorem evalPSoundSpec_proof (hmul : HoldsMulSpec) (hnorm : HoldsNormSpec) (hcst : HoldsCstSpec)
    (hbvar : HoldsBvarSpec) (hrcp : HoldsRcpSpec) (hrnz : RcpNonzeroSpec) : EvalPSoundSpec := by
  intro n ly L R D P hP prog hwf fins pins seeds finsF pinsF hfins hpins hseeds hok
  obtain ⟨h1, h2⟩ := evalP_inv D hP hmul hnorm hcst hbvar hrcp hrnz fins pins seeds finsF pinsF hfins hpins hseeds
    prog hwf hok
  refine ⟨fun k => ?_, h2⟩
  have e1 : nodeAt (evalP ly prog fins pins seeds).1 k =
      (evalP ly prog fins pins seeds).1.getD (prog.length - 1 - k) zero := by
    unfold nodeAt
    rw [evalP_length]
    rfl
  have e2 : (fun b => semAt L.SC b (finsF b) (pinsF b) prog k) =
      fun b => (semP L.SC b (finsF b) (pinsF b) prog).getD (prog.length - 1 - k) 0 := by
    funext b
    unfold semAt
    simp only [semP_length]
  rw [e1, e2]
  exact h1 (prog.length - 1 - k)

/-- S7, model half, every hypothesis written out: each node of a program whose guards pass holds its complex
value -/
theorem evalP_sound (hmul : HoldsMulSpec) (hnorm : HoldsNormSpec) (hcst : HoldsCstSpec) (hbvar : HoldsBvarSpec)
    (hrcp : HoldsRcpSpec) (hrnz : RcpNonzeroSpec)
    {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (prog : List Node)
    (hwf : ∀ nd ∈ prog, ∀ i : ℕ, nd = .bv i → i < n) (fins pins seeds : List CM)
    (finsF pinsF : (ℕ → ℂ) → List ℂ)
    (hfins : ∀ j, Holds L P (fins.getD j zero) (fun b => (finsF b).getD j 0))
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hseeds : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    (hok : (evalP ly prog fins pins seeds).2 = true) (k : ℕ) :
    Holds L P (nodeAt (evalP ly prog fins pins seeds).1 k) (fun b => semAt L.SC b (finsF b) (pinsF b) prog k) :=
  (evalPSoundSpec_proof hmul hnorm hcst hbvar hrcp hrnz D hP prog hwf fins pins seeds finsF pinsF hfins hpins
    hseeds hok).1 k

/-- S7, reciprocal half, every hypothesis written out: each reciprocal argument of a program whose guards pass is
nonzero on `P` -/
theorem evalP_rcpNZ (hmul : HoldsMulSpec) (hnorm : HoldsNormSpec) (hcst : HoldsCstSpec) (hbvar : HoldsBvarSpec)
    (hrcp : HoldsRcpSpec) (hrnz : RcpNonzeroSpec)
    {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (prog : List Node)
    (hwf : ∀ nd ∈ prog, ∀ i : ℕ, nd = .bv i → i < n) (fins pins seeds : List CM)
    (finsF pinsF : (ℕ → ℂ) → List ℂ)
    (hfins : ∀ j, Holds L P (fins.getD j zero) (fun b => (finsF b).getD j 0))
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hseeds : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    (hok : (evalP ly prog fins pins seeds).2 = true) :
    ∀ b ∈ P, RcpNZ L.SC b (finsF b) (pinsF b) prog :=
  (evalPSoundSpec_proof hmul hnorm hcst hbvar hrcp hrnz D hP prog hwf fins pins seeds finsF pinsF hfins hpins
    hseeds hok).2

end PTM

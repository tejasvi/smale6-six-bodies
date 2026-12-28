import PTMSemIface2_v1
noncomputable section

set_option autoImplicit false

/-!
# `diffP` keeps base-variable references in range (`PTMDiffWF_v1.lean`)

`diffPWFSpec : DiffPWFSpec`. Every node emitted by `dStep` for an input node `a` is either `a` itself (cases `bv`, `fv`,
`pv`, `cst`) or a node that is no base variable, and the two seed nodes of `diffP` are constants. So every `bv i` of
`(diffP one nf prog).1` is a `bv i` of `prog`.
-/

namespace PTM

/-- the nodes added from `st` to `st'` are no base variables -/
def NoBv (st st' : DSt) : Prop := ∀ nd ∈ st'.out, nd ∈ st.out ∨ ∀ i, nd ≠ .bv i

theorem NoBv.refl (st : DSt) : NoBv st st := fun _ h => Or.inl h

theorem NoBv.trans {s1 s2 s3 : DSt} (h1 : NoBv s1 s2) (h2 : NoBv s2 s3) : NoBv s1 s3 := by
  intro nd hnd
  rcases h2 nd hnd with h | h
  · exact h1 nd h
  · exact Or.inr h

theorem NoBv.emit (st : DSt) (t : Node) (ht : ∀ i, t ≠ .bv i) : NoBv st (st.emit t) := by
  intro nd hnd
  rcases List.mem_cons.mp hnd with h | h
  · right
    rw [h]
    exact ht
  · exact Or.inl h

theorem noBv_dAdd (st : DSt) (a b : Option ℕ) : NoBv st (dAdd st a b).1 := by
  rcases a with _ | p <;> rcases b with _ | q
  · exact NoBv.refl st
  · exact NoBv.refl st
  · exact NoBv.refl st
  · exact NoBv.emit st _ (fun i h => Node.noConfusion h)

theorem noBv_dSub (st : DSt) (a b : Option ℕ) : NoBv st (dSub st a b).1 := by
  rcases a with _ | p <;> rcases b with _ | q
  · exact NoBv.refl st
  · exact NoBv.emit st _ (fun i h => Node.noConfusion h)
  · exact NoBv.refl st
  · exact NoBv.emit st _ (fun i h => Node.noConfusion h)

theorem noBv_dNeg (st : DSt) (a : Option ℕ) : NoBv st (dNeg st a).1 := by
  rcases a with _ | p
  · exact NoBv.refl st
  · exact NoBv.emit st _ (fun i h => Node.noConfusion h)

theorem noBv_dSmul (st : DSt) (k : Int) (a : Option ℕ) : NoBv st (dSmul st k a).1 := by
  rcases a with _ | p
  · exact NoBv.refl st
  · exact NoBv.emit st _ (fun i h => Node.noConfusion h)

theorem noBv_dMul (st : DSt) (vx vy : ℕ) (a b : Option ℕ) : NoBv st (dMul st vx vy a b).1 := by
  rcases a with _ | p <;> rcases b with _ | q
  · exact NoBv.refl st
  · exact NoBv.emit st _ (fun i h => Node.noConfusion h)
  · exact NoBv.emit st _ (fun i h => Node.noConfusion h)
  · exact ((NoBv.emit st _ (fun i h => Node.noConfusion h)).trans
      (NoBv.emit _ _ (fun i h => Node.noConfusion h))).trans (NoBv.emit _ _ (fun i h => Node.noConfusion h))

theorem noBv_dRcp (st : DSt) (qp : ℕ) (a : Option ℕ) : NoBv st (dRcp st qp a).1 := by
  rcases a with _ | p
  · exact NoBv.refl st
  · exact (NoBv.emit st _ (fun i h => Node.noConfusion h)).trans (NoBv.emit _ _ (fun i h => Node.noConfusion h))

theorem noBv_dMap (f : DSt → ℕ → DSt × Option ℕ) (hf : ∀ s j, NoBv s (f s j).1) :
    ∀ (k j : ℕ) (s : DSt), NoBv s (dMap s f k j).1 := by
  intro k
  induction k with
  | zero => intro j s; exact NoBv.refl s
  | succ k ih => intro j s; exact (hf s j).trans (ih (j + 1) (f s j).1)

/-- every node emitted by `dStep` is the processed node itself or no base variable -/
theorem dStep_out (nf : ℕ) (st : DSt) (a : Node) :
    ∀ nd ∈ (dStep nf st a).out, nd ∈ st.out ∨ (∀ i, nd ≠ .bv i) ∨ nd = a := by
  have hsimple : ∀ t : Node, ∀ nd ∈ (st.emit t).out, nd ∈ st.out ∨ (∀ i, nd ≠ .bv i) ∨ nd = t := by
    intro t nd hnd
    rcases List.mem_cons.mp hnd with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hlift : ∀ {st' : DSt}, NoBv st st' → ∀ nd ∈ st'.out, nd ∈ st.out ∨ (∀ i, nd ≠ .bv i) ∨ nd = a := by
    intro st' h nd hnd
    rcases h nd hnd with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  cases a with
  | bv i => exact hsimple _
  | fv k => exact hsimple _
  | pv k => exact hsimple _
  | cst a b => exact hsimple _
  | add x y =>
    exact hlift ((NoBv.emit st _ (fun i h => Node.noConfusion h)).trans
      (noBv_dMap _ (fun s j => noBv_dAdd s _ _) nf 0 _))
  | sub x y =>
    exact hlift ((NoBv.emit st _ (fun i h => Node.noConfusion h)).trans
      (noBv_dMap _ (fun s j => noBv_dSub s _ _) nf 0 _))
  | neg x =>
    exact hlift ((NoBv.emit st _ (fun i h => Node.noConfusion h)).trans
      (noBv_dMap _ (fun s j => noBv_dNeg s _) nf 0 _))
  | mul x y =>
    exact hlift ((NoBv.emit st _ (fun i h => Node.noConfusion h)).trans
      (noBv_dMap _ (fun s j => noBv_dMul s _ _ _ _) nf 0 _))
  | smul k x =>
    exact hlift ((NoBv.emit st _ (fun i h => Node.noConfusion h)).trans
      (noBv_dMap _ (fun s j => noBv_dSmul s k _) nf 0 _))
  | rcp x r =>
    exact hlift (((NoBv.emit st _ (fun i h => Node.noConfusion h)).trans
      (NoBv.emit _ _ (fun i h => Node.noConfusion h))).trans (noBv_dMap _ (fun s j => noBv_dRcp s _ _) nf 0 _))
  | norm x =>
    exact hlift (NoBv.emit st _ (fun i h => Node.noConfusion h))

theorem fold_out (nf n : ℕ) : ∀ (prog : List Node) (st : DSt), (∀ nd ∈ st.out, ∀ i, nd = .bv i → i < n) →
    (∀ nd ∈ prog, ∀ i, nd = .bv i → i < n) → ∀ nd ∈ (prog.foldl (dStep nf) st).out, ∀ i, nd = .bv i → i < n := by
  intro prog
  induction prog with
  | nil => intro st h _; exact h
  | cons a prog ih =>
    intro st hst hprog
    rw [List.foldl_cons]
    apply ih
    · intro nd hnd i hi
      rcases dStep_out nf st a nd hnd with h | h | h
      · exact hst nd h i hi
      · exact absurd hi (h i)
      · exact hprog a List.mem_cons_self i (h ▸ hi)
    · intro nd hnd
      exact hprog nd (List.mem_cons_of_mem _ hnd)

/-- `DiffPWFSpec`: the differentiated program keeps base-variable references below `n` -/
theorem diffPWFSpec : DiffPWFSpec := by
  intro one nf n prog hWF nd hnd i hi
  have hnd' : nd ∈ (prog.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩).out := List.mem_reverse.mp hnd
  refine fold_out nf n prog _ ?_ hWF nd hnd' i hi
  intro nd hnd i hi
  rcases List.mem_cons.mp hnd with h | h
  · rw [h] at hi
    exact Node.noConfusion hi
  · rcases List.mem_cons.mp h with h | h
    · rw [h] at hi
      exact Node.noConfusion hi
    · exact absurd h (List.not_mem_nil)

end PTM

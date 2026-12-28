import PTMSemSym_v1
noncomputable section

set_option autoImplicit false

/-!
# Programs with named nodes (`NamedNodes.lean`)

`semAt_eq_eval` of `PTMSemSym_v1` unfolds a program node down to the inputs: the tree of a long program with shared nodes is too big.
Here the walk stops at the nodes of a list `stop`: a later node sees a named node `j` as `.bv j`, and `.bv j` is read as the value of
node `j`. So every named node has a small tree over the earlier named nodes.
`semAt_stop`: `semAt prog k = (stopAt stop prog k).eval (fun j => semAt prog j)`, for every program without base variables.
-/

namespace PTM

/-- the tree of one node over the trees of the earlier nodes (newest first) -/
def symNode (acc : List SE) (nd : Node) : SE := (symStep acc nd).headD SE.zero

/-- one step: first list = what later nodes see, second list = the trees -/
def stopStep (stop : List ℕ) (st : List SE × List SE) (nd : Node) : List SE × List SE :=
  ((if stop.elem st.1.length then .bv st.1.length else symNode st.1 nd) :: st.1, symNode st.1 nd :: st.2)

/-- the tree of node `k` over the named nodes `stop` -/
def stopAt (stop : List ℕ) (prog : List Node) (k : ℕ) : SE :=
  let r := (prog.foldl (stopStep stop) ([], [])).2
  r.getD (r.length - 1 - k) SE.zero

/-- not a base variable -/
def nBv : Node → Bool
  | .bv _ => false
  | _ => true

/-- the program has no base variable -/
def noBv (prog : List Node) : Bool := prog.all nBv

section

variable (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ)

theorem symStep_eq (acc : List SE) (nd : Node) : symStep acc nd = symNode acc nd :: acc := by cases nd <;> rfl

theorem semP_appendN (p q : List Node) : ∃ X : List ℂ, X.length = q.length ∧ semP SC b fins pins (p ++ q) = X ++ semP SC b fins pins p := by
  unfold semP
  rw [List.foldl_append]
  generalize p.foldl (semStep SC b fins pins) [] = acc
  induction q generalizing acc with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons nd q ih =>
    rw [List.foldl_cons]
    have e : ∃ v, semStep SC b fins pins acc nd = v :: acc := by cases nd <;> exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := e
    obtain ⟨X, h1, h2⟩ := ih (v :: acc)
    refine ⟨X ++ [v], by rw [List.length_append, h1]; rfl, ?_⟩
    rw [hv, h2, List.append_assoc]
    rfl

theorem semP_lengthN (p : List Node) : (semP SC b fins pins p).length = p.length := by
  obtain ⟨X, h1, h2⟩ := semP_appendN SC b fins pins [] p
  rw [List.nil_append] at h2
  rw [h2, List.length_append, h1]
  rfl

/-- the values of the first nodes do not depend on the later ones -/
theorem semAt_appendN (p q : List Node) {k : ℕ} (hk : k < p.length) :
    semAt SC b fins pins (p ++ q) k = semAt SC b fins pins p k := by
  obtain ⟨X, h1, h2⟩ := semP_appendN SC b fins pins p q
  show (semP SC b fins pins (p ++ q)).getD ((semP SC b fins pins (p ++ q)).length - 1 - k) 0 =
    (semP SC b fins pins p).getD ((semP SC b fins pins p).length - 1 - k) 0
  have hl := semP_lengthN SC b fins pins p
  rw [h2, List.length_append, List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

theorem semStep_noBv (V : ℕ → ℂ) (acc : List ℂ) {nd : Node} (h : nBv nd = true) :
    semStep SC V fins pins acc nd = semStep SC b fins pins acc nd := by
  cases nd <;> first | rfl | simp [nBv] at h

/-- **a node is its small tree over the named nodes** -/
theorem semAt_stop (stop : List ℕ) (prog : List Node) (h : noBv prog = true) (k : ℕ) :
    semAt SC b fins pins prog k =
      (stopAt stop prog k).eval SC (fun j => semAt SC b fins pins prog j) fins pins := by
  set V : ℕ → ℂ := fun j => semAt SC b fins pins prog j with hV
  have key : ∀ (p q : List Node), prog = p ++ q →
      ((p.foldl (stopStep stop) ([], [])).1.map (SE.eval SC V fins pins) = semP SC b fins pins p) ∧
      ((p.foldl (stopStep stop) ([], [])).2.map (SE.eval SC V fins pins) = semP SC b fins pins p) := by
    intro p
    induction p using List.reverseRecOn with
    | nil => intro q _; exact ⟨rfl, rfl⟩
    | append_singleton p nd ih =>
      intro q hq
      have hq' : prog = p ++ ([nd] ++ q) := by rw [hq, List.append_assoc]
      obtain ⟨i1, i2⟩ := ih _ hq'
      have hnd : nBv nd = true :=
        List.all_eq_true.mp h nd (by rw [hq]; simp)
      have hs : semP SC b fins pins (p ++ [nd]) =
          (symNode (p.foldl (stopStep stop) ([], [])).1 nd).eval SC V fins pins :: semP SC b fins pins p := by
        show (p ++ [nd]).foldl (semStep SC b fins pins) [] = _
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        show semStep SC b fins pins (semP SC b fins pins p) nd = _
        rw [← semStep_noBv SC b fins pins V _ hnd, ← i1, semStep_map, symStep_eq, List.map_cons]
      have hlen : (p.foldl (stopStep stop) ([], [])).1.length = p.length := by
        have := congrArg List.length i1
        rwa [List.length_map, semP_lengthN] at this
      have hval : V p.length = (symNode (p.foldl (stopStep stop) ([], [])).1 nd).eval SC V fins pins := by
        show semAt SC b fins pins prog p.length = _
        rw [hq, semAt_appendN SC b fins pins (p ++ [nd]) q (by simp)]
        show (semP SC b fins pins (p ++ [nd])).getD ((semP SC b fins pins (p ++ [nd])).length - 1 - p.length) 0 = _
        rw [hs, List.length_cons, semP_lengthN, Nat.add_sub_cancel, Nat.sub_self]
        rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hs]
      refine ⟨?_, ?_⟩
      · show List.map _ ((if _ then _ else _) :: _) = _
        rw [List.map_cons, i1, hlen]
        congr 1
        split_ifs
        · exact hval
        · rfl
      · show List.map _ (_ :: _) = _
        rw [List.map_cons, i2]
  obtain ⟨-, h2⟩ := key prog [] (List.append_nil _).symm
  show (semP SC b fins pins prog).getD ((semP SC b fins pins prog).length - 1 - k) 0 = _
  rw [← h2, List.length_map, getD_map_eval]
  rfl

end

end PTM

#print axioms PTM.semAt_stop

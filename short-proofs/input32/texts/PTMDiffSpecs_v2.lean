import Mathlib
import PTMSemIface2_v1
import PTMDiffSound_v2
noncomputable section

set_option autoImplicit false

/-!
# S8 in the interface form (`PTMDiffSpecs_v2.lean`)

* `diffPSound : DiffPSoundSpec`: the `StOK` fold of `PTMDiffSound_v2` with the reciprocal hypothesis `RcpNZ`.
* `diffPRcp : DiffPRcpSpec`: a value-only invariant `VOK` along the fold of `dStep`, for any fibre list. `dStep`
  emits the value node of each input node first, so the output program before that node is the output of the state,
  and the argument of an emitted `rcp` reads the value of the input argument.
-/

namespace PTM

/-! ## S8 with `RcpNZ` -/

theorem stOK_prefix_nz (SC : ℕ) (one : ℤ) (hone : (one : ℂ) = 2 ^ SC) (nf : ℕ) (prog : List Node) (b : ℕ → ℂ)
    (pins : List ℂ) (z : Fin nf → ℂ) (hrcp : RcpNZ SC b (List.ofFn z) pins prog) :
    ∀ l : List Node, l <+: prog → StOK SC b pins nf z (l.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩) l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; exact stOK_base hone
  | append_singleton l a ih =>
    intro hpre
    obtain ⟨t, ht⟩ := hpre
    have hl : l <+: prog := ⟨[a] ++ t, by rw [← ht, List.append_assoc]⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine step_ok a (ih hl) ?_
    intro x r ha _
    have hprog : prog = l ++ a :: t := by rw [← ht, List.append_assoc, List.singleton_append]
    have hk : l.length < prog.length := by rw [hprog, List.length_append, List.length_cons]; omega
    have hget : prog.getD l.length (Node.cst 0 0) = Node.rcp x r := by
      rw [hprog, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero, ha]
    have h1 := hrcp l.length hk x r hget
    rwa [hprog, List.take_left] at h1

/-- S8 `DiffPSoundSpec`: value and fibre derivative of every input node, read from the differentiated program -/
theorem diffPSound : DiffPSoundSpec := by
  intro SC one hone nf prog b pins z hrcp k hk
  obtain ⟨_, hlen, hall⟩ := stOK_prefix_nz SC one hone nf prog b pins z hrcp prog (List.prefix_refl prog)
  have he : (diffP one nf prog).2.getD k ⟨1, []⟩ =
      (prog.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩).ents.getD (prog.length - 1 - k) ⟨1, []⟩ := by
    show (prog.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩).ents.reverse.getD k ⟨1, []⟩ = _
    rw [List.getD_reverse k (by rw [hlen]; exact hk), hlen]
  obtain ⟨_, hval, _, hder⟩ := hall (prog.length - 1 - k)
  rw [← he] at hval hder
  have hfun : (fun z' : Fin nf → ℂ => semAt SC b (List.ofFn z') pins prog k) =
      fun w => (semP SC b (List.ofFn w) pins prog).getD (prog.length - 1 - k) 0 := by
    funext w
    rw [semAt_eq]
  refine ⟨?_, ?_⟩
  · show oval SC b (List.ofFn z) pins (prog.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩)
      ((diffP one nf prog).2.getD k ⟨1, []⟩).v = _
    rw [hval, semAt_eq]
  · rw [hfun]
    exact hder

/-! ## Reciprocals of `diffP` -/

/-- the value node that `dStep` emits first for the input node `a` -/
def vnode (st : DSt) : Node → Node
  | .bv i => .bv i
  | .fv k => .fv k
  | .pv k => .pv k
  | .cst a c => .cst a c
  | .add x y => .add (st.br (entB st x).v) (st.br (entB st y).v)
  | .sub x y => .sub (st.br (entB st x).v) (st.br (entB st y).v)
  | .neg x => .neg (st.br (entB st x).v)
  | .mul x y => .mul (st.br (entB st x).v) (st.br (entB st y).v)
  | .smul k x => .smul k (st.br (entB st x).v)
  | .rcp x r => .rcp (st.br (entB st x).v) r
  | .norm x => .norm (st.br (entB st x).v)

theorem dAdd_ext (s : DSt) (a c : Option ℕ) : ExtO s (dAdd s a c).1 := by
  cases a <;> cases c
  · exact ExtO.refl s
  · exact ExtO.refl s
  · exact ExtO.refl s
  · exact ExtO.emit s _

theorem dSub_ext (s : DSt) (a c : Option ℕ) : ExtO s (dSub s a c).1 := by
  cases a <;> cases c
  · exact ExtO.refl s
  · exact ExtO.emit s _
  · exact ExtO.refl s
  · exact ExtO.emit s _

theorem dNeg_ext (s : DSt) (a : Option ℕ) : ExtO s (dNeg s a).1 := by
  cases a
  · exact ExtO.refl s
  · exact ExtO.emit s _

theorem dSmul_ext (s : DSt) (k : ℤ) (a : Option ℕ) : ExtO s (dSmul s k a).1 := by
  cases a
  · exact ExtO.refl s
  · exact ExtO.emit s _

theorem dMul_ext (s : DSt) (vx vy : ℕ) (a c : Option ℕ) : ExtO s (dMul s vx vy a c).1 := by
  cases a <;> cases c
  · exact ExtO.refl s
  · exact ExtO.emit s _
  · exact ExtO.emit s _
  · exact ⟨[_, _, _], rfl, rfl⟩

theorem dRcp_ext (s : DSt) (qp : ℕ) (a : Option ℕ) : ExtO s (dRcp s qp a).1 := by
  cases a
  · exact ExtO.refl s
  · exact ⟨[_, _], rfl, rfl⟩

theorem dMap_ext (f : DSt → ℕ → DSt × Option ℕ) (hf : ∀ s j, ExtO s (f s j).1) :
    ∀ (k : ℕ) (s0 : DSt) (j : ℕ), ExtO s0 (dMap s0 f k j).1 := by
  intro k
  induction k with
  | zero => intro s0 j; exact ExtO.refl s0
  | succ k ih => intro s0 j; exact (hf s0 j).trans (ih (f s0 j).1 (j + 1))

/-- every step emits the value node first and then appends more nodes -/
theorem dStep_shape (nf : ℕ) (st : DSt) (a : Node) :
    ∃ S : DSt, ∃ d : List (Option ℕ), ExtO (st.emit (vnode st a)) S ∧
      dStep nf st a = ⟨S.out, S.len, ⟨st.len, d⟩ :: st.ents⟩ := by
  cases a with
  | bv i => exact ⟨st.emit (.bv i), _, ExtO.refl _, rfl⟩
  | fv k => exact ⟨st.emit (.fv k), _, ExtO.refl _, rfl⟩
  | pv k => exact ⟨st.emit (.pv k), _, ExtO.refl _, rfl⟩
  | cst c1 c2 => exact ⟨st.emit (.cst c1 c2), _, ExtO.refl _, rfl⟩
  | add x y =>
    exact ⟨(dMap (st.emit (vnode st (.add x y)))
      (fun s j => dAdd s (dGet (entB st x) j) (dGet (entB st y) j)) nf 0).1, _,
      dMap_ext _ (fun s j => dAdd_ext s _ _) nf _ 0, rfl⟩
  | sub x y =>
    exact ⟨(dMap (st.emit (vnode st (.sub x y)))
      (fun s j => dSub s (dGet (entB st x) j) (dGet (entB st y) j)) nf 0).1, _,
      dMap_ext _ (fun s j => dSub_ext s _ _) nf _ 0, rfl⟩
  | neg x =>
    exact ⟨(dMap (st.emit (vnode st (.neg x))) (fun s j => dNeg s (dGet (entB st x) j)) nf 0).1, _,
      dMap_ext _ (fun s j => dNeg_ext s _) nf _ 0, rfl⟩
  | mul x y =>
    exact ⟨(dMap (st.emit (vnode st (.mul x y)))
      (fun s j => dMul s (entB st x).v (entB st y).v (dGet (entB st x) j) (dGet (entB st y) j)) nf 0).1, _,
      dMap_ext _ (fun s j => dMul_ext s _ _ _ _) nf _ 0, rfl⟩
  | smul k x =>
    exact ⟨(dMap (st.emit (vnode st (.smul k x))) (fun s j => dSmul s k (dGet (entB st x) j)) nf 0).1, _,
      dMap_ext _ (fun s j => dSmul_ext s _ _) nf _ 0, rfl⟩
  | rcp x r =>
    exact ⟨(dMap ((st.emit (vnode st (.rcp x r))).emit (.mul 1 1))
      (fun s j => dRcp s (st.len + 1) (dGet (entB st x) j)) nf 0).1, _,
      (ExtO.emit _ _).trans (dMap_ext _ (fun s j => dRcp_ext s _ _) nf _ 0), rfl⟩
  | norm x => exact ⟨st.emit (vnode st (.norm x)), _, ExtO.refl _, rfl⟩

theorem dStep_ext (nf : ℕ) (st : DSt) (a : Node) : ExtO st (dStep nf st a) := by
  obtain ⟨S, d, hext, hstep⟩ := dStep_shape nf st a
  obtain ⟨R, ho, hl⟩ := (ExtO.emit st (vnode st a)).trans hext
  rw [hstep]
  exact ⟨R, ho, hl⟩

theorem fold_ext (nf : ℕ) (t : List Node) : ∀ st : DSt, ExtO st (t.foldl (dStep nf) st) := by
  induction t with
  | nil => intro st; exact ExtO.refl st
  | cons a t ih => intro st; exact (dStep_ext nf st a).trans (ih (dStep nf st a))

/-- the output of `diffP` on `l ++ a :: t` is the output after `l`, then the value node of `a`, then more nodes -/
theorem diffP_out_split (one : ℤ) (nf : ℕ) (l t : List Node) (a : Node) :
    ∃ U : List Node, (diffP one nf (l ++ a :: t)).1 =
      (l.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩).out.reverse ++
        vnode (l.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩) a :: U := by
  generalize hst : l.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩ = st
  obtain ⟨S, d, ⟨R1, ho1, _⟩, hstep⟩ := dStep_shape nf st a
  obtain ⟨R2, ho2, _⟩ := fold_ext nf t (dStep nf st a)
  refine ⟨(R2 ++ R1).reverse, ?_⟩
  have h1 : (diffP one nf (l ++ a :: t)).1 = (t.foldl (dStep nf) (dStep nf st a)).out.reverse := by
    show ((l ++ a :: t).foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩).out.reverse = _
    rw [List.foldl_append, hst, List.foldl_cons]
  have h2 : (dStep nf st a).out = S.out := by rw [hstep]
  rw [h1, ho2, h2, ho1]
  show (R2 ++ (R1 ++ (vnode st a :: st.out))).reverse = _
  simp [List.reverse_append, List.append_assoc]

section Val

variable {SC : ℕ} {b : ℕ → ℂ} {fins pins : List ℂ}

/-- value invariant: output node `1` is zero and every entry names an output node holding the input value -/
def VOK (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (st : DSt) (l : List Node) : Prop :=
  st.len = st.out.length ∧ 2 ≤ st.len ∧ oval SC b fins pins st 1 = 0 ∧
    ∀ m, (st.ents.getD m ⟨1, []⟩).v < st.len ∧
      oval SC b fins pins st (st.ents.getD m ⟨1, []⟩).v = (semP SC b fins pins l).getD m 0

theorem vnode_val {st : DSt} {l : List Node} (h : VOK SC b fins pins st l) (a : Node) :
    nodeVal SC b fins pins (semP SC b fins pins st.out.reverse) (vnode st a) =
      nodeVal SC b fins pins (semP SC b fins pins l) a := by
  obtain ⟨hlen, _, _, hall⟩ := h
  have hb : ∀ x, (semP SC b fins pins st.out.reverse).getD (st.br (entB st x).v - 1) 0 =
      (semP SC b fins pins l).getD (x - 1) 0 := fun x =>
    (br_val hlen (hall (x - 1)).1).trans (hall (x - 1)).2
  cases a with
  | bv i => rfl
  | fv k => rfl
  | pv k => rfl
  | cst c1 c2 => rfl
  | add x y => exact congrArg₂ (fun u v => u + v) (hb x) (hb y)
  | sub x y => exact congrArg₂ (fun u v => u - v) (hb x) (hb y)
  | neg x => exact congrArg (fun u => -u) (hb x)
  | mul x y => exact congrArg₂ (fun u v => u * v) (hb x) (hb y)
  | smul k x => exact congrArg (fun u => (k : ℂ) * u) (hb x)
  | rcp x r => exact congrArg (fun u => u⁻¹) (hb x)
  | norm x => exact hb x

theorem vok_step {st : DSt} {l : List Node} (nf : ℕ) (a : Node) (h : VOK SC b fins pins st l) :
    VOK SC b fins pins (dStep nf st a) (l ++ [a]) := by
  obtain ⟨S, d, hext, hstep⟩ := dStep_shape nf st a
  have hval := vnode_val h a
  obtain ⟨hlen, h2, h1, hall⟩ := h
  obtain ⟨R, ho, hl⟩ := (ExtO.emit st (vnode st a)).trans hext
  have hle : st.len + 1 ≤ S.len := hext.len_le
  have hlen1 : (st.emit (vnode st a)).len = (st.emit (vnode st a)).out.length := by
    show st.len + 1 = st.out.length + 1
    omega
  rw [hstep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show S.len = S.out.length
    rw [hl, ho, List.length_append, hlen]
    omega
  · show 2 ≤ S.len
    omega
  · show oval SC b fins pins S 1 = 0
    rw [oval_ext hlen ⟨R, ho, hl⟩ (by omega)]
    exact h1
  · intro m
    cases m with
    | zero =>
      refine ⟨by show st.len < S.len; omega, ?_⟩
      show oval SC b fins pins S st.len = _
      rw [oval_ext hlen1 hext (show st.len < st.len + 1 by omega), oval_emit hlen, hval, semP_snoc_head]
    | succ m =>
      obtain ⟨hv, hvv⟩ := hall m
      refine ⟨by show (st.ents.getD m ⟨1, []⟩).v < S.len; omega, ?_⟩
      show oval SC b fins pins S (st.ents.getD m ⟨1, []⟩).v = _
      rw [oval_ext hlen ⟨R, ho, hl⟩ hv, hvv, dsemP_snoc, List.getD_cons_succ]

theorem vok_fold (one : ℤ) (nf : ℕ) :
    ∀ l : List Node, VOK SC b fins pins (l.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩) l := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, le_refl 2, ?_, fun m => ⟨by show 1 < 2; omega, ?_⟩⟩
    · show ((((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ SC) = 0
      simp
    · show ((((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ SC) = ([] : List ℂ).getD m 0
      simp
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact vok_step nf a ih

end Val

/-- `DiffPRcpSpec`: every reciprocal of `prog` is emitted by `diffP` with an argument of the same value -/
theorem diffPRcp : DiffPRcpSpec := by
  intro SC one nf prog b fins pins hout m hm x r hget
  have hgm : prog[m] = Node.rcp x r := by rw [← List.getD_eq_getElem _ (Node.cst 0 0) hm]; exact hget
  obtain ⟨l, t, hprog, hlm⟩ : ∃ l t : List Node, prog = l ++ Node.rcp x r :: t ∧ l.length = m :=
    ⟨prog.take m, prog.drop (m + 1), by rw [← hgm, ← List.drop_eq_getElem_cons hm, List.take_append_drop],
      List.length_take_of_le hm.le⟩
  subst hprog hlm
  rw [List.take_left]
  obtain ⟨U, hU⟩ := diffP_out_split one nf l t (Node.rcp x r)
  obtain ⟨hlen, _, _, hall⟩ := vok_fold (SC := SC) (b := b) (fins := fins) (pins := pins) one nf l
  generalize l.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩ = st at hU hlen hall
  rw [hU] at hout
  have hp : st.out.reverse.length = st.len := by rw [List.length_reverse, hlen]
  have hget' : (st.out.reverse ++ vnode st (Node.rcp x r) :: U).getD st.len (Node.cst 0 0) =
      Node.rcp (st.br (entB st x).v) r := by
    rw [List.getD_append_right _ _ _ _ (le_of_eq hp), hp, Nat.sub_self, List.getD_cons_zero]
    rfl
  have h1 := hout st.len (by rw [List.length_append, hp, List.length_cons]; omega) _ r hget'
  rw [List.take_left' hp] at h1
  have hb : (semP SC b fins pins st.out.reverse).getD (st.br (entB st x).v - 1) 0 =
      (semP SC b fins pins l).getD (x - 1) 0 :=
    (br_val hlen (hall (x - 1)).1).trans (hall (x - 1)).2
  exact fun h0 => h1 (hb.trans h0)

end PTM

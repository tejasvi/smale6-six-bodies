import K40W.DriveV1

set_option autoImplicit false

/-!
# `K40W.AutoV1` (k40Leaf1, 2026-12-23): the automatic driver with an output list

General, as `K40W.DriveV1`, but without a stored tree (order of cell40lead3, 2026-12-23): evaluate a node, take the dead pairs out of the mask; if nothing is alive, stop; else cut into four and go on. A node
that is still alive at the last depth is no failure: it goes into an output list.
* `Dra`: the functions: cut, equality of nodes, evaluation (new approximations and dead pairs), compatibility of approximations; `DraOk`: what they satisfy (letters first: a node that no datum can meet,
  by region or by size, may return any approximations);
* `aut D m n o L`: the run from the node `n`, depth `m`, state `o`; `L` is the EXPECTED output list, read from the front; the result is what is left of it, `none` if the run does not fit the list;
* `autP`: `d` cuts without an evaluation, then `aut`; `autL`: a list of start nodes, all four pairs alive;
* `outs`: the same run that RETURNS its output list (for a compiled program that makes the lists);
* **`aut_sound`, `autL_sound`**: every point of a start node with letters of a datum lies in a node of the output list.
-/

namespace K40W

/-- **the functions of the evaluator**, without moves and without data -/
structure Dra (N S : Type) where
  /-- the four quarters of a node -/
  cut : N → Fin 4 → N
  /-- equality of nodes -/
  eq : N → N → Bool
  /-- evaluate a node, with the old approximations as a start: new approximations and the set (bits 0 .. 3) of dead pairs -/
  ev : N → Option S → Option (S × ℕ)
  /-- the two approximations name the pairs in the same way -/
  cp : S → S → Bool

variable {N S U L : Type}

/-- **what the functions satisfy** (names as in `DrvOk`) -/
structure DraOk (D : Dra N S) (reg : N → U → Prop) (good : U → L → Prop) (val : S → U → Prop) (lab : S → U → L → Fin 4) : Prop where
  cut : ∀ n u, reg n u → ∃ i, reg (D.cut n i) u
  eq : ∀ a b, D.eq a b = true → a = b
  ev : ∀ n o l k, D.ev n o = some (l, k) → ∀ u, reg n u → ∀ σ, good u σ → val l u ∧ k.testBit (lab l u σ) = false
  cp : ∀ l l' u, D.cp l l' = true → val l u → val l' u → ∀ σ, good u σ → lab l u σ = lab l' u σ

/-- the pairs alive after an evaluation -/
def nxa (D : Dra N S) (o : Option (S × ℕ)) (r : S × ℕ) : ℕ :=
  match o with
  | none => 15 ^^^ (15 &&& r.2)
  | some p => bif D.cp p.1 r.1 then p.2 ^^^ (p.2 &&& r.2) else 15 ^^^ (15 &&& r.2)

/-- **the automatic run** with the expected output list `L` -/
def aut (D : Dra N S) : ℕ → N → Option (S × ℕ) → List N → Option (List N)
  | 0, n, _, L =>
    match L with
    | [] => none
    | c :: L' => bif D.eq c n then some L' else none
  | m + 1, n, o, L =>
    match D.ev n (o.map Prod.fst) with
    | none =>
      match aut D m (D.cut n 0) o L with
      | none => none
      | some L1 => match aut D m (D.cut n 1) o L1 with
        | none => none
        | some L2 => match aut D m (D.cut n 2) o L2 with
          | none => none
          | some L3 => aut D m (D.cut n 3) o L3
    | some r => bif Nat.beq (nxa D o r) 0 then some L else
      match aut D m (D.cut n 0) (some (r.1, nxa D o r)) L with
      | none => none
      | some L1 => match aut D m (D.cut n 1) (some (r.1, nxa D o r)) L1 with
        | none => none
        | some L2 => match aut D m (D.cut n 2) (some (r.1, nxa D o r)) L2 with
          | none => none
          | some L3 => aut D m (D.cut n 3) (some (r.1, nxa D o r)) L3

/-- `d` cuts without an evaluation, then the automatic run of depth `m` -/
def autP (D : Dra N S) (m : ℕ) : ℕ → N → List N → Option (List N)
  | 0, n, L => aut D m n none L
  | d + 1, n, L =>
    match autP D m d (D.cut n 0) L with
    | none => none
    | some L1 => match autP D m d (D.cut n 1) L1 with
      | none => none
      | some L2 => match autP D m d (D.cut n 2) L2 with
        | none => none
        | some L3 => autP D m d (D.cut n 3) L3

/-- a list of start nodes -/
def autL (D : Dra N S) (m d : ℕ) : List N → List N → Option (List N)
  | [], L => some L
  | n :: l, L =>
    match autP D m d n L with
    | none => none
    | some L1 => autL D m d l L1

/-- **the run that returns its output list** (in the order of `aut`, collected at the front, so the list comes out reversed) -/
def outs (D : Dra N S) : ℕ → N → Option (S × ℕ) → List N → List N
  | 0, n, _, acc => n :: acc
  | m + 1, n, o, acc =>
    match D.ev n (o.map Prod.fst) with
    | none => outs D m (D.cut n 3) o (outs D m (D.cut n 2) o (outs D m (D.cut n 1) o (outs D m (D.cut n 0) o acc)))
    | some r => bif Nat.beq (nxa D o r) 0 then acc else
      outs D m (D.cut n 3) (some (r.1, nxa D o r)) (outs D m (D.cut n 2) (some (r.1, nxa D o r)) (outs D m (D.cut n 1) (some (r.1, nxa D o r)) (outs D m (D.cut n 0) (some (r.1, nxa D o r)) acc)))

/-- the output list of a list of start nodes (to be reversed for `autL`) -/
def outsP (D : Dra N S) (m : ℕ) : ℕ → N → List N → List N
  | 0, n, acc => outs D m n none acc
  | d + 1, n, acc => outsP D m d (D.cut n 3) (outsP D m d (D.cut n 2) (outsP D m d (D.cut n 1) (outsP D m d (D.cut n 0) acc)))

variable {D : Dra N S} {reg : N → U → Prop} {good : U → L → Prop} {val : S → U → Prop} {lab : S → U → L → Fin 4}

/-- after an evaluation the letters of a datum are alive in the new state -/
theorem adm_nxa (h : DraOk D reg good val lab) {n : N} {o : Option (S × ℕ)} {r : S × ℕ} (he : D.ev n (o.map Prod.fst) = some r) {u : U} (hu : reg n u) {σ : L} (hg : good u σ)
    (ha : adm val lab o u σ) : val r.1 u ∧ (nxa D o r).testBit (lab r.1 u σ) = true := by
  obtain ⟨v, k1⟩ := h.ev n _ r.1 r.2 he u hu σ hg
  have all : (15 ^^^ (15 &&& r.2)).testBit (lab r.1 u σ) = true := by rw [testBit_diff, testBit_15, k1]; rfl
  refine ⟨v, ?_⟩
  cases o with
  | none => exact all
  | some p =>
    obtain ⟨a1, a2⟩ := ha
    show (bif D.cp p.1 r.1 then p.2 ^^^ (p.2 &&& r.2) else 15 ^^^ (15 &&& r.2)).testBit _ = true
    cases hc : D.cp p.1 r.1 with
    | false => exact all
    | true =>
      rw [Bool.cond_true, testBit_diff, k1, ← h.cp _ _ u hc a1 v σ hg, a2]; rfl

/-- **soundness of the automatic run**: what is left of the list is a part of it, and every point of the node with living letters lies in a node of the list that was read -/
theorem aut_sound (h : DraOk D reg good val lab) : ∀ (m : ℕ) (n : N) (o : Option (S × ℕ)) (L L' : List N), aut D m n o L = some L' →
    (∀ c ∈ L', c ∈ L) ∧ ∀ u, reg n u → ∀ σ, good u σ → adm val lab o u σ → ∃ c ∈ L, reg c u := by
  intro m
  induction m with
  | zero =>
    intro n o L L' hr
    cases L with
    | nil => exact absurd hr (by simp [aut])
    | cons c l =>
      simp only [aut] at hr
      cases he : D.eq c n with
      | false => rw [he] at hr; exact absurd hr (by simp)
      | true =>
        rw [he, Bool.cond_true, Option.some.injEq] at hr
        subst hr
        exact ⟨fun c' hc' => List.mem_cons_of_mem _ hc', fun u hu _ _ _ => ⟨c, List.mem_cons_self, by rw [h.eq c n he]; exact hu⟩⟩
  | succ m ih =>
    intro n o L L' hr
    -- four quarters with a common state
    have four : ∀ o' : Option (S × ℕ), (match aut D m (D.cut n 0) o' L with
        | none => none
        | some L1 => match aut D m (D.cut n 1) o' L1 with
          | none => none
          | some L2 => match aut D m (D.cut n 2) o' L2 with
            | none => none
            | some L3 => aut D m (D.cut n 3) o' L3) = some L' →
        (∀ c ∈ L', c ∈ L) ∧ ∀ u, reg n u → ∀ σ, good u σ → adm val lab o' u σ → ∃ c ∈ L, reg c u := by
      intro o' h4
      split at h4
      · exact absurd h4 (by simp)
      · rename_i L1 h1
        split at h4
        · exact absurd h4 (by simp)
        · rename_i L2 h2
          split at h4
          · exact absurd h4 (by simp)
          · rename_i L3 h3
            obtain ⟨s0, g0⟩ := ih _ _ _ _ h1
            obtain ⟨s1, g1⟩ := ih _ _ _ _ h2
            obtain ⟨s2, g2⟩ := ih _ _ _ _ h3
            obtain ⟨s3, g3⟩ := ih _ _ _ _ h4
            refine ⟨fun c hc => s0 c (s1 c (s2 c (s3 c hc))), fun u hu σ hg ha => ?_⟩
            obtain ⟨i, hi⟩ := h.cut n u hu
            fin_cases i
            · exact g0 u hi σ hg ha
            · obtain ⟨c, c1, c2⟩ := g1 u hi σ hg ha; exact ⟨c, s0 c c1, c2⟩
            · obtain ⟨c, c1, c2⟩ := g2 u hi σ hg ha; exact ⟨c, s0 c (s1 c c1), c2⟩
            · obtain ⟨c, c1, c2⟩ := g3 u hi σ hg ha; exact ⟨c, s0 c (s1 c (s2 c c1)), c2⟩
    simp only [aut] at hr
    split at hr
    · exact four o hr
    · rename_i r he
      cases hz : Nat.beq (nxa D o r) 0 with
      | true =>
        rw [hz, Bool.cond_true, Option.some.injEq] at hr
        subst hr
        refine ⟨fun c hc => hc, fun u hu σ hg ha => ?_⟩
        obtain ⟨-, k⟩ := adm_nxa h he hu hg ha
        rw [Nat.eq_of_beq_eq_true hz, Nat.zero_testBit] at k
        exact absurd k Bool.false_ne_true
      | false =>
        rw [hz, Bool.cond_false] at hr
        obtain ⟨p1, p2⟩ := four _ hr
        exact ⟨p1, fun u hu σ hg ha => p2 u hu σ hg (adm_nxa h he hu hg ha)⟩

theorem autP_sound (h : DraOk D reg good val lab) {m : ℕ} : ∀ (d : ℕ) (n : N) (L L' : List N), autP D m d n L = some L' →
    (∀ c ∈ L', c ∈ L) ∧ ∀ u, reg n u → ∀ σ, good u σ → ∃ c ∈ L, reg c u := by
  intro d
  induction d with
  | zero =>
    intro n L L' hr
    obtain ⟨p1, p2⟩ := aut_sound h m n none L L' hr
    exact ⟨p1, fun u hu σ hg => p2 u hu σ hg trivial⟩
  | succ d ih =>
    intro n L L' h4
    simp only [autP] at h4
    split at h4
    · exact absurd h4 (by simp)
    · rename_i L1 h1
      split at h4
      · exact absurd h4 (by simp)
      · rename_i L2 h2
        split at h4
        · exact absurd h4 (by simp)
        · rename_i L3 h3
          obtain ⟨s0, g0⟩ := ih _ _ _ h1
          obtain ⟨s1, g1⟩ := ih _ _ _ h2
          obtain ⟨s2, g2⟩ := ih _ _ _ h3
          obtain ⟨s3, g3⟩ := ih _ _ _ h4
          refine ⟨fun c hc => s0 c (s1 c (s2 c (s3 c hc))), fun u hu σ hg => ?_⟩
          obtain ⟨i, hi⟩ := h.cut n u hu
          fin_cases i
          · exact g0 u hi σ hg
          · obtain ⟨c, c1, c2⟩ := g1 u hi σ hg; exact ⟨c, s0 c c1, c2⟩
          · obtain ⟨c, c1, c2⟩ := g2 u hi σ hg; exact ⟨c, s0 c (s1 c c1), c2⟩
          · obtain ⟨c, c1, c2⟩ := g3 u hi σ hg; exact ⟨c, s0 c (s1 c (s2 c c1)), c2⟩

/-- **soundness for a list of start nodes** -/
theorem autL_sound (h : DraOk D reg good val lab) {m d : ℕ} : ∀ (l L L' : List N), autL D m d l L = some L' →
    (∀ c ∈ L', c ∈ L) ∧ ∀ n ∈ l, ∀ u, reg n u → ∀ σ, good u σ → ∃ c ∈ L, reg c u := by
  intro l
  induction l with
  | nil =>
    intro L L' hr
    simp only [autL, Option.some.injEq] at hr
    subst hr
    exact ⟨fun c hc => hc, fun n hn => absurd hn (by simp)⟩
  | cons n l ih =>
    intro L L' hr
    simp only [autL] at hr
    split at hr
    · exact absurd hr (by simp)
    · rename_i L1 h1
      obtain ⟨s0, g0⟩ := autP_sound h d n L L1 h1
      obtain ⟨s1, g1⟩ := ih L1 L' hr
      refine ⟨fun c hc => s0 c (s1 c hc), fun n' hn u hu σ hg => ?_⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · exact g0 u hu σ hg
      · obtain ⟨c, c1, c2⟩ := g1 n' hn u hu σ hg; exact ⟨c, s0 c c1, c2⟩

end K40W

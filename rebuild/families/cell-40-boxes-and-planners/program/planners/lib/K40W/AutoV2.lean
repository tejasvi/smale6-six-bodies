import K40W.DriveV1

set_option autoImplicit false

/-!
# `K40W.AutoV2` (k40Leaf1, 2026-12-23): the automatic driver with free choices, and the halving of the mass box inside one check

General. As `K40W.AutoV1`, with the changes ordered by cell40lead3
* a living node goes into the output list exactly when the function `dec` says so (any function of the node and the values; no proof about it), or at the end of the depth;
* after an evaluation the node may be MOVED (`mv`, any function of the values with `reg n u -> reg (mv n s) u`);
* the output list keeps the state (approximations, living pairs) of every node, and it is the RESULT of the run (`rund`, `rundL`), no expected list is needed;
* **`solve`**: over a box of masses `b` with a start list: run; if the list is empty, done; else both halves of the box with the output list as start list. The halves, the direction and the number `m`
  of cuts are free. So one kernel check does a whole tree of mass boxes, and nothing is stored;
* **`rund_sound`**, `rundL_sound`, **`solve_sound`**.
-/

namespace K40W

/-- hand on the VALUE of `n` (compiled code: just `k n`) -/
def fnatN {A : Type} (n : ℕ) (k : ℕ → A) : A := k n
@[implemented_by fnatN] def fnat {A : Type} (n : ℕ) (k : ℕ → A) : A := @Nat.rec (fun _ => A) (k 0) (fun m _ => k m) (Nat.succ n)
theorem fnat_eq {A : Type} (n : ℕ) (k : ℕ → A) : fnat n k = k n := rfl

/-- a node with its state (approximations and living pairs) -/
abbrev NS (N S : Type) : Type := N × Option (S × ℕ)

/-- **the functions of the driver** -/
structure Dr (N S : Type) where
  /-- the four quarters of a node -/
  cut : N → Fin 4 → N
  /-- evaluate a node, with the old approximations as a start: new approximations and the set (bits 0 .. 3) of dead pairs -/
  ev : N → Option S → Option (S × ℕ)
  /-- the two approximations name the pairs in the same way -/
  cp : S → S → Bool
  /-- move a node, as the values say -/
  mv : N → S → N
  /-- a living node goes into the output list -/
  dec : N → S → Bool
  /-- a node without values goes into the output list -/
  stp : N → Bool
  /-- hand on a node with its numbers as numerals -/
  fc : N → (N → List (NS N S)) → List (NS N S)

variable {N S U L : Type}

/-- **what the functions satisfy** (nothing about `dec`, `stp`) -/
structure DrOk (D : Dr N S) (reg : N → U → Prop) (good : U → L → Prop) (val : S → U → Prop) (lab : S → U → L → Fin 4) : Prop where
  cut : ∀ n u, reg n u → ∃ i, reg (D.cut n i) u
  ev : ∀ n o l k, D.ev n o = some (l, k) → ∀ u, reg n u → ∀ σ, good u σ → val l u ∧ k.testBit (lab l u σ) = false
  cp : ∀ l l' u, D.cp l l' = true → val l u → val l' u → ∀ σ, good u σ → lab l u σ = lab l' u σ
  mv : ∀ n s u, reg n u → reg (D.mv n s) u
  fc : ∀ n k, D.fc n k = k n

/-- the pairs alive after an evaluation -/
def nxr (D : Dr N S) (o : Option (S × ℕ)) (r : S × ℕ) : ℕ :=
  match o with
  | none => 15 ^^^ (15 &&& r.2)
  | some p => bif D.cp p.1 r.1 then p.2 ^^^ (p.2 &&& r.2) else 15 ^^^ (15 &&& r.2)

/-- **the run**: at most `m` cuts; the output list is collected in front of `acc` -/
def rund (D : Dr N S) : ℕ → N → Option (S × ℕ) → List (NS N S) → List (NS N S)
  | 0, n, o, acc => (n, o) :: acc
  | m + 1, n, o, acc =>
    match D.ev n (o.map Prod.fst) with
    | none => bif D.stp n then (n, o) :: acc else
      D.fc (D.cut n 0) fun n0 => rund D m n0 o (D.fc (D.cut n 1) fun n1 => rund D m n1 o (D.fc (D.cut n 2) fun n2 => rund D m n2 o (D.fc (D.cut n 3) fun n3 => rund D m n3 o acc)))
    | some r => fnat (nxr D o r) fun k => bif Nat.beq k 0 then acc else
      D.fc (D.mv n r.1) fun n' => bif D.dec n r.1 then (n', some (r.1, k)) :: acc else
        D.fc (D.cut n' 0) fun n0 => rund D m n0 (some (r.1, k)) (D.fc (D.cut n' 1) fun n1 => rund D m n1 (some (r.1, k)) (D.fc (D.cut n' 2) fun n2 => rund D m n2 (some (r.1, k))
          (D.fc (D.cut n' 3) fun n3 => rund D m n3 (some (r.1, k)) acc)))

/-- the run on a list of nodes -/
def rundL (D : Dr N S) (m : ℕ) : List (NS N S) → List (NS N S)
  | [] => []
  | c :: l => rund D m c.1 c.2 (rundL D m l)

section Sound

variable {D : Dr N S} {reg : N → U → Prop} {good : U → L → Prop} {val : S → U → Prop} {lab : S → U → L → Fin 4}

/-- the point `u` with the letters `σ` lies in a node of the list in which its pair is alive -/
def Cov (reg : N → U → Prop) (val : S → U → Prop) (lab : S → U → L → Fin 4) (X : List (NS N S)) (u : U) (σ : L) : Prop := ∃ c ∈ X, reg c.1 u ∧ adm val lab c.2 u σ

theorem adm_nxr (h : DrOk D reg good val lab) {n : N} {o : Option (S × ℕ)} {r : S × ℕ} (he : D.ev n (o.map Prod.fst) = some r) {u : U} (hu : reg n u) {σ : L} (hg : good u σ)
    (ha : adm val lab o u σ) : val r.1 u ∧ (nxr D o r).testBit (lab r.1 u σ) = true := by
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

/-- **soundness of the run** -/
theorem rund_sound (h : DrOk D reg good val lab) : ∀ (m : ℕ) (n : N) (o : Option (S × ℕ)) (acc : List (NS N S)),
    (∀ c ∈ acc, c ∈ rund D m n o acc) ∧ ∀ u σ, reg n u → good u σ → adm val lab o u σ → Cov reg val lab (rund D m n o acc) u σ := by
  intro m
  induction m with
  | zero => exact fun n o acc => ⟨fun c hc => List.mem_cons_of_mem _ hc, fun u σ hu _ ha => ⟨(n, o), List.mem_cons_self, hu, ha⟩⟩
  | succ m ih =>
    intro n o acc
    have four : ∀ (n : N) (o : Option (S × ℕ)), (∀ c ∈ acc, c ∈ (D.fc (D.cut n 0) fun n0 => rund D m n0 o (D.fc (D.cut n 1) fun n1 => rund D m n1 o (D.fc (D.cut n 2) fun n2 => rund D m n2 o
          (D.fc (D.cut n 3) fun n3 => rund D m n3 o acc)))) ) ∧ ∀ u σ, reg n u → good u σ → adm val lab o u σ →
          Cov reg val lab (D.fc (D.cut n 0) fun n0 => rund D m n0 o (D.fc (D.cut n 1) fun n1 => rund D m n1 o (D.fc (D.cut n 2) fun n2 => rund D m n2 o (D.fc (D.cut n 3) fun n3 => rund D m n3 o acc)))) u σ := by
      intro n o
      rw [h.fc, h.fc, h.fc, h.fc]
      obtain ⟨s3, g3⟩ := ih (D.cut n 3) o acc
      obtain ⟨s2, g2⟩ := ih (D.cut n 2) o (rund D m (D.cut n 3) o acc)
      obtain ⟨s1, g1⟩ := ih (D.cut n 1) o (rund D m (D.cut n 2) o (rund D m (D.cut n 3) o acc))
      obtain ⟨s0, g0⟩ := ih (D.cut n 0) o (rund D m (D.cut n 1) o (rund D m (D.cut n 2) o (rund D m (D.cut n 3) o acc)))
      refine ⟨fun c hc => s0 c (s1 c (s2 c (s3 c hc))), fun u σ hu hg ha => ?_⟩
      obtain ⟨i, hi⟩ := h.cut n u hu
      fin_cases i
      · exact g0 u σ hi hg ha
      · obtain ⟨c, c1, c2⟩ := g1 u σ hi hg ha; exact ⟨c, s0 c c1, c2⟩
      · obtain ⟨c, c1, c2⟩ := g2 u σ hi hg ha; exact ⟨c, s0 c (s1 c c1), c2⟩
      · obtain ⟨c, c1, c2⟩ := g3 u σ hi hg ha; exact ⟨c, s0 c (s1 c (s2 c c1)), c2⟩
    have out : ∀ (n : N) (o : Option (S × ℕ)), (∀ c ∈ acc, c ∈ (n, o) :: acc) ∧ ∀ u σ, reg n u → good u σ → adm val lab o u σ → Cov reg val lab ((n, o) :: acc) u σ :=
      fun n o => ⟨fun c hc => List.mem_cons_of_mem _ hc, fun u σ hu _ ha => ⟨(n, o), List.mem_cons_self, hu, ha⟩⟩
    simp only [rund]
    split
    · cases D.stp n with
      | true => exact out n o
      | false => exact four n o
    · rename_i r he
      rw [fnat_eq, h.fc]
      cases hz : Nat.beq (nxr D o r) 0 with
      | true =>
        refine ⟨fun c hc => hc, fun u σ hu hg ha => ?_⟩
        obtain ⟨-, k⟩ := adm_nxr h he hu hg ha
        rw [Nat.eq_of_beq_eq_true hz, Nat.zero_testBit] at k
        exact absurd k Bool.false_ne_true
      | false =>
        have st : ∀ {u σ}, reg n u → good u σ → adm val lab o u σ → reg (D.mv n r.1) u ∧ adm val lab (some (r.1, nxr D o r)) u σ := fun hu hg ha => ⟨h.mv n r.1 _ hu, adm_nxr h he hu hg ha⟩
        cases D.dec n r.1 with
        | true =>
          obtain ⟨p1, p2⟩ := out (D.mv n r.1) (some (r.1, nxr D o r))
          exact ⟨p1, fun u σ hu hg ha => p2 u σ (st hu hg ha).1 hg (st hu hg ha).2⟩
        | false =>
          obtain ⟨p1, p2⟩ := four (D.mv n r.1) (some (r.1, nxr D o r))
          exact ⟨p1, fun u σ hu hg ha => p2 u σ (st hu hg ha).1 hg (st hu hg ha).2⟩

/-- **soundness of the run on a list**: a point in the start list is in the output list -/
theorem rundL_sound (h : DrOk D reg good val lab) {m : ℕ} : ∀ (X : List (NS N S)) (u : U) (σ : L), good u σ → Cov reg val lab X u σ → Cov reg val lab (rundL D m X) u σ := by
  intro X
  induction X with
  | nil => intro u σ _ hc; obtain ⟨c, hc, -⟩ := hc; exact absurd hc (by simp)
  | cons c l ih =>
    intro u σ hg hc
    obtain ⟨p1, p2⟩ := rund_sound h m c.1 c.2 (rundL D m l)
    obtain ⟨c', h1, h2, h3⟩ := hc
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact p2 u σ h2 hg h3
    · obtain ⟨c2, k1, k2⟩ := ih u σ hg ⟨c', h1, h2, h3⟩
      exact ⟨c2, p1 c2 k1, k2⟩

end Sound

/-! ## the halving of the mass box -/

/-- **the functions over boxes of masses**: `X` = start list, `I` = what a box hands on to its halves -/
structure Ms (B X I : Type) where
  /-- constants of the box and the run on the start list; `none` if the constants can not be made -/
  step : B → List X → Option (List X × I)
  /-- the two halves after a run (direction from the list) -/
  hv : B → List X → I → Fin 2 → B
  /-- the two halves without constants -/
  hv0 : B → Fin 2 → B

variable {B X I V : Type}

/-- what the functions satisfy: `mem b v`: the point `v` belongs to the box, `cov l v`: it lies in the list -/
structure MsOk (M : Ms B X I) (mem : B → V → Prop) (memI : B → I → V → Prop) (cov : List X → V → Prop) : Prop where
  step : ∀ b l l' i, M.step b l = some (l', i) → ∀ v, mem b v → cov l v → cov l' v ∧ memI b i v
  hv : ∀ b l i v, mem b v → memI b i v → ∃ e, mem (M.hv b l i e) v
  hv0 : ∀ b v, mem b v → ∃ e, mem (M.hv0 b e) v
  nil : ∀ v, ¬ cov [] v

/-- **the whole tree of mass boxes in one check** -/
def solve (M : Ms B X I) : ℕ → B → List X → Bool
  | 0, _, l => match l with
    | [] => true
    | _ :: _ => false
  | f + 1, b, l =>
    match M.step b l with
    | none => solve M f (M.hv0 b 0) l && solve M f (M.hv0 b 1) l
    | some r => match r.1 with
      | [] => true
      | c :: l' => solve M f (M.hv b (c :: l') r.2 0) (c :: l') && solve M f (M.hv b (c :: l') r.2 1) (c :: l')

/-- **soundness**: no point of the box in the start list -/
theorem solve_sound {M : Ms B X I} {mem : B → V → Prop} {memI : B → I → V → Prop} {cov : List X → V → Prop} (h : MsOk M mem memI cov) : ∀ (f : ℕ) (b : B) (l : List X), solve M f b l = true →
    ∀ v, mem b v → ¬ cov l v := by
  intro f
  induction f with
  | zero =>
    intro b l hr v _ hc
    cases l with
    | nil => exact h.nil v hc
    | cons c l => exact absurd hr (by simp [solve])
  | succ f ih =>
    intro b l hr v hv hc
    simp only [solve] at hr
    split at hr
    · rw [Bool.and_eq_true] at hr
      obtain ⟨e, he⟩ := h.hv0 b v hv
      fin_cases e
      · exact ih _ _ hr.1 v he hc
      · exact ih _ _ hr.2 v he hc
    · rename_i r he
      obtain ⟨c1, c2⟩ := h.step b l r.1 r.2 he v hv hc
      split at hr
      · rename_i h0; rw [h0] at c1; exact h.nil v c1
      · rename_i c l' h0
        rw [h0] at c1
        rw [Bool.and_eq_true] at hr
        obtain ⟨e, he⟩ := h.hv b (c :: l') r.2 v hv c2
        fin_cases e
        · exact ih _ _ hr.1 v he c1
        · exact ih _ _ hr.2 v he c1

end K40W

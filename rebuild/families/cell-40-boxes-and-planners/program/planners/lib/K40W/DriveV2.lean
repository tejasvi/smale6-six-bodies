import K40W.DriveV1

set_option autoImplicit false

/-!
# `K40W.DriveV2` (k40Leaf1, 2026-12-23): the driver, version 2: a leaf that fails cuts itself into four

As `K40W.DriveV1` (same functions `Drv`, same conditions `DrvOk`), with one more rule (order of cell40lead3): a leaf at which a living pair is left is cut into four, and every quarter is tried in the same
way with the same data, at most `m` times deep. So a tree from a search with approximate bounds is enough.

THE STREAM (a natural number, read from the low end, three bits per step; `s % 8`, rest `s / 8`):
* `1`: LEAF: two bits `m`, then the data `e` of the evaluation: all living pairs must die (`rep D e m`);
* `2`: EVALUATE AND GO ON: the data `e`; the next step belongs to the same node, with the new approximations and the pairs that are left;
* `3`: CUT: the four quarters `cut n 0 .. cut n 3` follow one after the other, each with the state of the node;
* `4`: MOVE: the data of the move; the next step belongs to the moved node;
* `5`: TWO GROUPS: four bits `k`; first the tree for the living pairs in `k`, then the tree for the other living pairs, both at the same node (only after an evaluation);
* anything else: the run fails.
* `rep_sound`, **`run2_sound`**, `run2_sound_none`.
-/

namespace K40W

variable {N S E M U L : Type}

/-- **a leaf that repairs itself**: evaluate; if a living pair is left (or the node can not be evaluated), cut into four, at most `m` times deep -/
def rep (D : Drv N S E M) (e : E) : ℕ → N → Option (S × ℕ) → Bool
  | 0, n, o =>
    match D.ev e n (o.map Prod.fst) with
    | none => false
    | some r => Nat.beq (nx D o r) 0
  | m + 1, n, o =>
    match D.ev e n (o.map Prod.fst) with
    | none => rep D e m (D.cut n 0) o && (rep D e m (D.cut n 1) o && (rep D e m (D.cut n 2) o && rep D e m (D.cut n 3) o))
    | some r => bif Nat.beq (nx D o r) 0 then true else
        rep D e m (D.cut n 0) (some (r.1, nx D o r)) && (rep D e m (D.cut n 1) (some (r.1, nx D o r)) &&
          (rep D e m (D.cut n 2) (some (r.1, nx D o r)) && rep D e m (D.cut n 3) (some (r.1, nx D o r))))

/-- **the driver, version 2**: fuel, stream, node, state; the result is the rest of the stream -/
def run2 (D : Drv N S E M) : ℕ → ℕ → N → Option (S × ℕ) → Option ℕ
  | 0, _, _, _ => none
  | f + 1, s, n, o =>
    match s % 8 with
    | 1 => bif rep D (D.rdE (s / 32)).1 (s / 8 % 4) n o then some (D.rdE (s / 32)).2 else none
    | 2 => match D.ev (D.rdE (s / 8)).1 n (o.map Prod.fst) with
      | none => none
      | some r => run2 D f (D.rdE (s / 8)).2 n (some (r.1, nx D o r))
    | 3 => match run2 D f (s / 8) (D.cut n 0) o with
      | none => none
      | some s1 => match run2 D f s1 (D.cut n 1) o with
        | none => none
        | some s2 => match run2 D f s2 (D.cut n 2) o with
          | none => none
          | some s3 => run2 D f s3 (D.cut n 3) o
    | 4 => match D.mv n (D.rdM (s / 8)).1 with
      | none => none
      | some n' => run2 D f (D.rdM (s / 8)).2 n' o
    | 5 => match o with
      | none => none
      | some p => match run2 D f (s / 128) n (some (p.1, p.2 &&& (s / 8 % 16))) with
        | none => none
        | some s1 => run2 D f s1 n (some (p.1, p.2 ^^^ (p.2 &&& (s / 8 % 16))))
    | _ => none

variable {D : Drv N S E M} {reg : N → U → Prop} {good : U → L → Prop} {val : S → U → Prop} {lab : S → U → L → Fin 4}

/-- an evaluation after which no pair is left excludes everything that was alive -/
theorem nx_zero (h : DrvOk D reg good val lab) {e : E} {n : N} {o : Option (S × ℕ)} {r : S × ℕ} (he : D.ev e n (o.map Prod.fst) = some r) (hz : Nat.beq (nx D o r) 0 = true) {u : U} (hu : reg n u)
    {σ : L} (hg : good u σ) (ha : adm val lab o u σ) : False := by
  obtain ⟨-, k⟩ := adm_nx h he hu hg ha
  rw [Nat.eq_of_beq_eq_true hz, Nat.zero_testBit] at k
  exact Bool.false_ne_true k

/-- four quarters that all hold exclude the node -/
theorem four_sound (h : DrvOk D reg good val lab) {m : ℕ} {e : E} {n : N} {o : Option (S × ℕ)}
    (ih : ∀ (n : N) (o : Option (S × ℕ)), rep D e m n o = true → ∀ u, reg n u → ∀ σ, good u σ → adm val lab o u σ → False)
    (hr : (rep D e m (D.cut n 0) o && (rep D e m (D.cut n 1) o && (rep D e m (D.cut n 2) o && rep D e m (D.cut n 3) o))) = true) {u : U} (hu : reg n u) {σ : L} (hg : good u σ)
    (ha : adm val lab o u σ) : False := by
  simp only [Bool.and_eq_true] at hr
  obtain ⟨h0, h1, h2, h3⟩ := hr
  obtain ⟨i, hi⟩ := h.cut n u hu
  fin_cases i
  · exact ih _ _ h0 u hi σ hg ha
  · exact ih _ _ h1 u hi σ hg ha
  · exact ih _ _ h2 u hi σ hg ha
  · exact ih _ _ h3 u hi σ hg ha

/-- **soundness of a leaf** -/
theorem rep_sound (h : DrvOk D reg good val lab) (e : E) : ∀ (m : ℕ) (n : N) (o : Option (S × ℕ)), rep D e m n o = true → ∀ u, reg n u → ∀ σ, good u σ → adm val lab o u σ → False := by
  intro m
  induction m with
  | zero =>
    intro n o hr u hu σ hg ha
    unfold rep at hr
    split at hr
    · exact absurd hr Bool.false_ne_true
    · rename_i r he
      exact nx_zero h he hr hu hg ha
  | succ m ih =>
    intro n o hr u hu σ hg ha
    unfold rep at hr
    split at hr
    · exact four_sound h ih hr hu hg ha
    · rename_i r he
      cases hz : Nat.beq (nx D o r) 0 with
      | true => exact nx_zero h he hz hu hg ha
      | false =>
        rw [hz] at hr
        exact four_sound h ih hr hu hg (adm_nx h he hu hg ha)

/-- **soundness of the driver**: a successful run excludes every point of the node with letters that are alive -/
theorem run2_sound (h : DrvOk D reg good val lab) : ∀ (f s : ℕ) (n : N) (o : Option (S × ℕ)) (s' : ℕ), run2 D f s n o = some s' → ∀ u, reg n u → ∀ σ, good u σ → adm val lab o u σ → False := by
  intro f
  induction f with
  | zero => intro s n o s' hr; exact absurd hr (by simp [run2])
  | succ f ih =>
    intro s n o s' hr u hu σ hg ha
    unfold run2 at hr
    split at hr
    · -- leaf
      cases hb : rep D (D.rdE (s / 32)).1 (s / 8 % 4) n o with
      | false => rw [hb] at hr; exact absurd hr (by simp)
      | true => exact rep_sound h _ _ n o hb u hu σ hg ha
    · -- evaluate and go on
      split at hr
      · exact absurd hr (by simp)
      · rename_i r he
        exact ih _ _ _ _ hr u hu σ hg (adm_nx h he hu hg ha)
    · -- four quarters
      split at hr
      · exact absurd hr (by simp)
      · rename_i s1 h1
        split at hr
        · exact absurd hr (by simp)
        · rename_i s2 h2
          split at hr
          · exact absurd hr (by simp)
          · rename_i s3 h3
            obtain ⟨i, hi⟩ := h.cut n u hu
            fin_cases i
            · exact ih _ _ _ _ h1 u hi σ hg ha
            · exact ih _ _ _ _ h2 u hi σ hg ha
            · exact ih _ _ _ _ h3 u hi σ hg ha
            · exact ih _ _ _ _ hr u hi σ hg ha
    · -- move
      split at hr
      · exact absurd hr (by simp)
      · rename_i n' hm
        exact ih _ _ _ _ hr u (h.mv n _ n' hm u hu) σ hg ha
    · -- the pairs in two groups
      split at hr
      · exact absurd hr (by simp)
      · rename_i p
        split at hr
        · exact absurd hr (by simp)
        · rename_i s1 h1
          obtain ⟨a1, a2⟩ := ha
          cases hk : (s / 8 % 16).testBit (lab p.1 u σ) with
          | true => exact ih _ _ _ _ h1 u hu σ hg ⟨a1, by show (p.2 &&& (s / 8 % 16)).testBit _ = true; rw [Nat.testBit_and, a2, hk]; rfl⟩
          | false => exact ih _ _ _ _ hr u hu σ hg ⟨a1, by show (p.2 ^^^ (p.2 &&& (s / 8 % 16))).testBit _ = true; rw [testBit_diff, a2, hk]; rfl⟩
    · exact absurd hr (by simp)

/-- **the start**: no approximations, all four pairs alive -/
theorem run2_sound_none (h : DrvOk D reg good val lab) {f s : ℕ} {n : N} {s' : ℕ} (hr : run2 D f s n none = some s') {u : U} (hu : reg n u) {σ : L} (hg : good u σ) : False :=
  run2_sound h f s n none s' hr u hu σ hg trivial

end K40W

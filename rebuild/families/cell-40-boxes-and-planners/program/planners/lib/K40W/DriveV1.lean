import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# `K40W.DriveV1` (k40Leaf1, 2026-12-23): the driver that the kernel runs over the tree of one mass box

General: nothing of the problem and nothing of the evaluator is known here.
* a NODE `n : N` (centre and half side), a STATE `Option (S × ℕ)`: approximations `l : S` of the root letters and the set (bits 0 .. 3) of the sign pairs that are still alive; `none`: no approximations yet, all
  four pairs alive. Sign pairs are names relative to `l` (`lab l u σ`);
* the tree is a stream of bits (a natural number), read from the low end, three bits per step:
  `1` evaluate, all pairs alive must die; `2` evaluate, go on with the pairs left; `3` cut in four; `4` move the centre; `5` give the pairs in a set (4 bits) to a first tree, the others to a second one;
* `Drv`: the functions of the evaluator (cut, move, evaluation, compatibility of approximations, reading of data from the stream); `DrvOk`: what they have to satisfy;
* `run`: the driver: the rest of the stream, or `none`;
* **`run_sound`**: a successful run excludes every point of the node with letters that are alive.
-/

namespace K40W

/-- **the functions of the evaluator**: `N` nodes, `S` approximations, `E` data of an evaluation, `M` data of a move -/
structure Drv (N S E M : Type) where
  /-- the four quarters of a node -/
  cut : N → Fin 4 → N
  /-- a node with another centre that contains the given one -/
  mv : N → M → Option N
  /-- read the data of a move from the stream -/
  rdM : ℕ → M × ℕ
  /-- read the data of an evaluation from the stream -/
  rdE : ℕ → E × ℕ
  /-- evaluate a node (with the old approximations as a start): new approximations and the set of dead pairs -/
  ev : E → N → Option S → Option (S × ℕ)
  /-- the two approximations name the pairs in the same way -/
  cp : S → S → Bool

variable {N S E M U L : Type}

/-- **what the functions satisfy**: `reg n u`: the point `u` lies in the node; `good u σ`: `σ` are letters of a datum at `u`; `val l u`: `l` are valid approximations at `u`; `lab l u σ`: the name of the
sign pair of `σ` relative to `l` -/
structure DrvOk (D : Drv N S E M) (reg : N → U → Prop) (good : U → L → Prop) (val : S → U → Prop) (lab : S → U → L → Fin 4) : Prop where
  cut : ∀ n u, reg n u → ∃ i, reg (D.cut n i) u
  mv : ∀ n m n', D.mv n m = some n' → ∀ u, reg n u → reg n' u
  ev : ∀ e n o l k, D.ev e n o = some (l, k) → ∀ u, reg n u → val l u ∧ ∀ σ, good u σ → k.testBit (lab l u σ) = false
  cp : ∀ l l' u, D.cp l l' = true → val l u → val l' u → ∀ σ, good u σ → lab l u σ = lab l' u σ

/-- the pairs alive after an evaluation -/
def nx (D : Drv N S E M) (o : Option (S × ℕ)) (r : S × ℕ) : ℕ :=
  match o with
  | none => 15 ^^^ (15 &&& r.2)
  | some p => bif D.cp p.1 r.1 then p.2 ^^^ (p.2 &&& r.2) else 15 ^^^ (15 &&& r.2)

/-- **the driver**: fuel, stream, node, state; the result is the rest of the stream -/
def run (D : Drv N S E M) : ℕ → ℕ → N → Option (S × ℕ) → Option ℕ
  | 0, _, _, _ => none
  | f + 1, s, n, o =>
    match s % 8 with
    | 1 => match D.ev (D.rdE (s / 8)).1 n (o.map Prod.fst) with
      | none => none
      | some r => bif Nat.beq (nx D o r) 0 then some (D.rdE (s / 8)).2 else none
    | 2 => match D.ev (D.rdE (s / 8)).1 n (o.map Prod.fst) with
      | none => none
      | some r => run D f (D.rdE (s / 8)).2 n (some (r.1, nx D o r))
    | 3 => match run D f (s / 8) (D.cut n 0) o with
      | none => none
      | some s1 => match run D f s1 (D.cut n 1) o with
        | none => none
        | some s2 => match run D f s2 (D.cut n 2) o with
          | none => none
          | some s3 => run D f s3 (D.cut n 3) o
    | 4 => match D.mv n (D.rdM (s / 8)).1 with
      | none => none
      | some n' => run D f (D.rdM (s / 8)).2 n' o
    | 5 => match o with
      | none => none
      | some p => match run D f (s / 128) n (some (p.1, p.2 &&& (s / 8 % 16))) with
        | none => none
        | some s1 => run D f s1 n (some (p.1, p.2 ^^^ (p.2 &&& (s / 8 % 16))))
    | _ => none

/-- the letters `σ` at the point `u` are alive in the state `o` -/
def adm (val : S → U → Prop) (lab : S → U → L → Fin 4) (o : Option (S × ℕ)) (u : U) (σ : L) : Prop :=
  match o with
  | none => True
  | some p => val p.1 u ∧ p.2.testBit (lab p.1 u σ) = true

theorem testBit_diff (m k i : ℕ) : (m ^^^ (m &&& k)).testBit i = (m.testBit i && !k.testBit i) := by
  rw [Nat.testBit_xor, Nat.testBit_and]; cases m.testBit i <;> cases k.testBit i <;> rfl

theorem testBit_15 (i : Fin 4) : (15 : ℕ).testBit i = true := by fin_cases i <;> rfl

variable {D : Drv N S E M} {reg : N → U → Prop} {good : U → L → Prop} {val : S → U → Prop} {lab : S → U → L → Fin 4}

/-- after an evaluation the letters of a datum are alive in the new state -/
theorem adm_nx (h : DrvOk D reg good val lab) {e : E} {n : N} {o : Option (S × ℕ)} {r : S × ℕ} (he : D.ev e n (o.map Prod.fst) = some r) {u : U} (hu : reg n u) {σ : L} (hg : good u σ)
    (ha : adm val lab o u σ) : val r.1 u ∧ (nx D o r).testBit (lab r.1 u σ) = true := by
  obtain ⟨v, k⟩ := h.ev e n _ r.1 r.2 he u hu
  have k1 := k σ hg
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
      rw [cond_true, testBit_diff, k1, ← h.cp _ _ u hc a1 v σ hg, a2]; rfl

/-- **soundness of the driver**: a successful run excludes every point of the node with letters that are alive -/
theorem run_sound (h : DrvOk D reg good val lab) : ∀ (f s : ℕ) (n : N) (o : Option (S × ℕ)) (s' : ℕ), run D f s n o = some s' → ∀ u, reg n u → ∀ σ, good u σ → adm val lab o u σ → False := by
  intro f
  induction f with
  | zero => intro s n o s' hr; exact absurd hr (by simp [run])
  | succ f ih =>
    intro s n o s' hr u hu σ hg ha
    unfold run at hr
    split at hr
    · -- evaluate, everything must die
      split at hr
      · exact absurd hr (by simp)
      · rename_i r he
        obtain ⟨-, k⟩ := adm_nx h he hu hg ha
        cases hb : Nat.beq (nx D o r) 0 with
        | false => rw [hb] at hr; exact absurd hr (by simp)
        | true =>
          rw [Nat.eq_of_beq_eq_true hb, Nat.zero_testBit] at k
          exact Bool.false_ne_true k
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
theorem run_sound_none (h : DrvOk D reg good val lab) {f s : ℕ} {n : N} {s' : ℕ} (hr : run D f s n none = some s') {u : U} (hu : reg n u) {σ : L} (hg : good u σ) : False :=
  run_sound h f s n none s' hr u hu σ hg trivial

end K40W

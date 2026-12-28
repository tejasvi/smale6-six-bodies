import K40W.PartV2
import K40W.CovV2
import K40J.OuterV1
import SCLeaf1.K40Q.SharpV3

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40RN.RunV1` (p1hr1c357, 2026-12-23): the closed runs of a cell of cell 40, cut into many short kernel checks

On `K40W.PartV2.runP2` (k40Leaf1: one part of a cell, tests T1 and T2), `K40J.OuterV1.solve` (hDiagLead1: outer loop over the halves), `SCLeaf1.K40Q.SharpV3.wP` (scLeaf1: register of the solution of a disc on any box).
* `wfD`, `rR`, `rR_ok`: the instance for the outer loop;
* `PF (FP b2 b3 D) n i j k l` = the lists `l` are closed on the part `(n, i, j, k)`; lists are joined with `++` (`PF_app`, `PF_left`, `PF_right`, `PF_nil`);
* `stepB`: ONE run gives exactly the squares of the given lists `l'`; `stepB_ok`: `l'` closed gives `l` closed;
* `solB`: the whole loop below a part; `solB_ok`: `l` closed;
* `unp`: a list of squares of one level packed in one number;
* `ClosedOn`: a disc is closed on a part of a cell; `closed_of` (cover of the cube roots and closed root lists), halves; **`cell_of`**: four closed discs that hold every solution give `K40J.CellN`.
-/

namespace K40RN

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J RGC.K40B.Curve

/-- the register of the solution of a disc on any box -/
def wfD (b2 b3 : Bool) (D : Dsk) {A : Type} (B : MBox) (K : FR → Option A) : Option A := SCLeaf1.K40Q.Sh.wP B b2 b3 D.a1 D.a2 D.c1 D.c2 D.r 4 K

theorem wfD_ok (b2 b3 : Bool) (D : Dsk) {A : Type} : WfOk b2 b3 D (A := A) (fun B K => wfD b2 b3 D B K) := fun _ _ _ h => SCLeaf1.K40Q.Sh.wP_ok h

/-- a table of stop levels, 8 bits for every level of a part -/
def kmT (t n : ℕ) : ℕ := Nat.land (Nat.shiftRight t (Nat.mul 8 n)) 255

/-- the functions of one run, stop levels from the table `d` -/
def rR (b2 b3 : Bool) (D : Dsk) (d : ℕ) : Run CL := ⟨runP2 b2 b3 false (fun B K => wfD b2 b3 D B K) (fun n => kmT d n), empC⟩

variable {b2 b3 : Bool} {D : Dsk} {n i j k : ℕ} {ξ η s : ℝ}

theorem rR_run {d n i j k : ℕ} {l : CL} : (rR b2 b3 D d).run n i j k l = runP2 b2 b3 false (fun B K => wfD b2 b3 D B K) (fun n => kmT d n) n i j k l := rfl

theorem rR_ok {d : ℕ} : RunOk (rR b2 b3 D d) (FP b2 b3 D) := by
  refine ⟨fun n i j k l l' h ξ η s hp h' => ?_, fun l h => FP_nil l h, fun l ξ η s _ h => FP_high h l⟩
  rw [rR_run] at h
  exact runP2_ok (fun h => absurd h Bool.false_ne_true) (wfD_ok b2 b3 D) h hp.a0 hp.a1 hp.b0 hp.b1 hp.c0 hp.c1 h'

/-! ## lists of squares -/

/-- all squares with their cases -/
def flt : CL → List (Cas × Nk)
  | [] => []
  | e :: l => (e.2.map fun n => (e.1, n)) ++ flt l

theorem mem_flt {q : Cas × Nk} : ∀ {l : CL}, q ∈ flt l ↔ ∃ e ∈ l, e.1 = q.1 ∧ q.2 ∈ e.2 := by
  intro l
  induction l with
  | nil => simp [flt]
  | cons a l ih =>
    rw [flt, List.mem_append, ih]
    constructor
    · rintro (h | ⟨e, he, h⟩)
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
        exact ⟨a, List.mem_cons_self, rfl, hn⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, h⟩
    · rintro ⟨e, he, h1, h2⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl (List.mem_map.mpr ⟨q.2, h2, by rw [h1]⟩)
      · exact Or.inr ⟨e, he, h1, h2⟩

/-- the statement of the lists depends on the squares alone -/
theorem FP_flt {l l' : CL} (h : ∀ q ∈ flt l, q ∈ flt l') (H : FP b2 b3 D ξ η s l') : FP b2 b3 D ξ η s l := by
  intro w2 w3 r h1 h2 h3 h4 e he L h5 h6 u hu
  obtain ⟨n, hn, hr⟩ := hu
  obtain ⟨e', he', h1', hn'⟩ := mem_flt.mp (h (e.1, n) (mem_flt.mpr ⟨e, he, rfl, hn⟩))
  have h1'' : e'.1 = e.1 := h1'
  have := H w2 w3 r h1 h2 h3 h4 e' he' L (by rw [h1'']; exact h5) (by rw [h1'']; exact h6) u ⟨n, hn', hr⟩
  rw [h1''] at this
  exact this

def eqA (a b : Cas) : Bool := Nat.beq a.c.val b.c.val && (Nat.beq a.l1 b.l1 && (Nat.beq a.l2 b.l2 && Nat.beq a.ys b.ys))

theorem eqA_ok {a b : Cas} (h : eqA a b = true) : a = b := by
  obtain ⟨c, l1, l2, ys⟩ := a
  obtain ⟨c', l1', l2', ys'⟩ := b
  simp only [eqA, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Fin.ext (Nat.eq_of_beq_eq_true h1), Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

def eqQ : List (Cas × Nk) → List (Cas × Nk) → Bool
  | [], [] => true
  | a :: l, b :: m => eqK a.2 b.2 && (eqA a.1 b.1 && eqQ l m)
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem eqQ_ok : ∀ {a b : List (Cas × Nk)}, eqQ a b = true → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b with
    | nil => rfl
    | cons _ _ => exact absurd h (by simp [eqQ])
  | cons x l ih => intro b h; cases b with
    | nil => exact absurd h (by simp [eqQ])
    | cons y m =>
      obtain ⟨a, n⟩ := x
      obtain ⟨a', n'⟩ := y
      simp only [eqQ, Bool.and_eq_true] at h
      rw [eqK_ok _ _ h.1, eqA_ok h.2.1, ih h.2.2]

/-- a list of squares of the level `k`, packed in one number: `2 k` bits for each, first `X`, then `Y` -/
def unp (k : ℕ) : ℕ → ℕ → List Nk
  | 0, _ => []
  | t + 1, N => fnat (Nat.land N (Nat.sub (Nat.pow 2 k) 1)) fun X => fnat (Nat.land (Nat.shiftRight N k) (Nat.sub (Nat.pow 2 k) 1)) fun Y => ⟨k, X, Y⟩ :: unp k t (Nat.shiftRight N (Nat.mul 2 k))

/-! ## closed lists on a part -/

theorem PF_nil : PF (FP b2 b3 D) n i j k [] := fun ξ η s _ => FP_nil [] rfl ξ η s
theorem PF_app {l1 l2 : CL} (h1 : PF (FP b2 b3 D) n i j k l1) (h2 : PF (FP b2 b3 D) n i j k l2) : PF (FP b2 b3 D) n i j k (l1 ++ l2) := fun ξ η s hp w2 w3 r a b c d e he =>
  (List.mem_append.mp he).elim (h1 ξ η s hp w2 w3 r a b c d e) (h2 ξ η s hp w2 w3 r a b c d e)
theorem PF_left {l1 l2 : CL} (h : PF (FP b2 b3 D) n i j k (l1 ++ l2)) : PF (FP b2 b3 D) n i j k l1 := fun ξ η s hp w2 w3 r a b c d e he => h ξ η s hp w2 w3 r a b c d e (List.mem_append_left _ he)
theorem PF_right {l1 l2 : CL} (h : PF (FP b2 b3 D) n i j k (l1 ++ l2)) : PF (FP b2 b3 D) n i j k l2 := fun ξ η s hp w2 w3 r a b c d e he => h ξ η s hp w2 w3 r a b c d e (List.mem_append_right _ he)

/-- **one run**: the output is exactly the given lists -/
def stepB (b2 b3 : Bool) (D : Dsk) (K n i j k : ℕ) (l l' : CL) : Bool :=
  match runP2 b2 b3 false (fun B q => wfD b2 b3 D B q) (fun _ => K) n i j k l with
  | none => false
  | some r => eqQ (flt r) (flt l')

theorem stepB_ok {K : ℕ} {l l' : CL} (h : stepB b2 b3 D K n i j k l l' = true) (H : PF (FP b2 b3 D) n i j k l') : PF (FP b2 b3 D) n i j k l := by
  unfold stepB at h
  split at h
  · exact absurd h (by simp)
  · rename_i r hr
    exact fun ξ η s hp => runP2_ok (fun h => absurd h Bool.false_ne_true) (wfD_ok b2 b3 D) hr hp.a0 hp.a1 hp.b0 hp.b1 hp.c0 hp.c1 (FP_flt (by rw [eqQ_ok h]; exact fun _ h => h) (H ξ η s hp))

/-- **the whole loop below a part**, at most `m` halvings, stop levels from the table `d` -/
def solB (b2 b3 : Bool) (D : Dsk) (d m n i j k : ℕ) (l : CL) : Bool := solve (rR b2 b3 D d) m n i j k l

theorem solB_ok {d m : ℕ} {l : CL} (h : solB b2 b3 D d m n i j k l = true) : PF (FP b2 b3 D) n i j k l := PF.of_solve rR_ok h

/-- a part above `sqrt 2 - 1` -/
theorem PF_high (h : highB n k = true) (l : CL) : PF (FP b2 b3 D) n i j k l := PF.high (rR_ok (d := 1)) h

/-! ## the same statements with explicit arguments, for the command `k40closed` -/

/-- the lists `l` are closed on the part `(n, i, j, k)` -/
def PFL (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (l : CL) : Prop := PF (FP b2 b3 D) n i j k l
def nilL : CL := []
def cap (l1 l2 : CL) : CL := List.append l1 l2

theorem nil_ok (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) : PFL b2 b3 D n i j k nilL := PF_nil
theorem cap_ok (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (l1 l2 : CL) (h1 : PFL b2 b3 D n i j k l1) (h2 : PFL b2 b3 D n i j k l2) : PFL b2 b3 D n i j k (cap l1 l2) := PF_app h1 h2
theorem cap_left (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (l1 l2 : CL) (h : PFL b2 b3 D n i j k (cap l1 l2)) : PFL b2 b3 D n i j k l1 := PF_left (l2 := l2) h
theorem cap_right (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (l1 l2 : CL) (h : PFL b2 b3 D n i j k (cap l1 l2)) : PFL b2 b3 D n i j k l2 := PF_right (l1 := l1) h
theorem high_ok (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (l : CL) (h : highB n k = true) : PFL b2 b3 D n i j k l := PF_high h l
theorem solB_ok' (b2 b3 : Bool) (D : Dsk) (n i j k d m : ℕ) (l : CL) (h : solB b2 b3 D d m n i j k l = true) : PFL b2 b3 D n i j k l := solB_ok h
theorem stepB_ok' (b2 b3 : Bool) (D : Dsk) (n i j k K : ℕ) (l l' : CL) (h : stepB b2 b3 D K n i j k l l' = true) (H : PFL b2 b3 D n i j k l') : PFL b2 b3 D n i j k l := stepB_ok h H
theorem halve8_ok (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (l : CL) (h000 : PFL b2 b3 D (n + 1) (2 * i) (2 * j) (2 * k) l) (h001 : PFL b2 b3 D (n + 1) (2 * i) (2 * j) (2 * k + 1) l)
    (h010 : PFL b2 b3 D (n + 1) (2 * i) (2 * j + 1) (2 * k) l) (h011 : PFL b2 b3 D (n + 1) (2 * i) (2 * j + 1) (2 * k + 1) l) (h100 : PFL b2 b3 D (n + 1) (2 * i + 1) (2 * j) (2 * k) l)
    (h101 : PFL b2 b3 D (n + 1) (2 * i + 1) (2 * j) (2 * k + 1) l) (h110 : PFL b2 b3 D (n + 1) (2 * i + 1) (2 * j + 1) (2 * k) l) (h111 : PFL b2 b3 D (n + 1) (2 * i + 1) (2 * j + 1) (2 * k + 1) l) :
    PFL b2 b3 D n i j k l := PF.halve8 h000 h001 h010 h011 h100 h101 h110 h111
theorem halve6_ok (b2 b3 : Bool) (D : Dsk) (n i k : ℕ) (l : CL) (h000 : PFL b2 b3 D (n + 1) (2 * i) (2 * i) (2 * k) l) (h001 : PFL b2 b3 D (n + 1) (2 * i) (2 * i) (2 * k + 1) l)
    (h100 : PFL b2 b3 D (n + 1) (2 * i + 1) (2 * i) (2 * k) l) (h101 : PFL b2 b3 D (n + 1) (2 * i + 1) (2 * i) (2 * k + 1) l) (h110 : PFL b2 b3 D (n + 1) (2 * i + 1) (2 * i + 1) (2 * k) l)
    (h111 : PFL b2 b3 D (n + 1) (2 * i + 1) (2 * i + 1) (2 * k + 1) l) : PFL b2 b3 D n i i k l := PF.halve6 h000 h001 h100 h101 h110 h111

/-! ## a closed disc -/

/-- **the disc `D` holds no solution of a datum on the part** -/
def ClosedOn (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) : Prop := ∀ ξ η s : ℝ, InCell n i j k ξ η s → 0 < ξ → 0 < η → ClosedD b2 b3 D ξ η s

/-- the check that the cases cover the cube roots -/
def covB (b2 b3 : Bool) (D : Dsk) (cs : List Cas) (n i j k : ℕ) : Bool := covP b2 b3 (fun B q => wfD b2 b3 D B q) cs n i j k

theorem closed_of {cs : List Cas} (hC : covB b2 b3 D cs n i j k = true) (H : PF (FP b2 b3 D) n i j k (cs.map fun a => (a, rootL))) : ClosedOn b2 b3 D n i j k := fun ξ η s h h1 h2 =>
  closed_of_runs h1 h2 (covP_ok (wfD_ok b2 b3 D) hC h.a0 h.a1 h.b0 h.b1 h.c0 h.c1) fun a ha => FP_one (H ξ η s h) (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- the lists of the cases, one after the other -/
def rootsL (cs : List Cas) : CL := cs.map fun a => (a, rootL)
theorem roots_nil (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) : PFL b2 b3 D n i j k (rootsL []) := PF_nil
theorem roots_cons (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (a : Cas) (cs : List Cas) (h : PFL b2 b3 D n i j k [(a, rootL)]) (h' : PFL b2 b3 D n i j k (rootsL cs)) : PFL b2 b3 D n i j k (rootsL (a :: cs)) :=
  PF_app (l1 := [(a, rootL)]) h h'
theorem closed_of' (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (cs : List Cas) (hC : covB b2 b3 D cs n i j k = true) (H : PFL b2 b3 D n i j k (rootsL cs)) : ClosedOn b2 b3 D n i j k := closed_of hC H

theorem ClosedOn.high (h : highB n k = true) : ClosedOn b2 b3 D n i j k := fun ξ η s hp _ _ w2 w3 r hj W => by
  have := (PF_high (b2 := b2) (b3 := b3) (D := D) (i := i) (j := j) h []) ξ η s hp
  have h1 : 2 * (2 ^ n) ^ 2 ≤ (2 ^ n + k) ^ 2 := Nat.le_of_ble_eq_true h
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h' : (2 : ℝ) * (2 ^ n) ^ 2 ≤ (2 ^ n + (k : ℝ)) ^ 2 := by exact_mod_cast h1
  have c : (k : ℝ) ≤ s * 2 ^ n := (div_le_iff₀ p).mp hp.c0
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (2 ^ n + (k : ℝ)) ^ 2 ≤ ((1 + s) * 2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e2 : ((1 + s) * 2 ^ n) ^ 2 = (1 + s) ^ 2 * (2 ^ n) ^ 2 := by ring
  have q : (0 : ℝ) < (2 ^ n) ^ 2 := by positivity
  have : 2 ≤ (1 + s) ^ 2 := le_of_mul_le_mul_right (by linarith) q
  exact absurd W.low (not_lt.mpr this)

theorem ClosedOn.halve (h : ∀ a b c : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → (i = j → b ≤ a) → ClosedOn b2 b3 D (n + 1) (2 * i + a) (2 * j + b) (2 * k + c)) : ClosedOn b2 b3 D n i j k := fun ξ η s hp h1 h2 => by
  obtain ⟨a, b, c, ha, hb, hc, hd, h'⟩ := hp.half
  exact h a b c ha hb hc hd ξ η s h' h1 h2

theorem ClosedOn.halve8 (h000 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * j) (2 * k)) (h001 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * j) (2 * k + 1)) (h010 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * j + 1) (2 * k))
    (h011 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * j + 1) (2 * k + 1)) (h100 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * j) (2 * k)) (h101 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * j) (2 * k + 1))
    (h110 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * j + 1) (2 * k)) (h111 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * j + 1) (2 * k + 1)) : ClosedOn b2 b3 D n i j k := by
  refine ClosedOn.halve fun a b c ha hb hc _ => ?_
  interval_cases a <;> interval_cases b <;> interval_cases c <;> assumption

theorem ClosedOn.halve6 (h000 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * i) (2 * k)) (h001 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * i) (2 * k + 1)) (h100 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * i) (2 * k))
    (h101 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * i) (2 * k + 1)) (h110 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * i + 1) (2 * k)) (h111 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * i + 1) (2 * k + 1)) :
    ClosedOn b2 b3 D n i i k := by
  refine ClosedOn.halve fun a b c ha hb hc hd => ?_
  have hd' := hd rfl
  interval_cases a <;> interval_cases b <;> interval_cases c <;> assumption

theorem ClosedOn.high' (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (h : highB n k = true) : ClosedOn b2 b3 D n i j k := ClosedOn.high h
theorem ClosedOn.halve8' (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (h000 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * j) (2 * k)) (h001 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * j) (2 * k + 1))
    (h010 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * j + 1) (2 * k)) (h011 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * j + 1) (2 * k + 1)) (h100 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * j) (2 * k))
    (h101 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * j) (2 * k + 1)) (h110 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * j + 1) (2 * k)) (h111 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * j + 1) (2 * k + 1)) :
    ClosedOn b2 b3 D n i j k := ClosedOn.halve8 h000 h001 h010 h011 h100 h101 h110 h111
theorem ClosedOn.halve6' (b2 b3 : Bool) (D : Dsk) (n i k : ℕ) (h000 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * i) (2 * k)) (h001 : ClosedOn b2 b3 D (n + 1) (2 * i) (2 * i) (2 * k + 1))
    (h100 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * i) (2 * k)) (h101 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * i) (2 * k + 1)) (h110 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * i + 1) (2 * k))
    (h111 : ClosedOn b2 b3 D (n + 1) (2 * i + 1) (2 * i + 1) (2 * k + 1)) : ClosedOn b2 b3 D n i i k := ClosedOn.halve6 h000 h001 h100 h101 h110 h111

/-- **a cell**: every solution lies in one of the four discs, every disc is closed -/
theorem cell_of {J : Type} (hj : 1 ≤ j) (Dk : J → Dsk) (hD : ∀ ξ η s : ℝ, InCell n i j k ξ η s → ∀ w2 w3 : ℂ, Rows (ξ ^ 2) (η ^ 2) b2 b3 s w2 w3 → ∃ q, (Dk q).In w2) (hC : ∀ q, ClosedOn b2 b3 (Dk q) n i j k) :
    CellN n b2 b3 i j k := CellN.of_in fun ξ η s h => by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h2 : 0 < η := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) p) h.b0
  have h1 : 0 < ξ := lt_of_lt_of_le h2 h.le
  exact noW_of_closed Dk (hD ξ η s h) fun q => hC q ξ η s h h1 h2

/-- **a cell from four closed discs and the box check of scLeaf1** (`SCLeaf1.K40Q.BoxV3.mbox_discs`, one module per cell) -/
theorem cell4 {D1 D2 D3 D4 : Dsk} (hj : 1 ≤ j) (h1 : ClosedOn b2 b3 D1 n i j k) (h2 : ClosedOn b2 b3 D2 n i j k) (h3 : ClosedOn b2 b3 D3 n i j k) (h4 : ClosedOn b2 b3 D4 n i j k)
    (hD : ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP ((⟨n, i, n, j, n, k⟩ : MBox).S p) ^ 2) (Kc b2 ((⟨n, i, n, j, n, k⟩ : MBox).S p)) (Kc b3 ((⟨n, i, n, j, n, k⟩ : MBox).S p)) w2 w3 →
      RowC (((⟨n, i, n, j, n, k⟩ : MBox).X p ^ 2 : ℝ) : ℂ) (((⟨n, i, n, j, n, k⟩ : MBox).Y p ^ 2 : ℝ) : ℂ) w2 w3 → D1.In w2 ∨ D2.In w2 ∨ D3.In w2 ∨ D4.In w2) : CellN n b2 b3 i j k := by
  refine cell_of hj ![D1, D2, D3, D4] (fun ξ η s h w2 w3 hw => ?_) (fun q => ?_)
  · have p2 : (0 : ℝ) < 2 ^ n := by positivity
    have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
      ⟨⟨(div_le_iff₀ p2).mp h.a0, (le_div_iff₀ p2).mp h.a1⟩, ⟨(div_le_iff₀ p2).mp h.b0, (le_div_iff₀ p2).mp h.b1⟩, ⟨(div_le_iff₀ p2).mp h.c0, (le_div_iff₀ p2).mp h.c1⟩⟩
    obtain ⟨p, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
    rcases hD p w2 w3 (by rw [← e3]; exact hw.L) (by rw [← e1, ← e2]; exact hw.C) with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · fin_cases q
    exacts [h1, h2, h3, h4]

end K40RN

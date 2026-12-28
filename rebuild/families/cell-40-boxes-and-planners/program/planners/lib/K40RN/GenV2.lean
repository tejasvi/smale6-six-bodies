import K40W.PartV3
import K40RN.BoxV1
import SCLeaf1.K40Q.TubeRgK1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40RN.GenV2` (p1hr1c357, 2026-12-23; as GenV1, with the TUBE of scLeaf1 as a second kind of solution): closed runs of a cell, evaluation `ev3` (size test, T1, T2), any box, ANY condition on `w2`

On `K40W.PartV3.runD_ok` (k40Leaf1). A solution is given by `Sl` = data for the program of the register of `w2` (constant disc `Dsk`, or the tube `j` of a checked cell `T : SCLeaf1.K40Q.BoxD`, `m` Newton steps).
* `Sl.cnd`: the condition on `w2` at a point; `wfS`, `wfS_ok`: the register on any box;
* `PC S B l`: the lists `l` are closed on the box `B` for `η <= ξ` under the condition of `S`; halves, diagonal, above `sqrt 2 - 1`, joined lists;
* `BT` (from `K40RN.BoxV1`) with **`solG`**, `solG_ok`; `stepG`, `stepG_ok`;
* `covG`: the cases cover the cube roots on a box; `ClosedG S B`: no datum under the condition of `S` on the box; `closedG_of`; **`cellG`**: four closed solutions that hold every `w2` give `K40J.CellN`.
-/

namespace K40RN.G2

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J RGC.K40B.Curve SCLeaf1.K40Q

/-- a solution of the quartic as data -/
inductive Sl where
  | disc (D : Dsk)
  | tube (T : BoxD) (j : Fin 4) (m : ℕ)

/-- the condition on `w2` -/
def Sl.cnd : Sl → Cnd
  | .disc D => D.cnd
  | .tube T j _ => T.tube j

/-- the tube belongs to the pattern, its box has no negative numbers -/
def tubOK (b2 b3 : Bool) (T : BoxD) : Bool :=
  Bool.and (Bool.and (T.b2 == b2) (T.b3 == b3)) (Bool.and (Bool.and (decide (0 ≤ T.X0)) (decide (0 ≤ T.HX))) (Bool.and (Bool.and (decide (0 ≤ T.Y0)) (decide (0 ≤ T.HY))) (Bool.and (decide (0 ≤ T.S0)) (decide (0 ≤ T.HS)))))

/-- the register of `w2` on a box -/
def wfS (b2 b3 : Bool) (S : Sl) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match S with
  | .disc D => wfD b2 b3 D B K
  | .tube T j m => cond (tubOK b2 b3 T) (T.wtj j B m K) none

theorem wfS_ok (b2 b3 : Bool) (S : Sl) (B : MBox) {A : Type} : RgOk b2 b3 S.cnd B (A := A) (fun K => wfS b2 b3 S B K) := by
  cases S with
  | disc D => exact fun K r h => wfD_ok b2 b3 D B K r h
  | tube T j m =>
    intro K r h
    have h : cond (tubOK b2 b3 T) (T.wtj j B m K) none = some r := h
    cases ht : tubOK b2 b3 T with
    | false => rw [ht] at h; exact absurd h (by simp)
    | true =>
      rw [ht, cond_true] at h
      simp only [tubOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
      obtain ⟨⟨e2, e3⟩, ⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := ht
      have := T.wtj_rgok a1 a2 a3 a4 a5 a6 j B m K r h
      rw [e2, e3] at this
      exact this

/-- one run -/
def runG (b2 b3 : Bool) (S : Sl) (K : ℕ) (B : MBox) (l : CL) : Option CL := runD b2 b3 (fun q => wfS b2 b3 S B q) K B l

/-- **the lists are closed on the box** (for `η <= ξ`) -/
def PC (b2 b3 : Bool) (S : Sl) (B : MBox) (l : CL) : Prop := ∀ ξ η s : ℝ, B.Mem ξ η s → η ≤ ξ → FPC b2 b3 S.cnd ξ η s l

variable {b2 b3 : Bool} {S : Sl} {ξ η s : ℝ}

theorem runG_ok {K : ℕ} {B : MBox} {l l' : CL} (h : runG b2 b3 S K B l = some l') (hB : B.Mem ξ η s) (h' : FPC b2 b3 S.cnd ξ η s l') : FPC b2 b3 S.cnd ξ η s l := runD_ok (wfS_ok b2 b3 S B) h hB h'

theorem FPC_nil : ∀ (l : CL), empC l = true → FPC b2 b3 S.cnd ξ η s l := by
  intro l
  induction l with
  | nil => intro _ w2 w3 r _ _ _ _ e he; exact absurd he (by simp)
  | cons a l ih =>
    intro h w2 w3 r h1 h2 h3 h4 e he L h5 h6
    obtain ⟨a, X⟩ := a
    cases X with
    | nil =>
      rcases List.mem_cons.mp he with rfl | he
      · exact noU_nil
      · exact ih h w2 w3 r h1 h2 h3 h4 e he L h5 h6
    | cons n X => exact absurd h (by simp [empC])

theorem FPC_flt {l l' : CL} (h : ∀ q ∈ flt l, q ∈ flt l') (H : FPC b2 b3 S.cnd ξ η s l') : FPC b2 b3 S.cnd ξ η s l := by
  intro w2 w3 r h1 h2 h3 h4 e he L h5 h6 u hu
  obtain ⟨n, hn, hr⟩ := hu
  obtain ⟨e', he', h1', hn'⟩ := mem_flt.mp (h (e.1, n) (mem_flt.mpr ⟨e, he, rfl, hn⟩))
  have h1'' : e'.1 = e.1 := h1'
  have := H w2 w3 r h1 h2 h3 h4 e' he' L (by rw [h1'']; exact h5) (by rw [h1'']; exact h6) u ⟨n, hn', hr⟩
  rw [h1''] at this
  exact this

/-! ## halves, borders, lists -/

theorem PC_h1 (b2 b3 : Bool) (S : Sl) (k1 i1 k2 i2 k3 i3 : ℕ) (l : CL) (h0 : PC b2 b3 S ⟨k1 + 1, 2 * i1, k2, i2, k3, i3⟩ l) (h1 : PC b2 b3 S ⟨k1 + 1, 2 * i1 + 1, k2, i2, k3, i3⟩ l) : PC b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ l :=
  fun ξ η s h => (half_mem h.1).elim (fun a => h0 ξ η s ⟨a, h.2⟩) (fun a => h1 ξ η s ⟨a, h.2⟩)
theorem PC_h2 (b2 b3 : Bool) (S : Sl) (k1 i1 k2 i2 k3 i3 : ℕ) (l : CL) (h0 : PC b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2, k3, i3⟩ l) (h1 : PC b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2 + 1, k3, i3⟩ l) : PC b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ l :=
  fun ξ η s h => (half_mem h.2.1).elim (fun a => h0 ξ η s ⟨h.1, a, h.2.2⟩) (fun a => h1 ξ η s ⟨h.1, a, h.2.2⟩)
theorem PC_h3 (b2 b3 : Bool) (S : Sl) (k1 i1 k2 i2 k3 i3 : ℕ) (l : CL) (h0 : PC b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3⟩ l) (h1 : PC b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3 + 1⟩ l) : PC b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ l :=
  fun ξ η s h => (half_mem h.2.2).elim (fun a => h0 ξ η s ⟨h.1, h.2.1, a⟩) (fun a => h1 ξ η s ⟨h.1, h.2.1, a⟩)

/-- nothing to do: above `sqrt 2 - 1`, or strictly above the diagonal -/
def offX (B : MBox) : Bool := highX B || Nat.blt (Nat.shiftLeft (Nat.succ B.i1) B.k2) (Nat.shiftLeft B.i2 B.k1)

theorem PC_off (b2 b3 : Bool) (S : Sl) (B : MBox) (l : CL) (h : offX B = true) : PC b2 b3 S B l := fun ξ η s hB hle => by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have h1 : 2 * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + B.i3) ^ 2 := Nat.le_of_ble_eq_true h
    have p : (0 : ℝ) < 2 ^ B.k3 := by positivity
    have h' : (2 : ℝ) * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 := by exact_mod_cast h1
    have c : (B.i3 : ℝ) ≤ s * 2 ^ B.k3 := hB.2.2.1
    have k0 : (0 : ℝ) ≤ B.i3 := Nat.cast_nonneg _
    have e : (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 ≤ ((1 + s) * 2 ^ B.k3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e2 : ((1 + s) * 2 ^ B.k3) ^ 2 = (1 + s) ^ 2 * (2 ^ B.k3) ^ 2 := by ring
    have q : (0 : ℝ) < (2 ^ B.k3) ^ 2 := by positivity
    have hs : 2 ≤ (1 + s) ^ 2 := le_of_mul_le_mul_right (by linarith) q
    exact fun w2 w3 r _ _ W _ => absurd W.low (not_lt.mpr hs)
  · exfalso
    have h1 : (B.i1 + 1) * 2 ^ B.k2 < B.i2 * 2 ^ B.k1 := by
      have := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h)
      rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this
    have h2 : ((B.i1 : ℝ) + 1) * 2 ^ B.k2 < B.i2 * 2 ^ B.k1 := by exact_mod_cast h1
    have p1 : (0 : ℝ) < 2 ^ B.k1 := by positivity
    have p2 : (0 : ℝ) < 2 ^ B.k2 := by positivity
    have a := hB.1.2
    have b := hB.2.1.1
    have c1 : (B.i2 : ℝ) * 2 ^ B.k1 ≤ η * 2 ^ B.k2 * 2 ^ B.k1 := mul_le_mul_of_nonneg_right b p1.le
    have c2 : ξ * 2 ^ B.k1 * 2 ^ B.k2 ≤ ((B.i1 : ℝ) + 1) * 2 ^ B.k2 := mul_le_mul_of_nonneg_right a p2.le
    have c3 : η * 2 ^ B.k2 * 2 ^ B.k1 ≤ ξ * 2 ^ B.k1 * 2 ^ B.k2 := by
      have : η * (2 ^ B.k2 * 2 ^ B.k1) ≤ ξ * (2 ^ B.k2 * 2 ^ B.k1) := mul_le_mul_of_nonneg_right hle (by positivity)
      linarith
    linarith

theorem PC_nil (b2 b3 : Bool) (S : Sl) (B : MBox) : PC b2 b3 S B nilL := fun _ _ _ _ _ => FPC_nil [] rfl
theorem PC_cap (b2 b3 : Bool) (S : Sl) (B : MBox) (l1 l2 : CL) (h1 : PC b2 b3 S B l1) (h2 : PC b2 b3 S B l2) : PC b2 b3 S B (cap l1 l2) := fun ξ η s hp hl w2 w3 r a b c d e he =>
  (List.mem_append.mp he).elim (h1 ξ η s hp hl w2 w3 r a b c d e) (h2 ξ η s hp hl w2 w3 r a b c d e)
theorem PC_left (b2 b3 : Bool) (S : Sl) (B : MBox) (l1 l2 : CL) (h : PC b2 b3 S B (cap l1 l2)) : PC b2 b3 S B l1 := fun ξ η s hp hl w2 w3 r a b c d e he => h ξ η s hp hl w2 w3 r a b c d e (List.mem_append_left _ he)
theorem PC_right (b2 b3 : Bool) (S : Sl) (B : MBox) (l1 l2 : CL) (h : PC b2 b3 S B (cap l1 l2)) : PC b2 b3 S B l2 := fun ξ η s hp hl w2 w3 r a b c d e he => h ξ η s hp hl w2 w3 r a b c d e (List.mem_append_right _ he)

/-! ## the kernel follows a plan -/

theorem halfG_ok {B : MBox} {d : ℕ} {f g : MBox → Bool} (h : halfX B d f g = true) {l : CL} (hf : ∀ B', f B' = true → PC b2 b3 S B' l) (hg : ∀ B', g B' = true → PC b2 b3 S B' l) : PC b2 b3 S B l := by
  obtain ⟨k1, i1, k2, i2, k3, i3⟩ := B
  unfold halfX at h
  simp only [fnat_eq] at h
  cases h1 : Nat.beq d 1 with
  | true =>
    rw [h1, Bool.cond_true, Bool.and_eq_true] at h
    exact PC_h1 b2 b3 S _ _ _ _ _ _ l (hf _ h.1) (hg _ h.2)
  | false =>
    rw [h1, Bool.cond_false] at h
    cases h2 : Nat.beq d 2 with
    | true =>
      rw [h2, Bool.cond_true, Bool.and_eq_true] at h
      exact PC_h2 b2 b3 S _ _ _ _ _ _ l (hf _ h.1) (hg _ h.2)
    | false =>
      rw [h2, Bool.cond_false, Bool.and_eq_true] at h
      exact PC_h3 b2 b3 S _ _ _ _ _ _ l (hf _ h.1) (hg _ h.2)

/-- **follow the plan** (`H` = nothing to do on the box) -/
def solG (b2 b3 : Bool) (S : Sl) : BT → MBox → CL → Bool
  | .H, B, _ => offX B
  | .E K, B, l => match runG b2 b3 S K B l with
    | none => false
    | some r => empC r
  | .J d a b, B, l => halfX B d (fun B' => solG b2 b3 S a B' l) (fun B' => solG b2 b3 S b B' l)
  | .C K d a b, B, l => match runG b2 b3 S K B l with
    | none => halfX B d (fun B' => solG b2 b3 S a B' l) (fun B' => solG b2 b3 S b B' l)
    | some r => empC r || halfX B d (fun B' => solG b2 b3 S a B' r) (fun B' => solG b2 b3 S b B' r)

theorem solG_ok (b2 b3 : Bool) (S : Sl) : ∀ (t : BT) (B : MBox) (l : CL), solG b2 b3 S t B l = true → PC b2 b3 S B l := by
  intro t
  induction t with
  | H => intro B l h; exact PC_off b2 b3 S B l h
  | E K =>
    intro B l h
    rw [solG] at h
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i r hr
      exact fun ξ η s hB _ => runG_ok hr hB (FPC_nil r h)
  | J d a b ha hb =>
    intro B l h
    rw [solG] at h
    exact halfG_ok h (fun B' h' => ha B' l h') (fun B' h' => hb B' l h')
  | C K d a b ha hb =>
    intro B l h
    rw [solG] at h
    split at h
    · exact halfG_ok h (fun B' h' => ha B' l h') (fun B' h' => hb B' l h')
    · rename_i r hr
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact fun ξ η s hB _ => runG_ok hr hB (FPC_nil r h)
      · exact fun ξ η s hB hl => runG_ok hr hB (halfG_ok h (fun B' h' => ha B' r h') (fun B' h' => hb B' r h') ξ η s hB hl)

/-- **one run**: the output is exactly the given lists -/
def stepG (b2 b3 : Bool) (S : Sl) (K : ℕ) (B : MBox) (l l' : CL) : Bool :=
  match runG b2 b3 S K B l with
  | none => false
  | some r => eqQ (flt r) (flt l')

theorem stepG_ok (b2 b3 : Bool) (S : Sl) (K : ℕ) (B : MBox) (l l' : CL) (h : stepG b2 b3 S K B l l' = true) (H : PC b2 b3 S B l') : PC b2 b3 S B l := by
  unfold stepG at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i r hr
    exact fun ξ η s hB hl => runG_ok hr hB (FPC_flt (by rw [eqQ_ok h]; exact fun _ h => h) (H ξ η s hB hl))

/-! ## cube roots, closed solutions, cells -/

/-- the cases cover the cube roots of all charts on the box (as `K40W.covP`) -/
def covG (b2 b3 : Bool) (S : Sl) (cs : List Cas) (B : MBox) : Bool :=
  match wfS b2 b3 S B fun w => coF B.k3 B.i3 tF3 fun s => rowF b2 b3 s w fun w3 => chkC w w3 cs 0 (chkC w w3 cs 1 (chkC w w3 cs 2 (chkC w w3 cs 3 (chkC w w3 cs 4 (chkC w w3 cs 5 (some true)))))) with
  | none => false
  | some b => b

/-- every cube root of every chart is near a case, or the region is empty -/
def CovG (b2 b3 : Bool) (P : Cnd) (ξ η s : ℝ) (cs : List Cas) : Prop :=
  ∀ w2 w3 : ℂ, 0 < ξ → 0 < η → Rows (ξ ^ 2) (η ^ 2) b2 b3 s w2 w3 → P ξ η s w2 → ∀ (c : Fin 6) (L : ℂ), L ^ 3 * wJ c w2 w3 = -wP c w2 w3 →
    (∃ a ∈ cs, a.c = c ∧ ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16) ∨ ∀ u κ r : ℂ, ¬ Reg c w2 w3 L u κ r

theorem covG_ok {cs : List Cas} {B : MBox} (h : covG b2 b3 S cs B = true) (hB : B.Mem ξ η s) : CovG b2 b3 S.cnd ξ η s cs := by
  intro w2 w3 hξ hη hw hD c L hL
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold covG at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i b hb
  obtain ⟨W, hb, HW⟩ := wfS_ok b2 b3 S B _ _ hb
  obtain ⟨T, hb, HS⟩ := coF_ok hb
  obtain ⟨w3', hb, H3⟩ := rowF_ok hb
  obtain ⟨hb, C0⟩ := chkC_ok hb
  obtain ⟨hb, C1⟩ := chkC_ok hb
  obtain ⟨hb, C2⟩ := chkC_ok hb
  obtain ⟨hb, C3⟩ := chkC_ok hb
  obtain ⟨hb, C4⟩ := chkC_ok hb
  obtain ⟨-, C5⟩ := chkC_ok (hb.trans (by rw [h]))
  have eX : B.X p0 = ξ := e1.symm
  have eY : B.Y p0 = η := e2.symm
  have eS : co B.k3 B.i3 p0.t3 = s := e3.symm
  obtain ⟨π, hπ⟩ : ∃ π : Unit → Pnt, π = fun _ => p0 := ⟨_, rfl⟩
  have hμ (u : Unit) : Mo L35.y (π u).mu := (π u).mo
  have hold : HolF (fun u => (π u).mu) W (fun _ => w2) := fun u => by
    rw [hπ]; exact HW p0 w2 w3 (by rw [show B.S p0 = s from eS]; exact hw.L) (by rw [eX, eY]; exact hw.C) (by rw [eX, eY, show B.S p0 = s from eS]; exact hD)
  have hs := HS _ hμ (fun u => (π u).t3) (tF3_ok π)
  have h3 : HolF (fun u => (π u).mu) w3' (fun _ => w3) := H3 _ hμ (fun u => co B.k3 B.i3 (π u).t3) (fun _ => w2) (fun _ => w3) hs hold (fun u => by
    rw [hπ]; show RowL (kapP (co B.k3 B.i3 p0.t3) ^ 2) _ _ _ _; rw [eS]; exact hw.L)
  fin_cases c
  · exact C0 _ hμ _ _ hold h3 () L hL
  · exact C1 _ hμ _ _ hold h3 () L hL
  · exact C2 _ hμ _ _ hold h3 () L hL
  · exact C3 _ hμ _ _ hold h3 () L hL
  · exact C4 _ hμ _ _ hold h3 () L hL
  · exact C5 _ hμ _ _ hold h3 () L hL

/-- **no datum under the condition of `S` on the box** (for `0 < η <= ξ`) -/
def ClosedG (b2 b3 : Bool) (S : Sl) (B : MBox) : Prop := ∀ ξ η s : ℝ, B.Mem ξ η s → η ≤ ξ → 0 < η → ∀ (w2 w3 : ℂ) (r : RedN ℂ), S.cnd ξ η s w2 → ¬ WDat (ξ ^ 2) (η ^ 2) s b2 b3 w2 w3 r

theorem rootsG_nil (b2 b3 : Bool) (S : Sl) (B : MBox) : PC b2 b3 S B (rootsL []) := PC_nil b2 b3 S B
theorem rootsG_cons (b2 b3 : Bool) (S : Sl) (B : MBox) (a : Cas) (cs : List Cas) (h : PC b2 b3 S B [(a, rootL)]) (h' : PC b2 b3 S B (rootsL cs)) : PC b2 b3 S B (rootsL (a :: cs)) := PC_cap b2 b3 S B [(a, rootL)] (rootsL cs) h h'

theorem closedG_of (b2 b3 : Bool) (S : Sl) (B : MBox) (cs : List Cas) (hC : covG b2 b3 S cs B = true) (H : PC b2 b3 S B (rootsL cs)) : ClosedG b2 b3 S B := by
  intro ξ η s hB hle hη w2 w3 r hj W
  have hξ : 0 < ξ := lt_of_lt_of_le hη hle
  have hw := W.rows
  refine no_wdat_of_noU (b2 := b2) (b3 := b3) (x := ξ ^ 2) (y := η ^ 2) (s := s) (by positivity) (by positivity) (fun c => ?_) r W
  have nJ : wJ c w2 w3 ≠ 0 := by
    have := hw.w2_ne; have := hw.w3_ne
    fin_cases c <;> first | assumption | exact one_ne_zero
  obtain ⟨L, hL⟩ := IsAlgClosed.exists_pow_nat_eq (-wP c w2 w3 / wJ c w2 w3) (n := 3) (by norm_num)
  have hL' : L ^ 3 * wJ c w2 w3 = -wP c w2 w3 := by rw [hL]; field_simp
  refine ⟨L, hL', fun m => ?_⟩
  have hm : (om ^ (m : ℕ) * L) ^ 3 * wJ c w2 w3 = -wP c w2 w3 := by
    have e : (om ^ (m : ℕ)) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, om_cube, one_pow]
    rw [mul_pow, e, one_mul]; exact hL'
  refine noU_of_noUQ ?_
  rcases covG_ok hC hB w2 w3 hξ hη hw hj c _ hm with ⟨a, ha, hac, hn⟩ | hno
  · subst hac
    exact noU_disc (H ξ η s hB hle w2 w3 r hξ hη W hj (a, rootL) (List.mem_map.mpr ⟨a, ha, rfl⟩) _ hm hn)
  · exact fun u _ κ r hR _ _ _ _ _ _ => hno u κ r hR

theorem ClosedG_off (b2 b3 : Bool) (S : Sl) (B : MBox) (h : offX B = true) : ClosedG b2 b3 S B := by
  intro ξ η s hB hle hη w2 w3 r hj W
  have hξ : 0 < ξ := lt_of_lt_of_le hη hle
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have h1 : 2 * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + B.i3) ^ 2 := Nat.le_of_ble_eq_true h
    have p : (0 : ℝ) < 2 ^ B.k3 := by positivity
    have h' : (2 : ℝ) * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 := by exact_mod_cast h1
    have c : (B.i3 : ℝ) ≤ s * 2 ^ B.k3 := hB.2.2.1
    have k0 : (0 : ℝ) ≤ B.i3 := Nat.cast_nonneg _
    have e : (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 ≤ ((1 + s) * 2 ^ B.k3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e2 : ((1 + s) * 2 ^ B.k3) ^ 2 = (1 + s) ^ 2 * (2 ^ B.k3) ^ 2 := by ring
    have q : (0 : ℝ) < (2 ^ B.k3) ^ 2 := by positivity
    exact absurd W.low (not_lt.mpr (le_of_mul_le_mul_right (by linarith) q))
  · have h1 : (B.i1 + 1) * 2 ^ B.k2 < B.i2 * 2 ^ B.k1 := by
      have := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h)
      rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this
    have h2 : ((B.i1 : ℝ) + 1) * 2 ^ B.k2 < B.i2 * 2 ^ B.k1 := by exact_mod_cast h1
    have p1 : (0 : ℝ) < 2 ^ B.k1 := by positivity
    have p2 : (0 : ℝ) < 2 ^ B.k2 := by positivity
    have c1 : (B.i2 : ℝ) * 2 ^ B.k1 ≤ η * 2 ^ B.k2 * 2 ^ B.k1 := mul_le_mul_of_nonneg_right hB.2.1.1 p1.le
    have c2 : ξ * 2 ^ B.k1 * 2 ^ B.k2 ≤ ((B.i1 : ℝ) + 1) * 2 ^ B.k2 := mul_le_mul_of_nonneg_right hB.1.2 p2.le
    have c3 : η * (2 ^ B.k2 * 2 ^ B.k1) ≤ ξ * (2 ^ B.k2 * 2 ^ B.k1) := mul_le_mul_of_nonneg_right hle (by positivity)
    linarith

theorem ClosedG_h1 (b2 b3 : Bool) (S : Sl) (k1 i1 k2 i2 k3 i3 : ℕ) (h0 : ClosedG b2 b3 S ⟨k1 + 1, 2 * i1, k2, i2, k3, i3⟩) (h1 : ClosedG b2 b3 S ⟨k1 + 1, 2 * i1 + 1, k2, i2, k3, i3⟩) : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ :=
  fun ξ η s h => (half_mem h.1).elim (fun a => h0 ξ η s ⟨a, h.2⟩) (fun a => h1 ξ η s ⟨a, h.2⟩)
theorem ClosedG_h2 (b2 b3 : Bool) (S : Sl) (k1 i1 k2 i2 k3 i3 : ℕ) (h0 : ClosedG b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2, k3, i3⟩) (h1 : ClosedG b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2 + 1, k3, i3⟩) : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ :=
  fun ξ η s h => (half_mem h.2.1).elim (fun a => h0 ξ η s ⟨h.1, a, h.2.2⟩) (fun a => h1 ξ η s ⟨h.1, a, h.2.2⟩)
theorem ClosedG_h3 (b2 b3 : Bool) (S : Sl) (k1 i1 k2 i2 k3 i3 : ℕ) (h0 : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3⟩) (h1 : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3 + 1⟩) : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ :=
  fun ξ η s h => (half_mem h.2.2).elim (fun a => h0 ξ η s ⟨h.1, h.2.1, a⟩) (fun a => h1 ξ η s ⟨h.1, h.2.1, a⟩)

/-- **a cell**: four solutions that hold every `w2` at every point of the cell, all closed -/
theorem cellG {n i j k : ℕ} {S1 S2 S3 S4 : Sl} (hj : 1 ≤ j) (h1 : ClosedG b2 b3 S1 ⟨n, i, n, j, n, k⟩) (h2 : ClosedG b2 b3 S2 ⟨n, i, n, j, n, k⟩) (h3 : ClosedG b2 b3 S3 ⟨n, i, n, j, n, k⟩) (h4 : ClosedG b2 b3 S4 ⟨n, i, n, j, n, k⟩)
    (hD : ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP ((⟨n, i, n, j, n, k⟩ : MBox).S p) ^ 2) (Kc b2 ((⟨n, i, n, j, n, k⟩ : MBox).S p)) (Kc b3 ((⟨n, i, n, j, n, k⟩ : MBox).S p)) w2 w3 →
      RowC (((⟨n, i, n, j, n, k⟩ : MBox).X p ^ 2 : ℝ) : ℂ) (((⟨n, i, n, j, n, k⟩ : MBox).Y p ^ 2 : ℝ) : ℂ) w2 w3 →
      S1.cnd ((⟨n, i, n, j, n, k⟩ : MBox).X p) ((⟨n, i, n, j, n, k⟩ : MBox).Y p) ((⟨n, i, n, j, n, k⟩ : MBox).S p) w2 ∨ S2.cnd ((⟨n, i, n, j, n, k⟩ : MBox).X p) ((⟨n, i, n, j, n, k⟩ : MBox).Y p) ((⟨n, i, n, j, n, k⟩ : MBox).S p) w2 ∨
      S3.cnd ((⟨n, i, n, j, n, k⟩ : MBox).X p) ((⟨n, i, n, j, n, k⟩ : MBox).Y p) ((⟨n, i, n, j, n, k⟩ : MBox).S p) w2 ∨ S4.cnd ((⟨n, i, n, j, n, k⟩ : MBox).X p) ((⟨n, i, n, j, n, k⟩ : MBox).Y p) ((⟨n, i, n, j, n, k⟩ : MBox).S p) w2) :
    CellN n b2 b3 i j k := by
  refine CellN.of_in fun ξ η s h => ?_
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hη : 0 < η := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) p2) h.b0
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp h.a0, (le_div_iff₀ p2).mp h.a1⟩, ⟨(div_le_iff₀ p2).mp h.b0, (le_div_iff₀ p2).mp h.b1⟩, ⟨(div_le_iff₀ p2).mp h.c0, (le_div_iff₀ p2).mp h.c1⟩⟩
  obtain ⟨p, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  intro w2 w3 r W
  have hw := W.rows
  rcases hD p w2 w3 (by rw [← e3]; exact hw.L) (by rw [← e1, ← e2]; exact hw.C) with h' | h' | h' | h'
  · exact h1 ξ η s hB h.le hη w2 w3 r (by rw [e1, e2, e3]; exact h') W
  · exact h2 ξ η s hB h.le hη w2 w3 r (by rw [e1, e2, e3]; exact h') W
  · exact h3 ξ η s hB h.le hη w2 w3 r (by rw [e1, e2, e3]; exact h') W
  · exact h4 ξ η s hB h.le hη w2 w3 r (by rw [e1, e2, e3]; exact h') W

/-- the checked cell `T` is the cell `(n, i, j, k)` of the pattern -/
def fitB (b2 b3 : Bool) (T : BoxD) (n i j k : ℕ) : Bool :=
  Bool.and (Bool.and (T.b2 == b2) (T.b3 == b3)) (Bool.and (Bool.and (decide (T.X0 = (i : ℤ) ^ 2 + ((i : ℤ) + 1) ^ 2)) (Bool.and (decide (T.HX = 2 * (i : ℤ) + 1)) (Nat.beq T.QX (2 * n + 1))))
    (Bool.and (Bool.and (decide (T.Y0 = (j : ℤ) ^ 2 + ((j : ℤ) + 1) ^ 2)) (Bool.and (decide (T.HY = 2 * (j : ℤ) + 1)) (Nat.beq T.QY (2 * n + 1))))
      (Bool.and (decide (T.S0 = 2 * (k : ℤ) + 1)) (Bool.and (decide (T.HS = 1)) (Nat.beq T.QS (n + 1))))))

/-- **a cell from the box check of scLeaf1 and four closed tubes** -/
theorem cellT {T : BoxD} {n i j k m1 m2 m3 m4 : ℕ} (hj : 1 ≤ j) (hc : T.check = true) (hf : fitB b2 b3 T n i j k = true) (h1 : ClosedG b2 b3 (.tube T 0 m1) ⟨n, i, n, j, n, k⟩) (h2 : ClosedG b2 b3 (.tube T 1 m2) ⟨n, i, n, j, n, k⟩)
    (h3 : ClosedG b2 b3 (.tube T 2 m3) ⟨n, i, n, j, n, k⟩) (h4 : ClosedG b2 b3 (.tube T 3 m4) ⟨n, i, n, j, n, k⟩) : CellN n b2 b3 i j k := by
  refine CellN.of_in fun ξ η s h => ?_
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hη : 0 < η := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) p2) h.b0
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp h.a0, (le_div_iff₀ p2).mp h.a1⟩, ⟨(div_le_iff₀ p2).mp h.b0, (le_div_iff₀ p2).mp h.b1⟩, ⟨(div_le_iff₀ p2).mp h.c0, (le_div_iff₀ p2).mp h.c1⟩⟩
  simp only [fitB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
  obtain ⟨⟨e2, e3⟩, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := hf
  intro w2 w3 r W
  have hw := W.rows
  obtain ⟨q, hq⟩ := T.cell_tubes hc ⟨n, i, n, j, n, k⟩ a1 a2 (Nat.eq_of_beq_eq_true a3) a4 a5 (Nat.eq_of_beq_eq_true a6) a7 a8 (Nat.eq_of_beq_eq_true a9) hB (w2 := w2) (w3 := w3) (by rw [e2, e3]; exact hw.L) hw.C
  fin_cases q
  · exact h1 ξ η s hB h.le hη w2 w3 r hq W
  · exact h2 ξ η s hB h.le hη w2 w3 r hq W
  · exact h3 ξ η s hB h.le hη w2 w3 r hq W
  · exact h4 ξ η s hB h.le hη w2 w3 r hq W

end K40RN.G2

#print axioms K40RN.G2.solG_ok
#print axioms K40RN.G2.stepG_ok
#print axioms K40RN.G2.closedG_of
#print axioms K40RN.G2.cellG
#print axioms K40RN.G2.cellT

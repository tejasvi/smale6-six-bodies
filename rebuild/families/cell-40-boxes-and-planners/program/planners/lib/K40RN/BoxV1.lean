import K40RN.RunV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40RN.BoxV1` (p1hr1c357, 2026-12-23): the runs on ANY box of the masses, halved in one direction at a time

`K40W.runP2` of k40Leaf1 is stated for the cubes `(n, i, j, k)`; its proof holds for every `MBox`. A cube has eight halves, a box halved in the direction with the largest spread has two.
* `runB`, `runB_ok`: one run on a box `B` with the stop level `K`; `PB b2 b3 D B l` = the lists `l` are closed on the box;
* `lo1 .. hi3`: the halves in the three directions; `PB_h1`, `PB_h2`, `PB_h3`;
* `BT`: a plan (run with stop level `K`, then halve in the direction `d`, ..); **`solT`**, `solT_ok`: the kernel follows the plan; `stepX`, `stepX_ok`: one run with given output;
* `PFL_of_PB`: back to the cubes.
-/

namespace K40RN

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J RGC.K40B.Curve

/-- one run on a box -/
def runB (b2 b3 : Bool) (D : Dsk) (K : ℕ) (B : MBox) (l : CL) : Option CL :=
  wfD b2 b3 D B fun w => massG B b2 b3 w fun R => runC2 (hnum B (gLow B (!b2 && !b3))) R K l none

variable {b2 b3 : Bool} {D : Dsk} {ξ η s : ℝ}

/-- **one run on a box** (the proof of `K40W.runP2_ok`, k40Leaf1, for any box) -/
theorem runB_ok {K : ℕ} {B : MBox} {l l' : CL} (h : runB b2 b3 D K B l = some l') (hB : B.Mem ξ η s) (h' : FP b2 b3 D ξ η s l') : FP b2 b3 D ξ η s l := by
  intro w2 w3 r hξ hη hW hD
  have hw := hW.rows
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold runB at h
  obtain ⟨W, h, HW⟩ := wfD_ok b2 b3 D _ _ _ h
  obtain ⟨R, γ1, γ2, γ3, h, HR⟩ := massG_ok h
  have eX (z) : B.X (fre p0 z) = ξ := by rw [e1]; rfl
  have eY (z) : B.Y (fre p0 z) = η := by rw [e2]; rfl
  have eS (z) : B.S (fre p0 z) = s := by rw [e3]; rfl
  have hold : HolF (fun z => (fre p0 z).mu) W (fun _ => w2) := fun z => HW (fre p0 z) w2 w3 (by rw [eS]; exact hw.L) (by rw [eX, eY]; exact hw.C) hD
  have O := HR p0 w2 w3 hold (by rw [← e3]; exact hw.L) _ rfl
  rw [← e1, ← e2] at O
  obtain ⟨v, hv⟩ : ∃ v : MW, v = ⟨((ξ ^ 2 : ℝ) : ℂ), ((η ^ 2 : ℝ) : ℂ), w2, w3, γ1 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2 - ((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2), γ2 (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2 - 1), γ3 (1 - ((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2)⟩ := ⟨_, rfl⟩
  rw [← hv] at O
  have v1 : v.w2 = w2 := by rw [hv]
  have v2 : v.w3 = w3 := by rw [hv]
  have v3 : v.A2 = ((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2 := by rw [hv]; rfl
  have v4 : v.A3 = ((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2 := by rw [hv]; rfl
  have F' : FQ b2 b3 ξ η s v l' := by
    have := h' w2 w3 r hξ hη hW hD
    rw [← v3, ← v4, ← v1, ← v2] at this
    exact this
  have F := runC2_ok hξ hη ⟨by rw [hv], by rw [hv]⟩ (gLow_ok rfl hB) O (hnum_ok hB) l none l' (fun p hp => absurd hp (by simp)) h F'
  unfold FQ at F
  rw [v3, v4, v1, v2] at F
  exact F

/-- **the lists are closed on the box** -/
def PB (b2 b3 : Bool) (D : Dsk) (B : MBox) (l : CL) : Prop := ∀ ξ η s : ℝ, B.Mem ξ η s → FP b2 b3 D ξ η s l

/-! ## halves -/

theorem half_mem {k i : ℕ} {t : ℝ} (h : (i : ℝ) ≤ t * 2 ^ k ∧ t * 2 ^ k ≤ i + 1) :
    (((2 * i : ℕ) : ℝ) ≤ t * 2 ^ (k + 1) ∧ t * 2 ^ (k + 1) ≤ ((2 * i : ℕ) : ℝ) + 1) ∨ (((2 * i + 1 : ℕ) : ℝ) ≤ t * 2 ^ (k + 1) ∧ t * 2 ^ (k + 1) ≤ ((2 * i + 1 : ℕ) : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := h
  have e : t * 2 ^ (k + 1) = 2 * (t * 2 ^ k) := by rw [pow_succ]; ring
  rw [e]
  push_cast
  rcases le_total (2 * (t * 2 ^ k)) (2 * (i : ℝ) + 1) with c | c
  · exact Or.inl ⟨by linarith, c⟩
  · exact Or.inr ⟨c, by linarith⟩

theorem PB_h1 (b2 b3 : Bool) (D : Dsk) (k1 i1 k2 i2 k3 i3 : ℕ) (l : CL) (h0 : PB b2 b3 D ⟨k1 + 1, 2 * i1, k2, i2, k3, i3⟩ l) (h1 : PB b2 b3 D ⟨k1 + 1, 2 * i1 + 1, k2, i2, k3, i3⟩ l) : PB b2 b3 D ⟨k1, i1, k2, i2, k3, i3⟩ l :=
  fun ξ η s h => (half_mem h.1).elim (fun a => h0 ξ η s ⟨a, h.2⟩) (fun a => h1 ξ η s ⟨a, h.2⟩)
theorem PB_h2 (b2 b3 : Bool) (D : Dsk) (k1 i1 k2 i2 k3 i3 : ℕ) (l : CL) (h0 : PB b2 b3 D ⟨k1, i1, k2 + 1, 2 * i2, k3, i3⟩ l) (h1 : PB b2 b3 D ⟨k1, i1, k2 + 1, 2 * i2 + 1, k3, i3⟩ l) : PB b2 b3 D ⟨k1, i1, k2, i2, k3, i3⟩ l :=
  fun ξ η s h => (half_mem h.2.1).elim (fun a => h0 ξ η s ⟨h.1, a, h.2.2⟩) (fun a => h1 ξ η s ⟨h.1, a, h.2.2⟩)
theorem PB_h3 (b2 b3 : Bool) (D : Dsk) (k1 i1 k2 i2 k3 i3 : ℕ) (l : CL) (h0 : PB b2 b3 D ⟨k1, i1, k2, i2, k3 + 1, 2 * i3⟩ l) (h1 : PB b2 b3 D ⟨k1, i1, k2, i2, k3 + 1, 2 * i3 + 1⟩ l) : PB b2 b3 D ⟨k1, i1, k2, i2, k3, i3⟩ l :=
  fun ξ η s h => (half_mem h.2.2).elim (fun a => h0 ξ η s ⟨h.1, h.2.1, a⟩) (fun a => h1 ξ η s ⟨h.1, h.2.1, a⟩)

/-- above `sqrt 2 - 1` nothing is left to do -/
def highX (B : MBox) : Bool := highB B.k3 B.i3

theorem PB_high (b2 b3 : Bool) (D : Dsk) (B : MBox) (l : CL) (h : highX B = true) : PB b2 b3 D B l := fun ξ η s hB => by
  have h1 : 2 * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + B.i3) ^ 2 := Nat.le_of_ble_eq_true h
  have p : (0 : ℝ) < 2 ^ B.k3 := by positivity
  have h' : (2 : ℝ) * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 := by exact_mod_cast h1
  have c : (B.i3 : ℝ) ≤ s * 2 ^ B.k3 := hB.2.2.1
  have k0 : (0 : ℝ) ≤ B.i3 := Nat.cast_nonneg _
  have e : (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 ≤ ((1 + s) * 2 ^ B.k3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e2 : ((1 + s) * 2 ^ B.k3) ^ 2 = (1 + s) ^ 2 * (2 ^ B.k3) ^ 2 := by ring
  have q : (0 : ℝ) < (2 ^ B.k3) ^ 2 := by positivity
  exact FP_high (le_of_mul_le_mul_right (by linarith) q) l

/-! ## a plan of runs and halves, followed by the kernel -/

/-- a plan: `E K` = run with the stop level `K`, everything dead; `C K d a b` = run with the stop level `K`, then the two halves in the direction `d`; `J d a b` = only halve; `H` = above `sqrt 2 - 1` -/
inductive BT where
  | E (K : ℕ)
  | C (K d : ℕ) (a b : BT)
  | J (d : ℕ) (a b : BT)
  | H

/-- hand on the two halves of a box in the direction `d` (1, 2, else 3) with numbers as numerals -/
def halfX (B : MBox) (d : ℕ) (f g : MBox → Bool) : Bool :=
  bif Nat.beq d 1 then fnat (Nat.succ B.k1) fun k => fnat (Nat.mul 2 B.i1) fun i => f ⟨k, i, B.k2, B.i2, B.k3, B.i3⟩ && fnat (Nat.succ i) fun j => g ⟨k, j, B.k2, B.i2, B.k3, B.i3⟩
  else bif Nat.beq d 2 then fnat (Nat.succ B.k2) fun k => fnat (Nat.mul 2 B.i2) fun i => f ⟨B.k1, B.i1, k, i, B.k3, B.i3⟩ && fnat (Nat.succ i) fun j => g ⟨B.k1, B.i1, k, j, B.k3, B.i3⟩
  else fnat (Nat.succ B.k3) fun k => fnat (Nat.mul 2 B.i3) fun i => f ⟨B.k1, B.i1, B.k2, B.i2, k, i⟩ && fnat (Nat.succ i) fun j => g ⟨B.k1, B.i1, B.k2, B.i2, k, j⟩

theorem halfX_ok {B : MBox} {d : ℕ} {f g : MBox → Bool} (h : halfX B d f g = true) {l : CL} (hf : ∀ B', f B' = true → PB b2 b3 D B' l) (hg : ∀ B', g B' = true → PB b2 b3 D B' l) : PB b2 b3 D B l := by
  obtain ⟨k1, i1, k2, i2, k3, i3⟩ := B
  unfold halfX at h
  simp only [fnat_eq] at h
  cases h1 : Nat.beq d 1 with
  | true =>
    rw [h1, Bool.cond_true, Bool.and_eq_true] at h
    exact PB_h1 b2 b3 D _ _ _ _ _ _ l (hf _ h.1) (hg _ h.2)
  | false =>
    rw [h1, Bool.cond_false] at h
    cases h2 : Nat.beq d 2 with
    | true =>
      rw [h2, Bool.cond_true, Bool.and_eq_true] at h
      exact PB_h2 b2 b3 D _ _ _ _ _ _ l (hf _ h.1) (hg _ h.2)
    | false =>
      rw [h2, Bool.cond_false, Bool.and_eq_true] at h
      exact PB_h3 b2 b3 D _ _ _ _ _ _ l (hf _ h.1) (hg _ h.2)

/-- **follow the plan** -/
def solT (b2 b3 : Bool) (D : Dsk) : BT → MBox → CL → Bool
  | .H, B, _ => highX B
  | .E K, B, l => match runB b2 b3 D K B l with
    | none => false
    | some r => empC r
  | .J d a b, B, l => halfX B d (fun B' => solT b2 b3 D a B' l) (fun B' => solT b2 b3 D b B' l)
  | .C K d a b, B, l => match runB b2 b3 D K B l with
    | none => halfX B d (fun B' => solT b2 b3 D a B' l) (fun B' => solT b2 b3 D b B' l)
    | some r => empC r || halfX B d (fun B' => solT b2 b3 D a B' r) (fun B' => solT b2 b3 D b B' r)

theorem solT_ok (b2 b3 : Bool) (D : Dsk) : ∀ (t : BT) (B : MBox) (l : CL), solT b2 b3 D t B l = true → PB b2 b3 D B l := by
  intro t
  induction t with
  | H => intro B l h; exact PB_high b2 b3 D B l h
  | E K =>
    intro B l h
    rw [solT] at h
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i r hr
      exact fun ξ η s hB => runB_ok hr hB (FP_nil r h ξ η s)
  | J d a b ha hb =>
    intro B l h
    rw [solT] at h
    exact halfX_ok h (fun B' h' => ha B' l h') (fun B' h' => hb B' l h')
  | C K d a b ha hb =>
    intro B l h
    rw [solT] at h
    split at h
    · exact halfX_ok h (fun B' h' => ha B' l h') (fun B' h' => hb B' l h')
    · rename_i r hr
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact fun ξ η s hB => runB_ok hr hB (FP_nil r h ξ η s)
      · exact fun ξ η s hB => runB_ok hr hB (halfX_ok h (fun B' h' => ha B' r h') (fun B' h' => hb B' r h') ξ η s hB)

/-- **one run**: the output is exactly the given lists -/
def stepX (b2 b3 : Bool) (D : Dsk) (K : ℕ) (B : MBox) (l l' : CL) : Bool :=
  match runB b2 b3 D K B l with
  | none => false
  | some r => eqQ (flt r) (flt l')

theorem stepX_ok (b2 b3 : Bool) (D : Dsk) (K : ℕ) (B : MBox) (l l' : CL) (h : stepX b2 b3 D K B l l' = true) (H : PB b2 b3 D B l') : PB b2 b3 D B l := by
  unfold stepX at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i r hr
    exact fun ξ η s hB => runB_ok hr hB (FP_flt (by rw [eqQ_ok h]; exact fun _ h => h) (H ξ η s hB))

/-! ## lists -/

theorem PB_nil (b2 b3 : Bool) (D : Dsk) (B : MBox) : PB b2 b3 D B nilL := fun ξ η s _ => FP_nil [] rfl ξ η s
theorem PB_cap (b2 b3 : Bool) (D : Dsk) (B : MBox) (l1 l2 : CL) (h1 : PB b2 b3 D B l1) (h2 : PB b2 b3 D B l2) : PB b2 b3 D B (cap l1 l2) := fun ξ η s hp w2 w3 r a b c d e he =>
  (List.mem_append.mp he).elim (h1 ξ η s hp w2 w3 r a b c d e) (h2 ξ η s hp w2 w3 r a b c d e)
theorem PB_left (b2 b3 : Bool) (D : Dsk) (B : MBox) (l1 l2 : CL) (h : PB b2 b3 D B (cap l1 l2)) : PB b2 b3 D B l1 := fun ξ η s hp w2 w3 r a b c d e he => h ξ η s hp w2 w3 r a b c d e (List.mem_append_left _ he)
theorem PB_right (b2 b3 : Bool) (D : Dsk) (B : MBox) (l1 l2 : CL) (h : PB b2 b3 D B (cap l1 l2)) : PB b2 b3 D B l2 := fun ξ η s hp w2 w3 r a b c d e he => h ξ η s hp w2 w3 r a b c d e (List.mem_append_right _ he)

/-- **back to the cubes** -/
theorem PFL_of_PB (b2 b3 : Bool) (D : Dsk) (n i j k : ℕ) (l : CL) (h : PB b2 b3 D ⟨n, i, n, j, n, k⟩ l) : PFL b2 b3 D n i j k l := fun ξ η s hp => by
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  exact h ξ η s ⟨⟨(div_le_iff₀ p2).mp hp.a0, (le_div_iff₀ p2).mp hp.a1⟩, ⟨(div_le_iff₀ p2).mp hp.b0, (le_div_iff₀ p2).mp hp.b1⟩, ⟨(div_le_iff₀ p2).mp hp.c0, (le_div_iff₀ p2).mp hp.c1⟩⟩

end K40RN

#print axioms K40RN.solT_ok
#print axioms K40RN.stepX_ok
#print axioms K40RN.PFL_of_PB

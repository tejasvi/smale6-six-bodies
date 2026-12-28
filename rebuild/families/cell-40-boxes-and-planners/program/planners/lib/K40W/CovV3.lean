import K40W.PartV3

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.CovV3` (k40Leaf1, 2026-12-23): cover of the cube roots and the end theorem for ANY condition on `w2` (disc or tube), any box of masses

As `K40W.CovV2`, with a condition `P : Cnd` in place of a constant disc.
* `covD b2 b3 wf cs B`: the kernel check that the cases `cs` hold every cube root of every chart on the box `B` (or the chart is empty); **`covD_ok : CovC ..`**;
* `ClosedC`: no datum whose `w2` satisfies the condition; **`closedC_of_runs`**; **`noW_of_closedC`**;
* `PFC b2 b3 P B l`: the lists `l` are closed on the box `B` (below the diagonal): `step` (one run), `halfX`, `halfY`, `halfS`, `nil`, `app`, `left`, `right`, `high`, `diag`;
* `ClosedB`: the condition is closed on a box; `ClosedB.of`, halves; `CovB`; **`cellN_of_closedB`**: conditions that hold every solution, all closed on the box `(n, i, n, j, n, k)`: `K40J.CellN`.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt RGC.K40B.Curve

/-- **every cube root of every chart is near a case of the list, or the region is empty** -/
def CovC (b2 b3 : Bool) (P : Cnd) (ξ η s : ℝ) (cs : List Cas) : Prop :=
  ∀ w2 w3 : ℂ, 0 < ξ → 0 < η → Rows (ξ ^ 2) (η ^ 2) b2 b3 s w2 w3 → P ξ η s w2 → ∀ (c : Fin 6) (L : ℂ), L ^ 3 * wJ c w2 w3 = -wP c w2 w3 →
    (∃ a ∈ cs, a.c = c ∧ ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16) ∨ ∀ u κ r : ℂ, ¬ Reg c w2 w3 L u κ r

/-- **the check of all charts for a part of a cell** -/
def covD (b2 b3 : Bool) (wf : (FR → Option Bool) → Option Bool) (cs : List Cas) (B : MBox) : Bool :=
  match wf fun w => coF B.k3 B.i3 tF3 fun s => rowF b2 b3 s w fun w3 => chkC w w3 cs 0 (chkC w w3 cs 1 (chkC w w3 cs 2 (chkC w w3 cs 3 (chkC w w3 cs 4 (chkC w w3 cs 5 (some true)))))) with
  | none => false
  | some b => b

theorem covD_ok {b2 b3 : Bool} {P : Cnd} {B : MBox} {wf : (FR → Option Bool) → Option Bool} (hwf : RgOk b2 b3 P B wf) {cs : List Cas} (h : covD b2 b3 wf cs B = true) {ξ η s : ℝ} (hB : B.Mem ξ η s) : CovC b2 b3 P ξ η s cs := by
  intro w2 w3 hξ hη hw hD c L hL
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold covD at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i b hb
  obtain ⟨W, hb, HW⟩ := hwf _ _ hb
  obtain ⟨S, hb, HS⟩ := coF_ok hb
  obtain ⟨w3', hb, H3⟩ := rowF_ok hb
  obtain ⟨hb, C0⟩ := chkC_ok hb
  obtain ⟨hb, C1⟩ := chkC_ok hb
  obtain ⟨hb, C2⟩ := chkC_ok hb
  obtain ⟨hb, C3⟩ := chkC_ok hb
  obtain ⟨hb, C4⟩ := chkC_ok hb
  obtain ⟨-, C5⟩ := chkC_ok hb
  -- the point alone
  have eX : B.X p0 = ξ := e1.symm
  have eY : B.Y p0 = η := e2.symm
  have eS : co B.k3 B.i3 p0.t3 = s := e3.symm
  obtain ⟨π, hπ⟩ : ∃ π : Unit → Pnt, π = fun _ => p0 := ⟨_, rfl⟩
  have hμ (u : Unit) : Mo L35.y (π u).mu := (π u).mo
  have hold : HolF (fun u => (π u).mu) W (fun _ => w2) := fun u => by rw [hπ]; exact HW p0 w2 w3 (by rw [show B.S p0 = s from eS]; exact hw.L) (by rw [eX, eY]; exact hw.C) (by rw [eX, eY, show B.S p0 = s from eS]; exact hD)
  have hs := HS _ hμ (fun u => (π u).t3) (tF3_ok π)
  have h3 : HolF (fun u => (π u).mu) w3' (fun _ => w3) := H3 _ hμ (fun u => co B.k3 B.i3 (π u).t3) (fun _ => w2) (fun _ => w3) hs hold (fun u => by rw [hπ]; show RowL (kapP (co B.k3 B.i3 p0.t3) ^ 2) _ _ _ _; rw [eS]; exact hw.L)
  fin_cases c
  · exact C0 _ hμ _ _ hold h3 () L hL
  · exact C1 _ hμ _ _ hold h3 () L hL
  · exact C2 _ hμ _ _ hold h3 () L hL
  · exact C3 _ hμ _ _ hold h3 () L hL
  · exact C4 _ hμ _ _ hold h3 () L hL
  · exact C5 _ hμ _ _ hold h3 () L hL

/-- **one condition at a point of the parameters: no datum whose `w2` satisfies it** -/
def ClosedC (b2 b3 : Bool) (P : Cnd) (ξ η s : ℝ) : Prop := ∀ (w2 w3 : ℂ) (r : RedN ℂ), P ξ η s w2 → ¬ WDat (ξ ^ 2) (η ^ 2) s b2 b3 w2 w3 r

/-- **all runs of one solution closed** -/
theorem closedC_of_runs {b2 b3 : Bool} {ξ η s : ℝ} (hξ : 0 < ξ) (hη : 0 < η) {P : Cnd} {cs : List Cas} (hC : CovC b2 b3 P ξ η s cs) (hU : ∀ a ∈ cs, FPC b2 b3 P ξ η s [(a, rootL)]) : ClosedC b2 b3 P ξ η s := by
  intro w2 w3 r hj W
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
  rcases hC w2 w3 hξ hη hw hj c _ hm with ⟨a, ha, hac, hn⟩ | hno
  · subst hac
    exact noU_disc (hU a ha w2 w3 r hξ hη W hj (a, rootL) List.mem_cons_self _ hm hn)
  · exact fun u _ κ r hR _ _ _ _ _ _ => hno u κ r hR

/-- **every solution satisfies one of the conditions, every condition closed: `NoW`** -/
theorem noW_of_closedC {b2 b3 : Bool} {ξ η s : ℝ} {J : Type} (Pk : J → Cnd) (hD : ∀ w2 w3 : ℂ, Rows (ξ ^ 2) (η ^ 2) b2 b3 s w2 w3 → ∃ j, Pk j ξ η s w2) (hC : ∀ j, ClosedC b2 b3 (Pk j) ξ η s) :
    NoW b2 b3 (ξ ^ 2) (η ^ 2) s := fun w2 w3 r W => by
  obtain ⟨j, hj⟩ := hD w2 w3 W.rows
  exact hC j w2 w3 r hj W

/-! ## statements on a box -/

section Box

variable {b2 b3 : Bool} {P : Cnd} {B : MBox} {l l' l1 l2 : CL}

/-- the lists `l` are closed on the box, below the diagonal -/
def PFC (b2 b3 : Bool) (P : Cnd) (B : MBox) (l : CL) : Prop := ∀ ξ η s : ℝ, B.Mem ξ η s → η ≤ ξ → FPC b2 b3 P ξ η s l

/-- **one run** -/
theorem PFC.step {wf : (FR → Option CL) → Option CL} (hwf : RgOk b2 b3 P B wf) {km : ℕ} (h : runD b2 b3 wf km B l = some l') (h' : PFC b2 b3 P B l') : PFC b2 b3 P B l :=
  fun ξ η s hB hle => runD_ok hwf h hB (h' ξ η s hB hle)

theorem FPC_nil : ∀ (l : CL), empC l = true → ∀ ξ η s : ℝ, FPC b2 b3 P ξ η s l := by
  intro l
  induction l with
  | nil => intro _ ξ η s w2 w3 r _ _ _ _ e he; exact absurd he (by simp)
  | cons a l ih =>
    intro h ξ η s w2 w3 r h1 h2 h3 h4 e he L h5 h6
    obtain ⟨a, X⟩ := a
    cases X with
    | nil =>
      rcases List.mem_cons.mp he with rfl | he
      · exact noU_nil
      · exact ih h ξ η s w2 w3 r h1 h2 h3 h4 e he L h5 h6
    | cons n X => exact absurd h (by simp [empC])

theorem PFC.nil (h : empC l = true) : PFC b2 b3 P B l := fun ξ η s _ _ => FPC_nil l h ξ η s
theorem PFC.app (h1 : PFC b2 b3 P B l1) (h2 : PFC b2 b3 P B l2) : PFC b2 b3 P B (l1 ++ l2) := fun ξ η s hB hle w2 w3 r a b c d e he =>
  (List.mem_append.mp he).elim (h1 ξ η s hB hle w2 w3 r a b c d e) (h2 ξ η s hB hle w2 w3 r a b c d e)
theorem PFC.left (h : PFC b2 b3 P B (l1 ++ l2)) : PFC b2 b3 P B l1 := fun ξ η s hB hle w2 w3 r a b c d e he => h ξ η s hB hle w2 w3 r a b c d e (List.mem_append_left _ he)
theorem PFC.right (h : PFC b2 b3 P B (l1 ++ l2)) : PFC b2 b3 P B l2 := fun ξ η s hB hle w2 w3 r a b c d e he => h ξ η s hB hle w2 w3 r a b c d e (List.mem_append_right _ he)

def hxB (B : MBox) (a : ℕ) : MBox := ⟨B.k1 + 1, 2 * B.i1 + a, B.k2, B.i2, B.k3, B.i3⟩
def hyB (B : MBox) (a : ℕ) : MBox := ⟨B.k1, B.i1, B.k2 + 1, 2 * B.i2 + a, B.k3, B.i3⟩
def hsB (B : MBox) (a : ℕ) : MBox := ⟨B.k1, B.i1, B.k2, B.i2, B.k3 + 1, 2 * B.i3 + a⟩

theorem halfM {n i : ℕ} {t : ℝ} (h : (i : ℝ) ≤ t * 2 ^ n ∧ t * 2 ^ n ≤ i + 1) : (((2 * i + 0 : ℕ) : ℝ) ≤ t * 2 ^ (n + 1) ∧ t * 2 ^ (n + 1) ≤ ((2 * i + 0 : ℕ) : ℝ) + 1) ∨
    (((2 * i + 1 : ℕ) : ℝ) ≤ t * 2 ^ (n + 1) ∧ t * 2 ^ (n + 1) ≤ ((2 * i + 1 : ℕ) : ℝ) + 1) := by
  have e : t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) := by ring
  rw [e]
  rcases le_total (2 * (t * 2 ^ n)) (2 * i + 1) with c | c
  · left; push_cast; constructor <;> linarith [h.1, h.2]
  · right; push_cast; constructor <;> linarith [h.1, h.2]

/-- a statement about the points of a box follows from its halves in one direction -/
theorem Mem.halfX {Q : ℝ → ℝ → ℝ → Prop} (h0 : ∀ ξ η s, (hxB B 0).Mem ξ η s → Q ξ η s) (h1 : ∀ ξ η s, (hxB B 1).Mem ξ η s → Q ξ η s) : ∀ ξ η s, B.Mem ξ η s → Q ξ η s := fun ξ η s ⟨a, b, c⟩ =>
  (halfM a).elim (fun a => h0 ξ η s ⟨a, b, c⟩) fun a => h1 ξ η s ⟨a, b, c⟩
theorem Mem.halfY {Q : ℝ → ℝ → ℝ → Prop} (h0 : ∀ ξ η s, (hyB B 0).Mem ξ η s → Q ξ η s) (h1 : ∀ ξ η s, (hyB B 1).Mem ξ η s → Q ξ η s) : ∀ ξ η s, B.Mem ξ η s → Q ξ η s := fun ξ η s ⟨a, b, c⟩ =>
  (halfM b).elim (fun b => h0 ξ η s ⟨a, b, c⟩) fun b => h1 ξ η s ⟨a, b, c⟩
theorem Mem.halfS {Q : ℝ → ℝ → ℝ → Prop} (h0 : ∀ ξ η s, (hsB B 0).Mem ξ η s → Q ξ η s) (h1 : ∀ ξ η s, (hsB B 1).Mem ξ η s → Q ξ η s) : ∀ ξ η s, B.Mem ξ η s → Q ξ η s := fun ξ η s ⟨a, b, c⟩ =>
  (halfM c).elim (fun c => h0 ξ η s ⟨a, b, c⟩) fun c => h1 ξ η s ⟨a, b, c⟩

theorem PFC.halfX (h0 : PFC b2 b3 P (hxB B 0) l) (h1 : PFC b2 b3 P (hxB B 1) l) : PFC b2 b3 P B l := Mem.halfX (Q := fun ξ η s => η ≤ ξ → FPC b2 b3 P ξ η s l) h0 h1
theorem PFC.halfY (h0 : PFC b2 b3 P (hyB B 0) l) (h1 : PFC b2 b3 P (hyB B 1) l) : PFC b2 b3 P B l := Mem.halfY (Q := fun ξ η s => η ≤ ξ → FPC b2 b3 P ξ η s l) h0 h1
theorem PFC.halfS (h0 : PFC b2 b3 P (hsB B 0) l) (h1 : PFC b2 b3 P (hsB B 1) l) : PFC b2 b3 P B l := Mem.halfS (Q := fun ξ η s => η ≤ ξ → FPC b2 b3 P ξ η s l) h0 h1

/-- the box lies above `sqrt 2 - 1` -/
theorem high_s (h : K40J.highB B.k3 B.i3 = true) {ξ η s : ℝ} (hB : B.Mem ξ η s) : 2 ≤ (1 + s) ^ 2 := by
  have h1 : 2 * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + B.i3) ^ 2 := Nat.le_of_ble_eq_true h
  have p : (0 : ℝ) < 2 ^ B.k3 := by positivity
  have h2 : (2 : ℝ) * (2 ^ B.k3) ^ 2 ≤ (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 := by exact_mod_cast h1
  have c : (B.i3 : ℝ) ≤ s * 2 ^ B.k3 := hB.2.2.1
  have k0 : (0 : ℝ) ≤ B.i3 := Nat.cast_nonneg _
  have e : (2 ^ B.k3 + (B.i3 : ℝ)) ^ 2 ≤ ((1 + s) * 2 ^ B.k3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e2 : ((1 + s) * 2 ^ B.k3) ^ 2 = (1 + s) ^ 2 * (2 ^ B.k3) ^ 2 := by ring
  have q : (0 : ℝ) < (2 ^ B.k3) ^ 2 := by positivity
  exact le_of_mul_le_mul_right (by linarith) q
/-- the box lies above the diagonal -/
theorem diag_no (h : Nat.blt ((B.i1 + 1) * 2 ^ B.k2) (B.i2 * 2 ^ B.k1) = true) {ξ η s : ℝ} (hB : B.Mem ξ η s) : ¬ η ≤ ξ := fun hle => by
  have h1 : (B.i1 + 1) * 2 ^ B.k2 < B.i2 * 2 ^ B.k1 := by simpa [Nat.blt_eq] using h
  have h2 : ((B.i1 : ℝ) + 1) * 2 ^ B.k2 < (B.i2 : ℝ) * 2 ^ B.k1 := by exact_mod_cast h1
  have p1 : (0 : ℝ) < 2 ^ B.k1 := by positivity
  have p2 : (0 : ℝ) < 2 ^ B.k2 := by positivity
  have a := mul_le_mul_of_nonneg_right hB.1.2 p2.le
  have b := mul_le_mul_of_nonneg_right hB.2.1.1 p1.le
  have c : η * 2 ^ B.k2 * 2 ^ B.k1 ≤ ξ * 2 ^ B.k1 * 2 ^ B.k2 := by
    have := mul_le_mul_of_nonneg_right hle (mul_pos p1 p2).le
    linarith
  linarith

theorem PFC.high (h : K40J.highB B.k3 B.i3 = true) (l : CL) : PFC b2 b3 P B l := fun _ _ _ hB _ _ _ _ _ _ W => absurd W.low (not_lt.mpr (high_s h hB))
theorem PFC.diag (h : Nat.blt ((B.i1 + 1) * 2 ^ B.k2) (B.i2 * 2 ^ B.k1) = true) (l : CL) : PFC b2 b3 P B l := fun _ _ _ hB hle => absurd hle (diag_no h hB)

/-- **the condition is closed on the box**, below the diagonal -/
def ClosedB (b2 b3 : Bool) (P : Cnd) (B : MBox) : Prop := ∀ ξ η s : ℝ, B.Mem ξ η s → η ≤ ξ → 0 < ξ → 0 < η → ClosedC b2 b3 P ξ η s

theorem ClosedB.halfX (h0 : ClosedB b2 b3 P (hxB B 0)) (h1 : ClosedB b2 b3 P (hxB B 1)) : ClosedB b2 b3 P B := Mem.halfX (Q := fun ξ η s => η ≤ ξ → 0 < ξ → 0 < η → ClosedC b2 b3 P ξ η s) h0 h1
theorem ClosedB.halfY (h0 : ClosedB b2 b3 P (hyB B 0)) (h1 : ClosedB b2 b3 P (hyB B 1)) : ClosedB b2 b3 P B := Mem.halfY (Q := fun ξ η s => η ≤ ξ → 0 < ξ → 0 < η → ClosedC b2 b3 P ξ η s) h0 h1
theorem ClosedB.halfS (h0 : ClosedB b2 b3 P (hsB B 0)) (h1 : ClosedB b2 b3 P (hsB B 1)) : ClosedB b2 b3 P B := Mem.halfS (Q := fun ξ η s => η ≤ ξ → 0 < ξ → 0 < η → ClosedC b2 b3 P ξ η s) h0 h1
theorem ClosedB.high (h : K40J.highB B.k3 B.i3 = true) : ClosedB b2 b3 P B := fun _ _ _ hB _ _ _ _ _ _ _ W => absurd W.low (not_lt.mpr (high_s h hB))
theorem ClosedB.diag (h : Nat.blt ((B.i1 + 1) * 2 ^ B.k2) (B.i2 * 2 ^ B.k1) = true) : ClosedB b2 b3 P B := fun _ _ _ hB hle => absurd hle (diag_no h hB)

/-- the cases cover on the whole box -/
def CovB (b2 b3 : Bool) (P : Cnd) (B : MBox) (cs : List Cas) : Prop := ∀ ξ η s : ℝ, B.Mem ξ η s → CovC b2 b3 P ξ η s cs
theorem CovB.of {wf : (FR → Option Bool) → Option Bool} (hwf : RgOk b2 b3 P B wf) {cs : List Cas} (h : covD b2 b3 wf cs B = true) : CovB b2 b3 P B cs := fun _ _ _ hB => covD_ok hwf h hB
theorem CovB.halfX {cs : List Cas} (h0 : CovB b2 b3 P (hxB B 0) cs) (h1 : CovB b2 b3 P (hxB B 1) cs) : CovB b2 b3 P B cs := Mem.halfX (Q := fun ξ η s => CovC b2 b3 P ξ η s cs) h0 h1
theorem CovB.halfY {cs : List Cas} (h0 : CovB b2 b3 P (hyB B 0) cs) (h1 : CovB b2 b3 P (hyB B 1) cs) : CovB b2 b3 P B cs := Mem.halfY (Q := fun ξ η s => CovC b2 b3 P ξ η s cs) h0 h1
theorem CovB.halfS {cs : List Cas} (h0 : CovB b2 b3 P (hsB B 0) cs) (h1 : CovB b2 b3 P (hsB B 1) cs) : CovB b2 b3 P B cs := Mem.halfS (Q := fun ξ η s => CovC b2 b3 P ξ η s cs) h0 h1

/-- **one condition on a box**: the cases cover, every case closed -/
theorem ClosedB.of {cs : List Cas} (hC : CovB b2 b3 P B cs) (hU : ∀ a ∈ cs, PFC b2 b3 P B [(a, rootL)]) : ClosedB b2 b3 P B := fun ξ η s hB hle h1 h2 =>
  closedC_of_runs h1 h2 (hC ξ η s hB) fun a ha => hU a ha ξ η s hB hle

/-- **a part of a cell**: conditions that hold every solution, all of them closed -/
theorem cellN_of_closedB {n i j k : ℕ} {J : Type} (hj : 1 ≤ j) (Pk : J → Cnd)
    (hD : ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP ((⟨n, i, n, j, n, k⟩ : MBox).S p) ^ 2) (Kc b2 ((⟨n, i, n, j, n, k⟩ : MBox).S p)) (Kc b3 ((⟨n, i, n, j, n, k⟩ : MBox).S p)) w2 w3 →
      RowC (((⟨n, i, n, j, n, k⟩ : MBox).X p ^ 2 : ℝ) : ℂ) (((⟨n, i, n, j, n, k⟩ : MBox).Y p ^ 2 : ℝ) : ℂ) w2 w3 →
      ∃ q, Pk q ((⟨n, i, n, j, n, k⟩ : MBox).X p) ((⟨n, i, n, j, n, k⟩ : MBox).Y p) ((⟨n, i, n, j, n, k⟩ : MBox).S p) w2)
    (hC : ∀ q, ClosedB b2 b3 (Pk q) ⟨n, i, n, j, n, k⟩) : K40J.CellN n b2 b3 i j k := K40J.CellN.of_in fun ξ η s hp => by
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp hp.a0, (le_div_iff₀ p2).mp hp.a1⟩, ⟨(div_le_iff₀ p2).mp hp.b0, (le_div_iff₀ p2).mp hp.b1⟩, ⟨(div_le_iff₀ p2).mp hp.c0, (le_div_iff₀ p2).mp hp.c1⟩⟩
  have h2 : 0 < η := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) p2) hp.b0
  have h1 : 0 < ξ := lt_of_lt_of_le h2 hp.le
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  refine noW_of_closedC Pk (fun w2 w3 r => ?_) fun q => hC q ξ η s hB hp.le h1 h2
  have := hD p0 w2 w3 (by rw [← e3]; exact r.L) (by rw [← e1, ← e2]; exact r.C)
  rw [← e1, ← e2, ← e3] at this
  exact this

end Box

end K40W

#print axioms K40W.covD_ok
#print axioms K40W.closedC_of_runs
#print axioms K40W.PFC.step
#print axioms K40W.ClosedB.of
#print axioms K40W.cellN_of_closedB

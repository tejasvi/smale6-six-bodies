import K40W.ChainV1
import K40W.JoinWV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.PartV1` (k40Leaf1, 2026-12-23): one part of a cell, one solution, any subset of the eighteen cases

For the outer loop of hDiagLead1 (`K40J.OuterV1`: `run`, `F`, `step`, `nil`).
* `Cas`: a case = chart and rough cube root; `CL`: a list of cases with their lists of squares;
* `Dsk`: a constant disc that holds ONE solution `w2` (fixed for the whole cell, a property of the point, so nothing is handed from a box to its halves); `WfOk`: a program that makes a register of `w2` on a box
  from the disc;
* `runP`: constants once for the part, then the run of every case; a living square of the level `km` goes into the output list, all others are cut;
* `NoC2`, `smlF`, `c2T`: the switch for the curve C2 (`|A_i - A_j| <= |A_i| / 16` excluded elsewhere): with the switch on, a part on which this holds everywhere is closed before any chart is run;
* `FP`: the statement of the lists at a point, for every `WDat` whose `w2` lies in the disc; **`runP_ok`**: `FP` of the output gives `FP` of the input at every point of the part; `FP_nil`, `FP_high`, `empC`.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt RGC.K40B.Curve

/-- a case: chart and rough cube root (`lcV l1 l2`), `ys` = direction as a start value -/
structure Cas where
  c : Fin 6
  l1 : ℕ
  l2 : ℕ
  ys : ℕ

/-- cases with their lists -/
abbrev CL : Type := List (Cas × List Nk)

/-- a constant disc: centre `((a1 - a2) + (c1 - c2) i) / 2 ^ 20`, radius `r / 2 ^ 20` -/
structure Dsk where
  a1 : ℕ
  a2 : ℕ
  c1 : ℕ
  c2 : ℕ
  r : ℕ

/-- `w` lies in the disc -/
def Dsk.In (D : Dsk) (w : ℂ) : Prop := ‖w - cstV D.a1 D.a2 D.c1 D.c2 20‖ ≤ (D.r : ℝ) / 2 ^ 20

/-- **what a program for the register of `w2` has to satisfy** -/
def WfOk (b2 b3 : Bool) (D : Dsk) {A : Type} (wf : MBox → (FR → Option A) → Option A) : Prop :=
  ∀ (B : MBox) (K : FR → Option A) (r : A), wf B K = some r → ∃ W : FR, K W = some r ∧ ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
    RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 → D.In w2 → Rg L35.y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0

/-- output at the level `km` -/
def decK (km : ℕ) (n : Nk) (_ : ℕ) : Bool := Nat.ble km n.k
def stpK (km : ℕ) (n : Nk) : Bool := Nat.ble km n.k

/-- one case with the constants of one box -/
def runA (w : FR) (R : MR) (km : ℕ) (a : Cas) (X : List Nk) : Option (List Nk) :=
  cubF a.c a.l1 a.l2 a.ys w R fun M => some (strp (rundL (drK (evw M) cpW (decK km) (stpK km)) 30 (stt X)))

/-- the result of one case in front of the results of the others; an empty list is dropped -/
def putC (r : Option (List Nk)) (a : Cas) (rest : Option CL) : Option CL :=
  match r with
  | none => none
  | some X => match X with
    | [] => rest
    | n :: Y => match rest with
      | none => none
      | some l => some ((a, n :: Y) :: l)

theorem putC_ok {r : Option (List Nk)} {a : Cas} {rest : Option CL} {l' : CL} (h : putC r a rest = some l') :
    ∃ X : List Nk, r = some X ∧ ((X = [] ∧ rest = some l') ∨ ∃ l : CL, rest = some l ∧ l' = (a, X) :: l) := by
  cases r with
  | none => exact absurd h (by simp [putC])
  | some X =>
    cases X with
    | nil => exact ⟨[], rfl, Or.inl ⟨rfl, h⟩⟩
    | cons n Y =>
      cases rest with
      | none => exact absurd h (by simp [putC])
      | some l => exact ⟨n :: Y, rfl, Or.inr ⟨l, rfl, by simpa [putC] using h.symm⟩⟩

/-- all cases with the constants of one box; empty lists are dropped -/
def runCs (w : FR) (R : MR) (km : ℕ) : CL → Option CL
  | [] => some []
  | e :: l => match e.2 with
    | [] => runCs w R km l
    | n :: X => putC (runA w R km e.1 (n :: X)) e.1 (runCs w R km l)

/-- `16 |a| <= |A|` on the whole box -/
def smlF (a b : FR) : Bool :=
  Nat.ble (Nat.add (Nat.mul 16 (Nat.shiftLeft (tm a.m) b.q)) (Nat.shiftLeft (oth 80 X1 b.m) a.q)) (Nat.shiftLeft (Nat.max (adf (cz b.a) OF) (adf (cz b.b) OF)) a.q)

/-- two of the numbers `1, A2, A3` are near each other on the whole box -/
def c2T (R : MR) : Bool := smlF R.a1 R.A2 || (smlF R.a2 oneF || smlF R.a3 oneF)

/-- **one part `(n, i, j, k)`** of a cell; `sw` = switch for the curve C2 -/
def runP (b2 b3 sw : Bool) (wf : MBox → (FR → Option CL) → Option CL) (km : ℕ → ℕ) (n i j k : ℕ) (l : CL) : Option CL :=
  wf ⟨n, i, n, j, n, k⟩ fun w => massF ⟨n, i, n, j, n, k⟩ b2 b3 w fun R => bsel (sw && c2T R) (some []) (runCs w R (km n) l)

/-- **no datum near the curve C2** (a hypothesis, proved elsewhere) -/
def NoC2 (b2 b3 : Bool) : Prop := ∀ (x y s : ℝ) (w2 w3 : ℂ) (r : RedN ℂ), 0 < x → 0 < y → WDat x y s b2 b3 w2 w3 r →
  ¬ ‖(x : ℂ) ^ 2 / w2 ^ 2 - (y : ℂ) ^ 2 / w3 ^ 2‖ ≤ ‖(x : ℂ) ^ 2 / w2 ^ 2‖ / 16 ∧ ¬ ‖(y : ℂ) ^ 2 / w3 ^ 2 - 1‖ ≤ 1 / 16 ∧ ¬ ‖1 - (x : ℂ) ^ 2 / w2 ^ 2‖ ≤ 1 / 16

/-- all lists are empty -/
def empC : CL → Bool
  | [] => true
  | (_, []) :: l => empC l
  | (_, _ :: _) :: _ => false

/-- **the statement of the lists at a point of the parameters**: for a `WDat` with the solution in the disc `D` and every cube root near the rough value of the case: no unknown in the list -/
def FP (b2 b3 : Bool) (D : Dsk) (ξ η s : ℝ) (l : CL) : Prop :=
  ∀ (w2 w3 : ℂ) (r : RedN ℂ), 0 < ξ → 0 < η → WDat (ξ ^ 2) (η ^ 2) s b2 b3 w2 w3 r → D.In w2 → ∀ e ∈ l, ∀ L : ℂ, L ^ 3 * wJ e.1.c w2 w3 = -wP e.1.c w2 w3 → ‖L - lcV e.1.l1 e.1.l2‖ ≤ ‖L‖ / 16 →
    NoUQ e.1.c (ξ ^ 2) (η ^ 2) s b2 b3 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2) w2 w3 L (fun _ _ => True) {u | InL e.2 u}

theorem FP_nil {b2 b3 : Bool} {D : Dsk} : ∀ (l : CL), empC l = true → ∀ ξ η s : ℝ, FP b2 b3 D ξ η s l := by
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

/-- above `sqrt 2 - 1` nothing is left to do -/
theorem FP_high {b2 b3 : Bool} {D : Dsk} {ξ η s : ℝ} (h : 2 ≤ (1 + s) ^ 2) (l : CL) : FP b2 b3 D ξ η s l := fun _ _ _ _ _ W => absurd W.low (not_lt.mpr h)

/-! ## soundness -/

section Snd

variable {B : MBox} {b2 b3 : Bool} {w : FR} {R : MR} {ξ η s : ℝ} {w2 w3 : ℂ}

/-- one case with given constants -/
theorem run1_ok {a : Cas} {km : ℕ} {X X' : List Nk} (h : runA w R km a X = some X')
    {p0 : Pnt} (hξ : 0 < ξ) (hη : 0 < η) {π : {z : ℂ // ‖z‖ ≤ 1} → Pnt} (hπ : π = fun z => ⟨p0.t1, p0.t2, p0.t3, z.1, p0.h1, p0.h2, p0.h3, z.2⟩) {r1 r2 r3 : ℂ}
    (hold : HolF (fun z => (π z).mu) w (fun _ => w2)) (O : R.Ok (fun z => (π z).mu) (fun _ => ξ) (fun _ => η) (fun _ => w2) (fun _ => w3) (fun _ => r1) (fun _ => r2) (fun _ => r3))
    {L : ℂ} (hL : L ^ 3 * wJ a.c w2 w3 = -wP a.c w2 w3) (hLc : ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16)
    (h' : NoUQ a.c (ξ ^ 2) (η ^ 2) s b2 b3 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2) w2 w3 L (fun _ _ => True) {u | InL X' u}) :
    NoUQ a.c (ξ ^ 2) (η ^ 2) s b2 b3 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2) w2 w3 L (fun _ _ => True) {u | InL X u} := by
  unfold runA at h
  obtain ⟨M, q, h, l1, l2, hq, HM⟩ := cubF_ok h
  rw [Option.some.injEq] at h
  subst h
  have C := HM π _ _ _ _ _ _ _ hold O
  have z0 : {z : ℂ // ‖z‖ ≤ 1} := ⟨0, by simp⟩
  have k1 := O.he1 z0; have k2 := O.he2 z0; have k3 := O.he3 z0
  have cube {r a : ℂ} (h : r ^ 2 * a = 1) : (r ^ 3) ^ 2 * a ^ 3 = 1 := by
    calc (r ^ 3) ^ 2 * a ^ 3 = (r ^ 2 * a) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  refine noUQ_run (by positivity) (by positivity) (cube k1) (cube k2) (cube k3) (evC_ev1 (M := M) hq p0.h1 p0.h2 p0.h3 (fun ζ hζ => ?_) hL (by rw [l1, l2]; exact hLc)) h'
  have C1 := C ⟨ζ, hζ⟩
  rw [hπ] at C1
  exact C1

/-- **all cases with the constants of one box** -/
theorem runCs_ok {km : ℕ} {p0 : Pnt} (hξ : 0 < ξ) (hη : 0 < η) {π : {z : ℂ // ‖z‖ ≤ 1} → Pnt} (hπ : π = fun z => ⟨p0.t1, p0.t2, p0.t3, z.1, p0.h1, p0.h2, p0.h3, z.2⟩) {r1 r2 r3 : ℂ}
    (hold : HolF (fun z => (π z).mu) w (fun _ => w2)) (O : R.Ok (fun z => (π z).mu) (fun _ => ξ) (fun _ => η) (fun _ => w2) (fun _ => w3) (fun _ => r1) (fun _ => r2) (fun _ => r3)) :
    ∀ (l l' : CL), runCs w R km l = some l' →
      (∀ e ∈ l', ∀ L : ℂ, L ^ 3 * wJ e.1.c w2 w3 = -wP e.1.c w2 w3 → ‖L - lcV e.1.l1 e.1.l2‖ ≤ ‖L‖ / 16 →
        NoUQ e.1.c (ξ ^ 2) (η ^ 2) s b2 b3 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2) w2 w3 L (fun _ _ => True) {u | InL e.2 u}) →
      ∀ e ∈ l, ∀ L : ℂ, L ^ 3 * wJ e.1.c w2 w3 = -wP e.1.c w2 w3 → ‖L - lcV e.1.l1 e.1.l2‖ ≤ ‖L‖ / 16 →
        NoUQ e.1.c (ξ ^ 2) (η ^ 2) s b2 b3 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2) w2 w3 L (fun _ _ => True) {u | InL e.2 u} := by
  intro l
  induction l with
  | nil => intro l' _ _ e he; exact absurd he (by simp)
  | cons a l ih =>
    intro l' h H e he L h5 h6
    obtain ⟨a, X⟩ := a
    cases X with
    | nil =>
      have h0 : runCs w R km l = some l' := h
      rcases List.mem_cons.mp he with he | he
      · rw [he]; exact noU_nil
      · exact ih l' h0 H e he L h5 h6
    | cons n X =>
      have h0 : putC (runA w R km a (n :: X)) a (runCs w R km l) = some l' := h
      obtain ⟨X', hc, h1⟩ := putC_ok h0
      rcases h1 with ⟨e1, hl⟩ | ⟨l1, hl, e1⟩
      · rcases List.mem_cons.mp he with he | he
        · rw [he] at h5 h6 ⊢
          exact run1_ok hc hξ hη hπ hold O h5 h6 (by rw [e1]; exact noU_nil)
        · exact ih l' hl H e he L h5 h6
      · rcases List.mem_cons.mp he with he | he
        · rw [he] at h5 h6 ⊢
          exact run1_ok hc hξ hη hπ hold O h5 h6 (H (a, X') (by rw [e1]; exact List.mem_cons_self) L h5 h6)
        · exact ih l1 hl (fun e he => H e (by rw [e1]; exact List.mem_cons_of_mem _ he)) e he L h5 h6

end Snd

theorem smlF_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo L35.y (μ p)) {a b : FR} {f g : P → ℂ} (ha : HolF μ a f) (hb : HolF μ b g) (h : smlF a b = true) : ∀ p, ‖f p‖ ≤ ‖g p‖ / 16 := by
  intro p
  obtain ⟨X, Y, e1, e2, e3⟩ := Rg.con0 (hμ p) lc.hWM lc.hk (by decide) (by decide) (hb p).1 (juW (by norm_num)) (hb p).2 (by decide +kernel) hz0 rfl
  have t := tot (hμ p) (ha p).1 (by norm_num)
  have h1 : 16 * (tm a.m * 2 ^ b.q) + oth 80 X1 b.m * 2 ^ a.q ≤ max (adf (cz b.a) OF) (adf (cz b.b) OF) * 2 ^ a.q := by
    have := Nat.le_of_ble_eq_true h
    simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this
    exact this
  obtain ⟨T, hT⟩ : ∃ T, T = tm a.m := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = oth 80 X1 b.m := ⟨_, rfl⟩
  have eo : oth L35.y.W X1 b.m = o := by rw [ho]; rfl
  have eX1 : 2 ^ L35.y.W - 1 = X1 := by decide +kernel
  rw [eX1, eo] at e3
  rw [← hT] at t h1
  rw [← ho] at h1
  have aX : adf (cz b.a) OF = X.natAbs := adf_eq (by rw [e1]; rfl)
  have aY : adf (cz b.b) OF = Y.natAbs := adf_eq (by rw [e2]; rfl)
  rw [aX, aY] at h1
  have qa : (0 : ℝ) < 2 ^ a.q := by positivity
  have qb : (0 : ℝ) < 2 ^ b.q := by positivity
  -- the constant digit is a lower bound
  have m1 : ((max X.natAbs Y.natAbs : ℕ) : ℝ) ≤ ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ := by
    rcases le_total X.natAbs Y.natAbs with c | c
    · rw [max_eq_right c]
      have := Complex.abs_im_le_norm ((X : ℂ) + (Y : ℂ) * Complex.I)
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im] at this
      rw [Nat.cast_natAbs, Int.cast_abs]; simpa using this
    · rw [max_eq_left c]
      have := Complex.abs_re_le_norm ((X : ℂ) + (Y : ℂ) * Complex.I)
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im] at this
      rw [Nat.cast_natAbs, Int.cast_abs]; simpa using this
  have m2 : ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ ≤ ‖g p‖ * 2 ^ b.q + o := by
    have : ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ ≤ ‖g p * 2 ^ b.q‖ + ‖g p * 2 ^ b.q - ((X : ℂ) + (Y : ℂ) * Complex.I)‖ := by
      calc ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ = ‖g p * 2 ^ b.q - (g p * 2 ^ b.q - ((X : ℂ) + (Y : ℂ) * Complex.I))‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_mul, norm_pow, Complex.norm_ofNat] at this
    linarith
  have h2 : (16 : ℝ) * (T * 2 ^ b.q) + o * 2 ^ a.q ≤ ((max X.natAbs Y.natAbs : ℕ) : ℝ) * 2 ^ a.q := by exact_mod_cast h1
  have h3 : (16 : ℝ) * (T * 2 ^ b.q) ≤ ‖g p‖ * 2 ^ b.q * 2 ^ a.q := by
    have := mul_le_mul_of_nonneg_right (m1.trans m2) qa.le
    nlinarith
  have h4 : 16 * (‖f p‖ * 2 ^ a.q * 2 ^ b.q) ≤ ‖g p‖ * 2 ^ b.q * 2 ^ a.q := le_trans (by gcongr) (by linarith : (16 : ℝ) * (T * 2 ^ b.q) ≤ _)
  have h5 : 16 * ‖f p‖ * (2 ^ a.q * 2 ^ b.q) ≤ ‖g p‖ * (2 ^ a.q * 2 ^ b.q) := by linarith
  have := le_of_mul_le_mul_right h5 (by positivity)
  linarith

/-- **one part of a cell**: the statement of the output lists gives the statement of the input lists, at every point of the part -/
theorem runP_ok {b2 b3 sw : Bool} (hsw : sw = true → NoC2 b2 b3) {D : Dsk} {wf : MBox → (FR → Option CL) → Option CL} (hwf : WfOk b2 b3 D wf) {km : ℕ → ℕ} {n i j k : ℕ} {l l' : CL} (h : runP b2 b3 sw wf km n i j k l = some l')
    {ξ η s : ℝ} (a0 : (i : ℝ) / 2 ^ n ≤ ξ) (a1 : ξ ≤ (i + 1 : ℝ) / 2 ^ n) (b0 : (j : ℝ) / 2 ^ n ≤ η) (b1 : η ≤ (j + 1 : ℝ) / 2 ^ n) (c0 : (k : ℝ) / 2 ^ n ≤ s) (c1 : s ≤ (k + 1 : ℝ) / 2 ^ n)
    (h' : FP b2 b3 D ξ η s l') : FP b2 b3 D ξ η s l := by
  intro w2 w3 r hξ hη hW hD
  have hw := hW.rows
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp a0, (le_div_iff₀ p2).mp a1⟩, ⟨(div_le_iff₀ p2).mp b0, (le_div_iff₀ p2).mp b1⟩, ⟨(div_le_iff₀ p2).mp c0, (le_div_iff₀ p2).mp c1⟩⟩
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold runP at h
  obtain ⟨W, h, HW⟩ := hwf _ _ _ h
  obtain ⟨R, γ1, γ2, γ3, h, HR⟩ := massF_ok h
  obtain ⟨π, hπ⟩ : ∃ π : {z : ℂ // ‖z‖ ≤ 1} → Pnt, π = fun z => ⟨p0.t1, p0.t2, p0.t3, z.1, p0.h1, p0.h2, p0.h3, z.2⟩ := ⟨_, rfl⟩
  have eX (z) : (⟨n, i, n, j, n, k⟩ : MBox).X (π z) = ξ := by rw [hπ, e1]; rfl
  have eY (z) : (⟨n, i, n, j, n, k⟩ : MBox).Y (π z) = η := by rw [hπ, e2]; rfl
  have eS (z) : (⟨n, i, n, j, n, k⟩ : MBox).S (π z) = s := by rw [hπ, e3]; rfl
  have hold : HolF (fun z => (π z).mu) W (fun _ => w2) := fun z => HW (π z) w2 w3 (by rw [eS]; exact hw.L) (by rw [eX, eY]; exact hw.C) hD
  have O := HR π (fun _ => w2) (fun _ => w3) hold (fun z => by rw [eS]; exact hw.L)
  simp only [eX, eY] at O
  cases hc : (sw && c2T R) with
  | false => rw [hc, bsel_f] at h; exact runCs_ok hξ hη hπ hold O l l' h (h' w2 w3 r hξ hη hW hD)
  | true =>
    exfalso
    rw [Bool.and_eq_true] at hc
    obtain ⟨k1, k2, k3⟩ := hsw hc.1 _ _ _ w2 w3 r (by positivity) (by positivity) hW
    have hμ (z) : Mo L35.y (π z).mu := (π z).mo
    have z0 : {z : ℂ // ‖z‖ ≤ 1} := ⟨0, by simp⟩
    have ht := hc.2
    simp only [c2T, Bool.or_eq_true] at ht
    rcases ht with ht | ht | ht
    · exact k1 (smlF_ok hμ O.ha1 O.hA2 ht z0)
    · exact k2 (by have := smlF_ok hμ O.ha2 (oneF_ok hμ) ht z0; rwa [norm_one] at this)
    · exact k3 (by have := smlF_ok hμ O.ha3 (oneF_ok hμ) ht z0; rwa [norm_one] at this)

end K40W

import K40W.PartV2
import K40W.GlueV3
import K40J.OuterV1
import SCLeaf1.K40Q.SharpV3
import K40W.CovV2

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.PartV3` (k40Leaf1, 2026-12-23): one part of a cell with the size test (`K40W.Miss.ev3`), on any box of masses, for any condition on `w2`

* `runA3`, `runC3`, `runP3`: as `runA2`, `runC2`, `runP2` of `K40W.PartV2` with `evw3`; **`runC3_ok`**, **`runP3_ok`**: the same statements `FQ`, `FP`;
* `Cnd`: a condition on `w2` at a point of the parameters (constant disc, tube round a polynomial ...); `RgOk`: a program for the register of `w2` on ONE box is right under the condition;
* `runD`: one run on any box `B : MBox` with any such program; `FPC`: the statement of the lists; **`runD_ok`**; `PFC`: the statement on a box, `PFC.step`, halves in one direction, `nil`, `app`, `high`, `diag`;
* `CovC`, `ClosedC`: every cube root is near a case; no datum under the condition; **`closedC_of_runs`**, **`noW_of_closedC`** (conditions that hold every solution, all closed: `NoW`).
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt RGC.K40B.Curve

/-- one case with the records of its chart -/
def runA3 (Q : Rec) (km : ℕ) (a : Cas) (X : List Nk) : List Nk :=
  strp (rundL (drK (evw3 (withL Q.M1 a.l1 a.l2 a.ys) Q.M2) cpW (decK km) (stpK km)) 30 (stt X))

/-- all cases with the constants of one box; empty lists are dropped -/
def runC3 (H : HNum) (R : MR2) (km : ℕ) : CL → Option (Fin 6 × Rec) → Option CL
  | [], _ => some []
  | e :: l, ch => match e.2 with
    | [] => runC3 H R km l ch
    | n :: X => getRec H R ch e.1.c fun Q => putC (some (runA3 Q km e.1 (n :: X))) e.1 (runC3 H R km l (some (e.1.c, Q)))

/-- **one part `(n, i, j, k)`** of a cell, tests T1 and T2; `sw` = switch for the curve C2 -/
def runP3 (b2 b3 sw : Bool) (wf : MBox → (FR → Option CL) → Option CL) (km : ℕ → ℕ) (n i j k : ℕ) (l : CL) : Option CL :=
  wf ⟨n, i, n, j, n, k⟩ fun w => massG ⟨n, i, n, j, n, k⟩ b2 b3 w fun R => bsel (sw && c2T2 R) (some []) (runC3 (hnum ⟨n, i, n, j, n, k⟩ (gLow ⟨n, i, n, j, n, k⟩ (!b2 && !b3))) R (km n) l none)

/-! ## soundness -/

section Snd

variable {b2 b3 : Bool} {R : MR2} {ξ η s g : ℝ} {w2 w3 : ℂ} {p0 : Pnt} {v : MW} {H : HNum}

/-- one case -/
theorem runA3_ok {a : Cas} {Q : Rec} {km : ℕ} {X : List Nk} (hξ : 0 < ξ) (hη : 0 < η) (hv : v.x = ((ξ ^ 2 : ℝ) : ℂ) ∧ v.y = ((η ^ 2 : ℝ) : ℂ)) (G : v.Good) (hg : GLow b2 b3 s g)
    (hQ : RecAt p0 v (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g a.c Q) {L : ℂ} (hL : L ^ 3 * wJ a.c v.w2 v.w3 = -wP a.c v.w2 v.w3) (hLc : ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16)
    (h' : NoUQ a.c (ξ ^ 2) (η ^ 2) s b2 b3 v.A2 v.A3 v.w2 v.w3 L (fun _ _ => True) {u | InL (runA3 Q km a X) u}) : NoUQ a.c (ξ ^ 2) (η ^ 2) s b2 b3 v.A2 v.A3 v.w2 v.w3 L (fun _ _ => True) {u | InL X u} := by
  obtain ⟨q, κ', hR⟩ := hQ
  have cube {r a : ℂ} (h : r ^ 2 * a = 1) : (r ^ 3) ^ 2 * a ^ 3 = 1 := by
    calc (r ^ 3) ^ 2 * a ^ 3 = (r ^ 2 * a) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  have ez2 : ((ξ ^ 2 : ℝ) : ℂ) * v.z2 = v.w2 := by rw [← hv.1]; unfold MW.z2; have := G.nx; field_simp
  have ez3 : ((η ^ 2 : ℝ) : ℂ) * v.z3 = v.w3 := by rw [← hv.2]; unfold MW.z3; have := G.ny; field_simp
  refine noUQ_run (by positivity) (by positivity) (cube G.h1) (cube G.h2) (cube G.h3) (evC_ev3 (M := withL Q.M1 a.l1 a.l2 a.ys) (N := Q.M2) (q := q) (κ' := κ') (g := g) (z2 := v.z2) (z3 := v.z3) (by positivity) (by positivity) ez2 ez3 hg
    p0.h1 p0.h2 p0.h3 (fun ζ hζ => withL_ok (hR ⟨ζ, hζ⟩).1 _ _ _) (fun ζ hζ => ?_) hL hLc) h'
  have h2 := (hR ⟨ζ, hζ⟩).2
  rw [hv.1, hv.2] at h2
  exact h2

/-- **all cases with the constants of one box** -/
theorem runC3_ok {km : ℕ} (hξ : 0 < ξ) (hη : 0 < η) (hv : v.x = ((ξ ^ 2 : ℝ) : ℂ) ∧ v.y = ((η ^ 2 : ℝ) : ℂ)) (hg : GLow b2 b3 s g) (O : R.Ok (fun z => (fre p0 z).mu) v)
    (HH : H.Ok (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g) : ∀ (l : CL) (ch : Option (Fin 6 × Rec)) (l' : CL),
      (∀ p, ch = some p → RecAt p0 v (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g p.1 p.2) → runC3 H R km l ch = some l' → FQ b2 b3 ξ η s v l' → FQ b2 b3 ξ η s v l := by
  intro l
  induction l with
  | nil => intro ch l' _ _ _ e he; exact absurd he (by simp)
  | cons a l ih =>
    intro ch l' hch h F e he L h5 h6
    obtain ⟨a, X⟩ := a
    cases X with
    | nil =>
      have h0 : runC3 H R km l ch = some l' := h
      rcases List.mem_cons.mp he with he | he
      · rw [he]; exact noU_nil
      · exact ih ch l' hch h0 F e he L h5 h6
    | cons n X =>
      have h0 : (getRec H R ch a.c fun Q => putC (some (runA3 Q km a (n :: X))) a (runC3 H R km l (some (a.c, Q)))) = some l' := h
      obtain ⟨Q, h1, hQ⟩ := getRec_ok hch h0 O HH
      obtain ⟨X', hc, h2⟩ := putC_ok h1
      rw [Option.some.injEq] at hc
      have hch' : ∀ p, some (a.c, Q) = some p → RecAt p0 v (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g p.1 p.2 := fun p hp => by
        rw [Option.some.injEq] at hp; rw [← hp]; exact hQ
      rcases h2 with ⟨e1, hl⟩ | ⟨l1, hl, e1⟩
      · rcases List.mem_cons.mp he with he | he
        · rw [he] at h5 h6 ⊢
          exact runA3_ok (km := km) hξ hη hv O.good hg hQ h5 h6 (by rw [hc, e1]; exact noU_nil)
        · exact ih _ l' hch' hl F e he L h5 h6
      · rcases List.mem_cons.mp he with he | he
        · rw [he] at h5 h6 ⊢
          exact runA3_ok (km := km) hξ hη hv O.good hg hQ h5 h6 (by rw [hc]; exact F (a, X') (by rw [e1]; exact List.mem_cons_self) L h5 h6)
        · exact ih _ l1 hch' hl (fun e he => F e (by rw [e1]; exact List.mem_cons_of_mem _ he)) e he L h5 h6

end Snd

/-- **one part of a cell, tests T1 and T2**: the statement of the output lists gives the statement of the input lists, at every point of the part -/
theorem runP3_ok {b2 b3 sw : Bool} (hsw : sw = true → NoC2 b2 b3) {D : Dsk} {wf : MBox → (FR → Option CL) → Option CL} (hwf : WfOk b2 b3 D wf) {km : ℕ → ℕ} {n i j k : ℕ} {l l' : CL} (h : runP3 b2 b3 sw wf km n i j k l = some l')
    {ξ η s : ℝ} (a0 : (i : ℝ) / 2 ^ n ≤ ξ) (a1 : ξ ≤ (i + 1 : ℝ) / 2 ^ n) (b0 : (j : ℝ) / 2 ^ n ≤ η) (b1 : η ≤ (j + 1 : ℝ) / 2 ^ n) (c0 : (k : ℝ) / 2 ^ n ≤ s) (c1 : s ≤ (k + 1 : ℝ) / 2 ^ n)
    (h' : FP b2 b3 D ξ η s l') : FP b2 b3 D ξ η s l := by
  intro w2 w3 r hξ hη hW hD
  have hw := hW.rows
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp a0, (le_div_iff₀ p2).mp a1⟩, ⟨(div_le_iff₀ p2).mp b0, (le_div_iff₀ p2).mp b1⟩, ⟨(div_le_iff₀ p2).mp c0, (le_div_iff₀ p2).mp c1⟩⟩
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold runP3 at h
  obtain ⟨W, h, HW⟩ := hwf _ _ _ h
  obtain ⟨R, γ1, γ2, γ3, h, HR⟩ := massG_ok h
  have eX (z) : (⟨n, i, n, j, n, k⟩ : MBox).X (fre p0 z) = ξ := by rw [e1]; rfl
  have eY (z) : (⟨n, i, n, j, n, k⟩ : MBox).Y (fre p0 z) = η := by rw [e2]; rfl
  have eS (z) : (⟨n, i, n, j, n, k⟩ : MBox).S (fre p0 z) = s := by rw [e3]; rfl
  have hold : HolF (fun z => (fre p0 z).mu) W (fun _ => w2) := fun z => HW (fre p0 z) w2 w3 (by rw [eS]; exact hw.L) (by rw [eX, eY]; exact hw.C) hD
  have O := HR p0 w2 w3 hold (by rw [← e3]; exact hw.L) _ rfl
  rw [← e1, ← e2] at O
  obtain ⟨v, hv⟩ : ∃ v : MW, v = ⟨((ξ ^ 2 : ℝ) : ℂ), ((η ^ 2 : ℝ) : ℂ), w2, w3, γ1 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2 - ((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2), γ2 (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2 - 1), γ3 (1 - ((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2)⟩ := ⟨_, rfl⟩
  rw [← hv] at O
  have v1 : v.w2 = w2 := by rw [hv]
  have v2 : v.w3 = w3 := by rw [hv]
  have v3 : v.A2 = ((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2 := by rw [hv]; rfl
  have v4 : v.A3 = ((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2 := by rw [hv]; rfl
  cases hc : (sw && c2T2 R) with
  | false =>
    rw [hc, bsel_f] at h
    have F' : FQ b2 b3 ξ η s v l' := by
      have := h' w2 w3 r hξ hη hW hD
      rw [← v3, ← v4, ← v1, ← v2] at this
      exact this
    have F := runC3_ok hξ hη ⟨by rw [hv], by rw [hv]⟩ (gLow_ok rfl hB) O (hnum_ok hB) l none l' (fun p hp => absurd hp (by simp)) h F'
    unfold FQ at F
    rw [v3, v4, v1, v2] at F
    exact F
  | true =>
    exfalso
    rw [Bool.and_eq_true] at hc
    obtain ⟨k1, k2, k3⟩ := hsw hc.1 _ _ _ w2 w3 r (by positivity) (by positivity) hW
    have hμ (z) : Mo L35.y (fre p0 z).mu := (fre p0 z).mo
    have z0 : {z : ℂ // ‖z‖ ≤ 1} := ⟨0, by simp⟩
    have ht := hc.2
    simp only [c2T2, Bool.or_eq_true] at ht
    rcases ht with ht | ht | ht
    · refine k1 ?_
      have := smlF_ok hμ O.ha1 O.hA2 ht z0
      rw [v3, v4] at this; exact this
    · refine k2 ?_
      have := smlF_ok hμ O.ha2 (oneF_ok hμ) ht z0
      rw [v4, norm_one] at this; exact this
    · refine k3 ?_
      have := smlF_ok hμ O.ha3 (oneF_ok hμ) ht z0
      rw [v3, norm_one] at this; exact this

/-! ## any condition on `w2`, any box -/

/-- a condition on `w2` at a point `ξ, η, s` of the parameters -/
abbrev Cnd : Type := ℝ → ℝ → ℝ → ℂ → Prop
/-- the constant disc -/
def Dsk.cnd (D : Dsk) : Cnd := fun _ _ _ w => D.In w

/-- **what a program for the register of `w2` on the box `B` has to satisfy** -/
def RgOk (b2 b3 : Bool) (P : Cnd) (B : MBox) {A : Type} (wf : (FR → Option A) → Option A) : Prop :=
  ∀ (K : FR → Option A) (r : A), wf K = some r → ∃ W : FR, K W = some r ∧ ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
    RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 → P (B.X p) (B.Y p) (B.S p) w2 → Rg L35.y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0

theorem WfOk.rg {b2 b3 : Bool} {D : Dsk} {A : Type} {wf : MBox → (FR → Option A) → Option A} (h : WfOk b2 b3 D wf) (B : MBox) : RgOk b2 b3 D.cnd B (wf B) := h B

/-- one run on any box with a program `wf` for the register of `w2` on this box -/
def runD (b2 b3 : Bool) (wf : (FR → Option CL) → Option CL) (km : ℕ) (B : MBox) (l : CL) : Option CL :=
  wf fun w => massG B b2 b3 w fun R => runC3 (hnum B (gLow B (!b2 && !b3))) R km l none

/-- the statement of the lists at a point under a condition on `w2` -/
def FPC (b2 b3 : Bool) (P : Cnd) (ξ η s : ℝ) (l : CL) : Prop :=
  ∀ (w2 w3 : ℂ) (r : RedN ℂ), 0 < ξ → 0 < η → WDat (ξ ^ 2) (η ^ 2) s b2 b3 w2 w3 r → P ξ η s w2 → ∀ e ∈ l, ∀ L : ℂ, L ^ 3 * wJ e.1.c w2 w3 = -wP e.1.c w2 w3 → ‖L - lcV e.1.l1 e.1.l2‖ ≤ ‖L‖ / 16 →
    NoUQ e.1.c (ξ ^ 2) (η ^ 2) s b2 b3 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2) w2 w3 L (fun _ _ => True) {u | InL e.2 u}

theorem FPC_disc {b2 b3 : Bool} {D : Dsk} {ξ η s : ℝ} {l : CL} : FPC b2 b3 D.cnd ξ η s l ↔ FP b2 b3 D ξ η s l := Iff.rfl

/-- **one run on a box, any condition** -/
theorem runD_ok {b2 b3 : Bool} {P : Cnd} {B : MBox} {wf : (FR → Option CL) → Option CL} (hwf : RgOk b2 b3 P B wf) {km : ℕ} {l l' : CL} (h : runD b2 b3 wf km B l = some l') {ξ η s : ℝ} (hB : B.Mem ξ η s) (h' : FPC b2 b3 P ξ η s l') :
    FPC b2 b3 P ξ η s l := by
  intro w2 w3 r hξ hη hW hD
  have hw := hW.rows
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold runD at h
  obtain ⟨W, h, HW⟩ := hwf _ _ h
  obtain ⟨R, γ1, γ2, γ3, h, HR⟩ := massG_ok h
  have eX (z) : B.X (fre p0 z) = ξ := by rw [e1]; rfl
  have eY (z) : B.Y (fre p0 z) = η := by rw [e2]; rfl
  have eS (z) : B.S (fre p0 z) = s := by rw [e3]; rfl
  have hold : HolF (fun z => (fre p0 z).mu) W (fun _ => w2) := fun z => HW (fre p0 z) w2 w3 (by rw [eS]; exact hw.L) (by rw [eX, eY]; exact hw.C) (by rw [eX, eY, eS]; exact hD)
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
  have F := runC3_ok hξ hη ⟨by rw [hv], by rw [hv]⟩ (gLow_ok rfl hB) O (hnum_ok hB) l none l' (fun p hp => absurd hp (by simp)) h F'
  unfold FQ at F
  rw [v3, v4, v1, v2] at F
  exact F

end K40W

#print axioms K40W.runC3_ok
#print axioms K40W.runP3_ok
#print axioms K40W.runD_ok

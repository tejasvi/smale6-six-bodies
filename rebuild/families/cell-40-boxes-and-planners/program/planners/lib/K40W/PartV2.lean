import K40W.PartV1
import K40W.CubCstV6
import K40W.GlueV2

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.PartV2` (k40Leaf1, 2026-12-23): one part of a cell with tests T1 AND T2 (cubic chart)

As `K40W.PartV1` (same lists `CL`, same statement `FP`, same theorem), with the constants `massG` (all charts at once) and the evaluation `ev2` of k40Tm4.
* `Rec`: both records of a chart; `mkRec`; `getRec`: the records of the chart before are used again if the chart is the same (so sort the cases by charts);
* `runA2`: the run of one case; `runC2`: all cases; `runP2`: one part `(n, i, j, k)`;
* **`runP2_ok`**: `FP` of the output gives `FP` of the input at every point of the part (the step of the outer loop).
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt RGC.K40B.Curve

/-- both records of a chart -/
structure Rec where
  M1 : T1b.MB1
  M2 : T2c.MB2

/-- the records of a chart from the constants of a box -/
def mkRec {A : Type} (c : Fin 6) (H : HNum) (R : MR2) (K : Rec → Option A) : Option A := cub1 c 0 0 0 R fun M1 => cub2 c H R fun M2 => K ⟨M1, M2⟩

/-- the rough cube root put into the record -/
def withL (M : T1b.MB1) (l1 l2 ys : ℕ) : T1b.MB1 := { M with lc1 := l1, lc2 := l2, ys := ys }

/-- one case with the records of its chart -/
def runA2 (Q : Rec) (km : ℕ) (a : Cas) (X : List Nk) : List Nk :=
  strp (rundL (drK (evw2 (withL Q.M1 a.l1 a.l2 a.ys) Q.M2) cpW (decK km) (stpK km)) 30 (stt X))

/-- the records of the chart `c`: those of the case before, if the chart is the same -/
def getRec {A : Type} (H : HNum) (R : MR2) (ch : Option (Fin 6 × Rec)) (c : Fin 6) (K : Rec → Option A) : Option A :=
  match ch with
  | none => mkRec c H R K
  | some p => bif Nat.beq p.1.val c.val then K p.2 else mkRec c H R K

/-- all cases with the constants of one box; empty lists are dropped -/
def runC2 (H : HNum) (R : MR2) (km : ℕ) : CL → Option (Fin 6 × Rec) → Option CL
  | [], _ => some []
  | e :: l, ch => match e.2 with
    | [] => runC2 H R km l ch
    | n :: X => getRec H R ch e.1.c fun Q => putC (some (runA2 Q km e.1 (n :: X))) e.1 (runC2 H R km l (some (e.1.c, Q)))

/-- two of the numbers `1, A2, A3` are near each other on the whole box -/
def c2T2 (R : MR2) : Bool := smlF R.a1 R.A2 || (smlF R.a2 oneF || smlF R.a3 oneF)

/-- **one part `(n, i, j, k)`** of a cell, tests T1 and T2; `sw` = switch for the curve C2 -/
def runP2 (b2 b3 sw : Bool) (wf : MBox → (FR → Option CL) → Option CL) (km : ℕ → ℕ) (n i j k : ℕ) (l : CL) : Option CL :=
  wf ⟨n, i, n, j, n, k⟩ fun w => massG ⟨n, i, n, j, n, k⟩ b2 b3 w fun R => bsel (sw && c2T2 R) (some []) (runC2 (hnum ⟨n, i, n, j, n, k⟩ (gLow ⟨n, i, n, j, n, k⟩ (!b2 && !b3))) R (km n) l none)

/-! ## soundness -/

section Snd

variable {b2 b3 : Bool} {R : MR2} {ξ η s g : ℝ} {w2 w3 : ℂ} {p0 : Pnt} {v : MW} {H : HNum}

/-- **the records are right at the point `p0`, for every `ζ`** -/
def RecAt (p0 : Pnt) (v : MW) (S N g : ℝ) (c : Fin 6) (Q : Rec) : Prop :=
  ∃ (q : ℂ) (κ' : T2c.Scl), ∀ z : {z : ℂ // ‖z‖ ≤ 1}, CubOk c Q.M1 q (fre p0 z).mu v.A2 v.A3 v.w2 v.w3 (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3) ∧
    T2c.InB2 Q.M2 (fre p0 z).mu (ccOf c v.x v.y v.w2 v.w3 v.z2 v.z3 v.A2 v.A3) (oI c * oP c (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3)) (oI c * oQ c (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3)) (oI c * oJ c (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3)) κ' S N g

theorem mkRec_ok {A : Type} {c : Fin 6} {S N : ℝ} {K : Rec → Option A} {r : A} (h : mkRec c H R K = some r) (O : R.Ok (fun z => (fre p0 z).mu) v) (HH : H.Ok S N g) : ∃ Q : Rec, K Q = some r ∧ RecAt p0 v S N g c Q := by
  unfold mkRec at h
  obtain ⟨M1, q, h, -, -, -, H1⟩ := cub1_ok h
  obtain ⟨M2, κ', h, H2⟩ := cub2_ok h
  have hμ (z) : Mo L35.y (fre p0 z).mu := (fre p0 z).mo
  exact ⟨⟨M1, M2⟩, h, q, κ', fun z => ⟨H1 _ hμ v O z, H2 _ hμ v S N g O HH z⟩⟩

theorem getRec_ok {A : Type} {c : Fin 6} {S N : ℝ} {ch : Option (Fin 6 × Rec)} (hch : ∀ p, ch = some p → RecAt p0 v S N g p.1 p.2) {K : Rec → Option A} {r : A} (h : getRec H R ch c K = some r)
    (O : R.Ok (fun z => (fre p0 z).mu) v) (HH : H.Ok S N g) : ∃ Q : Rec, K Q = some r ∧ RecAt p0 v S N g c Q := by
  unfold getRec at h
  cases ch with
  | none => exact mkRec_ok h O HH
  | some p =>
    have h' : (bif Nat.beq p.1.val c.val then K p.2 else mkRec c H R K) = some r := h
    cases hb : Nat.beq p.1.val c.val with
    | true =>
      rw [hb, Bool.cond_true] at h'
      have e : p.1 = c := Fin.ext (Nat.eq_of_beq_eq_true hb)
      exact ⟨p.2, h', by rw [← e]; exact hch p rfl⟩
    | false => rw [hb, Bool.cond_false] at h'; exact mkRec_ok h' O HH

/-- the rough cube root in the record changes nothing else -/
theorem withL_ok {c : Fin 6} {M : T1b.MB1} {q : ℂ} {μ : ℕ → ℂ} {A2 A3 α1 α2 α3 : ℂ} (h : CubOk c M q μ A2 A3 w2 w3 α1 α2 α3) (l1 l2 ys : ℕ) : CubOk c (withL M l1 l2 ys) q μ A2 A3 w2 w3 α1 α2 α3 := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, b1, b2, b3⟩ := h
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, b1, b2, b3⟩

/-- one case -/
theorem runA2_ok {a : Cas} {Q : Rec} {km : ℕ} {X : List Nk} (hξ : 0 < ξ) (hη : 0 < η) (hv : v.x = ((ξ ^ 2 : ℝ) : ℂ) ∧ v.y = ((η ^ 2 : ℝ) : ℂ)) (G : v.Good) (hg : GLow b2 b3 s g)
    (hQ : RecAt p0 v (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g a.c Q) {L : ℂ} (hL : L ^ 3 * wJ a.c v.w2 v.w3 = -wP a.c v.w2 v.w3) (hLc : ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16)
    (h' : NoUQ a.c (ξ ^ 2) (η ^ 2) s b2 b3 v.A2 v.A3 v.w2 v.w3 L (fun _ _ => True) {u | InL (runA2 Q km a X) u}) : NoUQ a.c (ξ ^ 2) (η ^ 2) s b2 b3 v.A2 v.A3 v.w2 v.w3 L (fun _ _ => True) {u | InL X u} := by
  obtain ⟨q, κ', hR⟩ := hQ
  have cube {r a : ℂ} (h : r ^ 2 * a = 1) : (r ^ 3) ^ 2 * a ^ 3 = 1 := by
    calc (r ^ 3) ^ 2 * a ^ 3 = (r ^ 2 * a) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  have ez2 : ((ξ ^ 2 : ℝ) : ℂ) * v.z2 = v.w2 := by rw [← hv.1]; unfold MW.z2; have := G.nx; field_simp
  have ez3 : ((η ^ 2 : ℝ) : ℂ) * v.z3 = v.w3 := by rw [← hv.2]; unfold MW.z3; have := G.ny; field_simp
  refine noUQ_run (by positivity) (by positivity) (cube G.h1) (cube G.h2) (cube G.h3) (evC_ev2 (M := withL Q.M1 a.l1 a.l2 a.ys) (N := Q.M2) (q := q) (κ' := κ') (g := g) (z2 := v.z2) (z3 := v.z3) (by positivity) (by positivity) ez2 ez3 hg
    p0.h1 p0.h2 p0.h3 (fun ζ hζ => withL_ok (hR ⟨ζ, hζ⟩).1 _ _ _) (fun ζ hζ => ?_) hL hLc) h'
  have h2 := (hR ⟨ζ, hζ⟩).2
  rw [hv.1, hv.2] at h2
  exact h2

/-- the statement for a list of cases at one solution -/
def FQ (b2 b3 : Bool) (ξ η s : ℝ) (v : MW) (l : CL) : Prop := ∀ e ∈ l, ∀ L : ℂ, L ^ 3 * wJ e.1.c v.w2 v.w3 = -wP e.1.c v.w2 v.w3 → ‖L - lcV e.1.l1 e.1.l2‖ ≤ ‖L‖ / 16 →
  NoUQ e.1.c (ξ ^ 2) (η ^ 2) s b2 b3 v.A2 v.A3 v.w2 v.w3 L (fun _ _ => True) {u | InL e.2 u}

/-- **all cases with the constants of one box** -/
theorem runC2_ok {km : ℕ} (hξ : 0 < ξ) (hη : 0 < η) (hv : v.x = ((ξ ^ 2 : ℝ) : ℂ) ∧ v.y = ((η ^ 2 : ℝ) : ℂ)) (hg : GLow b2 b3 s g) (O : R.Ok (fun z => (fre p0 z).mu) v)
    (HH : H.Ok (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g) : ∀ (l : CL) (ch : Option (Fin 6 × Rec)) (l' : CL),
      (∀ p, ch = some p → RecAt p0 v (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g p.1 p.2) → runC2 H R km l ch = some l' → FQ b2 b3 ξ η s v l' → FQ b2 b3 ξ η s v l := by
  intro l
  induction l with
  | nil => intro ch l' _ _ _ e he; exact absurd he (by simp)
  | cons a l ih =>
    intro ch l' hch h F e he L h5 h6
    obtain ⟨a, X⟩ := a
    cases X with
    | nil =>
      have h0 : runC2 H R km l ch = some l' := h
      rcases List.mem_cons.mp he with he | he
      · rw [he]; exact noU_nil
      · exact ih ch l' hch h0 F e he L h5 h6
    | cons n X =>
      have h0 : (getRec H R ch a.c fun Q => putC (some (runA2 Q km a (n :: X))) a (runC2 H R km l (some (a.c, Q)))) = some l' := h
      obtain ⟨Q, h1, hQ⟩ := getRec_ok hch h0 O HH
      obtain ⟨X', hc, h2⟩ := putC_ok h1
      rw [Option.some.injEq] at hc
      have hch' : ∀ p, some (a.c, Q) = some p → RecAt p0 v (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g p.1 p.2 := fun p hp => by
        rw [Option.some.injEq] at hp; rw [← hp]; exact hQ
      rcases h2 with ⟨e1, hl⟩ | ⟨l1, hl, e1⟩
      · rcases List.mem_cons.mp he with he | he
        · rw [he] at h5 h6 ⊢
          exact runA2_ok (km := km) hξ hη hv O.good hg hQ h5 h6 (by rw [hc, e1]; exact noU_nil)
        · exact ih _ l' hch' hl F e he L h5 h6
      · rcases List.mem_cons.mp he with he | he
        · rw [he] at h5 h6 ⊢
          exact runA2_ok (km := km) hξ hη hv O.good hg hQ h5 h6 (by rw [hc]; exact F (a, X') (by rw [e1]; exact List.mem_cons_self) L h5 h6)
        · exact ih _ l1 hch' hl (fun e he => F e (by rw [e1]; exact List.mem_cons_of_mem _ he)) e he L h5 h6

end Snd

/-- **one part of a cell, tests T1 and T2**: the statement of the output lists gives the statement of the input lists, at every point of the part -/
theorem runP2_ok {b2 b3 sw : Bool} (hsw : sw = true → NoC2 b2 b3) {D : Dsk} {wf : MBox → (FR → Option CL) → Option CL} (hwf : WfOk b2 b3 D wf) {km : ℕ → ℕ} {n i j k : ℕ} {l l' : CL} (h : runP2 b2 b3 sw wf km n i j k l = some l')
    {ξ η s : ℝ} (a0 : (i : ℝ) / 2 ^ n ≤ ξ) (a1 : ξ ≤ (i + 1 : ℝ) / 2 ^ n) (b0 : (j : ℝ) / 2 ^ n ≤ η) (b1 : η ≤ (j + 1 : ℝ) / 2 ^ n) (c0 : (k : ℝ) / 2 ^ n ≤ s) (c1 : s ≤ (k + 1 : ℝ) / 2 ^ n)
    (h' : FP b2 b3 D ξ η s l') : FP b2 b3 D ξ η s l := by
  intro w2 w3 r hξ hη hW hD
  have hw := hW.rows
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp a0, (le_div_iff₀ p2).mp a1⟩, ⟨(div_le_iff₀ p2).mp b0, (le_div_iff₀ p2).mp b1⟩, ⟨(div_le_iff₀ p2).mp c0, (le_div_iff₀ p2).mp c1⟩⟩
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold runP2 at h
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
    have F := runC2_ok hξ hη ⟨by rw [hv], by rw [hv]⟩ (gLow_ok rfl hB) O (hnum_ok hB) l none l' (fun p hp => absurd hp (by simp)) h F'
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

end K40W

import K40RN.GenV2
import K40W.PartV4
import K40W.RootV2

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40RN.GenV4` (p1hr1c357, 2026-12-23): the runs of a cell with the filter at the stop level (`K40W.evw4`), a stop level for every list, and a third kind of solution without any data of the cell

As `K40RN.GenV2` and `K40RN.GenV3`, on `K40W.PartV4`, `K40W.WsV1`, `K40W.RootV1`, `K40W.RootV2` (k40Leaf1).
* `S8`: a solution as data for the program of the register of `w2`: constant disc, tube of a checked cell (scLeaf1), or one of the four conditions `K40W.rtP`, or `K40W.rtQ`, that hold every solution without a check; `n` steps of sharpening;
* `S8.cnd`, `w8`, `w8_ok`; `PC S B l`: the lists `l` are closed on the box `B` for `η <= ξ`; halves, diagonal, above `sqrt 2 - 1`, joined lists;
* `EvS evw`: what the driver needs of an evaluation with a stop level; `evS4 : EvS K40W.evw4`; `runE`, `runE_ok`; `BE`, `solE`, `solE_ok`; `stepE`, `stepE_ok`;
* `AllPC L`: the leaves a plan leaves open (for the fold); `given_ok`;
* `covG`, `ClosedG`, `closedG_of`; **`cellG`** (four solutions that hold every `w2`), **`cellT`** (tubes and the box check of scLeaf1), **`cellR`**, **`cellR2`** (the four conditions `rtP`, `rtQ`, no data).
-/

namespace K40RN.G8

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J RGC.K40B.Curve SCLeaf1.K40Q

/-- a solution of the quartic as data -/
inductive S8 where
  | disc (D : Dsk) (n : ℕ)
  | tube (T : BoxD) (j : Fin 4) (m n : ℕ)
  | root (q : Fin 4) (n : ℕ)
  | root2 (q : Fin 4) (n : ℕ)

/-- the condition on `w2` -/
def S8.cnd (b2 b3 : Bool) : S8 → Cnd
  | .disc D _ => D.cnd
  | .tube T j _ _ => T.tube j
  | .root q _ => rtP b2 b3 q
  | .root2 q _ => rtQ b2 b3 q

/-- the register of `w2` on a box -/
def w8 (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match S with
  | .disc D n => K40W.wfS b2 b3 n B (fun K => K40W.wD D K) K
  | .tube T j m n => K40W.wfS b2 b3 n B (fun K => G2.wfS b2 b3 (.tube T j m) B K) K
  | .root q n => rtF b2 b3 q n B K
  | .root2 q n => rtF2 b2 b3 q n B K

theorem w8_ok (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => w8 b2 b3 S B K) := by
  cases S with
  | disc D n => exact fun K r h => wS_rg (P := D.cnd) (wf := fun K => K40W.wD D K) (fun K r h => wD_rg K r h) n K r h
  | tube T j m n => exact fun K r h => wS_rg (P := T.tube j) (wf := fun K => G2.wfS b2 b3 (.tube T j m) B K) (G2.wfS_ok b2 b3 (.tube T j m) B) n K r h
  | root q n => exact fun K r h => rtF_rg K r h
  | root2 q n => exact fun K r h => rtF2_rg K r h

/-- **the lists are closed on the box** (for `η <= ξ`) -/
def PC (b2 b3 : Bool) (S : S8) (B : MBox) (l : CL) : Prop := ∀ ξ η s : ℝ, B.Mem ξ η s → η ≤ ξ → FPC b2 b3 (S.cnd b2 b3) ξ η s l

variable {b2 b3 : Bool} {S : S8} {ξ η s : ℝ}

theorem FPC_nil : ∀ (l : CL), empC l = true → FPC b2 b3 (S.cnd b2 b3) ξ η s l := by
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

theorem FPC_flt {l l' : CL} (h : ∀ q ∈ flt l, q ∈ flt l') (H : FPC b2 b3 (S.cnd b2 b3) ξ η s l') : FPC b2 b3 (S.cnd b2 b3) ξ η s l := by
  intro w2 w3 r h1 h2 h3 h4 e he L h5 h6 u hu
  obtain ⟨n, hn, hr⟩ := hu
  obtain ⟨e', he', h1', hn'⟩ := mem_flt.mp (h (e.1, n) (mem_flt.mpr ⟨e, he, rfl, hn⟩))
  have h1'' : e'.1 = e.1 := h1'
  have := H w2 w3 r h1 h2 h3 h4 e' he' L (by rw [h1'']; exact h5) (by rw [h1'']; exact h6) u ⟨n, hn', hr⟩
  rw [h1''] at this
  exact this

/-! ## halves, borders, lists -/

theorem PC_h1 (b2 b3 : Bool) (S : S8) (k1 i1 k2 i2 k3 i3 : ℕ) (l : CL) (h0 : PC b2 b3 S ⟨k1 + 1, 2 * i1, k2, i2, k3, i3⟩ l) (h1 : PC b2 b3 S ⟨k1 + 1, 2 * i1 + 1, k2, i2, k3, i3⟩ l) : PC b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ l :=
  fun ξ η s h => (half_mem h.1).elim (fun a => h0 ξ η s ⟨a, h.2⟩) (fun a => h1 ξ η s ⟨a, h.2⟩)
theorem PC_h2 (b2 b3 : Bool) (S : S8) (k1 i1 k2 i2 k3 i3 : ℕ) (l : CL) (h0 : PC b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2, k3, i3⟩ l) (h1 : PC b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2 + 1, k3, i3⟩ l) : PC b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ l :=
  fun ξ η s h => (half_mem h.2.1).elim (fun a => h0 ξ η s ⟨h.1, a, h.2.2⟩) (fun a => h1 ξ η s ⟨h.1, a, h.2.2⟩)
theorem PC_h3 (b2 b3 : Bool) (S : S8) (k1 i1 k2 i2 k3 i3 : ℕ) (l : CL) (h0 : PC b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3⟩ l) (h1 : PC b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3 + 1⟩ l) : PC b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ l :=
  fun ξ η s h => (half_mem h.2.2).elim (fun a => h0 ξ η s ⟨h.1, h.2.1, a⟩) (fun a => h1 ξ η s ⟨h.1, h.2.1, a⟩)

theorem PC_off (b2 b3 : Bool) (S : S8) (B : MBox) (l : CL) (h : G2.offX B = true) : PC b2 b3 S B l := fun ξ η s hB hle => by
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

theorem PC_nil (b2 b3 : Bool) (S : S8) (B : MBox) : PC b2 b3 S B nilL := fun _ _ _ _ _ => FPC_nil [] rfl
theorem PC_cap (b2 b3 : Bool) (S : S8) (B : MBox) (l1 l2 : CL) (h1 : PC b2 b3 S B l1) (h2 : PC b2 b3 S B l2) : PC b2 b3 S B (cap l1 l2) := fun ξ η s hp hl w2 w3 r a b c d e he =>
  (List.mem_append.mp he).elim (h1 ξ η s hp hl w2 w3 r a b c d e) (h2 ξ η s hp hl w2 w3 r a b c d e)
theorem PC_left (b2 b3 : Bool) (S : S8) (B : MBox) (l1 l2 : CL) (h : PC b2 b3 S B (cap l1 l2)) : PC b2 b3 S B l1 := fun ξ η s hp hl w2 w3 r a b c d e he => h ξ η s hp hl w2 w3 r a b c d e (List.mem_append_left _ he)
theorem PC_right (b2 b3 : Bool) (S : S8) (B : MBox) (l1 l2 : CL) (h : PC b2 b3 S B (cap l1 l2)) : PC b2 b3 S B l2 := fun ξ η s hp hl w2 w3 r a b c d e he => h ξ η s hp hl w2 w3 r a b c d e (List.mem_append_right _ he)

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

/-! ## the evaluation -/

/-- an evaluation of the cubic chart on dyadic squares; the first argument is the level from which on it may do more -/
abbrev Evw : Type := ℕ → Fin 6 → MR2 → HNum → T1b.MB1 → T2c.MB2 → Nk → Option ℕ → Option (ℕ × ℕ)

/-- **what the driver needs of an evaluation** (the statement of `K40W.evC_ev4`) -/
def EvS (evw : Evw) : Prop := ∀ {Lf : ℕ} {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 : ℂ} {R : MR2} {H : HNum} {M : T1b.MB1} {N : T2c.MB2} {q : ℂ} {κ' : T2c.Scl} {g : ℝ}, 0 < x → 0 < y →
  (x : ℂ) * z2 = w2 → (y : ℂ) * z3 = w3 → GLow b2 b3 s g → ∀ {t1 t2 t3 : ℝ}, |t1| ≤ 1 → |t2| ≤ 1 → |t3| ≤ 1 → (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOk c M q (L35.mu t1 t2 t3 ζ) A2 A3 w2 w3 α1 α2 α3) →
  (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → T2c.InB2 N (L35.mu t1 t2 t3 ζ) (ccOf c x y w2 w3 z2 z3 A2 A3) (oI c * oP c α1 α2 α3) (oI c * oQ c α1 α2 α3) (oI c * oJ c α1 α2 α3) κ' (x + y + x * y) (1 + x + y) g) →
  (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu t1 t2 t3 ζ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3) → H.Ok (x + y + x * y) (1 + x + y) g →
  L ^ 3 * wJ c w2 w3 = -wP c w2 w3 → ‖L - ((((M.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((M.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10‖ ≤ ‖L‖ / 16 →
  EvC (evw Lf c R H M N) cpW c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 lamW

theorem evS4 : EvS evw4 := by
  intro Lf c x y s b2 b3 A2 A3 w2 w3 z2 z3 L α1 α2 α3 R H M N q κ' g hx hy hz2 hz3 hg t1 t2 t3 h1 h2 h3 hM hN hR hH hL hLc
  exact evC_ev4 hx hy hz2 hz3 hg h1 h2 h3 hM hN hR hH hL hLc

/-! ## one run -/

/-- one case with the records of its chart -/
def runA (evw : Evw) (R : MR2) (H : HNum) (Q : Rec) (km : ℕ) (a : Cas) (X : List Nk) : List Nk :=
  strp (rundL (drK (evw km a.c R H (withL Q.M1 a.l1 a.l2 a.ys) Q.M2) cpW (decK km) (stpK km)) 30 (stt X))

def hdN : List ℕ → ℕ
  | [] => 0
  | k :: _ => k
def tlN : List ℕ → List ℕ
  | [] => []
  | _ :: l => l

/-- all cases with the constants of one box, each with its own stop level; empty lists are dropped -/
def runC (evw : Evw) (H : HNum) (R : MR2) : CL → List ℕ → Option (Fin 6 × Rec) → Option CL
  | [], _, _ => some []
  | e :: l, ks, ch => match e.2 with
    | [] => runC evw H R l (tlN ks) ch
    | n :: X => getRec H R ch e.1.c fun Q => putC (some (runA evw R H Q (hdN ks) e.1 (n :: X))) e.1 (runC evw H R l (tlN ks) (some (e.1.c, Q)))

/-- **one run on a box** -/
def runE (evw : Evw) (b2 b3 : Bool) (S : S8) (ks : List ℕ) (B : MBox) (l : CL) : Option CL :=
  w8 b2 b3 S B fun w => massG B b2 b3 w fun R => runC evw (hnum B (gLow B (!b2 && !b3))) R l ks none

section Snd

variable {evw : Evw} {b2 b3 : Bool} {R : MR2} {ξ η s g : ℝ} {w2 w3 : ℂ} {p0 : Pnt} {v : MW} {H : HNum}

/-- one case (the proof of `K40W.runA4_ok`, k40Leaf1) -/
theorem runA_ok (hev : EvS evw) {a : Cas} {Q : Rec} {km : ℕ} {X : List Nk} (hξ : 0 < ξ) (hη : 0 < η) (hv : v.x = ((ξ ^ 2 : ℝ) : ℂ) ∧ v.y = ((η ^ 2 : ℝ) : ℂ)) (G : v.Good) (hg : GLow b2 b3 s g)
    (hQ : RecAt p0 v (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g a.c Q) (O : R.Ok (fun z => (fre p0 z).mu) v) (HH : H.Ok (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g) {L : ℂ} (hL : L ^ 3 * wJ a.c v.w2 v.w3 = -wP a.c v.w2 v.w3) (hLc : ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16)
    (h' : NoUQ a.c (ξ ^ 2) (η ^ 2) s b2 b3 v.A2 v.A3 v.w2 v.w3 L (fun _ _ => True) {u | InL (runA evw R H Q km a X) u}) : NoUQ a.c (ξ ^ 2) (η ^ 2) s b2 b3 v.A2 v.A3 v.w2 v.w3 L (fun _ _ => True) {u | InL X u} := by
  obtain ⟨q, κ', hR⟩ := hQ
  have cube {r a : ℂ} (h : r ^ 2 * a = 1) : (r ^ 3) ^ 2 * a ^ 3 = 1 := by
    calc (r ^ 3) ^ 2 * a ^ 3 = (r ^ 2 * a) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  have ez2 : ((ξ ^ 2 : ℝ) : ℂ) * v.z2 = v.w2 := by rw [← hv.1]; unfold MW.z2; have := G.nx; field_simp
  have ez3 : ((η ^ 2 : ℝ) : ℂ) * v.z3 = v.w3 := by rw [← hv.2]; unfold MW.z3; have := G.ny; field_simp
  refine noUQ_run (by positivity) (by positivity) (cube G.h1) (cube G.h2) (cube G.h3) (hev (Lf := km) (R := R) (H := H) (M := withL Q.M1 a.l1 a.l2 a.ys) (N := Q.M2) (q := q) (κ' := κ') (g := g) (z2 := v.z2) (z3 := v.z3) (by positivity) (by positivity) ez2 ez3 hg
    p0.h1 p0.h2 p0.h3 (fun ζ hζ => withL_ok (hR ⟨ζ, hζ⟩).1 _ _ _) (fun ζ hζ => ?_) (fun ζ hζ => ?_) HH hL hLc) h'
  · have h2 := (hR ⟨ζ, hζ⟩).2
    rw [hv.1, hv.2] at h2
    exact h2
  · have h2 := (O.vl).at ⟨ζ, hζ⟩
    rw [hv.1, hv.2] at h2
    exact h2

/-- all cases (the proof of `K40W.runC4_ok`, k40Leaf1) -/
theorem runC_ok (hev : EvS evw) (hξ : 0 < ξ) (hη : 0 < η) (hv : v.x = ((ξ ^ 2 : ℝ) : ℂ) ∧ v.y = ((η ^ 2 : ℝ) : ℂ)) (hg : GLow b2 b3 s g) (O : R.Ok (fun z => (fre p0 z).mu) v)
    (HH : H.Ok (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g) : ∀ (l : CL) (ks : List ℕ) (ch : Option (Fin 6 × Rec)) (l' : CL),
      (∀ p, ch = some p → RecAt p0 v (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g p.1 p.2) → runC evw H R l ks ch = some l' → FQ b2 b3 ξ η s v l' → FQ b2 b3 ξ η s v l := by
  intro l
  induction l with
  | nil => intro ks ch l' _ _ _ e he; exact absurd he (by simp)
  | cons a l ih =>
    intro ks ch l' hch h F e he L h5 h6
    obtain ⟨a, X⟩ := a
    cases X with
    | nil =>
      have h0 : runC evw H R l (tlN ks) ch = some l' := h
      rcases List.mem_cons.mp he with he | he
      · rw [he]; exact noU_nil
      · exact ih _ ch l' hch h0 F e he L h5 h6
    | cons n X =>
      have h0 : (getRec H R ch a.c fun Q => putC (some (runA evw R H Q (hdN ks) a (n :: X))) a (runC evw H R l (tlN ks) (some (a.c, Q)))) = some l' := h
      obtain ⟨Q, h1, hQ⟩ := getRec_ok hch h0 O HH
      obtain ⟨X', hc, h2⟩ := putC_ok h1
      rw [Option.some.injEq] at hc
      have hch' : ∀ p, some (a.c, Q) = some p → RecAt p0 v (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) g p.1 p.2 := fun p hp => by
        rw [Option.some.injEq] at hp; rw [← hp]; exact hQ
      rcases h2 with ⟨e1, hl⟩ | ⟨l1, hl, e1⟩
      · rcases List.mem_cons.mp he with he | he
        · rw [he] at h5 h6 ⊢
          exact runA_ok hev (km := hdN ks) hξ hη hv O.good hg hQ O HH h5 h6 (by rw [hc, e1]; exact noU_nil)
        · exact ih _ _ l' hch' hl F e he L h5 h6
      · rcases List.mem_cons.mp he with he | he
        · rw [he] at h5 h6 ⊢
          exact runA_ok hev (km := hdN ks) hξ hη hv O.good hg hQ O HH h5 h6 (by rw [hc]; exact F (a, X') (by rw [e1]; exact List.mem_cons_self) L h5 h6)
        · exact ih _ _ l1 hch' hl (fun e he => F e (by rw [e1]; exact List.mem_cons_of_mem _ he)) e he L h5 h6

end Snd

variable {evw : Evw}

/-- **soundness of one run on a box** (the proof of `K40W.runD_ok`, k40Leaf1) -/
theorem runE_ok (hev : EvS evw) {ks : List ℕ} {B : MBox} {l l' : CL} (h : runE evw b2 b3 S ks B l = some l') (hB : B.Mem ξ η s) (h' : FPC b2 b3 (S.cnd b2 b3) ξ η s l') : FPC b2 b3 (S.cnd b2 b3) ξ η s l := by
  intro w2 w3 r hξ hη hW hD
  have hw := hW.rows
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold runE at h
  obtain ⟨W, h, HW⟩ := w8_ok b2 b3 S B _ _ h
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
  have F := runC_ok hev hξ hη ⟨by rw [hv], by rw [hv]⟩ (gLow_ok rfl hB) O (hnum_ok hB) l ks none l' (fun p hp => absurd hp (by simp)) h F'
  unfold FQ at F
  rw [v3, v4, v1, v2] at F
  exact F

/-! ## the kernel follows a plan -/

/-- a plan: `E ks` = run, everything dead; `C ks d a b` = run, then the two halves in the direction `d`; `J d a b` = only halve; `H` = nothing to do on the box -/
inductive BE where
  | E (ks : List ℕ)
  | C (ks : List ℕ) (d : ℕ) (a b : BE)
  | J (d : ℕ) (a b : BE)
  | H

/-- **follow the plan** -/
def solE (evw : Evw) (b2 b3 : Bool) (S : S8) : BE → MBox → CL → Bool
  | .H, B, _ => G2.offX B
  | .E ks, B, l => match runE evw b2 b3 S ks B l with
    | none => false
    | some r => empC r
  | .J d a b, B, l => halfX B d (fun B' => solE evw b2 b3 S a B' l) (fun B' => solE evw b2 b3 S b B' l)
  | .C ks d a b, B, l => match runE evw b2 b3 S ks B l with
    | none => halfX B d (fun B' => solE evw b2 b3 S a B' l) (fun B' => solE evw b2 b3 S b B' l)
    | some r => empC r || halfX B d (fun B' => solE evw b2 b3 S a B' r) (fun B' => solE evw b2 b3 S b B' r)

theorem solE_ok (evw : Evw) (hev : EvS evw) (b2 b3 : Bool) (S : S8) : ∀ (t : BE) (B : MBox) (l : CL), solE evw b2 b3 S t B l = true → PC b2 b3 S B l := by
  intro t
  induction t with
  | H => intro B l h; exact PC_off b2 b3 S B l h
  | E ks =>
    intro B l h
    rw [solE] at h
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i r hr
      exact fun ξ η s hB _ => runE_ok hev hr hB (FPC_nil r h)
  | J d a b ha hb =>
    intro B l h
    rw [solE] at h
    exact halfG_ok h (fun B' h' => ha B' l h') (fun B' h' => hb B' l h')
  | C ks d a b ha hb =>
    intro B l h
    rw [solE] at h
    split at h
    · exact halfG_ok h (fun B' h' => ha B' l h') (fun B' h' => hb B' l h')
    · rename_i r hr
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact fun ξ η s hB _ => runE_ok hev hr hB (FPC_nil r h)
      · exact fun ξ η s hB hl => runE_ok hev hr hB (halfG_ok h (fun B' h' => ha B' r h') (fun B' h' => hb B' r h') ξ η s hB hl)

/-- **one run**: the output is exactly the given lists -/
def stepE (evw : Evw) (b2 b3 : Bool) (S : S8) (ks : List ℕ) (B : MBox) (l l' : CL) : Bool :=
  match runE evw b2 b3 S ks B l with
  | none => false
  | some r => eqQ (flt r) (flt l')

theorem stepE_ok (evw : Evw) (hev : EvS evw) (b2 b3 : Bool) (S : S8) (ks : List ℕ) (B : MBox) (l l' : CL) (h : stepE evw b2 b3 S ks B l l' = true) (H : PC b2 b3 S B l') : PC b2 b3 S B l := by
  unfold stepE at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i r hr
    exact fun ξ η s hB hl => runE_ok hev hr hB (FPC_flt (by rw [eqQ_ok h]; exact fun _ h => h) (H ξ η s hB hl))

/-! ## given leaves -/

/-- **all lists of `L` are closed on their boxes**: what a plan leaves open -/
def AllPC (b2 b3 : Bool) (S : S8) (L : List (MBox × CL)) : Prop := ∀ e ∈ L, PC b2 b3 S e.1 e.2

theorem given_ok (b2 b3 : Bool) (S : S8) (L : List (MBox × CL)) (h : AllPC b2 b3 S L) (q : ℕ) (B : MBox) (l : CL) (hq : L[q]? = some (B, l)) : PC b2 b3 S B l := h _ (List.mem_of_getElem? hq)

theorem AllPC_nil (b2 b3 : Bool) (S : S8) : AllPC b2 b3 S [] := fun _ h => absurd h (by simp)
theorem AllPC_cons (b2 b3 : Bool) (S : S8) (B : MBox) (l : CL) (L : List (MBox × CL)) (h : PC b2 b3 S B l) (h' : AllPC b2 b3 S L) : AllPC b2 b3 S ((B, l) :: L) := fun e he =>
  (List.mem_cons.mp he).elim (fun h0 => by rw [h0]; exact h) (h' e)
/-! ## cube roots, closed solutions, cells -/

/-- the cases cover the cube roots of all charts on the box (as `K40W.covP`) -/
def covG (b2 b3 : Bool) (S : S8) (cs : List Cas) (B : MBox) : Bool :=
  match w8 b2 b3 S B fun w => coF B.k3 B.i3 tF3 fun s => rowF b2 b3 s w fun w3 => chkC w w3 cs 0 (chkC w w3 cs 1 (chkC w w3 cs 2 (chkC w w3 cs 3 (chkC w w3 cs 4 (chkC w w3 cs 5 (some true)))))) with
  | none => false
  | some b => b

/-- every cube root of every chart is near a case, or the region is empty -/
def CovG (b2 b3 : Bool) (P : Cnd) (ξ η s : ℝ) (cs : List Cas) : Prop :=
  ∀ w2 w3 : ℂ, 0 < ξ → 0 < η → Rows (ξ ^ 2) (η ^ 2) b2 b3 s w2 w3 → P ξ η s w2 → ∀ (c : Fin 6) (L : ℂ), L ^ 3 * wJ c w2 w3 = -wP c w2 w3 →
    (∃ a ∈ cs, a.c = c ∧ ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16) ∨ ∀ u κ r : ℂ, ¬ Reg c w2 w3 L u κ r

theorem covG_ok {cs : List Cas} {B : MBox} (h : covG b2 b3 S cs B = true) (hB : B.Mem ξ η s) : CovG b2 b3 (S.cnd b2 b3) ξ η s cs := by
  intro w2 w3 hξ hη hw hD c L hL
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold covG at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i b hb
  obtain ⟨W, hb, HW⟩ := w8_ok b2 b3 S B _ _ hb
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
def ClosedG (b2 b3 : Bool) (S : S8) (B : MBox) : Prop := ∀ ξ η s : ℝ, B.Mem ξ η s → η ≤ ξ → 0 < η → ∀ (w2 w3 : ℂ) (r : RedN ℂ), (S.cnd b2 b3) ξ η s w2 → ¬ WDat (ξ ^ 2) (η ^ 2) s b2 b3 w2 w3 r

theorem rootsG_nil (b2 b3 : Bool) (S : S8) (B : MBox) : PC b2 b3 S B (rootsL []) := PC_nil b2 b3 S B
theorem rootsG_cons (b2 b3 : Bool) (S : S8) (B : MBox) (a : Cas) (cs : List Cas) (h : PC b2 b3 S B [(a, rootL)]) (h' : PC b2 b3 S B (rootsL cs)) : PC b2 b3 S B (rootsL (a :: cs)) := PC_cap b2 b3 S B [(a, rootL)] (rootsL cs) h h'

theorem closedG_of (b2 b3 : Bool) (S : S8) (B : MBox) (cs : List Cas) (hC : covG b2 b3 S cs B = true) (H : PC b2 b3 S B (rootsL cs)) : ClosedG b2 b3 S B := by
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

theorem ClosedG_off (b2 b3 : Bool) (S : S8) (B : MBox) (h : G2.offX B = true) : ClosedG b2 b3 S B := by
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

theorem ClosedG_h1 (b2 b3 : Bool) (S : S8) (k1 i1 k2 i2 k3 i3 : ℕ) (h0 : ClosedG b2 b3 S ⟨k1 + 1, 2 * i1, k2, i2, k3, i3⟩) (h1 : ClosedG b2 b3 S ⟨k1 + 1, 2 * i1 + 1, k2, i2, k3, i3⟩) : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ :=
  fun ξ η s h => (half_mem h.1).elim (fun a => h0 ξ η s ⟨a, h.2⟩) (fun a => h1 ξ η s ⟨a, h.2⟩)
theorem ClosedG_h2 (b2 b3 : Bool) (S : S8) (k1 i1 k2 i2 k3 i3 : ℕ) (h0 : ClosedG b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2, k3, i3⟩) (h1 : ClosedG b2 b3 S ⟨k1, i1, k2 + 1, 2 * i2 + 1, k3, i3⟩) : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ :=
  fun ξ η s h => (half_mem h.2.1).elim (fun a => h0 ξ η s ⟨h.1, a, h.2.2⟩) (fun a => h1 ξ η s ⟨h.1, a, h.2.2⟩)
theorem ClosedG_h3 (b2 b3 : Bool) (S : S8) (k1 i1 k2 i2 k3 i3 : ℕ) (h0 : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3⟩) (h1 : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3 + 1, 2 * i3 + 1⟩) : ClosedG b2 b3 S ⟨k1, i1, k2, i2, k3, i3⟩ :=
  fun ξ η s h => (half_mem h.2.2).elim (fun a => h0 ξ η s ⟨h.1, h.2.1, a⟩) (fun a => h1 ξ η s ⟨h.1, h.2.1, a⟩)

/-- **a cell**: four solutions that hold every `w2` at every point of the cell, all closed -/
theorem cellG {n i j k : ℕ} {S1 S2 S3 S4 : S8} (hj : 1 ≤ j) (h1 : ClosedG b2 b3 S1 ⟨n, i, n, j, n, k⟩) (h2 : ClosedG b2 b3 S2 ⟨n, i, n, j, n, k⟩) (h3 : ClosedG b2 b3 S3 ⟨n, i, n, j, n, k⟩) (h4 : ClosedG b2 b3 S4 ⟨n, i, n, j, n, k⟩)
    (hD : ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP ((⟨n, i, n, j, n, k⟩ : MBox).S p) ^ 2) (Kc b2 ((⟨n, i, n, j, n, k⟩ : MBox).S p)) (Kc b3 ((⟨n, i, n, j, n, k⟩ : MBox).S p)) w2 w3 →
      RowC (((⟨n, i, n, j, n, k⟩ : MBox).X p ^ 2 : ℝ) : ℂ) (((⟨n, i, n, j, n, k⟩ : MBox).Y p ^ 2 : ℝ) : ℂ) w2 w3 →
      (S1.cnd b2 b3) ((⟨n, i, n, j, n, k⟩ : MBox).X p) ((⟨n, i, n, j, n, k⟩ : MBox).Y p) ((⟨n, i, n, j, n, k⟩ : MBox).S p) w2 ∨ (S2.cnd b2 b3) ((⟨n, i, n, j, n, k⟩ : MBox).X p) ((⟨n, i, n, j, n, k⟩ : MBox).Y p) ((⟨n, i, n, j, n, k⟩ : MBox).S p) w2 ∨
      (S3.cnd b2 b3) ((⟨n, i, n, j, n, k⟩ : MBox).X p) ((⟨n, i, n, j, n, k⟩ : MBox).Y p) ((⟨n, i, n, j, n, k⟩ : MBox).S p) w2 ∨ (S4.cnd b2 b3) ((⟨n, i, n, j, n, k⟩ : MBox).X p) ((⟨n, i, n, j, n, k⟩ : MBox).Y p) ((⟨n, i, n, j, n, k⟩ : MBox).S p) w2) :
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

/-- **a cell from the box check of scLeaf1 and four closed tubes** -/
theorem cellT {T : BoxD} {n i j k m1 m2 m3 m4 n1 n2 n3 n4 : ℕ} (hj : 1 ≤ j) (hc : T.check = true) (hf : G2.fitB b2 b3 T n i j k = true) (h1 : ClosedG b2 b3 (.tube T 0 m1 n1) ⟨n, i, n, j, n, k⟩) (h2 : ClosedG b2 b3 (.tube T 1 m2 n2) ⟨n, i, n, j, n, k⟩)
    (h3 : ClosedG b2 b3 (.tube T 2 m3 n3) ⟨n, i, n, j, n, k⟩) (h4 : ClosedG b2 b3 (.tube T 3 m4 n4) ⟨n, i, n, j, n, k⟩) : CellN n b2 b3 i j k :=
  G2.cellT (m1 := m1) (m2 := m2) (m3 := m3) (m4 := m4) hj hc hf (fun ξ η s a b c w2 w3 r h => h1 ξ η s a b c w2 w3 r h) (fun ξ η s a b c w2 w3 r h => h2 ξ η s a b c w2 w3 r h) (fun ξ η s a b c w2 w3 r h => h3 ξ η s a b c w2 w3 r h) fun ξ η s a b c w2 w3 r h => h4 ξ η s a b c w2 w3 r h

/-- **a cell from the four conditions that hold every solution** (no data, no check of the cell) -/
theorem cellR {n i j k n1 n2 n3 n4 : ℕ} (hj : 1 ≤ j) (h1 : ClosedG b2 b3 (.root 0 n1) ⟨n, i, n, j, n, k⟩) (h2 : ClosedG b2 b3 (.root 1 n2) ⟨n, i, n, j, n, k⟩)
    (h3 : ClosedG b2 b3 (.root 2 n3) ⟨n, i, n, j, n, k⟩) (h4 : ClosedG b2 b3 (.root 3 n4) ⟨n, i, n, j, n, k⟩) : CellN n b2 b3 i j k :=
  cellN_of_root hj fun q ξ η s hB hle _ hη w2 w3 r hP => by
    fin_cases q
    · exact h1 ξ η s hB hle hη w2 w3 r hP
    · exact h2 ξ η s hB hle hη w2 w3 r hP
    · exact h3 ξ η s hB hle hη w2 w3 r hP
    · exact h4 ξ η s hB hle hη w2 w3 r hP

/-- the same with the second family of conditions (`eta` small, any `xi`) -/
theorem cellR2 {n i j k n1 n2 n3 n4 : ℕ} (hj : 1 ≤ j) (h1 : ClosedG b2 b3 (.root2 0 n1) ⟨n, i, n, j, n, k⟩) (h2 : ClosedG b2 b3 (.root2 1 n2) ⟨n, i, n, j, n, k⟩)
    (h3 : ClosedG b2 b3 (.root2 2 n3) ⟨n, i, n, j, n, k⟩) (h4 : ClosedG b2 b3 (.root2 3 n4) ⟨n, i, n, j, n, k⟩) : CellN n b2 b3 i j k :=
  cellN_of_root2 hj fun q ξ η s hB hle _ hη w2 w3 r hP => by
    fin_cases q
    · exact h1 ξ η s hB hle hη w2 w3 r hP
    · exact h2 ξ η s hB hle hη w2 w3 r hP
    · exact h3 ξ η s hB hle hη w2 w3 r hP
    · exact h4 ξ η s hB hle hη w2 w3 r hP

end K40RN.G8

#print axioms K40RN.G8.w8_ok
#print axioms K40RN.G8.evS4
#print axioms K40RN.G8.solE_ok
#print axioms K40RN.G8.stepE_ok
#print axioms K40RN.G8.given_ok
#print axioms K40RN.G8.cellG
#print axioms K40RN.G8.cellT
#print axioms K40RN.G8.cellR
#print axioms K40RN.G8.cellR2

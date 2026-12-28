import K40SY.NearV5

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.NearV6` (k40Leaf1, 2026-12-24): sharpening in the small weight with the right direction (written by py/mk_near6_v2.py)

`K40W.wS` sharpens in `w3` if `x |w3| <= y |w2|`, else in `w2`; it measures `|re| + |im|` instead of the modulus, and next to `|A2| = |A3|` it then takes the direction in which the error grows. `chB` compares the squares of the moduli.
* `chB`, `wSB`, `wSB_ok`, `wfSB`, `wSB_rg` (text of `K40W.WsV1`); `tubW`, **`wR`, `wR_ok`**: the register of the nearest root (`K40SY.NearV5`) with 24 such steps.
-/

namespace K40W.Flt

open PT PT.L35 RGC.K40B.Curve

variable {A : Type}

/-- square of the modulus of the centre of a register -/
def sqR (x : FR) : ℕ := Nat.add (Nat.mul (adf (cz x.a) (nat_lit 549755813888)) (adf (cz x.a) (nat_lit 549755813888))) (Nat.mul (adf (cz x.b) (nat_lit 549755813888)) (adf (cz x.b) (nat_lit 549755813888)))
/-- `x |w3| <= y |w2|` (no proof needed, only the speed depends on it) -/
def chB (x y w2 w3 : FR) : Bool :=
  Nat.ble (Nat.shiftLeft (Nat.mul (sqR x) (sqR w3)) (Nat.mul 2 (Nat.add y.q w2.q))) (Nat.shiftLeft (Nat.mul (sqR y) (sqR w2)) (Nat.mul 2 (Nat.add x.q w3.q)))

/-- **`n` steps of sharpening on the box `B`** from a register `W0` that holds `w2` -/
def wSB (b2 b3 : Bool) (n : ℕ) (B : MBox) (W0 : FR) (K : FR → Option A) : Option A :=
  coF B.k1 B.i1 tF1 fun X => coF B.k2 B.i2 tF2 fun Y => coF B.k3 B.i3 tF3 fun s => mulF X X fun x => mulF Y Y fun y => mulF x x fun xx => mulF xx x fun x3 => mulF y y fun yy => mulF yy y fun y3 =>
    cstF 0 0 1 0 0 fun I => mulF x X fun bx => mulF I bx fun ix => mulF y Y fun by' => mulF I by' fun iy => mulF I s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
      invF (selF b2 kk kb) fun i2 => invF (selF b3 kk kb) fun i3 => linF kk (selF b2 kk kb) i3 W0 fun W3 =>
        bsel (chB x y W0 W3) (itS x3 iy kk (selF b3 kk kb) i2 n W0 W3 fun W2 _ => K W2) (itS y3 ix kk (selF b2 kk kb) i3 n W3 W0 fun _ W2 => K W2)

/-- **the true `w2` stays in the register** -/
theorem wSB_ok {b2 b3 : Bool} {n : ℕ} {B : MBox} {W0 : FR} {K : FR → Option A} {r : A} (h : wSB b2 b3 n B W0 K = some r) : ∃ W : FR, K W = some r ∧
    ∀ {P : Type} (π : P → Pnt) (w2 w3 : P → ℂ), HolF (fun p => (π p).mu) W0 w2 → (∀ p, RowL (kapP (B.S (π p)) ^ 2) (Kc b2 (B.S (π p))) (Kc b3 (B.S (π p))) (w2 p) (w3 p)) →
      (∀ p, RowC ((B.X (π p) ^ 2 : ℝ) : ℂ) ((B.Y (π p) ^ 2 : ℝ) : ℂ) (w2 p) (w3 p)) → HolF (fun p => (π p).mu) W w2 := by
  unfold wSB at h
  obtain ⟨X, h, HX⟩ := coF_ok h
  obtain ⟨Y, h, HY⟩ := coF_ok h
  obtain ⟨s, h, HS⟩ := coF_ok h
  obtain ⟨x, h, H1⟩ := mulF_ok h
  obtain ⟨y1, h, H2⟩ := mulF_ok h
  obtain ⟨xx, h, H3⟩ := mulF_ok h
  obtain ⟨x3, h, H4⟩ := mulF_ok h
  obtain ⟨yy, h, H5⟩ := mulF_ok h
  obtain ⟨y3, h, H6⟩ := mulF_ok h
  obtain ⟨I, h, H7⟩ := cstF_ok h
  obtain ⟨bx, h, H7a⟩ := mulF_ok h
  obtain ⟨ix, h, H7b⟩ := mulF_ok h
  obtain ⟨by', h, H7c⟩ := mulF_ok h
  obtain ⟨iy, h, H7d⟩ := mulF_ok h
  obtain ⟨iS, h, H8⟩ := mulF_ok h
  obtain ⟨kp, h, H9⟩ := addF_ok h
  obtain ⟨km, h, H10⟩ := subF_ok h
  obtain ⟨kk, h, H11⟩ := mulF_ok h
  obtain ⟨kb, h, H12⟩ := mulF_ok h
  obtain ⟨i2, h, H13⟩ := invF_ok h
  obtain ⟨i3, h, H14⟩ := invF_ok h
  obtain ⟨W3, h, H15⟩ := linF_ok h
  -- what every branch needs
  have main : ∀ {P : Type} (π : P → Pnt) (w2 w3 : P → ℂ), HolF (fun p => (π p).mu) W0 w2 → (∀ p, RowL (kapP (B.S (π p)) ^ 2) (Kc b2 (B.S (π p))) (Kc b3 (B.S (π p))) (w2 p) (w3 p)) →
      (∀ p, RowC ((B.X (π p) ^ 2 : ℝ) : ℂ) ((B.Y (π p) ^ 2 : ℝ) : ℂ) (w2 p) (w3 p)) → HolF (fun p => (π p).mu) W3 w3 ∧ (HolF (fun p => (π p).mu) ix (fun p => Complex.I * ((B.X (π p) : ℝ) : ℂ) ^ 3) ∧ HolF (fun p => (π p).mu) iy (fun p => Complex.I * ((B.Y (π p) : ℝ) : ℂ) ^ 3)) ∧ HolF (fun p => (π p).mu) x3 (fun p => ((B.X (π p) ^ 2 : ℝ) : ℂ) ^ 3) ∧ HolF (fun p => (π p).mu) y3 (fun p => ((B.Y (π p) ^ 2 : ℝ) : ℂ) ^ 3) ∧
        HolF (fun p => (π p).mu) kk (fun p => kapP (B.S (π p)) ^ 2) ∧ HolF (fun p => (π p).mu) (selF b2 kk kb) (fun p => Kc b2 (B.S (π p))) ∧ HolF (fun p => (π p).mu) (selF b3 kk kb) (fun p => Kc b3 (B.S (π p))) ∧
        ((∀ p, Kc b2 (B.S (π p)) ≠ 0) ∧ HolF (fun p => (π p).mu) i2 (fun p => (Kc b2 (B.S (π p)))⁻¹)) ∧ ((∀ p, Kc b3 (B.S (π p)) ≠ 0) ∧ HolF (fun p => (π p).mu) i3 (fun p => (Kc b3 (B.S (π p)))⁻¹)) := by
    intro P π w2 w3 hw hL hC
    have hμ : ∀ p, Mo L35.y ((fun p => (π p).mu) p) := fun p => (π p).mo
    have kX := HX _ hμ (fun p => (π p).t1) (tF1_ok π)
    have kY := HY _ hμ (fun p => (π p).t2) (tF2_ok π)
    have kS := HS _ hμ (fun p => (π p).t3) (tF3_ok π)
    have k1 := H1 _ hμ _ _ kX kX
    have k2 := H2 _ hμ _ _ kY kY
    have k4 := H4 _ hμ _ _ (H3 _ hμ _ _ k1 k1) k1
    have k6 := H6 _ hμ _ _ (H5 _ hμ _ _ k2 k2) k2
    have eI : cstV 0 0 1 0 0 = Complex.I := by unfold cstV; push_cast; ring
    have k8 := H8 _ hμ _ _ (H7 _ hμ) kS
    have k9 := H9 _ hμ _ _ (oneF_ok hμ) k8
    have k10 := H10 _ hμ _ _ (oneF_ok hμ) k8
    have k11 : HolF (fun p => (π p).mu) kk (fun p => kapP (B.S (π p)) ^ 2) := (H11 _ hμ _ _ k9 k9).congr fun p => by rw [eI]; unfold kapP MBox.S; ring
    have k12 : HolF (fun p => (π p).mu) kb (fun p => kapM (B.S (π p)) ^ 2) := (H12 _ hμ _ _ k10 k10).congr fun p => by rw [eI]; unfold kapM MBox.S; ring
    have sel (b : Bool) : HolF (fun p => (π p).mu) (selF b kk kb) (fun p => Kc b (B.S (π p))) := by cases b; exacts [k12, k11]
    obtain ⟨n2, k13⟩ := H13 _ hμ _ (sel b2)
    obtain ⟨n3, k14⟩ := H14 _ hμ _ (sel b3)
    refine ⟨(H15 _ hμ _ _ _ _ k11 (sel b2) k14 hw).congr fun p => ?_, ⟨(H7b _ hμ _ _ (H7 _ hμ) (H7a _ hμ _ _ k1 kX)).congr fun p => by rw [eI]; unfold MBox.X; ring, (H7d _ hμ _ _ (H7 _ hμ) (H7c _ hμ _ _ k2 kY)).congr fun p => by rw [eI]; unfold MBox.Y; ring⟩, k4.congr fun p => by unfold MBox.X; push_cast; ring, k6.congr fun p => by unfold MBox.Y; push_cast; ring, k11, sel b2, sel b3, ⟨n2, k13⟩, n3, k14⟩
    have l := hL p
    unfold RowL at l
    have n := n3 p
    have : kapP (B.S (π p)) ^ 2 + Kc b2 (B.S (π p)) * w2 p = -(Kc b3 (B.S (π p)) * w3 p) := by linear_combination l
    show -((kapP (B.S (π p)) ^ 2 + Kc b2 (B.S (π p)) * w2 p) * (Kc b3 (B.S (π p)))⁻¹) = w3 p
    rw [this]; field_simp
  cases hc : chB x y1 W0 W3 with
  | true =>
    rw [hc, bsel_t] at h
    obtain ⟨V, V', h, H17⟩ := itS_ok n h
    refine ⟨V, h, fun π w2 w3 hw hL hC => ?_⟩
    have hμ : ∀ p, Mo L35.y ((fun p => (π p).mu) p) := fun p => (π p).mo
    obtain ⟨g3, ⟨ix', iy'⟩, gx, gy, gk, s2, s3, ⟨n2, g2⟩, n3, g3'⟩ := main π w2 w3 hw hL hC
    refine (H17 _ hμ _ _ _ _ _ w2 w3 gx iy' gk s3 g2 n2 hw g3 fun p => ⟨?_, ?_⟩).1
    · have l := hL p; unfold RowL at l; linear_combination l
    · have c := hC p; unfold RowC at c; push_cast at c ⊢; linear_combination c
  | false =>
    rw [hc, bsel_f] at h
    obtain ⟨V, V', h, H17⟩ := itS_ok n h
    refine ⟨V', h, fun π w2 w3 hw hL hC => ?_⟩
    have hμ : ∀ p, Mo L35.y ((fun p => (π p).mu) p) := fun p => (π p).mo
    obtain ⟨g3, ⟨ix', iy'⟩, gx, gy, gk, s2, s3, ⟨n2, g2⟩, n3, g3'⟩ := main π w2 w3 hw hL hC
    refine (H17 _ hμ _ _ _ _ _ w3 w2 gy ix' gk s2 g3' n3 g3 hw fun p => ⟨?_, ?_⟩).2
    · have l := hL p; unfold RowL at l; linear_combination l
    · have c := hC p; unfold RowC at c; push_cast at c ⊢; linear_combination c

end K40W.Flt

namespace K40W

open PT PT.L35 K40W.Flt RGC.K40B.Curve

/-- **a program for the register of `w2` followed by `n` steps of sharpening** -/
def wfSB {A : Type} (b2 b3 : Bool) (n : ℕ) (B : MBox) (wf : (FR → Option A) → Option A) (K : FR → Option A) : Option A := wf fun W0 => wSB b2 b3 n B W0 K

theorem wSB_rg {A : Type} {b2 b3 : Bool} {P : Cnd} {B : MBox} {wf : (FR → Option A) → Option A} (h : RgOk b2 b3 P B wf) (n : ℕ) : RgOk b2 b3 P B (wfSB b2 b3 n B wf) := by
  intro K r hr
  obtain ⟨W0, h1, H⟩ := h _ _ hr
  obtain ⟨W, h2, HW⟩ := wSB_ok h1
  refine ⟨W, h2, fun p w2 w3 hL hC hP => ?_⟩
  exact HW (P := Unit) (fun _ => p) (fun _ => w2) (fun _ => w3) (fun _ => H p w2 w3 hL hC hP) (fun _ => hL) (fun _ => hC) ()

end K40W

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE K40G RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

/-- `m` Newton steps, then `n` steps in the small weight -/
def tubW (b2 b3 : Bool) (S : SN) (m n : ℕ) (B : MBox) : Option FR := K40W.wfSB b2 b3 n B (fun K => tubQ b2 b3 S.T S.i S.j1 S.j2 S.j3 m B K) fun W => some W

/-- **the register of `w2` on a box** under the condition of the start -/
def wR (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match tubW b2 b3 S 2 24 B with
  | some V => cond (finR V) (K V) (pkF (btF (some V) (btF (tubW b2 b3 S 1 24 B) (btF (tubW b2 b3 S 0 24 B) (btF (tubW b2 b3 S 2 0 B) (tubW b2 b3 S 3 0 B))))) K fun _ => none)
  | none => pkF (btF (tubW b2 b3 S 1 24 B) (btF (tubW b2 b3 S 0 24 B) (btF (tubW b2 b3 S 2 0 B) (btF (tubW b2 b3 S 1 0 B) (tubW b2 b3 S 0 0 B))))) K fun _ => none

theorem wR_ok (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => wR b2 b3 S B K) := by
  intro K r h
  have u (m n : ℕ) := fun W hW => reg_of (K40W.wSB_rg (P := cndN S.T S.i) (wf := fun K => tubQ b2 b3 S.T S.i S.j1 S.j2 S.j3 m B K) (tubQ_ok b2 b3 S.T S.i S.j1 S.j2 S.j3 m B) n) (W := W) hW
  replace h : (match tubW b2 b3 S 2 24 B with
    | some V => cond (finR V) (K V) (pkF (btF (some V) (btF (tubW b2 b3 S 1 24 B) (btF (tubW b2 b3 S 0 24 B) (btF (tubW b2 b3 S 2 0 B) (tubW b2 b3 S 3 0 B))))) K fun _ => none)
    | none => pkF (btF (tubW b2 b3 S 1 24 B) (btF (tubW b2 b3 S 0 24 B) (btF (tubW b2 b3 S 2 0 B) (btF (tubW b2 b3 S 1 0 B) (tubW b2 b3 S 0 0 B))))) K fun _ => none) = some r := h
  split at h
  · rename_i V hV
    cases c : finR V with
    | true => rw [c, Bool.cond_true] at h; exact ⟨V, h, u 2 24 V hV⟩
    | false =>
      rw [c, Bool.cond_false] at h
      exact pkF_ok h (btF_ok (fun X hX => by rw [← Option.some.inj hX]; exact u 2 24 V hV) (btF_ok (u 1 24) (btF_ok (u 0 24) (btF_ok (u 2 0) (u 3 0))))) fun h => absurd h (by simp)
  · exact pkF_ok h (btF_ok (u 1 24) (btF_ok (u 0 24) (btF_ok (u 2 0) (btF_ok (u 1 0) (u 0 0))))) fun h => absurd h (by simp)

end K40SY

#print axioms K40SY.wR_ok

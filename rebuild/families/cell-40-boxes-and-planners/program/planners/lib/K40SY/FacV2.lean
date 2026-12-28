import K40SY.FacV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.FacV2` (k40Leaf1, 2026-12-24): the registers of `w2` with Newton steps by factors, one start type

* `RQ`: "the register holds every `w2` of the condition"; `polR`, `polR_ok`: `n` steps by factors (`K40SY.polL`) for a register;
* **`w13`, `w13_ok`**: start `S : K40RN.G8.S8`: at a tube three steps by factors from the polynomial with its radius; only if the rest is then not below `2 ^ -17`, the best of it, of `w12` and of `w12` with one more step; the other starts: `w9`, with two steps if its rest is not below `2 ^ -17`;
* **`wT13`, `wT13_ok`**: the same for the start "nearest" (`K40SY.SN`);
* **`SA`** = `old S` or `near S`, its condition `SA.cnd`, its register **`wA`, `wA_ok`**.
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE K40G RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

/-- the register holds every `w2` of the condition at every point of the box -/
def RQ (b2 b3 : Bool) (P : Cnd) (B : MBox) (W : FR) : Prop := ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
  RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 → P (B.X p) (B.Y p) (B.S p) w2 → Rg L35.y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0

/-- `n` steps by factors -/
def polR (b2 b3 : Bool) (n : ℕ) (B : MBox) (o : Option FR) : Option FR := match o with
  | some V => polL b2 b3 n B V fun W => some W
  | none => none

theorem polR_ok {b2 b3 : Bool} {P : Cnd} {n : ℕ} {B : MBox} {o : Option FR} (ho : ∀ V, o = some V → RQ b2 b3 P B V) : ∀ W, polR b2 b3 n B o = some W → RQ b2 b3 P B W := by
  intro W h
  cases o with
  | none => exact absurd h (by simp [polR])
  | some V =>
    have h : polL b2 b3 n B V (fun W => some W) = some W := h
    obtain ⟨W', e, H⟩ := polL_ok h
    rw [← Option.some.inj e]
    intro p w2 w3 hL hC hP
    exact H (P := Unit) (fun _ => p) (fun _ => w2) (fun _ => w3) (fun _ => ho V rfl p w2 w3 hL hC hP) (fun _ => hL) (fun _ => hC) ()

/-- a register or the same with one step by factors, whichever has the smaller rest -/
def reR (b2 b3 : Bool) (n : ℕ) (B : MBox) (o : Option FR) : Option FR := btF (polR b2 b3 n B o) o

theorem reR_ok {b2 b3 : Bool} {P : Cnd} {n : ℕ} {B : MBox} {o : Option FR} (ho : ∀ V, o = some V → RQ b2 b3 P B V) : ∀ W, reR b2 b3 n B o = some W → RQ b2 b3 P B W :=
  btF_ok (Q := RQ b2 b3 P B) (polR_ok ho) ho

/-- the rest of a register is below `2 ^ -17` -/
def finP (W : FR) : Bool := Nat.ble (Nat.shiftLeft (Nat.shiftRight W.m 320) 17) (Nat.shiftLeft 1 W.q)

/-- the first register if its rest is small, else the better one of two -/
def twoR {A : Type} (a : Option FR) (b : Unit → Option FR) (K : FR → Option A) : Option A := match a with
  | some V => cond (finP V) (K V) (pkF (btF (some V) (b ())) K fun _ => none)
  | none => pkF (b ()) K fun _ => none

theorem twoR_ok {A : Type} {Q : FR → Prop} {a : Option FR} {b : Unit → Option FR} {K : FR → Option A} {r : A} (h : twoR a b K = some r) (ha : ∀ W, a = some W → Q W) (hb : ∀ W, b () = some W → Q W) : ∃ W : FR, K W = some r ∧ Q W := by
  unfold twoR at h
  split at h
  · rename_i V
    cases c : finP V with
    | true => rw [c, Bool.cond_true] at h; exact ⟨V, h, ha V rfl⟩
    | false => rw [c, Bool.cond_false] at h; exact pkF_ok h (btF_ok ha hb) fun h => absurd h (by simp)
  · exact pkF_ok h hb fun h => absurd h (by simp)

/-- **the register of `w2` on a box** for a start `S` -/
def w13 (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match S with
  | .tube T j m n => twoR (polR b2 b3 3 B (tubS b2 b3 T j 0 B)) (fun _ => reR b2 b3 1 B (w12 b2 b3 (.tube T j m n) B fun W => some W)) K
  | S => twoR (w9 b2 b3 S B fun W => some W) (fun _ => polR b2 b3 2 B (w9 b2 b3 S B fun W => some W)) K

theorem w13_ok (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => w13 b2 b3 S B K) := by
  have g (S : S8) : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => twoR (w9 b2 b3 S B fun W => some W) (fun _ => polR b2 b3 2 B (w9 b2 b3 S B fun W => some W)) K) := by
    intro K r h
    have z : ∀ W, (w9 b2 b3 S B fun W => some W : Option FR) = some W → RQ b2 b3 (S.cnd b2 b3) B W := fun W hW => reg_of (w9_ok b2 b3 S B) (W := W) hW
    obtain ⟨o, ho⟩ : ∃ o : Option FR, o = (w9 b2 b3 S B fun W => some W) := ⟨_, rfl⟩
    have h : twoR (w9 b2 b3 S B fun W => some W) (fun _ => polR b2 b3 2 B (w9 b2 b3 S B fun W => some W)) K = some r := h
    rw [← ho] at h z
    exact twoR_ok (Q := RQ b2 b3 (S.cnd b2 b3) B) h z (polR_ok z)
  cases S with
  | disc D n => exact g (.disc D n)
  | tube T j m n =>
    intro K r h
    have z : ∀ W, (w12 b2 b3 (.tube T j m n) B fun W => some W : Option FR) = some W → RQ b2 b3 (T.tube j) B W := fun W hW => reg_of (w12_ok b2 b3 (.tube T j m n) B) (W := W) hW
    have v : ∀ W, tubS b2 b3 T j 0 B = some W → RQ b2 b3 (T.tube j) B W := fun W hW => reg_of (tubH_ok b2 b3 T j 0 B) (W := W) hW
    have h : twoR (polR b2 b3 3 B (tubS b2 b3 T j 0 B)) (fun _ => reR b2 b3 1 B (w12 b2 b3 (.tube T j m n) B fun W => some W)) K = some r := h
    obtain ⟨o, ho⟩ : ∃ o : Option FR, o = (w12 b2 b3 (.tube T j m n) B fun W => some W) := ⟨_, rfl⟩
    obtain ⟨o', ho'⟩ : ∃ o : Option FR, o = tubS b2 b3 T j 0 B := ⟨_, rfl⟩
    rw [← ho, ← ho'] at h; rw [← ho] at z; rw [← ho'] at v
    exact twoR_ok (Q := RQ b2 b3 (T.tube j) B) h (polR_ok v) (reR_ok z)
  | root q n => exact g (.root q n)
  | root2 q n => exact g (.root2 q n)

/-- **the register of `w2` on a box** for the start "nearest" -/
def wT13 (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} (K : FR → Option A) : Option A :=
  twoR (polR b2 b3 3 B (tubX b2 b3 S 0 0 B)) (fun _ => reR b2 b3 1 B (wT b2 b3 S B fun W => some W)) K

theorem wT13_ok (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => wT13 b2 b3 S B K) := by
  intro K r h
  have z : ∀ W, (wT b2 b3 S B fun W => some W : Option FR) = some W → RQ b2 b3 (S.cnd b2 b3) B W := fun W hW => reg_of (wT_ok b2 b3 S B) (W := W) hW
  have v : ∀ W, tubX b2 b3 S 0 0 B = some W → RQ b2 b3 (S.cnd b2 b3) B W := fun W hW =>
    reg_of (K40W.wSG_rg (P := cndN S.T S.i) (wf := fun K => tubQ b2 b3 S.T S.i S.j1 S.j2 S.j3 0 B K) (tubQ_ok b2 b3 S.T S.i S.j1 S.j2 S.j3 0 B) 0) (W := W) hW
  exact twoR_ok (Q := RQ b2 b3 (S.cnd b2 b3) B) h (polR_ok v) (reR_ok z)

/-! ## one start type -/

/-- a start: one of the starts of the kits before, or "nearest to one of the four polynomials" -/
inductive SA where
  | old (S : S8)
  | near (S : SN)

def SA.cnd (b2 b3 : Bool) : SA → Cnd
  | .old S => S.cnd b2 b3
  | .near S => S.cnd b2 b3

/-- **the register of `w2` on a box** -/
def wA (b2 b3 : Bool) (S : SA) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match S with
  | .old S => w13 b2 b3 S B K
  | .near S => wT13 b2 b3 S B K

theorem wA_ok (b2 b3 : Bool) (S : SA) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => wA b2 b3 S B K) := by
  cases S with
  | old S => exact w13_ok b2 b3 S B
  | near S => exact wT13_ok b2 b3 S B

end K40SY

#print axioms K40SY.w13_ok
#print axioms K40SY.wT13_ok
#print axioms K40SY.wA_ok

import K40SY.NearV6

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.NearV7` (k40Leaf1, 2026-12-24): sharpening in the small weight with a sharp inverse square root (written by py/mk_near7_v1.py)

One step of `K40W.wS` multiplies the error by `|A2 / A3| ^ (3/2)` in the right direction; but `K40W.Flt.isqF` starts from a rough root and enlarges the rest up to three times, so next to `|A2| = |A3|` the steps diverge on every box.
* `cenF`, **`isqG`, `isqG_ok`**: the root of `c^2 x` times `c`, `c` = centre of a first root; `stSG`, `itSG`, `wSG`, `wfSG`, `wSG_rg` (text of `K40W.WsV1`, direction `chB` of `K40SY.NearV6`);
* `tubX`, **`wT`, `wT_ok`**: the register of the nearest root with 32 such steps; `tubZ`, `newZ`, **`w12`, `w12_ok`**: the register for a tube (as `K40SY.w10`, same condition `S.cnd`).
-/

namespace K40W.Flt

open PT PT.L35 RGC.K40B.Curve

variable {A : Type}

/-- the centre of a register as a constant with 22 digits (any number is right, only the rest depends on it) -/
def cenF (x : FR) (K : FR → Option A) : Option A :=
  let a := cz x.a; let b := cz x.b; let o := nat_lit 549755813888; let d := Nat.sub x.q 22; let e := Nat.sub x.q d
  cstF (Nat.shiftRight (Nat.sub a o) d) (Nat.shiftRight (Nat.sub o a) d) (Nat.shiftRight (Nat.sub b o) d) (Nat.shiftRight (Nat.sub o b) d) e K

/-- **a sharp inverse square root** -/
def isqG (x : FR) (K : FR → Option A) : Option A := isqF x fun u => cenF u fun c => mulF c c fun c2 => mulF c2 x fun g => isqF g fun h => mulF c h K

theorem isqG_ok {x : FR} {k : FR → Option A} {r : A} (h : isqG x k = some r) : ∃ (z : FR) (g : ℂ → ℂ), k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, HolF μ x f → (∀ p, g (f p) ^ 2 * f p = 1) ∧ HolF μ z (fun p => g (f p)) := by
  unfold isqG at h
  obtain ⟨u, g0, h, -⟩ := isqF_ok h
  unfold cenF at h
  obtain ⟨c, h, H1⟩ := cstF_ok h
  obtain ⟨c2, h, H2⟩ := mulF_ok h
  obtain ⟨v, h, H3⟩ := mulF_ok h
  obtain ⟨w, g1, h, H4⟩ := isqF_ok h
  obtain ⟨z, h, H5⟩ := mulF_ok h
  obtain ⟨C, hC⟩ : ∃ C, C = cstV (Nat.shiftRight (Nat.sub (cz u.a) 549755813888) (Nat.sub u.q 22)) (Nat.shiftRight (Nat.sub 549755813888 (cz u.a)) (Nat.sub u.q 22)) (Nat.shiftRight (Nat.sub (cz u.b) 549755813888) (Nat.sub u.q 22)) (Nat.shiftRight (Nat.sub 549755813888 (cz u.b)) (Nat.sub u.q 22)) (Nat.sub u.q (Nat.sub u.q 22)) := ⟨_, rfl⟩
  refine ⟨z, fun t => C * g1 (C * C * t), h, fun {P} μ hμ f hf => ?_⟩
  have k1 : HolF μ c (fun _ => C) := by rw [hC]; exact H1 μ hμ
  have k2 := H2 μ hμ _ _ k1 k1
  have k3 := H3 μ hμ _ _ k2 hf
  obtain ⟨k4, k5⟩ := H4 μ hμ _ k3
  refine ⟨fun p => ?_, H5 μ hμ _ _ k1 k5⟩
  have e := k4 p
  linear_combination e

/-- one step: `W'` new from `W`, then `W` new from `W'`; `a3 = a^3`, `ib = i be` with `be^2 = b^3`, `Kb` = coefficient of `W'`, `ia` = inverse of the coefficient of `W` -/
def stSG (a3 ib kk Kb ia W W' : FR) (K : FR → FR → Option A) : Option A :=
  invF W fun j => mulF j j fun iw => mulF a3 iw fun a => addF a oneF fun b => isqG b fun g => mulF ib g fun z => sgnR z W' fun V' => linF kk Kb ia V' fun V => K V V'

theorem stSG_ok {a3 ib kk Kb ia W W' : FR} {K : FR → FR → Option A} {r : A} (h : stSG a3 ib kk Kb ia W W' K = some r) : ∃ V V' : FR, K V V' = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ fa fb fk fA fB w w' : P → ℂ, HolF μ a3 fa → HolF μ ib (fun p => Complex.I * fb p) → HolF μ kk fk → HolF μ Kb fB → HolF μ ia (fun p => (fA p)⁻¹) → (∀ p, fA p ≠ 0) →
      HolF μ W w → HolF μ W' w' → (∀ p, RwS (fa p) (fb p ^ 2) (fk p) (fA p) (fB p) (w p) (w' p)) → HolF μ V w ∧ HolF μ V' w' := by
  unfold stSG at h
  obtain ⟨j, h, H2⟩ := invF_ok h
  obtain ⟨iw, h, H1⟩ := mulF_ok h
  obtain ⟨a, h, H3⟩ := mulF_ok h
  obtain ⟨b, h, H4⟩ := addF_ok h
  obtain ⟨G, g, h, H6⟩ := isqG_ok h
  obtain ⟨z, h, H5⟩ := mulF_ok h
  obtain ⟨V', h, H7⟩ := sgnR_ok h
  obtain ⟨V, h, H8⟩ := linF_ok h
  refine ⟨V, V', h, fun μ hμ fa fb fk fA fB w w' ha hb hk hB hi nA hW hW' R => ?_⟩
  obtain ⟨nw, k1⟩ := H2 μ hμ _ hW
  have k2 := H1 μ hμ _ _ k1 k1
  obtain ⟨k6, k7⟩ := H6 μ hμ _ (H4 μ hμ _ _ (H3 μ hμ _ _ ha k2) (oneF_ok hμ))
  have k8 := H7 μ hμ _ _ (H5 μ hμ _ _ hb k7) hW' fun p => by
    have e := k6 p
    have n0 := nw p
    have c := (R p).C
    obtain ⟨T, hT⟩ : ∃ T, T = fa p * ((w p)⁻¹ * (w p)⁻¹) + 1 := ⟨_, rfl⟩
    have e1 : w' p ^ 2 * T = -(fb p ^ 2) := by
      rw [hT]; field_simp; linear_combination c
    have e2 : g T ^ 2 * T = 1 := by rw [hT]; exact e
    have nT : T ≠ 0 := fun h0 => by rw [h0, mul_zero] at e2; exact zero_ne_one e2
    have e3 : g (fa p * ((w p)⁻¹ * (w p)⁻¹) + 1) = g T := by rw [hT]
    refine mul_right_cancel₀ nT ?_
    show w' p ^ 2 * T = (Complex.I * fb p * g (fa p * ((w p)⁻¹ * (w p)⁻¹) + 1)) ^ 2 * T
    rw [e3, e1]
    linear_combination (fb p ^ 2) * e2 - fb p ^ 2 * g T ^ 2 * T * Complex.I_sq
  refine ⟨(H8 μ hμ _ _ _ _ hk hB hi k8).congr fun p => ?_, k8⟩
  have l := (R p).L
  have n := nA p
  have : fk p + fB p * w' p = -(fA p * w p) := by linear_combination l
  rw [this]; field_simp

/-- `n` steps -/
def itSG (a3 ib kk Kb ia : FR) : ℕ → FR → FR → (FR → FR → Option A) → Option A
  | 0, W, W', K => K W W'
  | n + 1, W, W', K => stSG a3 ib kk Kb ia W W' fun V V' => itSG a3 ib kk Kb ia n V V' K

theorem itSG_ok {a3 ib kk Kb ia : FR} : ∀ (n : ℕ) {W W' : FR} {K : FR → FR → Option A} {r : A}, itSG a3 ib kk Kb ia n W W' K = some r → ∃ V V' : FR, K V V' = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ fa fb fk fA fB w w' : P → ℂ, HolF μ a3 fa → HolF μ ib (fun p => Complex.I * fb p) → HolF μ kk fk → HolF μ Kb fB → HolF μ ia (fun p => (fA p)⁻¹) → (∀ p, fA p ≠ 0) →
      HolF μ W w → HolF μ W' w' → (∀ p, RwS (fa p) (fb p ^ 2) (fk p) (fA p) (fB p) (w p) (w' p)) → HolF μ V w ∧ HolF μ V' w'
  | 0, W, W', K, r, h => ⟨W, W', h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ => ⟨h1, h2⟩⟩
  | n + 1, W, W', K, r, h => by
      obtain ⟨V, V', h, H1⟩ := stSG_ok h
      obtain ⟨U, U', h, H2⟩ := itSG_ok n h
      refine ⟨U, U', h, fun μ hμ fa fb fk fA fB w w' ha hb hk hB hi nA hW hW' R => ?_⟩
      obtain ⟨k1, k2⟩ := H1 μ hμ _ _ _ _ _ _ _ ha hb hk hB hi nA hW hW' R
      exact H2 μ hμ _ _ _ _ _ _ _ ha hb hk hB hi nA k1 k2 R

/-- **`n` steps of sharpening on the box `B`** from a register `W0` that holds `w2` -/
def wSG (b2 b3 : Bool) (n : ℕ) (B : MBox) (W0 : FR) (K : FR → Option A) : Option A :=
  coF B.k1 B.i1 tF1 fun X => coF B.k2 B.i2 tF2 fun Y => coF B.k3 B.i3 tF3 fun s => mulF X X fun x => mulF Y Y fun y => mulF x x fun xx => mulF xx x fun x3 => mulF y y fun yy => mulF yy y fun y3 =>
    cstF 0 0 1 0 0 fun I => mulF x X fun bx => mulF I bx fun ix => mulF y Y fun by' => mulF I by' fun iy => mulF I s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
      invF (selF b2 kk kb) fun i2 => invF (selF b3 kk kb) fun i3 => linF kk (selF b2 kk kb) i3 W0 fun W3 =>
        bsel (chB x y W0 W3) (itSG x3 iy kk (selF b3 kk kb) i2 n W0 W3 fun W2 _ => K W2) (itSG y3 ix kk (selF b2 kk kb) i3 n W3 W0 fun _ W2 => K W2)

/-- **the true `w2` stays in the register** -/
theorem wSG_ok {b2 b3 : Bool} {n : ℕ} {B : MBox} {W0 : FR} {K : FR → Option A} {r : A} (h : wSG b2 b3 n B W0 K = some r) : ∃ W : FR, K W = some r ∧
    ∀ {P : Type} (π : P → Pnt) (w2 w3 : P → ℂ), HolF (fun p => (π p).mu) W0 w2 → (∀ p, RowL (kapP (B.S (π p)) ^ 2) (Kc b2 (B.S (π p))) (Kc b3 (B.S (π p))) (w2 p) (w3 p)) →
      (∀ p, RowC ((B.X (π p) ^ 2 : ℝ) : ℂ) ((B.Y (π p) ^ 2 : ℝ) : ℂ) (w2 p) (w3 p)) → HolF (fun p => (π p).mu) W w2 := by
  unfold wSG at h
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
    obtain ⟨V, V', h, H17⟩ := itSG_ok n h
    refine ⟨V, h, fun π w2 w3 hw hL hC => ?_⟩
    have hμ : ∀ p, Mo L35.y ((fun p => (π p).mu) p) := fun p => (π p).mo
    obtain ⟨g3, ⟨ix', iy'⟩, gx, gy, gk, s2, s3, ⟨n2, g2⟩, n3, g3'⟩ := main π w2 w3 hw hL hC
    refine (H17 _ hμ _ _ _ _ _ w2 w3 gx iy' gk s3 g2 n2 hw g3 fun p => ⟨?_, ?_⟩).1
    · have l := hL p; unfold RowL at l; linear_combination l
    · have c := hC p; unfold RowC at c; push_cast at c ⊢; linear_combination c
  | false =>
    rw [hc, bsel_f] at h
    obtain ⟨V, V', h, H17⟩ := itSG_ok n h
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
def wfSG {A : Type} (b2 b3 : Bool) (n : ℕ) (B : MBox) (wf : (FR → Option A) → Option A) (K : FR → Option A) : Option A := wf fun W0 => wSG b2 b3 n B W0 K

theorem wSG_rg {A : Type} {b2 b3 : Bool} {P : Cnd} {B : MBox} {wf : (FR → Option A) → Option A} (h : RgOk b2 b3 P B wf) (n : ℕ) : RgOk b2 b3 P B (wfSG b2 b3 n B wf) := by
  intro K r hr
  obtain ⟨W0, h1, H⟩ := h _ _ hr
  obtain ⟨W, h2, HW⟩ := wSG_ok h1
  refine ⟨W, h2, fun p w2 w3 hL hC hP => ?_⟩
  exact HW (P := Unit) (fun _ => p) (fun _ => w2) (fun _ => w3) (fun _ => H p w2 w3 hL hC hP) (fun _ => hL) (fun _ => hC) ()

end K40W

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE K40G RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

/-- `m` Newton steps, then `n` steps in the small weight -/
def tubX (b2 b3 : Bool) (S : SN) (m n : ℕ) (B : MBox) : Option FR := K40W.wfSG b2 b3 n B (fun K => tubQ b2 b3 S.T S.i S.j1 S.j2 S.j3 m B K) fun W => some W

/-- **the register of `w2` on a box** under the condition of the start -/
def wT (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match tubX b2 b3 S 2 32 B with
  | some V => cond (finR V) (K V) (pkF (btF (some V) (btF (tubX b2 b3 S 1 32 B) (btF (tubX b2 b3 S 0 32 B) (btF (tubX b2 b3 S 2 0 B) (tubX b2 b3 S 3 0 B))))) K fun _ => none)
  | none => pkF (btF (tubX b2 b3 S 1 32 B) (btF (tubX b2 b3 S 0 32 B) (btF (tubX b2 b3 S 2 0 B) (btF (tubX b2 b3 S 1 0 B) (tubX b2 b3 S 0 0 B))))) K fun _ => none

theorem wT_ok (b2 b3 : Bool) (S : SN) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => wT b2 b3 S B K) := by
  intro K r h
  have u (m n : ℕ) := fun W hW => reg_of (K40W.wSG_rg (P := cndN S.T S.i) (wf := fun K => tubQ b2 b3 S.T S.i S.j1 S.j2 S.j3 m B K) (tubQ_ok b2 b3 S.T S.i S.j1 S.j2 S.j3 m B) n) (W := W) hW
  replace h : (match tubX b2 b3 S 2 32 B with
    | some V => cond (finR V) (K V) (pkF (btF (some V) (btF (tubX b2 b3 S 1 32 B) (btF (tubX b2 b3 S 0 32 B) (btF (tubX b2 b3 S 2 0 B) (tubX b2 b3 S 3 0 B))))) K fun _ => none)
    | none => pkF (btF (tubX b2 b3 S 1 32 B) (btF (tubX b2 b3 S 0 32 B) (btF (tubX b2 b3 S 2 0 B) (btF (tubX b2 b3 S 1 0 B) (tubX b2 b3 S 0 0 B))))) K fun _ => none) = some r := h
  split at h
  · rename_i V hV
    cases c : finR V with
    | true => rw [c, Bool.cond_true] at h; exact ⟨V, h, u 2 32 V hV⟩
    | false =>
      rw [c, Bool.cond_false] at h
      exact pkF_ok h (btF_ok (fun X hX => by rw [← Option.some.inj hX]; exact u 2 32 V hV) (btF_ok (u 1 32) (btF_ok (u 0 32) (btF_ok (u 2 0) (u 3 0))))) fun h => absurd h (by simp)
  · exact pkF_ok h (btF_ok (u 1 32) (btF_ok (u 0 32) (btF_ok (u 2 0) (btF_ok (u 1 0) (u 0 0))))) fun h => absurd h (by simp)

/-- `m` of the new steps, then `n` steps of sharpening in the small weight (`K40W.wfSG`) -/
def tubZ (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (m n : ℕ) (B : MBox) : Option FR := K40W.wfSG b2 b3 n B (fun K => tubH b2 b3 T j m B K) fun W => some W

/-- the best of the new registers -/
def newZ (b2 b3 : Bool) (T : BoxD) (j : Fin 4) (B : MBox) : Option FR :=
  btF (tubZ b2 b3 T j 2 32 B) (btF (tubZ b2 b3 T j 0 32 B) (btF (tubZ b2 b3 T j 1 32 B) (btF (tubZ b2 b3 T j 3 32 B) (tubS b2 b3 T j 2 B))))

/-- **the register of `w2` on a box** for a start `S`: `K40SX.w9`; only at tubes and only if its rest is not below `2 ^ -16`: the best of it and of the new registers -/
def w12 (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} (K : FR → Option A) : Option A := match S with
  | .tube T j m n => match (w9 b2 b3 (.tube T j m n) B fun W => some W : Option FR) with
    | some V => cond (finR V) (K V) (pkF (btF (some V) (newZ b2 b3 T j B)) K fun _ => none)
    | none => pkF (newZ b2 b3 T j B) K fun _ => none
  | S => w9 b2 b3 S B K

theorem w12_ok (b2 b3 : Bool) (S : S8) (B : MBox) {A : Type} : RgOk b2 b3 (S.cnd b2 b3) B (A := A) (fun K => w12 b2 b3 S B K) := by
  cases S with
  | disc D n => exact w9_ok b2 b3 (.disc D n) B
  | tube T j m n =>
    intro K r h
    have u (m n : ℕ) := fun W hW => reg_of (K40W.wSG_rg (P := T.tube j) (wf := fun K => tubH b2 b3 T j m B K) (tubH_ok b2 b3 T j m B) n) (W := W) hW
    have v := fun W hW => reg_of (tubH_ok b2 b3 T j 2 B) (W := W) hW
    have z := fun W hW => reg_of (w9_ok b2 b3 (.tube T j m n) B) (W := W) hW
    have k := btF_ok (u 2 32) (btF_ok (u 0 32) (btF_ok (u 1 32) (btF_ok (u 3 32) v)))
    replace h : (match (w9 b2 b3 (.tube T j m n) B fun W => some W : Option FR) with
      | some V => cond (finR V) (K V) (pkF (btF (some V) (newZ b2 b3 T j B)) K fun _ => none)
      | none => pkF (newZ b2 b3 T j B) K fun _ => none) = some r := h
    split at h
    · rename_i V hV
      cases c : finR V with
      | true => rw [c, Bool.cond_true] at h; exact ⟨V, h, z V hV⟩
      | false =>
        rw [c, Bool.cond_false] at h
        exact pkF_ok h (btF_ok (fun X hX => by rw [← Option.some.inj hX]; exact z V hV) k) fun h => absurd h (by simp)
    · exact pkF_ok h k fun h => absurd h (by simp)
  | root q n => exact w9_ok b2 b3 (.root q n) B
  | root2 q n => exact w9_ok b2 b3 (.root2 q n) B

end K40SY

#print axioms K40SY.wT_ok
#print axioms K40SY.w12_ok

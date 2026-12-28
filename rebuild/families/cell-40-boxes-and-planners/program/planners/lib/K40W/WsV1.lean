import K40W.MissV1
import K40W.MassV2
import K40W.PartV3

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.WsV1` (k40Leaf1, 2026-12-23): sharpening of the register of `w2` in the SMALL weight

The rows are `kk + K2 w2 + K3 w3 = 0` and `w2^2 w3^2 + x^3 w3^2 + y^3 w2^2 = 0`. Newton on the quartic in `w2` fails when two solutions are near each other (they differ in the sign of a small weight).
Here one step is: `w3 = +- i eta^3 (1 + x^3 / w2^2)^(-1/2)` (one inverse, one inverse square root of a number near 1; `y = eta^2`, so the power of `eta` is exact), then `w2 = -(kk + K3 w3) / K2`; the error shrinks by
`|A2 / A3|^(3/2)`; the other way round when that is above 1.
No lemma on Newton is needed: the true `w2, w3` stay in the registers by the lemmas of the operations; the sign of the root is fixed by the old register.
* `sgnR`: the root with the sign of an old register; `linF`: the linear row; `stS`: one step; `wS`: `n` steps from any register that holds `w2`; **`wS_ok`**;
* **`wS_rg`**: a program with `RgOk` (disc, tube) followed by `n` steps satisfies `RgOk`.
-/

namespace K40W.Flt

open PT PT.L35 RGC.K40B.Curve

variable {A : Type}

/-- the root `z` or `-z`, whichever lies in the old register `w` -/
def sgnR (z w : FR) (K : FR → Option A) : Option A :=
  addF z w fun p => bsel (Nat.ble 1 (Miss.lo p.a p.b p.m)) (K z) (subF z w fun m => onlyIf (Nat.ble 1 (Miss.lo m.a m.b m.m)) (K (ngF z)))

theorem ne_of_lo {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo y (μ p)) {x : FR} {f : P → ℂ} (h : HolF μ x f) (hl : Nat.ble 1 (Miss.lo x.a x.b x.m) = true) (p : P) : f p ≠ 0 := by
  intro h0
  have t := Miss.lo_le (hμ p) (h p).1 (by norm_num) (h p).2
  rw [h0, norm_zero, zero_mul] at t
  have h1 : (1 : ℝ) ≤ ((Miss.lo x.a x.b x.m : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hl
  linarith

theorem sgnR_ok {z w : FR} {K : FR → Option A} {r : A} (h : sgnR z w K = some r) : ∃ v : FR, K v = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ g t : P → ℂ, HolF μ z g → HolF μ w t → (∀ p, t p ^ 2 = g p ^ 2) → HolF μ v t := by
  unfold sgnR at h
  obtain ⟨p, h, H1⟩ := addF_ok h
  cases hb : Nat.ble 1 (Miss.lo p.a p.b p.m) with
  | true =>
    rw [hb, bsel_t] at h
    refine ⟨z, h, fun μ hμ g t hz hw he => hz.congr fun q => ?_⟩
    have n := ne_of_lo hμ (H1 μ hμ _ _ hz hw) hb q
    have e : (g q + t q) * (g q - t q) = 0 := by linear_combination -(he q)
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left n)
  | false =>
    rw [hb, bsel_f] at h
    obtain ⟨m, h, H2⟩ := subF_ok h
    obtain ⟨hm, h⟩ := onlyIf_ok h
    refine ⟨ngF z, h, fun μ hμ g t hz hw he => (ngF_ok hμ hz).congr fun q => ?_⟩
    have n := ne_of_lo hμ (H2 μ hμ _ _ hz hw) hm q
    have e : (g q - t q) * (g q + t q) = 0 := by linear_combination -(he q)
    linear_combination -((mul_eq_zero.mp e).resolve_left n)

/-- `-(kk + Kb w) i` -/
def linF (kk Kb i w : FR) (K : FR → Option A) : Option A := mulF Kb w fun c => addF kk c fun d => mulF d i fun e => K (ngF e)

theorem linF_ok {kk Kb i w : FR} {K : FR → Option A} {r : A} (h : linF kk Kb i w K = some r) : ∃ v : FR, K v = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ fk fb fi fw : P → ℂ, HolF μ kk fk → HolF μ Kb fb → HolF μ i fi → HolF μ w fw → HolF μ v (fun p => -((fk p + fb p * fw p) * fi p)) := by
  unfold linF at h
  obtain ⟨c, h, H1⟩ := mulF_ok h
  obtain ⟨d, h, H2⟩ := addF_ok h
  obtain ⟨e, h, H3⟩ := mulF_ok h
  exact ⟨_, h, fun μ hμ fk fb fi fw h1 h2 h3 h4 => ngF_ok hμ (H3 μ hμ _ _ (H2 μ hμ _ _ h1 (H1 μ hμ _ _ h2 h4)) h3)⟩

/-- one step: `W'` new from `W`, then `W` new from `W'`; `a3 = a^3`, `ib = i be` with `be^2 = b^3`, `Kb` = coefficient of `W'`, `ia` = inverse of the coefficient of `W` -/
def stS (a3 ib kk Kb ia W W' : FR) (K : FR → FR → Option A) : Option A :=
  invF W fun j => mulF j j fun iw => mulF a3 iw fun a => addF a oneF fun b => isqF b fun g => mulF ib g fun z => sgnR z W' fun V' => linF kk Kb ia V' fun V => K V V'

/-- the two rows for the pair `(w, w')` -/
structure RwS (a3 b3 kk Ka Kb w w' : ℂ) : Prop where
  L : kk + Ka * w + Kb * w' = 0
  C : w' ^ 2 * (a3 + w ^ 2) = -(b3 * w ^ 2)

theorem stS_ok {a3 ib kk Kb ia W W' : FR} {K : FR → FR → Option A} {r : A} (h : stS a3 ib kk Kb ia W W' K = some r) : ∃ V V' : FR, K V V' = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ fa fb fk fA fB w w' : P → ℂ, HolF μ a3 fa → HolF μ ib (fun p => Complex.I * fb p) → HolF μ kk fk → HolF μ Kb fB → HolF μ ia (fun p => (fA p)⁻¹) → (∀ p, fA p ≠ 0) →
      HolF μ W w → HolF μ W' w' → (∀ p, RwS (fa p) (fb p ^ 2) (fk p) (fA p) (fB p) (w p) (w' p)) → HolF μ V w ∧ HolF μ V' w' := by
  unfold stS at h
  obtain ⟨j, h, H2⟩ := invF_ok h
  obtain ⟨iw, h, H1⟩ := mulF_ok h
  obtain ⟨a, h, H3⟩ := mulF_ok h
  obtain ⟨b, h, H4⟩ := addF_ok h
  obtain ⟨G, g, h, H6⟩ := isqF_ok h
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
def itS (a3 ib kk Kb ia : FR) : ℕ → FR → FR → (FR → FR → Option A) → Option A
  | 0, W, W', K => K W W'
  | n + 1, W, W', K => stS a3 ib kk Kb ia W W' fun V V' => itS a3 ib kk Kb ia n V V' K

theorem itS_ok {a3 ib kk Kb ia : FR} : ∀ (n : ℕ) {W W' : FR} {K : FR → FR → Option A} {r : A}, itS a3 ib kk Kb ia n W W' K = some r → ∃ V V' : FR, K V V' = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ fa fb fk fA fB w w' : P → ℂ, HolF μ a3 fa → HolF μ ib (fun p => Complex.I * fb p) → HolF μ kk fk → HolF μ Kb fB → HolF μ ia (fun p => (fA p)⁻¹) → (∀ p, fA p ≠ 0) →
      HolF μ W w → HolF μ W' w' → (∀ p, RwS (fa p) (fb p ^ 2) (fk p) (fA p) (fB p) (w p) (w' p)) → HolF μ V w ∧ HolF μ V' w'
  | 0, W, W', K, r, h => ⟨W, W', h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ => ⟨h1, h2⟩⟩
  | n + 1, W, W', K, r, h => by
      obtain ⟨V, V', h, H1⟩ := stS_ok h
      obtain ⟨U, U', h, H2⟩ := itS_ok n h
      refine ⟨U, U', h, fun μ hμ fa fb fk fA fB w w' ha hb hk hB hi nA hW hW' R => ?_⟩
      obtain ⟨k1, k2⟩ := H1 μ hμ _ _ _ _ _ _ _ ha hb hk hB hi nA hW hW' R
      exact H2 μ hμ _ _ _ _ _ _ _ ha hb hk hB hi nA k1 k2 R

/-! ## the program -/

/-- rough size of a register -/
def rgh (x : FR) : ℕ := Nat.add (adf (cz x.a) (nat_lit 549755813888)) (adf (cz x.b) (nat_lit 549755813888))
/-- `x |w3| <= y |w2|`: sharpen in `w3` (no proof needed, only the speed depends on it) -/
def chA (x y w2 w3 : FR) : Bool := Nat.ble (Nat.shiftLeft (Nat.mul (rgh x) (rgh w3)) (Nat.add y.q w2.q)) (Nat.shiftLeft (Nat.mul (rgh y) (rgh w2)) (Nat.add x.q w3.q))

/-- **`n` steps of sharpening on the box `B`** from a register `W0` that holds `w2` -/
def wS (b2 b3 : Bool) (n : ℕ) (B : MBox) (W0 : FR) (K : FR → Option A) : Option A :=
  coF B.k1 B.i1 tF1 fun X => coF B.k2 B.i2 tF2 fun Y => coF B.k3 B.i3 tF3 fun s => mulF X X fun x => mulF Y Y fun y => mulF x x fun xx => mulF xx x fun x3 => mulF y y fun yy => mulF yy y fun y3 =>
    cstF 0 0 1 0 0 fun I => mulF x X fun bx => mulF I bx fun ix => mulF y Y fun by' => mulF I by' fun iy => mulF I s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
      invF (selF b2 kk kb) fun i2 => invF (selF b3 kk kb) fun i3 => linF kk (selF b2 kk kb) i3 W0 fun W3 =>
        bsel (chA x y W0 W3) (itS x3 iy kk (selF b3 kk kb) i2 n W0 W3 fun W2 _ => K W2) (itS y3 ix kk (selF b2 kk kb) i3 n W3 W0 fun _ W2 => K W2)

/-- **the true `w2` stays in the register** -/
theorem wS_ok {b2 b3 : Bool} {n : ℕ} {B : MBox} {W0 : FR} {K : FR → Option A} {r : A} (h : wS b2 b3 n B W0 K = some r) : ∃ W : FR, K W = some r ∧
    ∀ {P : Type} (π : P → Pnt) (w2 w3 : P → ℂ), HolF (fun p => (π p).mu) W0 w2 → (∀ p, RowL (kapP (B.S (π p)) ^ 2) (Kc b2 (B.S (π p))) (Kc b3 (B.S (π p))) (w2 p) (w3 p)) →
      (∀ p, RowC ((B.X (π p) ^ 2 : ℝ) : ℂ) ((B.Y (π p) ^ 2 : ℝ) : ℂ) (w2 p) (w3 p)) → HolF (fun p => (π p).mu) W w2 := by
  unfold wS at h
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
  cases hc : chA x y1 W0 W3 with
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
def wfS {A : Type} (b2 b3 : Bool) (n : ℕ) (B : MBox) (wf : (FR → Option A) → Option A) (K : FR → Option A) : Option A := wf fun W0 => wS b2 b3 n B W0 K

theorem wS_rg {A : Type} {b2 b3 : Bool} {P : Cnd} {B : MBox} {wf : (FR → Option A) → Option A} (h : RgOk b2 b3 P B wf) (n : ℕ) : RgOk b2 b3 P B (wfS b2 b3 n B wf) := by
  intro K r hr
  obtain ⟨W0, h1, H⟩ := h _ _ hr
  obtain ⟨W, h2, HW⟩ := wS_ok h1
  refine ⟨W, h2, fun p w2 w3 hL hC hP => ?_⟩
  exact HW (P := Unit) (fun _ => p) (fun _ => w2) (fun _ => w3) (fun _ => H p w2 w3 hL hC hP) (fun _ => hL) (fun _ => hC) ()

/-- the constant disc as a start register -/
def wD {A : Type} (D : Dsk) (K : FR → Option A) : Option A := cstF D.a1 D.a2 D.c1 D.c2 20 fun w => slkF w (Nat.add (Nat.shiftRight (Nat.shiftLeft D.r w.q) 20) 1) K

theorem wD_rg {A : Type} {b2 b3 : Bool} {D : Dsk} {B : MBox} : RgOk b2 b3 D.cnd B (wD (A := A) D) := by
  intro K r h
  unfold wD at h
  obtain ⟨w, h, H1⟩ := cstF_ok h
  obtain ⟨z, h, H2⟩ := slkF_ok h
  refine ⟨z, h, fun p w2 w3 _ _ hP => ?_⟩
  refine H2 (P := Unit) (fun _ => p.mu) (fun _ => p.mo) _ (fun _ => w2) (H1 _ fun _ => p.mo) (fun _ => ?_) ()
  have hD : ‖w2 - cstV D.a1 D.a2 D.c1 D.c2 20‖ ≤ (D.r : ℝ) / 2 ^ 20 := hP
  have e : ((Nat.add (Nat.shiftRight (Nat.shiftLeft D.r w.q) 20) 1 : ℕ) : ℝ) = ((D.r * 2 ^ w.q / 2 ^ 20 + 1 : ℕ) : ℝ) := by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
  rw [e]
  have d : (D.r : ℝ) / 2 ^ 20 * 2 ^ w.q ≤ ((D.r * 2 ^ w.q / 2 ^ 20 + 1 : ℕ) : ℝ) := by
    have : D.r * 2 ^ w.q < (D.r * 2 ^ w.q / 2 ^ 20 + 1) * 2 ^ 20 := by
      have := Nat.lt_div_mul_add (a := D.r * 2 ^ w.q) (b := 2 ^ 20) (by norm_num)
      rw [add_mul, one_mul]; exact this
    have h2 : ((D.r : ℝ) * 2 ^ w.q) < ((D.r * 2 ^ w.q / 2 ^ 20 + 1 : ℕ) : ℝ) * 2 ^ 20 := by exact_mod_cast this
    have p20 : (0 : ℝ) < 2 ^ 20 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ p20]; exact h2.le
  exact (mul_le_mul_of_nonneg_right hD (by positivity)).trans d

end K40W

#print axioms K40W.wS_rg
#print axioms K40W.wD_rg

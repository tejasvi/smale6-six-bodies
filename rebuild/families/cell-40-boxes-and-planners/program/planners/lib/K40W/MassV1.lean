import K40W.FltV3
import RGC.K40B.RootCountV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.MassV1` (k40Leaf1, 2026-12-23): the constants of a box of masses as registers

A box is dyadic in `X, Y, s` (`x = X ^ 2`, `y = Y ^ 2`): `X = (2 i1 + 1 + t1) / 2 ^ (k1 + 1)` and so on. From ONE register that holds `w2` the kernel makes, with bounds, the registers of
* `varsF`: `X, Y, s`; `rowF`: `w3` from the linear row; `aF`: `A2 = x^2 / w2^2`, `A3 = y^2 / w3^2` and their inverses; `letF`: a letter `r` with `r ^ 2 a = 1` and `r ^ 3`;
* `massF`: all together, `MR`; **`massF_ok`**: `MR.Ok`: every register holds its value at every point of the box, the letters `α_k = r_k ^ 3` satisfy `α_k ^ 2 a_k ^ 3 = 1`.
-/

namespace K40W.Flt

open PT PT.L35 RGC.K40B.Curve

/-! ## 1. boxes -/

/-- a dyadic box in `X, Y, s` -/
structure MBox where
  k1 : ℕ
  i1 : ℕ
  k2 : ℕ
  i2 : ℕ
  k3 : ℕ
  i3 : ℕ
deriving DecidableEq, Repr

/-- a coordinate -/
noncomputable def co (k i : ℕ) (t : ℝ) : ℝ := (2 * (i : ℝ) + 1 + t) / 2 ^ (k + 1)

noncomputable def MBox.X (B : MBox) (p : Pnt) : ℝ := co B.k1 B.i1 p.t1
noncomputable def MBox.Y (B : MBox) (p : Pnt) : ℝ := co B.k2 B.i2 p.t2
noncomputable def MBox.S (B : MBox) (p : Pnt) : ℝ := co B.k3 B.i3 p.t3

/-- `(X, Y, s)` lies in the box -/
def MBox.Mem (B : MBox) (X Y s : ℝ) : Prop :=
  ((B.i1 : ℝ) ≤ X * 2 ^ B.k1 ∧ X * 2 ^ B.k1 ≤ B.i1 + 1) ∧ ((B.i2 : ℝ) ≤ Y * 2 ^ B.k2 ∧ Y * 2 ^ B.k2 ≤ B.i2 + 1) ∧ ((B.i3 : ℝ) ≤ s * 2 ^ B.k3 ∧ s * 2 ^ B.k3 ≤ B.i3 + 1)

theorem co_of {k i : ℕ} {X : ℝ} (h0 : (i : ℝ) ≤ X * 2 ^ k) (h1 : X * 2 ^ k ≤ i + 1) : ∃ t : ℝ, |t| ≤ 1 ∧ X = co k i t := by
  refine ⟨X * 2 ^ (k + 1) - (2 * i + 1), ?_, ?_⟩
  · rw [abs_le, pow_succ]; constructor <;> nlinarith
  · unfold co
    have : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp; ring

/-- **every point of the box is a point `Pnt`**, for every `ζ` -/
theorem MBox.pnt {B : MBox} {X Y s : ℝ} (h : B.Mem X Y s) {z : ℂ} (hz : ‖z‖ ≤ 1) : ∃ p : Pnt, p.z = z ∧ X = B.X p ∧ Y = B.Y p ∧ s = B.S p := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := h
  obtain ⟨t1, h1, e1⟩ := co_of a1 a2
  obtain ⟨t2, h2, e2⟩ := co_of b1 b2
  obtain ⟨t3, h3, e3⟩ := co_of c1 c2
  exact ⟨⟨t1, t2, t3, z, h1, h2, h3, hz⟩, rfl, e1, e2, e3⟩

/-! ## 2. the pieces of the program -/

section Prg

variable {A : Type}

/-- a coordinate from its variable -/
def coF (k i : ℕ) (t : FR) (K : FR → Option A) : Option A := cstF (Nat.add (Nat.mul 2 i) 1) 0 0 0 (Nat.add k 1) fun c => addF c (shF t (Nat.add k 1)) K

theorem coF_ok {k i : ℕ} {t : FR} {K : FR → Option A} {r : A} (h : coF k i t K = some r) : ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ τ : P → ℝ, HolF μ t (fun p => (τ p : ℂ)) → HolF μ z (fun p => (co k i (τ p) : ℂ)) := by
  unfold coF at h
  obtain ⟨c, h, H1⟩ := cstF_ok h
  obtain ⟨z, h, H2⟩ := addF_ok h
  refine ⟨z, h, fun μ hμ τ ht => (H2 μ hμ _ _ (H1 μ hμ) (shF_ok ht (k + 1))).congr fun p => ?_⟩
  have e1 : cstV (Nat.add (Nat.mul 2 i) 1) 0 0 0 (Nat.add k 1) = (2 * (i : ℂ) + 1) / 2 ^ (k + 1) := by
    unfold cstV
    show ((((2 * i + 1 : ℕ) : ℤ) - (0 : ℕ) : ℤ) + ((((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ℂ) * Complex.I) / 2 ^ (k + 1) = _
    push_cast; ring
  rw [e1]
  unfold co
  push_cast
  have : (2 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- zero -/
def zeF : FR := natF 0 31
theorem zeF_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo y (μ p)) : HolF μ zeF (fun _ => 0) :=
  (natF_ok hμ (n := 0) (e := 31) (by decide +kernel) (by decide +kernel)).congr fun _ => Nat.cast_zero

/-- choice of a register -/
def selF (b : Bool) (u v : FR) : FR := @Bool.rec (fun _ => FR) v u b

/-- **`w3` from the linear row** `κ ^ 2 + w2 K2 + w3 K3 = 0`; also hands on nothing else -/
def rowF (b2 b3 : Bool) (s w : FR) (K : FR → Option A) : Option A :=
  cstF 0 0 1 0 0 fun I => mulF I s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
    invF (selF b3 kk kb) fun iK => mulF w (selF b2 kk kb) fun e1 => addF kk e1 fun e2 => mulF e2 iK fun e3 => subF zeF e3 K

theorem rowF_ok {b2 b3 : Bool} {s w : FR} {K : FR → Option A} {r : A} (h : rowF b2 b3 s w K = some r) : ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ (σ : P → ℝ) (w2 w3 : P → ℂ), HolF μ s (fun p => (σ p : ℂ)) → HolF μ w w2 →
      (∀ p, RowL (kapP (σ p) ^ 2) (Kc b2 (σ p)) (Kc b3 (σ p)) (w2 p) (w3 p)) → HolF μ z w3 := by
  unfold rowF at h
  obtain ⟨I, h, H0⟩ := cstF_ok h
  obtain ⟨iS, h, H1⟩ := mulF_ok h
  obtain ⟨kp, h, H2⟩ := addF_ok h
  obtain ⟨km, h, H3⟩ := subF_ok h
  obtain ⟨kk, h, H4⟩ := mulF_ok h
  obtain ⟨kb, h, H5⟩ := mulF_ok h
  obtain ⟨iK, h, H6⟩ := invF_ok h
  obtain ⟨e1, h, H7⟩ := mulF_ok h
  obtain ⟨e2, h, H8⟩ := addF_ok h
  obtain ⟨e3, h, H9⟩ := mulF_ok h
  obtain ⟨z, h, H10⟩ := subF_ok h
  refine ⟨z, h, fun μ hμ σ w2 w3 hs hw hr => ?_⟩
  have eI : cstV 0 0 1 0 0 = Complex.I := by unfold cstV; push_cast; ring
  have g1 := H1 μ hμ _ _ (H0 μ hμ) hs
  have g2 := H2 μ hμ _ _ (oneF_ok hμ) g1
  have g3 := H3 μ hμ _ _ (oneF_ok hμ) g1
  have g4 : HolF μ kk (fun p => kapP (σ p) ^ 2) := (H4 μ hμ _ _ g2 g2).congr fun p => by rw [eI]; unfold kapP; ring
  have g5 : HolF μ kb (fun p => kapM (σ p) ^ 2) := (H5 μ hμ _ _ g3 g3).congr fun p => by rw [eI]; unfold kapM; ring
  have sel (b : Bool) : HolF μ (selF b kk kb) (fun p => Kc b (σ p)) := by cases b; exacts [g5, g4]
  obtain ⟨n6, g6⟩ := H6 μ hμ _ (sel b3)
  have g7 := H7 μ hμ _ _ hw (sel b2)
  have g8 := H8 μ hμ _ _ g4 g7
  have g9 := H9 μ hμ _ _ g8 g6
  refine (H10 μ hμ _ _ (zeF_ok hμ) g9).congr fun p => ?_
  have k := hr p
  unfold RowL at k
  have n := n6 p
  have : kapP (σ p) ^ 2 + w2 p * Kc b2 (σ p) = -(w3 p * Kc b3 (σ p)) := by linear_combination k
  show 0 - (kapP (σ p) ^ 2 + w2 p * Kc b2 (σ p)) * (Kc b3 (σ p))⁻¹ = w3 p
  rw [this]; field_simp; ring

/-- **`A = x^2 / w^2` and its inverse**, from `x` and `w` -/
def aF (x w : FR) (K : FR → FR → Option A) : Option A :=
  invF w fun v => mulF x v fun r => mulF r r fun a => invF r fun s => mulF s s fun i => K a i

theorem aF_ok {x w : FR} {K : FR → FR → Option A} {r : A} (h : aF x w K = some r) : ∃ a i : FR, K a i = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ X W : P → ℂ, HolF μ x X → HolF μ w W →
      (∀ p, X p ≠ 0) ∧ (∀ p, W p ≠ 0) ∧ HolF μ a (fun p => X p ^ 2 / W p ^ 2) ∧ HolF μ i (fun p => (X p ^ 2 / W p ^ 2)⁻¹) := by
  unfold aF at h
  obtain ⟨v, h, H1⟩ := invF_ok h
  obtain ⟨q, h, H2⟩ := mulF_ok h
  obtain ⟨a, h, H3⟩ := mulF_ok h
  obtain ⟨s, h, H4⟩ := invF_ok h
  obtain ⟨i, h, H5⟩ := mulF_ok h
  refine ⟨a, i, h, fun μ hμ X W hx hw => ?_⟩
  obtain ⟨n1, g1⟩ := H1 μ hμ _ hw
  have g2 := H2 μ hμ _ _ hx g1
  have g3 := H3 μ hμ _ _ g2 g2
  obtain ⟨n4, g4⟩ := H4 μ hμ _ g2
  have g5 := H5 μ hμ _ _ g4 g4
  have nX (p) : X p ≠ 0 := fun h0 => n4 p (by rw [h0, zero_mul])
  refine ⟨nX, n1, g3.congr fun p => ?_, g5.congr fun p => ?_⟩
  · have := n1 p; field_simp
  · have := n1 p; have := nX p; field_simp

/-- **a letter**: `r` with `r ^ 2 a = 1`, the register of `r ^ 3` -/
def letF (a : FR) (K : FR → Option A) : Option A := isqF a fun r => mulF r r fun q => mulF q r K

theorem letF_ok {a : FR} {K : FR → Option A} {r : A} (h : letF a K = some r) : ∃ (z : FR) (g : ℂ → ℂ), K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, HolF μ a f → (∀ p, g (f p) ^ 2 * f p = 1) ∧ HolF μ z (fun p => g (f p) ^ 3) := by
  unfold letF at h
  obtain ⟨q, g, h, H1⟩ := isqF_ok h
  obtain ⟨q2, h, H2⟩ := mulF_ok h
  obtain ⟨z, h, H3⟩ := mulF_ok h
  refine ⟨z, g, h, fun μ hμ f hf => ?_⟩
  obtain ⟨hw, g1⟩ := H1 μ hμ _ hf
  exact ⟨hw, (H3 μ hμ _ _ (H2 μ hμ _ _ g1 g1) g1).congr fun p => by ring⟩

/-! ## 3. all constants -/

/-- the registers of a mass box, for one solution `w2` -/
structure MR where
  x : FR
  y : FR
  w3 : FR
  A2 : FR
  A3 : FR
  i2 : FR
  i3 : FR
  a1 : FR
  a2 : FR
  a3 : FR
  l1 : FR
  l2 : FR
  l3 : FR
  g2 : FR
  g3 : FR
  k2 : FR
  k3 : FR

/-- **what the registers hold**: `l_k = α_k = r_k ^ 3`, `g_k = A_k α_k`, `k_k = m_k / A_k ^ 2` -/
structure MR.Ok {P : Type} (μ : P → ℕ → ℂ) (R : MR) (X Y : P → ℝ) (w2 w3 r1 r2 r3 : P → ℂ) : Prop where
  hx : HolF μ R.x (fun p => ((X p ^ 2 : ℝ) : ℂ))
  hy : HolF μ R.y (fun p => ((Y p ^ 2 : ℝ) : ℂ))
  hw3 : HolF μ R.w3 w3
  hA2 : HolF μ R.A2 (fun p => ((X p ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2)
  hA3 : HolF μ R.A3 (fun p => ((Y p ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2)
  hi2 : HolF μ R.i2 (fun p => (((X p ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2)⁻¹)
  hi3 : HolF μ R.i3 (fun p => (((Y p ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2)⁻¹)
  ha1 : HolF μ R.a1 (fun p => ((X p ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2 - ((Y p ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2)
  ha2 : HolF μ R.a2 (fun p => ((Y p ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2 - 1)
  ha3 : HolF μ R.a3 (fun p => 1 - ((X p ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2)
  hl1 : HolF μ R.l1 (fun p => r1 p ^ 3)
  hl2 : HolF μ R.l2 (fun p => r2 p ^ 3)
  hl3 : HolF μ R.l3 (fun p => r3 p ^ 3)
  hg2 : HolF μ R.g2 (fun p => ((X p ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2 * r2 p ^ 3)
  hg3 : HolF μ R.g3 (fun p => ((Y p ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2 * r3 p ^ 3)
  hk2 : HolF μ R.k2 (fun p => ((X p ^ 2 : ℝ) : ℂ) * (((X p ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2)⁻¹ ^ 2)
  hk3 : HolF μ R.k3 (fun p => ((Y p ^ 2 : ℝ) : ℂ) * (((Y p ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2)⁻¹ ^ 2)
  he1 : ∀ p, r1 p ^ 2 * (((X p ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2 - ((Y p ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2) = 1
  he2 : ∀ p, r2 p ^ 2 * (((Y p ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2 - 1) = 1
  he3 : ∀ p, r3 p ^ 2 * (1 - ((X p ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2) = 1
  nX : ∀ p, X p ≠ 0
  nY : ∀ p, Y p ≠ 0
  nw2 : ∀ p, w2 p ≠ 0
  nw3 : ∀ p, w3 p ≠ 0

/-- **the constants of a box of masses** from a register of `w2` -/
def massF (B : MBox) (b2 b3 : Bool) (w : FR) (K : MR → Option A) : Option A :=
  coF B.k1 B.i1 tF1 fun X => coF B.k2 B.i2 tF2 fun Y => coF B.k3 B.i3 tF3 fun s => rowF b2 b3 s w fun w3 =>
    mulF X X fun x => mulF Y Y fun y => aF x w fun A2 i2 => aF y w3 fun A3 i3 =>
      subF A2 A3 fun a1 => subF A3 oneF fun a2 => subF oneF A2 fun a3 => letF a1 fun l1 => letF a2 fun l2 => letF a3 fun l3 =>
        mulF A2 l2 fun g2 => mulF A3 l3 fun g3 => mulF i2 i2 fun j2 => mulF x j2 fun k2 => mulF i3 i3 fun j3 => mulF y j3 fun k3 =>
          K ⟨x, y, w3, A2, A3, i2, i3, a1, a2, a3, l1, l2, l3, g2, g3, k2, k3⟩

/-- **the registers hold their values at every point of the box**; the letters are functions `g1, g2, g3` of the values `a_k`, so they do not depend on `ζ` -/
theorem massF_ok {B : MBox} {b2 b3 : Bool} {w : FR} {K : MR → Option A} {r : A} (h : massF B b2 b3 w K = some r) : ∃ (R : MR) (γ1 γ2 γ3 : ℂ → ℂ), K R = some r ∧
    ∀ {P : Type} (π : P → Pnt) (w2 w3 : P → ℂ), HolF (fun p => (π p).mu) w w2 → (∀ p, RowL (kapP (B.S (π p)) ^ 2) (Kc b2 (B.S (π p))) (Kc b3 (B.S (π p))) (w2 p) (w3 p)) →
      R.Ok (fun p => (π p).mu) (fun p => B.X (π p)) (fun p => B.Y (π p)) w2 w3 (fun p => γ1 (((B.X (π p) ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2 - ((B.Y (π p) ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2))
        (fun p => γ2 (((B.Y (π p) ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2 - 1)) (fun p => γ3 (1 - ((B.X (π p) ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2)) := by
  unfold massF at h
  obtain ⟨X, h, HX⟩ := coF_ok h
  obtain ⟨Y, h, HY⟩ := coF_ok h
  obtain ⟨s, h, HS⟩ := coF_ok h
  obtain ⟨z3, h, H3⟩ := rowF_ok h
  obtain ⟨x, h, Hx⟩ := mulF_ok h
  obtain ⟨y, h, Hy⟩ := mulF_ok h
  obtain ⟨A2, i2, h, HA2⟩ := aF_ok h
  obtain ⟨A3, i3, h, HA3⟩ := aF_ok h
  obtain ⟨a1, h, Ha1⟩ := subF_ok h
  obtain ⟨a2, h, Ha2⟩ := subF_ok h
  obtain ⟨a3, h, Ha3⟩ := subF_ok h
  obtain ⟨l1, γ1, h, Hl1⟩ := letF_ok h
  obtain ⟨l2, γ2, h, Hl2⟩ := letF_ok h
  obtain ⟨l3, γ3, h, Hl3⟩ := letF_ok h
  obtain ⟨g2, h, Hg2⟩ := mulF_ok h
  obtain ⟨g3, h, Hg3⟩ := mulF_ok h
  obtain ⟨j2, h, Hj2⟩ := mulF_ok h
  obtain ⟨k2, h, Hk2⟩ := mulF_ok h
  obtain ⟨j3, h, Hj3⟩ := mulF_ok h
  obtain ⟨k3, h, Hk3⟩ := mulF_ok h
  refine ⟨_, γ1, γ2, γ3, h, fun π w2 w3 hw hr => ?_⟩
  have hμ (p) : Mo L35.y (π p).mu := (π p).mo
  have c1 := HX _ hμ _ (tF1_ok π)
  have c2 := HY _ hμ _ (tF2_ok π)
  have c3 := HS _ hμ _ (tF3_ok π)
  have d3 := H3 _ hμ (fun p => B.S (π p)) w2 w3 c3 hw hr
  have dx : HolF (fun p => (π p).mu) x (fun p => ((B.X (π p) ^ 2 : ℝ) : ℂ)) := (Hx _ hμ _ _ c1 c1).congr fun p => by unfold MBox.X; push_cast; ring
  have dy : HolF (fun p => (π p).mu) y (fun p => ((B.Y (π p) ^ 2 : ℝ) : ℂ)) := (Hy _ hμ _ _ c2 c2).congr fun p => by unfold MBox.Y; push_cast; ring
  obtain ⟨nx, n2, dA2, di2⟩ := HA2 _ hμ _ _ dx hw
  obtain ⟨ny, n3, dA3, di3⟩ := HA3 _ hμ _ _ dy d3
  have da1 := Ha1 _ hμ _ _ dA2 dA3
  have da2 := Ha2 _ hμ _ _ dA3 (oneF_ok hμ)
  have da3 := Ha3 _ hμ _ _ (oneF_ok hμ) dA2
  obtain ⟨e1, dl1⟩ := Hl1 _ hμ _ da1
  obtain ⟨e2, dl2⟩ := Hl2 _ hμ _ da2
  obtain ⟨e3, dl3⟩ := Hl3 _ hμ _ da3
  have dg2 := Hg2 _ hμ _ _ dA2 dl2
  have dg3 := Hg3 _ hμ _ _ dA3 dl3
  have dj2 := Hj2 _ hμ _ _ di2 di2
  have dk2 := Hk2 _ hμ _ _ dx dj2
  have dj3 := Hj3 _ hμ _ _ di3 di3
  have dk3 := Hk3 _ hμ _ _ dy dj3
  refine ⟨dx, dy, d3, dA2, dA3, di2, di3, da1, da2, da3, dl1, dl2, dl3, dg2, dg3, dk2.congr fun p => by ring, dk3.congr fun p => by ring, e1, e2, e3, fun p h0 => nx p ?_, fun p h0 => ny p ?_, n2, n3⟩
  · rw [h0]; norm_num
  · rw [h0]; norm_num

end Prg

end K40W.Flt

import K40W.MassV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.MassV2` (k40Leaf1, 2026-12-23): all constants of a mass box for the cubic chart, tests T1 and T2, for all six charts at once

From one register of `w2`. Four inverses, three letters, products. Bodies 1, 2, 3 with masses `1, x, y`, weights `1, w2, w3`, `A = (1, A2, A3)`, `A2 = x^2 / w2^2`, `A3 = y^2 / w3^2`, `z_k = w_k / m_k`,
`a1 = A2 - A3`, `a2 = A3 - 1`, `a3 = 1 - A2`, letters `α_k ^ 2 a_k ^ 3 = 1`.
* `MW`: the values at one point (constant in `ζ`), `MR2`: the registers, `MR2.Ok`;
* `q_ki = α_k A_k A_i` (relation), `c_ki = m_i a_l / A_k`, `u_k = z_k / A_k`, `n_k = m_k A_k`, `e_k = 1 / n_k`, `f_kj = u_k / n_j`, `A23 = A2 A3`, `v_k = i α_k` (`{i, k, l} = {1, 2, 3}`);
* **`massG`**, **`massG_ok`**.
-/

namespace K40W.Flt

open PT PT.L35 RGC.K40B.Curve

/-- the values at a point: `x, y`, the solution `w2, w3`, the letters `r_k` with `r_k ^ 2 a_k = 1` -/
structure MW where
  x : ℂ
  y : ℂ
  w2 : ℂ
  w3 : ℂ
  r1 : ℂ
  r2 : ℂ
  r3 : ℂ

namespace MW
noncomputable def A2 (v : MW) : ℂ := v.x ^ 2 / v.w2 ^ 2
noncomputable def A3 (v : MW) : ℂ := v.y ^ 2 / v.w3 ^ 2
noncomputable def z2 (v : MW) : ℂ := v.w2 / v.x
noncomputable def z3 (v : MW) : ℂ := v.w3 / v.y

/-- the letters belong to the differences, nothing is 0 -/
structure Good (v : MW) : Prop where
  h1 : v.r1 ^ 2 * (v.A2 - v.A3) = 1
  h2 : v.r2 ^ 2 * (v.A3 - 1) = 1
  h3 : v.r3 ^ 2 * (1 - v.A2) = 1
  nx : v.x ≠ 0
  ny : v.y ≠ 0
  n2 : v.w2 ≠ 0
  n3 : v.w3 ≠ 0
end MW

/-- the registers -/
structure MR2 where
  w2 : FR
  w3 : FR
  j2 : FR
  j3 : FR
  A2 : FR
  A3 : FR
  i2 : FR
  i3 : FR
  z2 : FR
  z3 : FR
  u2 : FR
  u3 : FR
  a1 : FR
  a2 : FR
  a3 : FR
  l1 : FR
  l2 : FR
  l3 : FR
  v1 : FR
  v2 : FR
  v3 : FR
  n2 : FR
  n3 : FR
  q12 : FR
  q13 : FR
  q21 : FR
  q23 : FR
  q31 : FR
  q32 : FR
  c12 : FR
  c13 : FR
  c21 : FR
  c23 : FR
  c31 : FR
  c32 : FR
  A23 : FR
  e2 : FR
  e3 : FR
  f23 : FR
  f32 : FR

/-- **what the registers hold** -/
structure MR2.Ok {P : Type} (μ : P → ℕ → ℂ) (R : MR2) (v : MW) : Prop where
  good : v.Good
  hw2 : HolF μ R.w2 (fun _ => v.w2)
  hw3 : HolF μ R.w3 (fun _ => v.w3)
  hj2 : HolF μ R.j2 (fun _ => v.w2⁻¹)
  hj3 : HolF μ R.j3 (fun _ => v.w3⁻¹)
  hA2 : HolF μ R.A2 (fun _ => v.A2)
  hA3 : HolF μ R.A3 (fun _ => v.A3)
  hi2 : HolF μ R.i2 (fun _ => v.A2⁻¹)
  hi3 : HolF μ R.i3 (fun _ => v.A3⁻¹)
  hz2 : HolF μ R.z2 (fun _ => v.z2)
  hz3 : HolF μ R.z3 (fun _ => v.z3)
  hu2 : HolF μ R.u2 (fun _ => v.z2 * v.A2⁻¹)
  hu3 : HolF μ R.u3 (fun _ => v.z3 * v.A3⁻¹)
  ha1 : HolF μ R.a1 (fun _ => v.A2 - v.A3)
  ha2 : HolF μ R.a2 (fun _ => v.A3 - 1)
  ha3 : HolF μ R.a3 (fun _ => 1 - v.A2)
  hl1 : HolF μ R.l1 (fun _ => v.r1 ^ 3)
  hl2 : HolF μ R.l2 (fun _ => v.r2 ^ 3)
  hl3 : HolF μ R.l3 (fun _ => v.r3 ^ 3)
  hv1 : HolF μ R.v1 (fun _ => Complex.I * v.r1 ^ 3)
  hv2 : HolF μ R.v2 (fun _ => Complex.I * v.r2 ^ 3)
  hv3 : HolF μ R.v3 (fun _ => Complex.I * v.r3 ^ 3)
  hn2 : HolF μ R.n2 (fun _ => v.x * v.A2)
  hn3 : HolF μ R.n3 (fun _ => v.y * v.A3)
  hq12 : HolF μ R.q12 (fun _ => v.r1 ^ 3 * v.A2)
  hq13 : HolF μ R.q13 (fun _ => v.r1 ^ 3 * v.A3)
  hq21 : HolF μ R.q21 (fun _ => v.r2 ^ 3 * v.A2)
  hq23 : HolF μ R.q23 (fun _ => v.r2 ^ 3 * v.A2 * v.A3)
  hq31 : HolF μ R.q31 (fun _ => v.r3 ^ 3 * v.A3)
  hq32 : HolF μ R.q32 (fun _ => v.r3 ^ 3 * v.A3 * v.A2)
  hc12 : HolF μ R.c12 (fun _ => v.x * (1 - v.A2))
  hc13 : HolF μ R.c13 (fun _ => v.y * (v.A3 - 1))
  hc21 : HolF μ R.c21 (fun _ => (1 - v.A2) * v.A2⁻¹)
  hc23 : HolF μ R.c23 (fun _ => v.y * (v.A2 - v.A3) * v.A2⁻¹)
  hc31 : HolF μ R.c31 (fun _ => (v.A3 - 1) * v.A3⁻¹)
  hc32 : HolF μ R.c32 (fun _ => v.x * (v.A2 - v.A3) * v.A3⁻¹)
  hA23 : HolF μ R.A23 (fun _ => v.A2 * v.A3)
  he2 : HolF μ R.e2 (fun _ => v.x⁻¹ * v.A2⁻¹)
  he3 : HolF μ R.e3 (fun _ => v.y⁻¹ * v.A3⁻¹)
  hf23 : HolF μ R.f23 (fun _ => v.z2 * v.A2⁻¹ * (v.y⁻¹ * v.A3⁻¹))
  hf32 : HolF μ R.f32 (fun _ => v.z3 * v.A3⁻¹ * (v.x⁻¹ * v.A2⁻¹))

section Prg

variable {A : Type}

/-- the number `i` -/
def iF : FR := ⟨0, Nat.shiftLeft 1 31, Nat.shiftLeft 1 31, 31⟩

theorem iF_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo L35.y (μ p)) : HolF μ iF (fun _ => Complex.I) := by
  intro p
  refine ⟨?_, by decide +kernel⟩
  have hN : 0x7fffffffffffffff < NN0 := by decide +kernel
  have r := Rg.cst (hμ p) (q := 31) 0 (2 ^ 31 : ℤ) (a := 0) (b := Nat.shiftLeft 1 31) (n := Nat.shiftLeft 1 31) (by rw [yN]; omega) (by rw [yN]; exact (show Nat.shiftLeft 1 31 ≤ 0x7fffffffffffffff by decide).trans_lt (by omega)) (Int.ModEq.refl _)
    (by exact Int.ModEq.refl _) (by decide) (by decide)
  have e2 : (((0 : ℤ) : ℂ) + (((2 ^ 31 : ℤ)) : ℂ) * Complex.I) / 2 ^ 31 = Complex.I := by
    push_cast
    have : (2 : ℂ) ^ 31 ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp; ring
  rw [e2] at r
  exact r

/-- the four numbers `w, 1/w, A, 1/A, z` of one light body from `m` and `w` -/
def bodF (m im w : FR) (K : FR → FR → FR → FR → FR → Option A) : Option A :=
  invF w fun j => mulF m j fun r => mulF r r fun a => mulF w im fun z => mulF z z fun i => mulF z i fun u => K j a i z u

theorem bodF_ok {m im w : FR} {K : FR → FR → FR → FR → FR → Option A} {r : A} (h : bodF m im w K = some r) : ∃ j a i z u : FR, K j a i z u = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ M W : ℂ, M ≠ 0 → HolF μ m (fun _ => M) → HolF μ im (fun _ => M⁻¹) → HolF μ w (fun _ => W) → (∀ _ : P, W ≠ 0) ∧
      HolF μ j (fun _ => W⁻¹) ∧ HolF μ a (fun _ => M ^ 2 / W ^ 2) ∧ HolF μ i (fun _ => (M ^ 2 / W ^ 2)⁻¹) ∧ HolF μ z (fun _ => W / M) ∧ HolF μ u (fun _ => W / M * (M ^ 2 / W ^ 2)⁻¹) := by
  unfold bodF at h
  obtain ⟨j, h, H1⟩ := invF_ok h
  obtain ⟨q, h, H2⟩ := mulF_ok h
  obtain ⟨a, h, H3⟩ := mulF_ok h
  obtain ⟨z, h, H4⟩ := mulF_ok h
  obtain ⟨i, h, H5⟩ := mulF_ok h
  obtain ⟨u, h, H6⟩ := mulF_ok h
  refine ⟨j, a, i, z, u, h, fun μ hμ M W hM hm him hw => ?_⟩
  obtain ⟨n1, g1⟩ := H1 μ hμ _ hw
  have g2 := H2 μ hμ _ _ hm g1
  have g3 := H3 μ hμ _ _ g2 g2
  have g4 := H4 μ hμ _ _ hw him
  have g5 := H5 μ hμ _ _ g4 g4
  have g6 := H6 μ hμ _ _ g4 g5
  refine ⟨n1, g1, g3.congr fun p => ?_, g5.congr fun p => ?_, g4.congr fun p => ?_, g6.congr fun p => ?_⟩
  · have := n1 p; field_simp
  · have := n1 p; field_simp
  · rw [div_eq_mul_inv]
  · have := n1 p; field_simp

/-- **all constants of a mass box** -/
def massG (B : MBox) (b2 b3 : Bool) (w : FR) (K : MR2 → Option A) : Option A :=
  coF B.k1 B.i1 tF1 fun X => coF B.k2 B.i2 tF2 fun Y => coF B.k3 B.i3 tF3 fun s => rowF b2 b3 s w fun w3 => mulF X X fun x => mulF Y Y fun y => invF x fun ix => invF y fun iy =>
    bodF x ix w fun j2 A2 i2 z2 u2 => bodF y iy w3 fun j3 A3 i3 z3 u3 => subF A2 A3 fun a1 => subF A3 oneF fun a2 => subF oneF A2 fun a3 => letF a1 fun l1 => letF a2 fun l2 => letF a3 fun l3 =>
      mulF iF l1 fun v1 => mulF iF l2 fun v2 => mulF iF l3 fun v3 => mulF x A2 fun n2 => mulF y A3 fun n3 =>
        mulF l1 A2 fun q12 => mulF l1 A3 fun q13 => mulF l2 A2 fun q21 => mulF q21 A3 fun q23 => mulF l3 A3 fun q31 => mulF q31 A2 fun q32 =>
          mulF x a3 fun c12 => mulF y a2 fun c13 => mulF a3 i2 fun c21 => mulF y a1 fun e1 => mulF e1 i2 fun c23 => mulF a2 i3 fun c31 => mulF x a1 fun e2 => mulF e2 i3 fun c32 =>
            mulF A2 A3 fun A23 => mulF ix i2 fun g2 => mulF iy i3 fun g3 => mulF u2 g3 fun f23 => mulF u3 g2 fun f32 =>
              K ⟨w, w3, j2, j3, A2, A3, i2, i3, z2, z3, u2, u3, a1, a2, a3, l1, l2, l3, v1, v2, v3, n2, n3, q12, q13, q21, q23, q31, q32, c12, c13, c21, c23, c31, c32, A23, g2, g3, f23, f32⟩

/-- the point of the box with free `ζ` -/
def fre (p0 : Pnt) (z : {z : ℂ // ‖z‖ ≤ 1}) : Pnt := ⟨p0.t1, p0.t2, p0.t3, z.1, p0.h1, p0.h2, p0.h3, z.2⟩

/-- **the registers hold their values at every point of the box, for every `ζ`** -/
theorem massG_ok {B : MBox} {b2 b3 : Bool} {w : FR} {K : MR2 → Option A} {r : A} (h : massG B b2 b3 w K = some r) : ∃ (R : MR2) (γ1 γ2 γ3 : ℂ → ℂ), K R = some r ∧
    ∀ (p0 : Pnt) (w2 w3 : ℂ), HolF (fun z => (fre p0 z).mu) w (fun _ => w2) → RowL (kapP (B.S p0) ^ 2) (Kc b2 (B.S p0)) (Kc b3 (B.S p0)) w2 w3 →
      ∀ v : MW, v = ⟨((B.X p0 ^ 2 : ℝ) : ℂ), ((B.Y p0 ^ 2 : ℝ) : ℂ), w2, w3, γ1 (((B.X p0 ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2 - ((B.Y p0 ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2), γ2 (((B.Y p0 ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2 - 1),
        γ3 (1 - ((B.X p0 ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2)⟩ → R.Ok (fun z => (fre p0 z).mu) v := by
  unfold massG at h
  obtain ⟨X, h, HX⟩ := coF_ok h
  obtain ⟨Y, h, HY⟩ := coF_ok h
  obtain ⟨s, h, HS⟩ := coF_ok h
  obtain ⟨z3', h, H3⟩ := rowF_ok h
  obtain ⟨x, h, Hx⟩ := mulF_ok h
  obtain ⟨y, h, Hy⟩ := mulF_ok h
  obtain ⟨ix, h, Hix⟩ := invF_ok h
  obtain ⟨iy, h, Hiy⟩ := invF_ok h
  obtain ⟨j2, A2, i2, z2, u2, h, HB2⟩ := bodF_ok h
  obtain ⟨j3, A3, i3, z3, u3, h, HB3⟩ := bodF_ok h
  obtain ⟨a1, h, Ha1⟩ := subF_ok h
  obtain ⟨a2, h, Ha2⟩ := subF_ok h
  obtain ⟨a3, h, Ha3⟩ := subF_ok h
  obtain ⟨l1, γ1, h, Hl1⟩ := letF_ok h
  obtain ⟨l2, γ2, h, Hl2⟩ := letF_ok h
  obtain ⟨l3, γ3, h, Hl3⟩ := letF_ok h
  obtain ⟨v1, h, Hv1⟩ := mulF_ok h
  obtain ⟨v2, h, Hv2⟩ := mulF_ok h
  obtain ⟨v3, h, Hv3⟩ := mulF_ok h
  obtain ⟨n2, h, Hn2⟩ := mulF_ok h
  obtain ⟨n3, h, Hn3⟩ := mulF_ok h
  obtain ⟨q12, h, Hq12⟩ := mulF_ok h
  obtain ⟨q13, h, Hq13⟩ := mulF_ok h
  obtain ⟨q21, h, Hq21⟩ := mulF_ok h
  obtain ⟨q23, h, Hq23⟩ := mulF_ok h
  obtain ⟨q31, h, Hq31⟩ := mulF_ok h
  obtain ⟨q32, h, Hq32⟩ := mulF_ok h
  obtain ⟨c12, h, Hc12⟩ := mulF_ok h
  obtain ⟨c13, h, Hc13⟩ := mulF_ok h
  obtain ⟨c21, h, Hc21⟩ := mulF_ok h
  obtain ⟨e1, h, He1⟩ := mulF_ok h
  obtain ⟨c23, h, Hc23⟩ := mulF_ok h
  obtain ⟨c31, h, Hc31⟩ := mulF_ok h
  obtain ⟨e2, h, He2⟩ := mulF_ok h
  obtain ⟨c32, h, Hc32⟩ := mulF_ok h
  obtain ⟨A23, h, HA23⟩ := mulF_ok h
  obtain ⟨g2, h, Hg2⟩ := mulF_ok h
  obtain ⟨g3, h, Hg3⟩ := mulF_ok h
  obtain ⟨f23, h, Hf23⟩ := mulF_ok h
  obtain ⟨f32, h, Hf32⟩ := mulF_ok h
  refine ⟨_, γ1, γ2, γ3, h, fun p0 w2 w3 hw hr v hv => ?_⟩
  obtain ⟨π, hπ⟩ : ∃ π, π = fre p0 := ⟨_, rfl⟩
  rw [← hπ] at hw ⊢
  have hμ (z) : Mo L35.y (π z).mu := (π z).mo
  have z0 : {z : ℂ // ‖z‖ ≤ 1} := ⟨0, by simp⟩
  have eX (z) : co B.k1 B.i1 (π z).t1 = B.X p0 := by rw [hπ]; rfl
  have eY (z) : co B.k2 B.i2 (π z).t2 = B.Y p0 := by rw [hπ]; rfl
  have eS (z) : co B.k3 B.i3 (π z).t3 = B.S p0 := by rw [hπ]; rfl
  have c1 := (HX _ hμ _ (tF1_ok π)).congr (g := fun _ => ((B.X p0 : ℝ) : ℂ)) fun z => by rw [eX]
  have c2 := (HY _ hμ _ (tF2_ok π)).congr (g := fun _ => ((B.Y p0 : ℝ) : ℂ)) fun z => by rw [eY]
  have c3 := (HS _ hμ _ (tF3_ok π)).congr (g := fun _ => ((B.S p0 : ℝ) : ℂ)) fun z => by rw [eS]
  have d3 := H3 _ hμ (fun _ => B.S p0) (fun _ => w2) (fun _ => w3) c3 hw (fun _ => hr)
  have dx := (Hx _ hμ _ _ c1 c1).congr (g := fun _ => ((B.X p0 ^ 2 : ℝ) : ℂ)) fun p => by push_cast; ring
  have dy := (Hy _ hμ _ _ c2 c2).congr (g := fun _ => ((B.Y p0 ^ 2 : ℝ) : ℂ)) fun p => by push_cast; ring
  obtain ⟨xx, hxx⟩ : ∃ xx, xx = ((B.X p0 ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨yy, hyy⟩ : ∃ yy, yy = ((B.Y p0 ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hxx, ← hyy] at hv
  rw [← hxx] at dx
  rw [← hyy] at dy
  obtain ⟨nx, gx⟩ := Hix _ hμ _ dx
  obtain ⟨ny, gy⟩ := Hiy _ hμ _ dy
  obtain ⟨m2, k1, k2, k3, k4, k5⟩ := HB2 _ hμ _ _ (nx z0) dx gx hw
  obtain ⟨m3, k1', k2', k3', k4', k5'⟩ := HB3 _ hμ _ _ (ny z0) dy gy d3
  have da1 := Ha1 _ hμ _ _ k2 k2'
  have da2 := Ha2 _ hμ _ _ k2' (oneF_ok hμ)
  have da3 := Ha3 _ hμ _ _ (oneF_ok hμ) k2
  obtain ⟨e1', dl1⟩ := Hl1 _ hμ _ da1
  obtain ⟨e2', dl2⟩ := Hl2 _ hμ _ da2
  obtain ⟨e3', dl3⟩ := Hl3 _ hμ _ da3
  subst hv
  exact ⟨⟨e1' z0, e2' z0, e3' z0, nx z0, ny z0, m2 z0, m3 z0⟩, hw, d3, k1, k1', k2, k2', k3, k3', k4, k4', k5, k5', da1, da2, da3, dl1, dl2, dl3, Hv1 _ hμ _ _ (iF_ok hμ) dl1, Hv2 _ hμ _ _ (iF_ok hμ) dl2, Hv3 _ hμ _ _ (iF_ok hμ) dl3,
    Hn2 _ hμ _ _ dx k2, Hn3 _ hμ _ _ dy k2', Hq12 _ hμ _ _ dl1 k2, Hq13 _ hμ _ _ dl1 k2', Hq21 _ hμ _ _ dl2 k2, Hq23 _ hμ _ _ (Hq21 _ hμ _ _ dl2 k2) k2', Hq31 _ hμ _ _ dl3 k2', Hq32 _ hμ _ _ (Hq31 _ hμ _ _ dl3 k2') k2,
    Hc12 _ hμ _ _ dx da3, Hc13 _ hμ _ _ dy da2, Hc21 _ hμ _ _ da3 k3, Hc23 _ hμ _ _ (He1 _ hμ _ _ dy da1) k3, Hc31 _ hμ _ _ da2 k3', Hc32 _ hμ _ _ (He2 _ hμ _ _ dx da1) k3',
    HA23 _ hμ _ _ k2 k2', Hg2 _ hμ _ _ gx k3, Hg3 _ hμ _ _ gy k3', Hf23 _ hμ _ _ k5 (Hg3 _ hμ _ _ gy k3'), Hf32 _ hμ _ _ k5' (Hg2 _ hμ _ _ gx k3)⟩

end Prg

end K40W.Flt

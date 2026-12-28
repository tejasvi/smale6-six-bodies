import K40W.FilV3
import K40W.FoldLV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FilV4` (k40Leaf1, 2026-12-23): the FOLD test in the registers of a node

`jC = R_1 F_2 - R_2 F_1` (`K40W.FoldLV2`) in two directions: 1 = six times the derivative along the mass parameter, with `u`, `v` scaled so that the cubic stays; 2 = along the cubic.
* `Ho`: a register holds a number at one point; `mulH`, `addH`, ..: the operations in this form;
* `FB`, `fbG`: the numbers of a box; `FC`, `fcG`: the numbers of a chart; `PR`, `polF`: the polynomials of a node; `DR`, `dir1F`, `dir2F`: the two directions; `dirF`: relation and light mass along a direction, by letters;
* `nzF`: the number is not 0; `folF`: the test for the classes that are alive; **`folF_ok`**.
-/

namespace K40W.Flt

open PT PT.L35 PT.T1b K40F K40COV

variable {A : Type}

/-! ## operations at one point -/

/-- the register `x` holds the number `z` at the point `μ` -/
def Ho (μ : ℕ → ℂ) (x : FR) (z : ℂ) : Prop := HolF (fun _ : Unit => μ) x (fun _ => z)

section Ops

variable {k : FR → Option A} {r : A} {x x' : FR}

theorem Ho.cg {μ : ℕ → ℂ} {a b : ℂ} (h : Ho μ x a) (e : a = b) : Ho μ x b := e ▸ h
theorem mulH (h : mulF x x' k = some r) : ∃ z : FR, k z = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a b : ℂ}, Ho μ x a → Ho μ x' b → Ho μ z (a * b) := by
  obtain ⟨z, h, H⟩ := mulF_ok h; exact ⟨z, h, fun hμ _ _ ha hb => H _ (fun _ => hμ) _ _ ha hb⟩
theorem addH (h : addF x x' k = some r) : ∃ z : FR, k z = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a b : ℂ}, Ho μ x a → Ho μ x' b → Ho μ z (a + b) := by
  obtain ⟨z, h, H⟩ := addF_ok h; exact ⟨z, h, fun hμ _ _ ha hb => H _ (fun _ => hμ) _ _ ha hb⟩
theorem subH (h : subF x x' k = some r) : ∃ z : FR, k z = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a b : ℂ}, Ho μ x a → Ho μ x' b → Ho μ z (a - b) := by
  obtain ⟨z, h, H⟩ := subF_ok h; exact ⟨z, h, fun hμ _ _ ha hb => H _ (fun _ => hμ) _ _ ha hb⟩
theorem invH (h : invF x k = some r) : ∃ z : FR, k z = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a : ℂ}, Ho μ x a → a ≠ 0 ∧ Ho μ z a⁻¹ := by
  obtain ⟨z, h, H⟩ := invF_ok h; exact ⟨z, h, fun hμ _ ha => ⟨(H _ (fun _ => hμ) _ ha).1 (), (H _ (fun _ => hμ) _ ha).2⟩⟩
theorem ngH {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {a : ℂ} (h : Ho μ x a) : Ho μ (ngF x) (-a) := ngF_ok (fun _ => hμ) h
theorem oneH {μ : ℕ → ℂ} (hμ : Mo L35.y μ) : Ho μ oneF 1 := oneF_ok fun _ => hμ
theorem zeH {μ : ℕ → ℂ} (hμ : Mo L35.y μ) : Ho μ zeF 0 := zeF_ok fun _ => hμ
theorem HolF.at {P : Type} {μ : P → ℕ → ℂ} {f : P → ℂ} (h : HolF μ x f) (p : P) : Ho (μ p) x (f p) := fun _ => h p

/-- a small multiple -/
def smF (n : ℕ) (x : FR) (K : FR → Option A) : Option A := onlyIf (Nat.ble n 15) (mulF (natF n 28) x K)
theorem smH {n : ℕ} (h : smF n x k = some r) : ∃ z : FR, k z = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a : ℂ}, Ho μ x a → Ho μ z ((n : ℂ) * a) := by
  unfold smF at h
  obtain ⟨c, h⟩ := onlyIf_ok h
  obtain ⟨z, h, H⟩ := mulH h
  have hn : n < 16 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true c)
  have w : ∀ m < 16, Nat.ble (Nat.shiftLeft m 28) (nat_lit 0x7fffffff_ffffffff) = true ∧ Nat.beq (Nat.land (Nat.shiftLeft m 28) WM) 0 = true := by decide +kernel
  exact ⟨z, h, fun hμ _ ha => H hμ (natF_ok (fun _ => hμ) (w n hn).1 (w n hn).2) ha⟩

/-- the sum or the difference -/
def pmF (s : Bool) (x z : FR) (K : FR → Option A) : Option A := bsel s (addF x z K) (subF x z K)
theorem pmH {s : Bool} (h : pmF s x x' k = some r) : ∃ z : FR, k z = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a b : ℂ}, Ho μ x a → Ho μ x' b → Ho μ z (a + sgn s * b) := by
  unfold pmF at h
  cases s with
  | true => rw [bsel_t] at h; obtain ⟨z, h, H⟩ := addH h; exact ⟨z, h, fun hμ _ _ ha hb => (H hμ ha hb).cg (by simp [sgn])⟩
  | false => rw [bsel_f] at h; obtain ⟨z, h, H⟩ := subH h; exact ⟨z, h, fun hμ _ _ ha hb => (H hμ ha hb).cg (by simp [sgn, sub_eq_add_neg])⟩

/-- not zero -/
def nzF (x : FR) (K : Bool → Option A) : Option A := lamI x fun l => mulF l x fun g => subF g oneF fun e => K (Nat.blt (tm e.m) (Nat.shiftLeft 1 e.q))
theorem nzH {K : Bool → Option A} (h : nzF x K = some r) : ∃ b : Bool, K b = some r ∧ (b = true → ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a : ℂ}, Ho μ x a → a ≠ 0) := by
  unfold nzF at h
  obtain ⟨l, lam, h, H0⟩ := lamI_ok h
  obtain ⟨g, h, H1⟩ := mulH h
  obtain ⟨e, h, H2⟩ := subH h
  refine ⟨_, h, fun hb μ hμ a ha h0 => ?_⟩
  have k := H2 hμ (H1 hμ (H0 (fun _ : Unit => μ) fun _ => hμ) ha) (oneH hμ)
  rw [h0, mul_zero, zero_sub] at k
  have t := L35.tot hμ (k ()).1 (by norm_num)
  rw [norm_neg, norm_one, one_mul] at t
  have c : tm e.m < 2 ^ e.q := by
    have := Nat.le_of_ble_eq_true hb
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at this
    exact this
  have c' : ((tm e.m : ℕ) : ℝ) < 2 ^ e.q := by exact_mod_cast c
  exact absurd (lt_of_le_of_lt t c') (lt_irrefl _)

end Ops

/-! ## the numbers of a box -/

/-- derivatives of `A2, A3`, their quotients by `A2, A3`, logarithmic derivatives of `A2 - A3, A3 - 1, 1 - A2` -/
structure FB where
  y1 : FR
  x1 : FR
  d2 : FR
  d3 : FR
  g1 : FR
  g2 : FR
  g3 : FR

/-- the numbers of a box from registers of `x`, `y` -/
def fbR (x y : FR) (R : MR2) (K : FB → Option A) : Option A :=
  mulF y R.i2 fun d2 => mulF (ngF x) R.i3 fun d3 => addF x y fun sx => mulF R.l1 R.a1 fun r1 => mulF r1 r1 fun i1 => mulF sx i1 fun g1 => mulF R.l2 R.a2 fun r2 => mulF r2 r2 fun i2 => mulF (ngF x) i2 fun g2 =>
    mulF R.l3 R.a3 fun r3 => mulF r3 r3 fun i3 => mulF (ngF y) i3 fun g3 => K ⟨y, ngF x, d2, d3, g1, g2, g3⟩

/-- the numbers of a box, `x`, `y` from the box -/
def fbG (B : MBox) (R : MR2) (K : FB → Option A) : Option A :=
  coF B.k1 B.i1 tF1 fun X => coF B.k2 B.i2 tF2 fun Y => mulF X X fun x => mulF Y Y fun y => fbR x y R K

structure FB.Ok (μ : ℕ → ℂ) (F : FB) (x y δ2 δ3 la1 la2 la3 : ℂ) : Prop where
  y1 : Ho μ F.y1 y
  x1 : Ho μ F.x1 (-x)
  d2 : Ho μ F.d2 δ2
  d3 : Ho μ F.d3 δ3
  g1 : Ho μ F.g1 la1
  g2 : Ho μ F.g2 la2
  g3 : Ho μ F.g3 la3

/-- what the numbers of a box need from the registers of the mass point -/
structure FbI (μ : ℕ → ℂ) (R : MR2) (A2 A3 α1 α2 α3 : ℂ) : Prop where
  i2 : Ho μ R.i2 A2⁻¹
  i3 : Ho μ R.i3 A3⁻¹
  a1 : Ho μ R.a1 (A2 - A3)
  a2 : Ho μ R.a2 (A3 - 1)
  a3 : Ho μ R.a3 (1 - A2)
  l1 : Ho μ R.l1 α1
  l2 : Ho μ R.l2 α2
  l3 : Ho μ R.l3 α3

theorem fbR_ok {x y : FR} {R : MR2} {K : FB → Option A} {r : A} (h : fbR x y R K = some r) : ∃ F : FB, K F = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {xx yy A2 A3 α1 α2 α3 : ℂ}, Ho μ x xx → Ho μ y yy → FbI μ R A2 A3 α1 α2 α3 → A2 ≠ 0 → A3 ≠ 0 →
    α1 ^ 2 * (A2 - A3) ^ 3 = 1 → α2 ^ 2 * (A3 - 1) ^ 3 = 1 → α3 ^ 2 * (1 - A2) ^ 3 = 1 → ∃ δ2 δ3 la1 la2 la3 : ℂ, FS xx yy A2 A3 δ2 δ3 la1 la2 la3 ∧ F.Ok μ xx yy δ2 δ3 la1 la2 la3 := by
  unfold fbR at h
  obtain ⟨d2, h, H3⟩ := mulH h
  obtain ⟨d3, h, H4⟩ := mulH h
  obtain ⟨sx, h, H5⟩ := addH h
  obtain ⟨r1, h, H6⟩ := mulH h
  obtain ⟨i1, h, H7⟩ := mulH h
  obtain ⟨g1, h, H8⟩ := mulH h
  obtain ⟨r2, h, H9⟩ := mulH h
  obtain ⟨i2, h, H10⟩ := mulH h
  obtain ⟨g2, h, H11⟩ := mulH h
  obtain ⟨r3, h, H12⟩ := mulH h
  obtain ⟨i3, h, H13⟩ := mulH h
  obtain ⟨g3, h, H14⟩ := mulH h
  refine ⟨_, h, fun {μ} hμ {xx yy A2 A3 α1 α2 α3} k1 k2 I n2 n3 a1 a2 a3 => ?_⟩
  have sq {α a : ℂ} (e : α ^ 2 * a ^ 3 = 1) (t : ℂ) : t * (α * a * (α * a)) * a = t := by linear_combination t * e
  refine ⟨yy * A2⁻¹, -xx * A3⁻¹, (xx + yy) * (α1 * (A2 - A3) * (α1 * (A2 - A3))), -xx * (α2 * (A3 - 1) * (α2 * (A3 - 1))), -yy * (α3 * (1 - A2) * (α3 * (1 - A2))),
    ⟨inv_mul_cancel_right₀ n2 yy, inv_mul_cancel_right₀ n3 (-xx), sq a1 _, sq a2 _, sq a3 _⟩, k2, ngH hμ k1, H3 hμ k2 I.i2, H4 hμ (ngH hμ k1) I.i3, ?_, ?_, ?_⟩
  · exact H8 hμ (H5 hμ k1 k2) (H7 hμ (H6 hμ I.l1 I.a1) (H6 hμ I.l1 I.a1))
  · exact H11 hμ (ngH hμ k1) (H10 hμ (H9 hμ I.l2 I.a2) (H9 hμ I.l2 I.a2))
  · exact H14 hμ (ngH hμ k2) (H13 hμ (H12 hμ I.l3 I.a3) (H12 hμ I.l3 I.a3))

theorem fbG_ok {B : MBox} {R : MR2} {K : FB → Option A} {r : A} (h : fbG B R K = some r) : ∃ F : FB, K F = some r ∧ ∀ (p : Pnt) {A2 A3 α1 α2 α3 : ℂ}, FbI p.mu R A2 A3 α1 α2 α3 → A2 ≠ 0 → A3 ≠ 0 →
    α1 ^ 2 * (A2 - A3) ^ 3 = 1 → α2 ^ 2 * (A3 - 1) ^ 3 = 1 → α3 ^ 2 * (1 - A2) ^ 3 = 1 → ∃ δ2 δ3 la1 la2 la3 : ℂ, FS ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) A2 A3 δ2 δ3 la1 la2 la3 ∧
      F.Ok p.mu ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) δ2 δ3 la1 la2 la3 := by
  unfold fbG at h
  obtain ⟨X, h, HX⟩ := coF_ok h
  obtain ⟨Y, h, HY⟩ := coF_ok h
  obtain ⟨x, h, H1⟩ := mulH h
  obtain ⟨y, h, H2⟩ := mulH h
  obtain ⟨F, h, H3⟩ := fbR_ok h
  refine ⟨F, h, fun p A2 A3 α1 α2 α3 I n2 n3 a1 a2 a3 => ?_⟩
  have hμ : Mo L35.y p.mu := p.mo
  have kX : Ho p.mu X ((B.X p : ℝ) : ℂ) := HX (fun _ : Unit => p.mu) (fun _ => hμ) (fun _ => p.t1) (tF1_ok fun _ : Unit => p)
  have kY : Ho p.mu Y ((B.Y p : ℝ) : ℂ) := HY (fun _ : Unit => p.mu) (fun _ => hμ) (fun _ => p.t2) (tF2_ok fun _ : Unit => p)
  exact H3 hμ ((H1 hμ kX kX).cg (by push_cast; ring)) ((H2 hμ kY kY).cg (by push_cast; ring)) I n2 n3 a1 a2 a3

/-! ## the numbers of a chart -/

/-- first group: `P1s .. D1s` of direction 1, second group: `aps ..`, third group: constants of direction 2 -/
structure FC where
  P1s : FR
  P2s : FR
  P3v : FR
  P3u : FR
  P2d : FR
  P1d : FR
  D0d : FR
  D1s : FR
  aps : FR
  aqs : FR
  ajs : FR
  lp : FR
  lq : FR
  lj : FR
  k1 : FR
  k2 : FR
  U1 : FR
  W0 : FR
  P1t : FR
  P2t : FR
  P3t : FR
  D1t : FR
  apt : FR
  aqt : FR
  ajt : FR

/-- the sums of the logarithmic derivatives: `k1, k2, 6 (δp + δj) .. , 2 k1, 2 k2, 3 δp` -/
def fcA (dp dq dj : FR) (K : FR → FR → FR → FR → FR → FR → FR → FR → Option A) : Option A :=
  subF dq dp fun k1 => subF dj dp fun k2 => addF dp dj fun a => addF dp dq fun b => addF dq dj fun e => smF 6 a fun a6 => smF 6 b fun b6 => smF 6 e fun e6 => smF 2 k1 fun t1 => smF 2 k2 fun t2 => smF 3 dp fun p3 => K k1 k2 a6 b6 e6 t1 t2 p3

theorem fcA_ok {dp dq dj : FR} {K : FR → FR → FR → FR → FR → FR → FR → FR → Option A} {r : A} (h : fcA dp dq dj K = some r) : ∃ k1 k2 a6 b6 e6 t1 t2 p3 : FR, K k1 k2 a6 b6 e6 t1 t2 p3 = some r ∧
    ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {p q j : ℂ}, Ho μ dp p → Ho μ dq q → Ho μ dj j → Ho μ k1 (q - p) ∧ Ho μ k2 (j - p) ∧ Ho μ a6 (6 * (p + j)) ∧ Ho μ b6 (6 * (p + q)) ∧ Ho μ e6 (6 * (q + j)) ∧ Ho μ t1 (2 * (q - p)) ∧ Ho μ t2 (2 * (j - p)) ∧ Ho μ p3 (3 * p) := by
  unfold fcA at h
  obtain ⟨k1, h, H1⟩ := subH h
  obtain ⟨k2, h, H2⟩ := subH h
  obtain ⟨a, h, H3⟩ := addH h
  obtain ⟨b, h, H4⟩ := addH h
  obtain ⟨e, h, H5⟩ := addH h
  obtain ⟨a6, h, H6⟩ := smH h
  obtain ⟨b6, h, H7⟩ := smH h
  obtain ⟨e6, h, H8⟩ := smH h
  obtain ⟨t1, h, H9⟩ := smH h
  obtain ⟨t2, h, H10⟩ := smH h
  obtain ⟨p3, h, H11⟩ := smH h
  exact ⟨k1, k2, a6, b6, e6, t1, t2, p3, h, fun hμ _ _ _ kp kq kj => ⟨H1 hμ kq kp, H2 hμ kj kp, H6 hμ (H3 hμ kp kj), H7 hμ (H4 hμ kp kq), H8 hμ (H5 hμ kq kj), H9 hμ (H1 hμ kq kp), H10 hμ (H2 hμ kj kp), H11 hμ kp⟩⟩

/-- the products of direction 1 -/
def fcB (P1 P2 P3 D0 D1 a6 b6 e6 t1 t2 p3 : FR) (K : FR → FR → FR → FR → FR → FR → FR → FR → Option A) : Option A :=
  addF a6 t2 fun s1 => mulF P1 s1 fun P1s => addF b6 t1 fun s2 => mulF P2 s2 fun P2s => addF e6 t2 fun s3 => mulF P3 s3 fun P3v => addF e6 t1 fun s4 => mulF P3 s4 fun P3u =>
    mulF P2 b6 fun P2d => mulF P1 a6 fun P1d => addF a6 p3 fun s5 => mulF (ngF D0) s5 fun D0d => addF e6 p3 fun s6 => mulF (ngF D1) s6 fun D1s => K P1s P2s P3v P3u P2d P1d D0d D1s

theorem fcB_ok {P1 P2 P3 D0 D1 a6 b6 e6 t1 t2 p3 : FR} {K : FR → FR → FR → FR → FR → FR → FR → FR → Option A} {r : A} (h : fcB P1 P2 P3 D0 D1 a6 b6 e6 t1 t2 p3 K = some r) :
    ∃ P1s P2s P3v P3u P2d P1d D0d D1s : FR, K P1s P2s P3v P3u P2d P1d D0d D1s = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {v1 v2 v3 d0 d1 a b e t t' p : ℂ}, Ho μ P1 v1 → Ho μ P2 v2 → Ho μ P3 v3 → Ho μ D0 d0 → Ho μ D1 d1 → Ho μ a6 a → Ho μ b6 b → Ho μ e6 e →
      Ho μ t1 t → Ho μ t2 t' → Ho μ p3 p → Ho μ P1s (v1 * (a + t')) ∧ Ho μ P2s (v2 * (b + t)) ∧ Ho μ P3v (v3 * (e + t')) ∧ Ho μ P3u (v3 * (e + t)) ∧ Ho μ P2d (v2 * b) ∧ Ho μ P1d (v1 * a) ∧ Ho μ D0d (-d0 * (a + p)) ∧ Ho μ D1s (-d1 * (e + p)) := by
  unfold fcB at h
  obtain ⟨s1, h, H1⟩ := addH h
  obtain ⟨P1s, h, G1⟩ := mulH h
  obtain ⟨s2, h, H2⟩ := addH h
  obtain ⟨P2s, h, G2⟩ := mulH h
  obtain ⟨s3, h, H3⟩ := addH h
  obtain ⟨P3v, h, G3⟩ := mulH h
  obtain ⟨s4, h, H4⟩ := addH h
  obtain ⟨P3u, h, G4⟩ := mulH h
  obtain ⟨P2d, h, G5⟩ := mulH h
  obtain ⟨P1d, h, G6⟩ := mulH h
  obtain ⟨s5, h, H7⟩ := addH h
  obtain ⟨D0d, h, G7⟩ := mulH h
  obtain ⟨s6, h, H8⟩ := addH h
  obtain ⟨D1s, h, G8⟩ := mulH h
  exact ⟨P1s, P2s, P3v, P3u, P2d, P1d, D0d, D1s, h, fun hμ _ _ _ _ _ _ _ _ _ _ _ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 =>
    ⟨G1 hμ k1 (H1 hμ k6 k10), G2 hμ k2 (H2 hμ k7 k9), G3 hμ k3 (H3 hμ k8 k10), G4 hμ k3 (H4 hμ k8 k9), G5 hμ k2 k7, G6 hμ k1 k6, G7 hμ (ngH hμ k4) (H7 hμ k6 k11), G8 hμ (ngH hμ k5) (H8 hμ k8 k11)⟩⟩

/-- the coefficients of `g` in direction 1; `yp, yq, yj` = the derivatives of `A_p, A_q, A_j` for the factor 1 -/
def fcD (yp yq yj ap aq aj t1 t2 : FR) (K : FR → FR → FR → Option A) : Option A :=
  subF yq yj fun bp => subF yj yp fun bq => subF yp yq fun bj => smF 6 bp fun bp => smF 6 bq fun bq => smF 6 bj fun bj =>
    addF t1 t2 fun t3 => mulF t3 ap fun ep => mulF t2 aq fun eq => mulF t1 aj fun ej => addF bp ep fun aps => addF bq eq fun aqs => addF bj ej fun ajs => K aps aqs ajs

theorem fcD_ok {yp yq yj ap aq aj t1 t2 : FR} {K : FR → FR → FR → Option A} {r : A} (h : fcD yp yq yj ap aq aj t1 t2 K = some r) : ∃ aps aqs ajs : FR, K aps aqs ajs = some r ∧
    ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {p q j a b d t t' : ℂ}, Ho μ yp p → Ho μ yq q → Ho μ yj j → Ho μ ap a → Ho μ aq b → Ho μ aj d → Ho μ t1 t → Ho μ t2 t' →
      Ho μ aps (6 * (q - j) + (t + t') * a) ∧ Ho μ aqs (6 * (j - p) + t' * b) ∧ Ho μ ajs (6 * (p - q) + t * d) := by
  unfold fcD at h
  obtain ⟨bp, h, H1⟩ := subH h
  obtain ⟨bq, h, H2⟩ := subH h
  obtain ⟨bj, h, H3⟩ := subH h
  obtain ⟨cp, h, H4⟩ := smH h
  obtain ⟨cq, h, H5⟩ := smH h
  obtain ⟨cj, h, H6⟩ := smH h
  obtain ⟨t3, h, H7⟩ := addH h
  obtain ⟨ep, h, H8⟩ := mulH h
  obtain ⟨eq, h, H9⟩ := mulH h
  obtain ⟨ej, h, H10⟩ := mulH h
  obtain ⟨aps, h, H11⟩ := addH h
  obtain ⟨aqs, h, H12⟩ := addH h
  obtain ⟨ajs, h, H13⟩ := addH h
  exact ⟨aps, aqs, ajs, h, fun hμ _ _ _ _ _ _ _ _ k1 k2 k3 k4 k5 k6 k7 k8 =>
    ⟨H11 hμ (H4 hμ (H1 hμ k2 k3)) (H8 hμ (H7 hμ k7 k8) k4), H12 hμ (H5 hμ (H2 hμ k3 k1)) (H9 hμ k8 k5), H13 hμ (H6 hμ (H3 hμ k1 k2)) (H10 hμ k7 k6)⟩⟩

/-- **all numbers of a chart** -/
def fcG (c : Fin 6) (R : MR2) (F : FB) (K : FC → Option A) : Option A :=
  fcA (oP c zeF F.d2 F.d3) (oQ c zeF F.d2 F.d3) (oJ c zeF F.d2 F.d3) fun k1 k2 a6 b6 e6 t1 t2 p3 => fcB (sP1 c R) (sP2 c R) (sP3 c R) (sD0 c R) (sD1 c R) a6 b6 e6 t1 t2 p3 fun P1s P2s P3v P3u P2d P1d D0d D1s =>
    fcD (oP c zeF F.y1 F.x1) (oQ c zeF F.y1 F.x1) (oJ c zeF F.y1 F.x1) (sap c R) (saq c R) (saj c R) t1 t2 fun aps aqs ajs => smF 9 (oP c F.g1 F.g2 F.g3) fun lp => smF 9 (oQ c F.g1 F.g2 F.g3) fun lq => smF 9 (oJ c F.g1 F.g2 F.g3) fun lj =>
      mulF (sD1 c R) (snq c R) fun U1 => mulF (sD0 c R) (snp c R) fun W0 => smF 2 (sP1 c R) fun P1t => smF 2 (sP2 c R) fun P2t => smF 2 (sP3 c R) fun P3t => smF 3 (sD1 c R) fun D1t => smF 2 (sap c R) fun apt => smF 2 (saq c R) fun aqt => smF 2 (saj c R) fun ajt =>
        K ⟨P1s, P2s, P3v, P3u, P2d, P1d, D0d, D1s, aps, aqs, ajs, lp, lq, lj, k1, k2, U1, W0, P1t, P2t, P3t, D1t, apt, aqt, ajt⟩

structure FC.Ok (μ : ℕ → ℂ) (F : FC) (C : CC) (δp δq δj lap laq laj : ℂ) : Prop where
  P1s : Ho μ F.P1s (C.Ap * C.Aj * (6 * (δp + δj) + 2 * (δj - δp)))
  P2s : Ho μ F.P2s (C.Ap * C.Aq * (6 * (δp + δq) + 2 * (δq - δp)))
  P3v : Ho μ F.P3v (C.Aq * C.Aj * (6 * (δq + δj) + 2 * (δj - δp)))
  P3u : Ho μ F.P3u (C.Aq * C.Aj * (6 * (δq + δj) + 2 * (δq - δp)))
  P2d : Ho μ F.P2d (C.Ap * C.Aq * (6 * (δp + δq)))
  P1d : Ho μ F.P1d (C.Ap * C.Aj * (6 * (δp + δj)))
  D0d : Ho μ F.D0d (-C.D0 * (6 * (δp + δj) + 3 * δp))
  D1s : Ho μ F.D1s (-C.D1 * (6 * (δq + δj) + 3 * δp))
  aps : Ho μ F.aps (6 * (δq * C.Aq - δj * C.Aj) + (2 * (δq - δp) + 2 * (δj - δp)) * (C.Aq - C.Aj))
  aqs : Ho μ F.aqs (6 * (δj * C.Aj - δp * C.Ap) + 2 * (δj - δp) * (C.Aj - C.Ap))
  ajs : Ho μ F.ajs (6 * (δp * C.Ap - δq * C.Aq) + 2 * (δq - δp) * (C.Ap - C.Aq))
  lp : Ho μ F.lp (9 * lap)
  lq : Ho μ F.lq (9 * laq)
  lj : Ho μ F.lj (9 * laj)
  k1 : Ho μ F.k1 (δq - δp)
  k2 : Ho μ F.k2 (δj - δp)
  U1 : Ho μ F.U1 (C.D1 * (C.mq * C.Aq))
  W0 : Ho μ F.W0 (C.D0 * (C.mp * C.Ap))
  P1t : Ho μ F.P1t (2 * (C.Ap * C.Aj))
  P2t : Ho μ F.P2t (2 * (C.Ap * C.Aq))
  P3t : Ho μ F.P3t (2 * (C.Aq * C.Aj))
  D1t : Ho μ F.D1t (3 * C.D1)
  apt : Ho μ F.apt (2 * (C.Aq - C.Aj))
  aqt : Ho μ F.aqt (2 * (C.Aj - C.Ap))
  ajt : Ho μ F.ajt (2 * (C.Ap - C.Aq))

theorem oH {μ : ℕ → ℂ} {x1 x2 x3 : FR} {a b d : ℂ} (h1 : Ho μ x1 a) (h2 : Ho μ x2 b) (h3 : Ho μ x3 d) (c : Fin 6) : Ho μ (oP c x1 x2 x3) (oP c a b d) ∧ Ho μ (oQ c x1 x2 x3) (oQ c a b d) ∧ Ho μ (oJ c x1 x2 x3) (oJ c a b d) := by
  fin_cases c <;> refine ⟨?_, ?_, ?_⟩ <;> assumption

/-- the derivatives of `A_k` from the logarithmic ones -/
theorem _root_.K40W.FS.der {x y A2 A3 δ2 δ3 la1 la2 la3 : ℂ} (F : FS x y A2 A3 δ2 δ3 la1 la2 la3) (c : Fin 6) :
    oP c 0 y (-x) = oP c 0 δ2 δ3 * oP c 1 A2 A3 ∧ oQ c 0 y (-x) = oQ c 0 δ2 δ3 * oQ c 1 A2 A3 ∧ oJ c 0 y (-x) = oJ c 0 δ2 δ3 * oJ c 1 A2 A3 := by
  fin_cases c <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact F.e2.symm | exact F.e3.symm | exact (zero_mul (1 : ℂ)).symm

theorem fcG_ok {c : Fin 6} {R : MR2} {F : FB} {K : FC → Option A} {r : A} (h : fcG c R F K = some r) : ∃ G : FC, K G = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 δ2 δ3 la1 la2 la3 : ℂ},
    R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3 → FS x y A2 A3 δ2 δ3 la1 la2 la3 → F.Ok μ x y δ2 δ3 la1 la2 la3 →
      G.Ok μ (ccOf c x y w2 w3 z2 z3 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3) := by
  unfold fcG at h
  obtain ⟨k1, k2, a6, b6, e6, t1, t2, p3, h, H1⟩ := fcA_ok h
  obtain ⟨P1s, P2s, P3v, P3u, P2d, P1d, D0d, D1s, h, H2⟩ := fcB_ok h
  obtain ⟨aps, aqs, ajs, h, H3⟩ := fcD_ok h
  obtain ⟨lp, h, H4⟩ := smH h
  obtain ⟨lq, h, H5⟩ := smH h
  obtain ⟨lj, h, H6⟩ := smH h
  obtain ⟨U1, h, H7⟩ := mulH h
  obtain ⟨W0, h, H8⟩ := mulH h
  obtain ⟨P1t, h, H9⟩ := smH h
  obtain ⟨P2t, h, H10⟩ := smH h
  obtain ⟨P3t, h, H11⟩ := smH h
  obtain ⟨D1t, h, H12⟩ := smH h
  obtain ⟨apt, h, H13⟩ := smH h
  obtain ⟨aqt, h, H14⟩ := smH h
  obtain ⟨ajt, h, H15⟩ := smH h
  refine ⟨_, h, fun {μ} hμ {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 δ2 δ3 la1 la2 la3} V S O => ?_⟩
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  obtain ⟨o1, o2, o3⟩ := oH (zeH hμ) O.d2 O.d3 c
  obtain ⟨y1, y2, y3⟩ := oH (zeH hμ) O.y1 O.x1 c
  obtain ⟨e1, e2, e3⟩ := S.der c
  rw [e1] at y1; rw [e2] at y2; rw [e3] at y3
  obtain ⟨g1, g2, g3⟩ := oH O.g1 O.g2 O.g3 c
  have p1 := sP1_ok hU V c
  have p2 := sP2_ok hU V c
  have p3' := sP3_ok hU V c
  have d0 := sD0_ok hU V c
  have d1 := sD1_ok hU V c
  have a1 := sap_ok hU V c
  have a2 := saq_ok hU V c
  have a3 := saj_ok hU V c
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := H1 hμ o1 o2 o3
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := H2 hμ p1 p2 p3' d0 d1 i3 i4 i5 i6 i7 i8
  obtain ⟨q1, q2, q3⟩ := H3 hμ y1 y2 y3 a1 a2 a3 i6 i7
  exact ⟨j1, j2, j3, j4, j5, j6, j7, j8, q1, q2, q3, H4 hμ g1, H5 hμ g2, H6 hμ g3, i1, i2, H7 hμ d1 (snq_ok hU V c), H8 hμ d0 (snp_ok hU V c), H9 hμ p1, H10 hμ p2, H11 hμ p3', H12 hμ d1, H13 hμ a1, H14 hμ a2, H15 hμ a3⟩

/-! ## the polynomials of a node -/

/-- `tp = u v h_p`, `tq = v h_q`, `tj = u h_j`, `Tq = v^2 tq`, `Tj = u^2 tj`, `w = u^2 v^2`, the polynomials `B, Bq, Bj, g, D`, products, `ip = 1 / (v^2 - u^2)`, `vq = v^2 / (1 - v^2)`, `uj = u^2 / (u^2 - 1)` -/
structure PR where
  tp : FR
  tq : FR
  tj : FR
  Tq : FR
  Tj : FR
  w : FR
  B : FR
  Bq : FR
  Bj : FR
  g : FR
  D : FR
  BD : FR
  gBD : FR
  ip : FR
  vq : FR
  uj : FR

/-- letters times powers -/
def plA (N : NR) (K : FR → FR → FR → FR → FR → Option A) : Option A :=
  mulF N.v N.hp fun a => mulF N.u a fun tp => mulF N.v N.hq fun tq => mulF N.u N.hj fun tj => mulF N.v2 tq fun Tq => mulF N.u2 tj fun Tj => K tp tq tj Tq Tj

/-- the polynomials -/
def plB (P1 P2 P3 ap aq aj D0 D1 : FR) (N : NR) (K : FR → FR → FR → FR → FR → FR → FR → FR → Option A) : Option A :=
  mulF P1 N.v2 fun a => mulF P2 N.u2 fun b => subF a b fun B => mulF P3 N.v2 fun a => subF P2 a fun Bq => mulF P3 N.u2 fun a => subF a P1 fun Bj =>
    mulF N.u2 N.v2 fun w => mulF ap w fun g1 => mulF aq N.v2 fun g2 => mulF aj N.u2 fun g3 => addF g1 g2 fun g4 => addF g4 g3 fun g => mulF D1 N.u3 fun d1 => subF D0 d1 fun D => mulF B D fun BD => mulF g BD fun gBD => K w B Bq Bj g D BD gBD

/-- the inverses of the differences -/
def plC (N : NR) (K : FR → FR → FR → Option A) : Option A :=
  subF N.v2 N.u2 fun dp => invF dp fun ip => subF oneF N.v2 fun dq => invF dq fun iq => subF N.u2 oneF fun dj => invF dj fun ij => mulF N.v2 iq fun vq => mulF N.u2 ij fun uj => K ip vq uj

def polF (c : Fin 6) (R : MR2) (N : NR) (K : PR → Option A) : Option A :=
  plA N fun tp tq tj Tq Tj => plB (sP1 c R) (sP2 c R) (sP3 c R) (sap c R) (saq c R) (saj c R) (sD0 c R) (sD1 c R) N fun w B Bq Bj g D BD gBD => plC N fun ip vq uj => K ⟨tp, tq, tj, Tq, Tj, w, B, Bq, Bj, g, D, BD, gBD, ip, vq, uj⟩

structure PR.Ok (μ : ℕ → ℂ) (P : PR) (C : CC) (u v hp hq hj : ℂ) : Prop where
  tp : Ho μ P.tp (u * (v * hp))
  tq : Ho μ P.tq (v * hq)
  tj : Ho μ P.tj (u * hj)
  Tq : Ho μ P.Tq (v ^ 2 * (v * hq))
  Tj : Ho μ P.Tj (u ^ 2 * (u * hj))
  w : Ho μ P.w (u ^ 2 * v ^ 2)
  B : Ho μ P.B (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2)
  Bq : Ho μ P.Bq (C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2)
  Bj : Ho μ P.Bj (C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj)
  g : Ho μ P.g (gO C.Ap C.Aq C.Aj u v)
  D : Ho μ P.D (C.D0 - C.D1 * u ^ 3)
  BD : Ho μ P.BD ((C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) * (C.D0 - C.D1 * u ^ 3))
  gBD : Ho μ P.gBD (gO C.Ap C.Aq C.Aj u v * ((C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) * (C.D0 - C.D1 * u ^ 3)))
  ip : Ho μ P.ip (v ^ 2 - u ^ 2)⁻¹
  vq : Ho μ P.vq (v ^ 2 * (1 - v ^ 2)⁻¹)
  uj : Ho μ P.uj (u ^ 2 * (u ^ 2 - 1)⁻¹)

theorem polF_ok {c : Fin 6} {R : MR2} {N : NR} {K : PR → Option A} {r : A} (h : polF c R N K = some r) : ∃ P : PR, K P = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 u v hp hq hj : ℂ},
    R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3 → N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj) → P.Ok μ (ccOf c x y w2 w3 z2 z3 A2 A3) u v hp hq hj := by
  unfold polF plA plB plC at h
  obtain ⟨_, h, A1⟩ := mulH h
  obtain ⟨_, h, A2⟩ := mulH h
  obtain ⟨_, h, A3⟩ := mulH h
  obtain ⟨_, h, A4⟩ := mulH h
  obtain ⟨_, h, A5⟩ := mulH h
  obtain ⟨_, h, A6⟩ := mulH h
  obtain ⟨_, h, B1⟩ := mulH h
  obtain ⟨_, h, B2⟩ := mulH h
  obtain ⟨_, h, B3⟩ := subH h
  obtain ⟨_, h, B4⟩ := mulH h
  obtain ⟨_, h, B5⟩ := subH h
  obtain ⟨_, h, B6⟩ := mulH h
  obtain ⟨_, h, B7⟩ := subH h
  obtain ⟨_, h, B8⟩ := mulH h
  obtain ⟨_, h, B9⟩ := mulH h
  obtain ⟨_, h, B10⟩ := mulH h
  obtain ⟨_, h, B11⟩ := mulH h
  obtain ⟨_, h, B12⟩ := addH h
  obtain ⟨_, h, B13⟩ := addH h
  obtain ⟨_, h, B14⟩ := mulH h
  obtain ⟨_, h, B15⟩ := subH h
  obtain ⟨_, h, B16⟩ := mulH h
  obtain ⟨_, h, B17⟩ := mulH h
  obtain ⟨_, h, C1⟩ := subH h
  obtain ⟨_, h, C2⟩ := invH h
  obtain ⟨_, h, C3⟩ := subH h
  obtain ⟨_, h, C4⟩ := invH h
  obtain ⟨_, h, C5⟩ := subH h
  obtain ⟨_, h, C6⟩ := invH h
  obtain ⟨_, h, C7⟩ := mulH h
  obtain ⟨_, h, C8⟩ := mulH h
  refine ⟨_, h, fun {μ} hμ {x y w2 w3 z2 z3 a2 a3 α1 α2 α3 u v hp hq hj} V O => ?_⟩
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  have o1 : Ho μ N.u u := O.u
  have o2 : Ho μ N.v v := O.v
  have o3 : Ho μ N.u2 (u ^ 2) := O.u2
  have o4 : Ho μ N.v2 (v ^ 2) := O.v2
  have o5 : Ho μ N.u3 (u ^ 3) := O.u3
  have o6 : Ho μ N.hp hp := O.hp
  have o7 : Ho μ N.hq hq := O.hq
  have o8 : Ho μ N.hj hj := O.hj
  have p1 := sP1_ok hU V c
  have p2 := sP2_ok hU V c
  have p3 := sP3_ok hU V c
  have k3 := B3 hμ (B1 hμ p1 o4) (B2 hμ p2 o3)
  have k8 := B8 hμ o3 o4
  have k13 := B13 hμ (B12 hμ (B9 hμ (sap_ok hU V c) k8) (B10 hμ (saq_ok hU V c) o4)) (B11 hμ (saj_ok hU V c) o3)
  have k15 := B15 hμ (sD0_ok hU V c) (B14 hμ (sD1_ok hU V c) o5)
  have k16 := B16 hμ k3 k15
  exact ⟨A2 hμ o1 (A1 hμ o2 o6), A3 hμ o2 o7, A4 hμ o1 o8, A5 hμ o4 (A3 hμ o2 o7), A6 hμ o3 (A4 hμ o1 o8), k8, k3, B5 hμ p2 (B4 hμ p3 o4), B7 hμ (B6 hμ p3 o3) p1, k13, k15, k16, B17 hμ k13 k16,
    (C2 hμ (C1 hμ o4 o3)).2, C7 hμ o4 (C4 hμ (C3 hμ (oneH hμ) o4)).2, C8 hμ o3 (C6 hμ (C5 hμ o3 (oneH hμ))).2⟩

/-! ## the two directions -/

/-- registers of the numbers `K40W.DV` of a direction -/
structure DR where
  B1 : FR
  Bq1 : FR
  Bj1 : FR
  g1 : FR
  D1 : FR
  ku : FR
  kv : FR
  lp : FR
  lq : FR
  lj : FR

structure DR.Ok (μ : ℕ → ℂ) (d : DR) (E : DV) : Prop where
  B1 : Ho μ d.B1 E.B1
  Bq1 : Ho μ d.Bq1 E.Bq1
  Bj1 : Ho μ d.Bj1 E.Bj1
  g1 : Ho μ d.g1 E.g1
  D1 : Ho μ d.D1 E.D1
  ku : Ho μ d.ku E.ku
  kv : Ho μ d.kv E.kv
  lp : Ho μ d.lp E.lp
  lq : Ho μ d.lq E.lq
  lj : Ho μ d.lj E.lj

/-- direction 1 -/
def dir1F (F : FC) (N : NR) (P : PR) (K : DR → Option A) : Option A :=
  mulF F.P1s N.v2 fun a => mulF F.P2s N.u2 fun b => subF a b fun B1 => mulF F.P3v N.v2 fun a => subF F.P2d a fun Bq1 => mulF F.P3u N.u2 fun a => subF a F.P1d fun Bj1 =>
  mulF F.aps P.w fun a => mulF F.aqs N.v2 fun b => addF a b fun a => mulF F.ajs N.u2 fun b => addF a b fun g1 => mulF F.D1s N.u3 fun a => subF F.D0d a fun D1 =>
  mulF F.k1 N.u2 fun a => mulF F.k2 N.v2 fun b => subF a b fun a => mulF a P.ip fun a => smF 3 a fun a => subF a F.lp fun lp => mulF F.k2 P.vq fun a => smF 3 a fun a => subF a F.lq fun lq => mulF F.k1 P.uj fun a => smF 3 a fun a => addF a F.lj fun a =>
    K ⟨B1, Bq1, Bj1, g1, D1, F.k1, F.k2, lp, lq, ngF a⟩

theorem dir1F_ok {F : FC} {N : NR} {P : PR} {K : DR → Option A} {r : A} (h : dir1F F N P K = some r) : ∃ d : DR, K d = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {C : CC} {δp δq δj lap laq laj u v hp hq hj : ℂ}, F.Ok μ C δp δq δj lap laq laj →
    N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj) → P.Ok μ C u v hp hq hj → d.Ok μ (C.E1 δp δq δj lap laq laj u v) := by
  unfold dir1F at h
  obtain ⟨_, h, A1⟩ := mulH h
  obtain ⟨_, h, A2⟩ := mulH h
  obtain ⟨_, h, A3⟩ := subH h
  obtain ⟨_, h, A4⟩ := mulH h
  obtain ⟨_, h, A5⟩ := subH h
  obtain ⟨_, h, A6⟩ := mulH h
  obtain ⟨_, h, A7⟩ := subH h
  obtain ⟨_, h, A8⟩ := mulH h
  obtain ⟨_, h, A9⟩ := mulH h
  obtain ⟨_, h, A10⟩ := addH h
  obtain ⟨_, h, A11⟩ := mulH h
  obtain ⟨_, h, A12⟩ := addH h
  obtain ⟨_, h, A13⟩ := mulH h
  obtain ⟨_, h, A14⟩ := subH h
  obtain ⟨_, h, B1⟩ := mulH h
  obtain ⟨_, h, B2⟩ := mulH h
  obtain ⟨_, h, B3⟩ := subH h
  obtain ⟨_, h, B4⟩ := mulH h
  obtain ⟨_, h, B5⟩ := smH h
  obtain ⟨_, h, B6⟩ := subH h
  obtain ⟨_, h, B7⟩ := mulH h
  obtain ⟨_, h, B8⟩ := smH h
  obtain ⟨_, h, B9⟩ := subH h
  obtain ⟨_, h, B10⟩ := mulH h
  obtain ⟨_, h, B11⟩ := smH h
  obtain ⟨_, h, B12⟩ := addH h
  refine ⟨_, h, fun {μ} hμ {C δp δq δj lap laq laj u v hp hq hj} F' O Q => ?_⟩
  have o3 : Ho μ N.u2 (u ^ 2) := O.u2
  have o4 : Ho μ N.v2 (v ^ 2) := O.v2
  have o5 : Ho μ N.u3 (u ^ 3) := O.u3
  exact ⟨(A3 hμ (A1 hμ F'.P1s o4) (A2 hμ F'.P2s o3)).cg (by unfold CC.E1 dvG; ring), (A5 hμ F'.P2d (A4 hμ F'.P3v o4)).cg (by unfold CC.E1 dvG; ring), (A7 hμ (A6 hμ F'.P3u o3) F'.P1d).cg (by unfold CC.E1 dvG; ring),
    (A12 hμ (A10 hμ (A8 hμ F'.aps Q.w) (A9 hμ F'.aqs o4)) (A11 hμ F'.ajs o3)).cg (by unfold CC.E1 dvG; ring), (A14 hμ F'.D0d (A13 hμ F'.D1s o5)).cg (by unfold CC.E1 dvG; ring), F'.k1, F'.k2,
    (B6 hμ (B5 hμ (B4 hμ (B3 hμ (B1 hμ F'.k1 o3) (B2 hμ F'.k2 o4)) Q.ip)) F'.lp).cg (by unfold CC.E1 dvG; push_cast; ring), (B9 hμ (B8 hμ (B7 hμ F'.k2 Q.vq)) F'.lq).cg (by unfold CC.E1 dvG; push_cast; ring),
    (ngH hμ (B12 hμ (B11 hμ (B10 hμ F'.k1 Q.uj)) F'.lj)).cg (by unfold CC.E1 dvG; push_cast; ring)⟩

/-- direction 2 -/
def dir2F (F : FC) (N : NR) (P : PR) (K : DR → Option A) : Option A :=
  mulF F.U1 N.u3 fun U => addF F.W0 U fun W => mulF F.P1t N.v2 fun a => mulF U a fun a => mulF F.P2t N.u2 fun b => mulF W b fun b => subF b a fun B1 => mulF F.P3t N.v2 fun a => mulF U a fun Bq1 => mulF F.P3t N.u2 fun a => mulF (ngF W) a fun Bj1 =>
  addF U W fun s => mulF F.apt P.w fun a => mulF a s fun a => mulF F.aqt N.v2 fun b => mulF b U fun b => addF a b fun a => mulF F.ajt N.u2 fun b => mulF b W fun b => addF a b fun g1 => mulF F.D1t N.u3 fun a => mulF W a fun D1 =>
  smF 3 U fun U3 => smF 3 W fun W3 => mulF U3 N.v2 fun a => mulF W3 N.u2 fun b => subF a b fun a => mulF a P.ip fun lp => mulF U3 P.vq fun lq => mulF W3 P.uj fun lj => K ⟨B1, Bq1, Bj1, ngF g1, D1, ngF W, ngF U, lp, ngF lq, lj⟩

theorem dir2F_ok {F : FC} {N : NR} {P : PR} {K : DR → Option A} {r : A} (h : dir2F F N P K = some r) : ∃ d : DR, K d = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {C : CC} {δp δq δj lap laq laj u v hp hq hj : ℂ}, F.Ok μ C δp δq δj lap laq laj →
    N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj) → P.Ok μ C u v hp hq hj → d.Ok μ (C.E2 δp δq δj lap laq laj u v) := by
  unfold dir2F at h
  obtain ⟨_, h, A1⟩ := mulH h
  obtain ⟨_, h, A2⟩ := addH h
  obtain ⟨_, h, A3⟩ := mulH h
  obtain ⟨_, h, A4⟩ := mulH h
  obtain ⟨_, h, A5⟩ := mulH h
  obtain ⟨_, h, A6⟩ := mulH h
  obtain ⟨_, h, A7⟩ := subH h
  obtain ⟨_, h, A8⟩ := mulH h
  obtain ⟨_, h, A9⟩ := mulH h
  obtain ⟨_, h, A10⟩ := mulH h
  obtain ⟨_, h, A11⟩ := mulH h
  obtain ⟨_, h, B1⟩ := addH h
  obtain ⟨_, h, B2⟩ := mulH h
  obtain ⟨_, h, B3⟩ := mulH h
  obtain ⟨_, h, B4⟩ := mulH h
  obtain ⟨_, h, B5⟩ := mulH h
  obtain ⟨_, h, B6⟩ := addH h
  obtain ⟨_, h, B7⟩ := mulH h
  obtain ⟨_, h, B8⟩ := mulH h
  obtain ⟨_, h, B9⟩ := addH h
  obtain ⟨_, h, B10⟩ := mulH h
  obtain ⟨_, h, B11⟩ := mulH h
  obtain ⟨_, h, C1⟩ := smH h
  obtain ⟨_, h, C2⟩ := smH h
  obtain ⟨_, h, C3⟩ := mulH h
  obtain ⟨_, h, C4⟩ := mulH h
  obtain ⟨_, h, C5⟩ := subH h
  obtain ⟨_, h, C6⟩ := mulH h
  obtain ⟨_, h, C7⟩ := mulH h
  obtain ⟨_, h, C8⟩ := mulH h
  refine ⟨_, h, fun {μ} hμ {C δp δq δj lap laq laj u v hp hq hj} F' O Q => ?_⟩
  have o3 : Ho μ N.u2 (u ^ 2) := O.u2
  have o4 : Ho μ N.v2 (v ^ 2) := O.v2
  have o5 : Ho μ N.u3 (u ^ 3) := O.u3
  have kU := A1 hμ F'.U1 o5
  have kW := A2 hμ F'.W0 kU
  have k3 := C1 hμ kU
  have k4 := C2 hμ kW
  exact ⟨(A7 hμ (A6 hμ kW (A5 hμ F'.P2t o3)) (A4 hμ kU (A3 hμ F'.P1t o4))).cg (by unfold CC.E2 dvG; ring), (A9 hμ kU (A8 hμ F'.P3t o4)).cg (by unfold CC.E2 dvG; ring), (A11 hμ (ngH hμ kW) (A10 hμ F'.P3t o3)).cg (by unfold CC.E2 dvG; ring),
    (ngH hμ (B9 hμ (B6 hμ (B3 hμ (B2 hμ F'.apt Q.w) (B1 hμ kU kW)) (B5 hμ (B4 hμ F'.aqt o4) kU)) (B8 hμ (B7 hμ F'.ajt o3) kW))).cg (by unfold CC.E2 dvG; ring), (B11 hμ kW (B10 hμ F'.D1t o5)).cg (by unfold CC.E2 dvG; ring),
    ngH hμ kW, ngH hμ kU, (C6 hμ (C5 hμ (C3 hμ k3 o4) (C4 hμ k4 o3)) Q.ip).cg (by unfold CC.E2 dvG; push_cast; ring), (ngH hμ (C7 hμ k3 Q.vq)).cg (by unfold CC.E2 dvG; push_cast; ring), (C8 hμ k4 Q.uj).cg (by unfold CC.E2 dvG; push_cast; ring)⟩

/-! ## relation and light mass along a direction, by letters -/

/-- the parts of the relation (`h_p`, `h_q`, `h_j`) and of the light mass (`h_j`, `h_q`) in one direction -/
def dirF (P : PR) (d : DR) (K : FR → FR → FR → FR → FR → Option A) : Option A :=
  addF d.ku d.kv fun a => addF a d.lp fun a => mulF P.B a fun a => addF d.B1 a fun a => mulF P.tp a fun rp => addF d.kv d.lq fun b => mulF P.Bq b fun b => addF d.Bq1 b fun b => mulF P.tq b fun rq =>
  addF d.ku d.lj fun e => mulF P.Bj e fun e => addF d.Bj1 e fun e => mulF P.tj e fun rj => mulF d.B1 P.D fun h1 => mulF P.B d.D1 fun h2 => addF h1 h2 fun h3 => mulF P.g h3 fun h4 => mulF d.g1 P.BD fun h5 => subF h5 h4 fun E =>
  smF 3 d.ku fun ku3 => addF ku3 d.lj fun mj => mulF P.gBD mj fun mj => addF E mj fun mj => mulF P.Tj mj fun fj => smF 3 d.kv fun kv3 => addF kv3 d.lq fun mq => mulF P.gBD mq fun mq => addF E mq fun mq => mulF P.Tq mq fun fq => K rp rq rj fj fq

/-- the parts of `fdV` -/
def fjV (B g D u hj : ℂ) (E : DV) : ℂ := u ^ 2 * (u * hj) * (E.g1 * (B * D) - g * (E.B1 * D + B * E.D1) + g * (B * D) * (3 * E.ku + E.lj))
def fqV (B g D v hq : ℂ) (E : DV) : ℂ := v ^ 2 * (v * hq) * (E.g1 * (B * D) - g * (E.B1 * D + B * E.D1) + g * (B * D) * (3 * E.kv + E.lq))

theorem dirF_ok {P : PR} {d : DR} {K : FR → FR → FR → FR → FR → Option A} {r : A} (h : dirF P d K = some r) : ∃ rp rq rj fj fq : FR, K rp rq rj fj fq = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {C : CC} {u v hp hq hj : ℂ} {E : DV}, P.Ok μ C u v hp hq hj → d.Ok μ E →
    Ho μ rp (u * (v * hp) * (E.B1 + (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) * (E.ku + E.kv + E.lp))) ∧ Ho μ rq (v * hq * (E.Bq1 + (C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * (E.kv + E.lq))) ∧
      Ho μ rj (u * hj * (E.Bj1 + (C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * (E.ku + E.lj))) ∧ Ho μ fj (fjV (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (gO C.Ap C.Aq C.Aj u v) (C.D0 - C.D1 * u ^ 3) u hj E) ∧
        Ho μ fq (fqV (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (gO C.Ap C.Aq C.Aj u v) (C.D0 - C.D1 * u ^ 3) v hq E) := by
  unfold dirF at h
  obtain ⟨_, h, A1⟩ := addH h
  obtain ⟨_, h, A2⟩ := addH h
  obtain ⟨_, h, A3⟩ := mulH h
  obtain ⟨_, h, A4⟩ := addH h
  obtain ⟨_, h, A5⟩ := mulH h
  obtain ⟨_, h, A6⟩ := addH h
  obtain ⟨_, h, A7⟩ := mulH h
  obtain ⟨_, h, A8⟩ := addH h
  obtain ⟨_, h, A9⟩ := mulH h
  obtain ⟨_, h, A10⟩ := addH h
  obtain ⟨_, h, A11⟩ := mulH h
  obtain ⟨_, h, A12⟩ := addH h
  obtain ⟨_, h, A13⟩ := mulH h
  obtain ⟨_, h, B1⟩ := mulH h
  obtain ⟨_, h, B2⟩ := mulH h
  obtain ⟨_, h, B3⟩ := addH h
  obtain ⟨_, h, B4⟩ := mulH h
  obtain ⟨_, h, B5⟩ := mulH h
  obtain ⟨_, h, B6⟩ := subH h
  obtain ⟨_, h, C1⟩ := smH h
  obtain ⟨_, h, C2⟩ := addH h
  obtain ⟨_, h, C3⟩ := mulH h
  obtain ⟨_, h, C4⟩ := addH h
  obtain ⟨_, h, C5⟩ := mulH h
  obtain ⟨_, h, C6⟩ := smH h
  obtain ⟨_, h, C7⟩ := addH h
  obtain ⟨_, h, C8⟩ := mulH h
  obtain ⟨_, h, C9⟩ := addH h
  obtain ⟨_, h, C10⟩ := mulH h
  refine ⟨_, _, _, _, _, h, fun {μ} hμ {C u v hp hq hj E} Q d' => ?_⟩
  have kE := B6 hμ (B5 hμ d'.g1 Q.BD) (B4 hμ Q.g (B3 hμ (B1 hμ d'.B1 Q.D) (B2 hμ Q.B d'.D1)))
  exact ⟨A5 hμ Q.tp (A4 hμ d'.B1 (A3 hμ Q.B (A2 hμ (A1 hμ d'.ku d'.kv) d'.lp))), A9 hμ Q.tq (A8 hμ d'.Bq1 (A7 hμ Q.Bq (A6 hμ d'.kv d'.lq))), A13 hμ Q.tj (A12 hμ d'.Bj1 (A11 hμ Q.Bj (A10 hμ d'.ku d'.lj))),
    C5 hμ Q.Tj (C4 hμ kE (C3 hμ Q.gBD (C2 hμ (C1 hμ d'.ku) d'.lj))), C10 hμ Q.Tq (C9 hμ kE (C8 hμ Q.gBD (C7 hμ (C6 hμ d'.kv) d'.lq)))⟩

/-! ## the classes -/

/-- one class with the signs `s2`, `s3`; `s`: skip it -/
def folC (s s2 s3 : Bool) (p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 : FR) (K : Bool → Option A) : Option A :=
  bsel s (K false) <| pmF s2 p1 q1 fun a => pmF s3 a j1 fun R1 => pmF s2 p2 q2 fun a => pmF s3 a j2 fun R2 => pmF (s2 == s3) fj1 (ngF fq1) fun F1 => pmF (s2 == s3) fj2 (ngF fq2) fun F2 =>
    mulF R1 F2 fun a => mulF R2 F1 fun b => subF a b fun J => nzF J K

theorem folC_ok {s s2 s3 : Bool} {p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 : FR} {K : Bool → Option A} {r : A} (h : folC s s2 s3 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 K = some r) : ∃ b : Bool, K b = some r ∧ (b = true → ∀ {μ : ℕ → ℂ}, Mo L35.y μ →
    ∀ {a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : ℂ}, Ho μ p1 a1 → Ho μ q1 b1 → Ho μ j1 c1 → Ho μ fj1 d1 → Ho μ fq1 e1 → Ho μ p2 a2 → Ho μ q2 b2 → Ho μ j2 c2 → Ho μ fj2 d2 → Ho μ fq2 e2 →
      (a1 + sgn s2 * b1 + sgn s3 * c1) * (sgn s3 * d2 - sgn s2 * e2) - (a2 + sgn s2 * b2 + sgn s3 * c2) * (sgn s3 * d1 - sgn s2 * e1) ≠ 0) := by
  unfold folC at h
  cases s with
  | true => rw [bsel_t] at h; exact ⟨false, h, fun h0 => absurd h0 (by simp)⟩
  | false =>
    rw [bsel_f] at h
    obtain ⟨_, h, A1⟩ := pmH h
    obtain ⟨_, h, A2⟩ := pmH h
    obtain ⟨_, h, A3⟩ := pmH h
    obtain ⟨_, h, A4⟩ := pmH h
    obtain ⟨_, h, A5⟩ := pmH h
    obtain ⟨_, h, A6⟩ := pmH h
    obtain ⟨_, h, A7⟩ := mulH h
    obtain ⟨_, h, A8⟩ := mulH h
    obtain ⟨_, h, A9⟩ := subH h
    obtain ⟨b, h, A10⟩ := nzH h
    refine ⟨b, h, fun hb μ hμ a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 h0 => ?_⟩
    refine A10 hb hμ (A9 hμ (A7 hμ (A2 hμ (A1 hμ k1 k2) k3) (A6 hμ k9 (ngH hμ k10))) (A8 hμ (A4 hμ (A3 hμ k6 k7) k8) (A5 hμ k4 (ngH hμ k5)))) ?_
    have e : sgn (s2 == s3) = sgn s2 * sgn s3 := (sgn_mul s2 s3).symm
    have sq := sgn_sq s3
    rw [e]
    linear_combination sgn s3 * h0 - ((a1 + sgn s2 * b1 + sgn s3 * c1) * d2 - (a2 + sgn s2 * b2 + sgn s3 * c2) * d1) * sq

/-- **the fold test for the classes that are alive**; `d` = classes that are dead already -/
def folF (c : Fin 6) (R : MR2) (F : FC) (d : ℕ) (N : NR) : Option ℕ :=
  polF c R N fun P => dir1F F N P fun d1 => dirF P d1 fun p1 q1 j1 fj1 fq1 => dir2F F N P fun d2 => dirF P d2 fun p2 q2 j2 fj2 fq2 =>
    folC (ddB d 0) true true p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 fun b0 => folC (ddB d 1) false true p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 fun b1 =>
      folC (ddB d 2) true false p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 fun b2 => folC (ddB d 3) false false p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 fun b3 => some (bits b0 b1 b2 b3)

/-- **the fold test** at a point of a node -/
theorem folF_ok {c : Fin 6} {R : MR2} {F : FC} {d m : ℕ} {N : NR} (h : folF c R F d N = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 u v hp hq hj δp δq δj lap laq laj : ℂ}
    (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) (O : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) (G : F.Ok μ (ccOf c x y w2 w3 z2 z3 A2 A3) δp δq δj lap laq laj) :
    ∀ i < 4, m.testBit i = true → jC (ccOf c x y w2 w3 z2 z3 A2 A3) δp δq δj lap laq laj u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) ≠ 0 := by
  unfold folF at h
  obtain ⟨P, h, H1⟩ := polF_ok h
  obtain ⟨d1, h, H2⟩ := dir1F_ok h
  obtain ⟨p1, q1, j1, fj1, fq1, h, H3⟩ := dirF_ok h
  obtain ⟨d2, h, H4⟩ := dir2F_ok h
  obtain ⟨p2, q2, j2, fj2, fq2, h, H5⟩ := dirF_ok h
  obtain ⟨b0, h, B0⟩ := folC_ok h
  obtain ⟨b1, h, B1⟩ := folC_ok h
  obtain ⟨b2, h, B2⟩ := folC_ok h
  obtain ⟨b3, h, B3⟩ := folC_ok h
  rw [Option.some.injEq] at h
  obtain ⟨t0, t1, t2, t3⟩ := bits_ok b0 b1 b2 b3
  have Q := H1 hμ V O
  obtain ⟨k1, k2, k3, k4, k5⟩ := H3 hμ Q (H2 hμ G O Q)
  obtain ⟨l1, l2, l3, l4, l5⟩ := H5 hμ Q (H4 hμ G O Q)
  rw [← h]
  -- the determinant of a class from its parts
  have key {t : ℂ} (e e' : ℂ) (s2 s3 : Bool) (h2 : e = sgn s2) (h3 : e' = sgn s3) (H : t ≠ 0) (he : jC (ccOf c x y w2 w3 z2 z3 A2 A3) δp δq δj lap laq laj u v hp (sgn s2 * hq) (sgn s3 * hj) = t) :
      jC (ccOf c x y w2 w3 z2 z3 A2 A3) δp δq δj lap laq laj u v hp (e * hq) (e' * hj) ≠ 0 := by rw [h2, h3, he]; exact H
  have s0 : T2c.e2 0 = sgn true ∧ T2c.e3 0 = sgn true ∧ T2c.e2 1 = sgn false ∧ T2c.e3 1 = sgn true ∧ T2c.e2 2 = sgn true ∧ T2c.e3 2 = sgn false ∧ T2c.e2 3 = sgn false ∧ T2c.e3 3 = sgn false := by
    unfold T2c.e2 T2c.e3 sgn; norm_num
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := s0
  refine T2c.lt4 ?_ ?_ ?_ ?_
  · intro hi; rw [t0] at hi
    exact key _ _ true true u1 u2 (B0 hi hμ k1 k2 k3 k4 k5 l1 l2 l3 l4 l5) (by unfold jC jG rdV fdV fjV fqV; ring)
  · intro hi; rw [t1] at hi
    exact key _ _ false true u3 u4 (B1 hi hμ k1 k2 k3 k4 k5 l1 l2 l3 l4 l5) (by unfold jC jG rdV fdV fjV fqV; ring)
  · intro hi; rw [t2] at hi
    exact key _ _ true false u5 u6 (B2 hi hμ k1 k2 k3 k4 k5 l1 l2 l3 l4 l5) (by unfold jC jG rdV fdV fjV fqV; ring)
  · intro hi; rw [t3] at hi
    exact key _ _ false false u7 u8 (B3 hi hμ k1 k2 k3 k4 k5 l1 l2 l3 l4 l5) (by unfold jC jG rdV fdV fjV fqV; ring)

end K40W.Flt

#print axioms K40W.Flt.fbG_ok
#print axioms K40W.Flt.fcG_ok
#print axioms K40W.Flt.folF_ok

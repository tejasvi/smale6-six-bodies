import K40SX.MissV1
import K40W.PartV18

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SX.HulV1` (stripLow1, 2026-12-24): general registers inside the trees of a hull, and for the map into a hull

A hull (`K40W.Hul`) is the square round `u = ± 1` of a chart with a rough value of `v`; its trees are checked by `K40W.killT` (registers of T1b). At small `η` the coefficient of the third body is tiny and that evaluation loses it; here the leaves of `K40SX.LeafV1`, `K40SX.MissV1` on the squares of a hull:
* `unkW`: the register of `u` on a square of `[-2, 2] ^ 2`; `hulC`: the constants of a hull (rough value `C`, `- w_p / w_j / C ^ 3`, `- w_q / w_j / C ^ 3`); `nodH`, `nodI`: `v = C r` with the principal cube root;
* `gnH`, **`gnH_ok`** (general registers and a filter), `msH`, **`msH_ok`** (one letter missing); `hlK`: leaf numbers below 16384 as `killT`, `16384 + z`, `16384 + 128 + w`; **`hulOk_ofY`**;
* `mapG`, **`mapG_ok`**: the image of a square lies in a hull, from general registers (also `|v| < 1/8`).
-/

namespace K40SX

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G RGC.K40B.Curve

section Prg

variable {A : Type} {r : A}

/-- the register of the unknown on a square of `[-2, 2] ^ 2` -/
def unkW (n : Nk) (K : FR → Option A) : Option A :=
  onlyIf (Nat.ble n.k (nat_lit 30)) (fnat (kMw n) fun um => onlyIf (Nat.beq (Nat.land um WM) (nat_lit 0)) (fnat (kAw n) fun ua => fnat (kBw n) fun ub => K ⟨ua, ub, um, 30⟩))

theorem unkW_ok {n : Nk} {K : FR → Option A} (h : unkW n K = some r) : ∃ U : FR, K U = some r ∧ ∀ {t1 t2 t3 : ℝ}, |t1| ≤ 1 → |t2| ≤ 1 → |t3| ≤ 1 → ∀ {u : ℂ}, regW n u → ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ Ho (L35.mu t1 t2 t3 ζ) U u := by
  unfold unkW at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  rw [fnat_eq] at h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  rw [fnat_eq, fnat_eq] at h
  refine ⟨_, h, fun {t1 t2 t3} h1 h2 h3 {u} hu => ?_⟩
  obtain ⟨ζ, hζ, ru⟩ := nkW_point1 h1 h2 h3 hu (Nat.le_of_ble_eq_true c1) (Nat.eq_of_beq_eq_true c2)
  exact ⟨ζ, hζ, fun _ => ⟨ru, Nat.eq_of_beq_eq_true c2⟩⟩

/-- the constants of a hull -/
def hulC (c : Fin 6) (R : MR2) (l1 l2 : ℕ) (K : FR → FR → FR → Option A) : Option A :=
  cstF (Nat.sub l1 (nat_lit 8192)) (Nat.sub (nat_lit 8192) l1) (Nat.sub l2 (nat_lit 8192)) (Nat.sub (nat_lit 8192) l2) 10 fun C => mulF C C fun C2 => mulF C2 C fun C3 => invF C3 fun i =>
    mulF (ngF (oP c oneF R.w2 R.w3)) (oJ c oneF R.j2 R.j3) fun G0 => mulF G0 i fun g0 => mulF (ngF (oQ c oneF R.w2 R.w3)) (oJ c oneF R.j2 R.j3) fun G1 => mulF G1 i fun g1 => K C g0 g1

theorem cst_lcV (l1 l2 : ℕ) : cstV (Nat.sub l1 8192) (Nat.sub 8192 l1) (Nat.sub l2 8192) (Nat.sub 8192 l2) 10 = lcV l1 l2 := by
  have d (a : ℕ) : ((Nat.sub a 8192 : ℕ) : ℤ) - ((Nat.sub 8192 a : ℕ) : ℤ) = (a : ℤ) - 8192 := by
    show ((a - 8192 : ℕ) : ℤ) - ((8192 - a : ℕ) : ℤ) = (a : ℤ) - 8192
    omega
  unfold cstV lcV; rw [d, d]

theorem hulC_ok {c : Fin 6} {R : MR2} {l1 l2 : ℕ} {K : FR → FR → FR → Option A} (h : hulC c R l1 l2 K = some r) : ∃ C g0 g1 : FR, K C g0 g1 = some r ∧ ∀ {P : Type} {μ : P → ℕ → ℂ}, (∀ p, Mo L35.y (μ p)) → ∀ {v : MW}, R.Ok μ v → ∀ p,
    lcV l1 l2 ≠ 0 ∧ Ho (μ p) C (lcV l1 l2) ∧ Ho (μ p) g0 (-wP c v.w2 v.w3 * (wJ c v.w2 v.w3)⁻¹ * (lcV l1 l2 ^ 3)⁻¹) ∧ Ho (μ p) g1 (-wQ c v.w2 v.w3 * (wJ c v.w2 v.w3)⁻¹ * (lcV l1 l2 ^ 3)⁻¹) := by
  unfold hulC at h
  obtain ⟨C, h, H1⟩ := cstF_ok h
  obtain ⟨C2, h, H2⟩ := mulF_ok h
  obtain ⟨C3, h, H3⟩ := mulF_ok h
  obtain ⟨i, h, H4⟩ := invF_ok h
  obtain ⟨G0, h, H5⟩ := mulF_ok h
  obtain ⟨g0, h, H6⟩ := mulF_ok h
  obtain ⟨G1, h, H7⟩ := mulF_ok h
  obtain ⟨g1, h, H8⟩ := mulF_ok h
  refine ⟨C, g0, g1, h, fun {P μ} hμ {v} O p => ?_⟩
  have o1 := oneF_ok hμ
  have k1 := H1 μ hμ
  rw [cst_lcV] at k1
  have k3 := H3 μ hμ _ _ (H2 μ hμ _ _ k1 k1) k1
  obtain ⟨n3, k4⟩ := H4 μ hμ _ k3
  have k5 := H5 μ hμ _ _ (ngF_ok hμ (oP_hol c o1 O.hw2 O.hw3)) (oJ_hol c o1 O.hj2 O.hj3)
  have k7 := H7 μ hμ _ _ (ngF_ok hμ (oQ_hol c o1 O.hw2 O.hw3)) (oJ_hol c o1 O.hj2 O.hj3)
  refine ⟨fun h0 => n3 p (by rw [h0, mul_zero]), k1.at p, ((H6 μ hμ _ _ k5 k4).at p).congr fun _ => ?_, ((H8 μ hμ _ _ k7 k4).at p).congr fun _ => ?_⟩
  · rw [oJ_inv, ← oP_w, ← oJ_w]; congr 2; ring
  · rw [oJ_inv, ← oQ_w, ← oJ_w]; congr 2; ring

/-- the constants as a value -/
def hulO (c : Fin 6) (R : MR2) (l1 l2 : ℕ) : Option (FR × FR × FR) := hulC c R l1 l2 fun C g0 g1 => some (C, g0, g1)

/-- the value of `v` on a square of a hull -/
def nodI (C g0 g1 U : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  mulF U U fun u2 => mulF u2 U fun u3 => mulF g1 u3 fun m => addG m g0 fun z => cbS z fun r => mulF C r fun v => mulF v v fun v2 => K u2 u3 v v2

theorem sec_half {w : ℂ} (h : ‖w - 1‖ ≤ 1 / 2) : Sec w := by
  have h1 := (Complex.abs_re_le_norm _).trans h
  have h2 := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re, Complex.one_re, abs_le] at h1
  rw [Complex.sub_im, Complex.one_im, sub_zero, abs_le] at h2
  exact ⟨by linarith [h1.1], by nlinarith [h1.1, h2.1, h2.2]⟩

theorem nodI_ok {C g0 g1 U : FR} {K : FR → FR → FR → FR → Option A} (h : nodI C g0 g1 U K = some r) : ∃ u2 u3 v v2 : FR, K u2 u3 v v2 = some r ∧ ∀ μ : ℕ → ℂ, Mo L35.y μ → ∀ {c0 G0 G1 u z : ℂ}, c0 ≠ 0 → Ho μ C c0 → Ho μ g0 (G0 * (c0 ^ 3)⁻¹) → Ho μ g1 (G1 * (c0 ^ 3)⁻¹) →
    Ho μ U u → z ^ 3 = G0 + G1 * u ^ 3 → ‖z - c0‖ ≤ ‖c0‖ / 2 → Ho μ u2 (u ^ 2) ∧ Ho μ u3 (u ^ 3) ∧ Ho μ v z ∧ Ho μ v2 (z ^ 2) := by
  unfold nodI at h
  obtain ⟨u2, h, H1⟩ := mulF_ok h
  obtain ⟨u3, h, H2⟩ := mulF_ok h
  obtain ⟨m, h, H3⟩ := mulF_ok h
  obtain ⟨y, h, H4⟩ := addG_ok h
  obtain ⟨rr, h, H5⟩ := cbS_ok h
  obtain ⟨vv, h, H6⟩ := mulF_ok h
  obtain ⟨v2, h, H7⟩ := mulF_ok h
  refine ⟨_, _, _, _, h, fun μ hμ {c0 G0 G1 u z} n0 k1 k2 k3 k4 e1 e2 => ?_⟩
  have m : ∀ _ : Unit, Mo L35.y μ := fun _ => hμ
  have q1 := H1 _ m _ _ k4 k4
  have q2 := H2 _ m _ _ q1 k4
  have q3 := H3 _ m _ _ k3 q2
  have q4 := H4 _ m _ _ q3 k2
  obtain ⟨t, et, st, q5⟩ := H5 μ hμ _ q4
  have e3 : (z / c0) ^ 3 = t ^ 3 := by rw [et, div_pow, e1]; field_simp; ring
  have s2 : Sec (z / c0) := by
    refine sec_half ?_
    rw [show z / c0 - 1 = (z - c0) / c0 by field_simp, norm_div, div_le_iff₀ (norm_pos_iff.mpr n0)]; linarith
  have e4 : c0 * t = z := by rw [← cbp_unique e3 s2 st]; field_simp
  have q6 : Ho μ vv z := (H6 _ m _ _ k1 q5).congr fun _ => e4
  exact ⟨q1.congr fun _ => by ring, q2.congr fun _ => by ring, q6, (H7 _ m _ _ q6 q6).congr fun _ => by ring⟩

/-- the registers of a node from `u, u ^ 2, u ^ 3, v, v ^ 2` -/
def tailN (lp lq lj U u2 u3 v v2 : FR) (K : NR → Option A) : Option A :=
  mulF v2 v fun v3 => subG v2 u2 fun dp => subG oneF v2 fun dq => subG u2 oneF fun dj => isqF dp fun sp => isqF dq fun sq => isqF dj fun sj => cuL lp sp fun hp => cuL lq sq fun hq => cuL lj sj fun hj => K ⟨U, v, u2, v2, u3, v3, hp, hq, hj⟩

theorem tailN_ok {lp lq lj U u2 u3 v v2 : FR} {K : NR → Option A} (h : tailN lp lq lj U u2 u3 v v2 K = some r) : ∃ N : NR, K N = some r ∧ ∀ μ : ℕ → ℂ, Mo L35.y μ → ∀ {u z a1 a2 a3 : ℂ}, Ho μ U u → Ho μ u2 (u ^ 2) → Ho μ u3 (u ^ 3) → Ho μ v z → Ho μ v2 (z ^ 2) → Ho μ lp a1 → Ho μ lq a2 → Ho μ lj a3 →
    ∃ s1 s2 s3 : ℂ, s1 ^ 2 * (z ^ 2 - u ^ 2) = 1 ∧ s2 ^ 2 * (1 - z ^ 2) = 1 ∧ s3 ^ 2 * (u ^ 2 - 1) = 1 ∧ N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => z) (fun _ => a1 * s1 ^ 3) (fun _ => a2 * s2 ^ 3) (fun _ => a3 * s3 ^ 3) := by
  unfold tailN at h
  obtain ⟨v3, h, H8⟩ := mulF_ok h
  obtain ⟨dp, h, H9⟩ := subG_ok h
  obtain ⟨dq, h, H10⟩ := subG_ok h
  obtain ⟨dj, h, H11⟩ := subG_ok h
  obtain ⟨sp, f1, h, H12⟩ := isqF_ok h
  obtain ⟨sq, f2, h, H13⟩ := isqF_ok h
  obtain ⟨sj, f3, h, H14⟩ := isqF_ok h
  obtain ⟨hp, h, H15⟩ := cuL_ok h
  obtain ⟨hq, h, H16⟩ := cuL_ok h
  obtain ⟨hj, h, H17⟩ := cuL_ok h
  refine ⟨_, h, fun μ hμ {u z a1 a2 a3} k1 k2 k3 k4 k5 l1 l2 l3 => ?_⟩
  have m : ∀ _ : Unit, Mo L35.y μ := fun _ => hμ
  obtain ⟨q1, g12⟩ := H12 _ m _ (H9 _ m _ _ k5 k2)
  obtain ⟨q2, g13⟩ := H13 _ m _ (H10 _ m _ _ (oneH hμ) k5)
  obtain ⟨q3, g14⟩ := H14 _ m _ (H11 _ m _ _ k2 (oneH hμ))
  exact ⟨_, _, _, q1 (), q2 (), q3 (), ⟨k1, k4, k2, k5, k3, (H8 _ m _ _ k5 k4).congr fun _ => by ring, H15 μ hμ _ _ l1 g12, H16 μ hμ _ _ l2 g13, H17 μ hμ _ _ l3 g14⟩⟩

/-- **general registers on a square of a hull**: every pair is dead by the filter `fl` -/
def gnH (ho : Option (FR × FR × FR)) (c : Fin 6) (R : MR2) (fl : ℕ → NR → Option ℕ) (n : Nk) : Bool := match ho with
  | none => false
  | some h => isT (unkW n fun U => nodI h.1 h.2.1 h.2.2 U fun u2 u3 v v2 => tailN (slp c R) (slq c R) (slj c R) U u2 u3 v v2 fun N => some (match fl 0 N with | none => false | some m => Nat.beq (Nat.land m (nat_lit 15)) (nat_lit 15)))

/-- the test with one missing letter from the registers of a square -/
def msK (c : Fin 6) (R : MR2) (w : ℕ) (U v u2 v2 : FR) : Option Bool := subG v2 u2 fun dp => subG oneF v2 fun dq => subG u2 oneF fun dj => cofM c R U v u2 v2 fun kp kq kj =>
  bsel (Nat.beq w (nat_lit 0)) (isqF dq fun s2 => isqF dj fun s3 => cuL kq s2 fun x => cuL kj s3 fun y => thrT x y kp dp)
    (bsel (Nat.beq w (nat_lit 1)) (isqF dp fun s1 => isqF dj fun s3 => cuL kp s1 fun x => cuL kj s3 fun y => thrT x y kq dq) (isqF dp fun s1 => isqF dq fun s2 => cuL kp s1 fun x => cuL kq s2 fun y => thrT x y kj dj))

/-- **one missing letter on a square of a hull** -/
def msH (ho : Option (FR × FR × FR)) (c : Fin 6) (R : MR2) (w : ℕ) (n : Nk) : Bool := match ho with
  | none => false
  | some h => isT (unkW n fun U => nodI h.1 h.2.1 h.2.2 U fun u2 _ v v2 => msK c R w U v u2 v2)

end Prg

section Lf

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {R : MR2} {p0 : Pnt} {v : MW} {A2 A3 α1 α2 α3 z2 z3 : ℂ}

theorem msK_ok {w : ℕ} {U vr u2 v2 : FR} (h : msK c R w U vr u2 v2 = some true) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {u z a1 a2 a3 σ1 σ2 σ3 : ℂ} (hA2 : Ho μ R.A2 A2) (hA3 : Ho μ R.A3 A3) (l1 : Ho μ (slp c R) a1) (l2 : Ho μ (slq c R) a2) (l3 : Ho μ (slj c R) a3)
    (ru : Ho μ U u) (g1 : Ho μ vr z) (g2 : Ho μ u2 (u ^ 2)) (g3 : Ho μ v2 (z ^ 2)) (d1 : σ1 ^ 2 * (z ^ 2 - u ^ 2) = 1) (d2 : σ2 ^ 2 * (1 - z ^ 2) = 1) (d3 : σ3 ^ 2 * (u ^ 2 - 1) = 1)
    (E : a1 * oP c 1 A2 A3 * (oJ c 1 A2 A3 * z ^ 2 - oQ c 1 A2 A3 * u ^ 2) * (u * z) * σ1 ^ 3 + a2 * oQ c 1 A2 A3 * (oP c 1 A2 A3 - oJ c 1 A2 A3 * z ^ 2) * z * σ2 ^ 3 + a3 * oJ c 1 A2 A3 * (oQ c 1 A2 A3 * u ^ 2 - oP c 1 A2 A3) * u * σ3 ^ 3 = 0) : False := by
  unfold msK at h
  obtain ⟨dp, h, G4⟩ := subG_ok h
  obtain ⟨dq, h, G5⟩ := subG_ok h
  obtain ⟨dj, h, G6⟩ := subG_ok h
  obtain ⟨kp, kq, kj, h, H2⟩ := cofM_ok h
  have m1 : ∀ _ : Unit, Mo L35.y μ := fun _ => hμ
  have g4 := G4 _ m1 _ _ g3 g2
  have g5 := G5 _ m1 _ _ (oneH hμ) g3
  have g6 := G6 _ m1 _ _ g2 (oneH hμ)
  obtain ⟨q1, q2, q3⟩ := H2 _ hμ hA2 hA3 l1 l2 l3 ru g1 g2 g3
  cases h0 : Nat.beq w 0 with
  | true =>
    rw [h0, bsel_t] at h
    obtain ⟨s2, f2, h, I2⟩ := isqF_ok h
    obtain ⟨s3, f3, h, I3⟩ := isqF_ok h
    obtain ⟨xx, h, X1⟩ := cuL_ok h
    obtain ⟨yy, h, X2⟩ := cuL_ok h
    obtain ⟨r2, i2⟩ := I2 _ m1 _ g5
    obtain ⟨r3, i3⟩ := I3 _ m1 _ g6
    exact thrT_ok hμ h (X1 _ hμ _ _ q2 i2) (X2 _ hμ _ _ q3 i3) q1 g4 (r2 ()) d2 (r3 ()) d3 d1 (by linear_combination E)
  | false =>
  rw [h0, bsel_f] at h
  cases h1 : Nat.beq w 1 with
  | true =>
    rw [h1, bsel_t] at h
    obtain ⟨s1, f1, h, I1⟩ := isqF_ok h
    obtain ⟨s3, f3, h, I3⟩ := isqF_ok h
    obtain ⟨xx, h, X1⟩ := cuL_ok h
    obtain ⟨yy, h, X2⟩ := cuL_ok h
    obtain ⟨r1, i1⟩ := I1 _ m1 _ g4
    obtain ⟨r3, i3⟩ := I3 _ m1 _ g6
    exact thrT_ok hμ h (X1 _ hμ _ _ q1 i1) (X2 _ hμ _ _ q3 i3) q2 g5 (r1 ()) d1 (r3 ()) d3 d2 (by linear_combination E)
  | false =>
    rw [h1, bsel_f] at h
    obtain ⟨s1, f1, h, I1⟩ := isqF_ok h
    obtain ⟨s2, f2, h, I2⟩ := isqF_ok h
    obtain ⟨xx, h, X1⟩ := cuL_ok h
    obtain ⟨yy, h, X2⟩ := cuL_ok h
    obtain ⟨r1, i1⟩ := I1 _ m1 _ g4
    obtain ⟨r2, i2⟩ := I2 _ m1 _ g5
    exact thrT_ok hμ h (X1 _ hμ _ _ q1 i1) (X2 _ hμ _ _ q2 i2) q3 g6 (r1 ()) d1 (r2 ()) d2 d3 (by linear_combination E)

/-- the cubic at a point of the chart -/
theorem cubW_eq (O : R.Ok (fun z => (fre p0 z).mu) v) {u z : ℂ} (hc : wP c v.w2 v.w3 + wQ c v.w2 v.w3 * u ^ 3 + wJ c v.w2 v.w3 * z ^ 3 = 0) : z ^ 3 = -wP c v.w2 v.w3 * (wJ c v.w2 v.w3)⁻¹ + -wQ c v.w2 v.w3 * (wJ c v.w2 v.w3)⁻¹ * u ^ 3 := by
  have nJ := (wne c O.good).2
  have : (wJ c v.w2 v.w3) * (wJ c v.w2 v.w3)⁻¹ = 1 := mul_inv_cancel₀ nJ
  linear_combination (-(z ^ 3)) * this + (wJ c v.w2 v.w3)⁻¹ * hc

/-- **general registers on a square of a hull are right** -/
theorem gnH_ok {T : ℂ → ℂ → ℂ → ℂ → ℂ → Prop} {fl : ℕ → NR → Option ℕ} {l1 l2 : ℕ} (hx : 0 < x) (hy : 0 < y) (O : R.Ok (fun z => (fre p0 z).mu) v) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (VL : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu p0.t1 p0.t2 p0.t3 ζ) (x : ℂ) (y : ℂ) v.w2 v.w3 z2 z3 A2 A3 α1 α2 α3) (hK : KilW c x y s b2 b3 A2 A3 v.w2 v.w3 α1 α2 α3 T) (hF : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → FlOk (L35.mu p0.t1 p0.t2 p0.t3 ζ) fl T)
    {n : Nk} (h : gnH (hulO c R l1 l2) c R fl n = true) {u z : ℂ} (hu : regW n u) {φ V t : ℝ} (hN : RealNum x y s b2 b3 φ V t) (P : CubAt c x y A2 A3 v.w2 v.w3 u z φ V) (hb : ‖z - lcV l1 l2‖ ≤ ‖lcV l1 l2‖ / 2) : False := by
  unfold gnH at h
  split at h
  · exact absurd h (by simp)
  rename_i q hq
  obtain ⟨C, g0, g1, hq, K⟩ := hulC_ok (show hulC c R l1 l2 (fun C g0 g1 => some (C, g0, g1)) = some q from hq)
  rw [Option.some.injEq] at hq
  subst hq
  obtain ⟨U, h, H⟩ := unkW_ok (isT_t h)
  obtain ⟨u2, u3, vr, v2, h, H1⟩ := nodI_ok h
  obtain ⟨N, h, H2⟩ := tailN_ok h
  rw [Option.some.injEq] at h
  split at h
  · exact absurd h (by simp)
  rename_i m hf
  have B := bits15 h
  obtain ⟨ζ, hζ, ru⟩ := H p0.h1 p0.h2 p0.h3 hu
  have hμ := L35.mo p0.h1 p0.h2 p0.h3 hζ
  have U1 : ∀ _ : Unit, Mo L35.y (L35.mu p0.t1 p0.t2 p0.t3 ζ) := fun _ => hμ
  obtain ⟨n0, k1, k2, k3⟩ := K (fun z => (fre p0 z).mo) O ⟨ζ, hζ⟩
  obtain ⟨e1, e2, e3, e4⟩ := H1 _ hμ n0 k1 k2 k3 ru (cubW_eq O P.cubW) hb
  obtain ⟨s1, s2, s3, r1, r2, r3, NN⟩ := H2 _ hμ ru e1 e2 e3 e4 (slp_ok U1 (VL ζ hζ) c) (slq_ok U1 (VL ζ hζ) c) (slj_ok U1 (VL ζ hζ) c)
  obtain ⟨σ1, σ2, σ3, f, hf', g⟩ := P.good hN.φ_pos hx hy a1 a2 a3
  have hσ : DatO c x y s b2 b3 A2 A3 v.w2 v.w3 α1 α2 α3 u z ⟨oI c * oP c σ1 σ2 σ3, oI c * oQ c σ1 σ2 σ3, oI c * oJ c σ1 σ2 σ3, f, φ, V, t⟩ := ⟨g.ord, hN, hf', P.u_ne, σ1, σ2, σ3, rfl, rfl, rfl, g⟩
  have NA := hF ζ hζ hf NN P.u_ne P.v_ne (pairOf ⟨s1, s2, s3⟩ ⟨oI c * oP c σ1 σ2 σ3, oI c * oQ c σ1 σ2 σ3, oI c * oJ c σ1 σ2 σ3, f, φ, V, t⟩).val (pairOf _ _).isLt (B _ (pairOf _ _).isLt)
  rw [e2_sgn, e3_sgn] at NA
  exact hK (l := ⟨s1, s2, s3⟩) P.cubW P.v_ne hσ (rootOf_self r1) (rootOf_self r2) (rootOf_self r3) NA rfl

/-- the last equation with the constants of the three pairs -/
theorem rowI {u z σ1 σ2 σ3 : ℂ} (g : GoodO c A2 A3 u z α1 α2 α3 (oI c * oP c σ1 σ2 σ3) (oI c * oQ c σ1 σ2 σ3) (oI c * oJ c σ1 σ2 σ3)) :
    (oI c * oP c α1 α2 α3) * oP c 1 A2 A3 * (oJ c 1 A2 A3 * z ^ 2 - oQ c 1 A2 A3 * u ^ 2) * (u * z) * (oI c * oP c σ1 σ2 σ3) ^ 3 + (oI c * oQ c α1 α2 α3) * oQ c 1 A2 A3 * (oP c 1 A2 A3 - oJ c 1 A2 A3 * z ^ 2) * z * (oI c * oQ c σ1 σ2 σ3) ^ 3 +
      (oI c * oJ c α1 α2 α3) * oJ c 1 A2 A3 * (oQ c 1 A2 A3 * u ^ 2 - oP c 1 A2 A3) * u * (oI c * oJ c σ1 σ2 σ3) ^ 3 = 0 := by linear_combination oI c * g.row

/-- **one missing letter on a square of a hull is right** -/
theorem msH_ok {w l1 l2 : ℕ} (hx : 0 < x) (hy : 0 < y) (O : R.Ok (fun z => (fre p0 z).mu) v) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (VL : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu p0.t1 p0.t2 p0.t3 ζ) (x : ℂ) (y : ℂ) v.w2 v.w3 z2 z3 A2 A3 α1 α2 α3)
    {n : Nk} (h : msH (hulO c R l1 l2) c R w n = true) {u z : ℂ} (hu : regW n u) {φ V t : ℝ} (hN : RealNum x y s b2 b3 φ V t) (P : CubAt c x y A2 A3 v.w2 v.w3 u z φ V) (hb : ‖z - lcV l1 l2‖ ≤ ‖lcV l1 l2‖ / 2) : False := by
  unfold msH at h
  split at h
  · exact absurd h (by simp)
  rename_i q hq
  obtain ⟨C, g0, g1, hq, K⟩ := hulC_ok (show hulC c R l1 l2 (fun C g0 g1 => some (C, g0, g1)) = some q from hq)
  rw [Option.some.injEq] at hq
  subst hq
  obtain ⟨U, h, H⟩ := unkW_ok (isT_t h)
  obtain ⟨u2, u3, vr, v2, h, H1⟩ := nodI_ok h
  obtain ⟨ζ, hζ, ru⟩ := H p0.h1 p0.h2 p0.h3 hu
  have hμ := L35.mo p0.h1 p0.h2 p0.h3 hζ
  have U1 : ∀ _ : Unit, Mo L35.y (L35.mu p0.t1 p0.t2 p0.t3 ζ) := fun _ => hμ
  obtain ⟨n0, k1, k2, k3⟩ := K (fun z => (fre p0 z).mo) O ⟨ζ, hζ⟩
  obtain ⟨e1, e2, e3, e4⟩ := H1 _ hμ n0 k1 k2 k3 ru (cubW_eq O P.cubW) hb
  obtain ⟨σ1, σ2, σ3, f, -, g⟩ := P.good hN.φ_pos hx hy a1 a2 a3
  have V' := VL ζ hζ
  exact msK_ok h hμ V'.hA2 V'.hA3 (slp_ok U1 V' c) (slq_ok U1 V' c) (slj_ok U1 V' c) ru e3 e1 e4 g.ord.dp g.ord.dq g.ord.dj (rowI g.ord)

end Lf

/-! ## a hull whose four trees are dead -/

/-- the leaves of a tree inside a hull -/
def hlK (ho : Option (FR × FR × FR)) (c : Fin 6) (R : MR2) (fl : ℕ → ℕ → NR → Option ℕ) (M : T1b.MB1) (N : T2c.MB2) (z : ℕ) (n : Nk) : Bool :=
  bsel (Nat.ble (nat_lit 16384) z) (bsel (Nat.ble (nat_lit 128) (Nat.sub z (nat_lit 16384))) (msH ho c R (Nat.sub (Nat.sub z (nat_lit 16384)) (nat_lit 128)) n) (gnH ho c R (fl (Nat.sub z (nat_lit 16384))) n)) (killT c R (fl z) M N n)

section Hl

variable {x y s g : ℝ} {b2 b3 : Bool} {R : MR2} {p0 : Pnt} {v : MW} {A2 A3 α1 α2 α3 z2 z3 : ℂ}

theorem hulOk_ofY {h : Hul} {fl : ℕ → ℕ → NR → Option ℕ} {T : ℂ → ℂ → ℂ → ℂ → ℂ → Prop} {M : T1b.MB1} {N : T2c.MB2} {q : ℂ} {κ' : T2c.Scl} (O : R.Ok (fun z => (fre p0 z).mu) v) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = v.w2) (hz3 : (y : ℂ) * z3 = v.w3) (hg : GLow b2 b3 s g)
    (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (l1 : M.lc1 = h.a.l1) (l2 : M.lc2 = h.a.l2) (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOkK h.a.c M q (L35.mu p0.t1 p0.t2 p0.t3 ζ) A2 A3 v.w2 v.w3 α1 α2 α3)
    (hN : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → T2c.InB2 N (L35.mu p0.t1 p0.t2 p0.t3 ζ) (ccOf h.a.c x y v.w2 v.w3 z2 z3 A2 A3) (oI h.a.c * oP h.a.c α1 α2 α3) (oI h.a.c * oQ h.a.c α1 α2 α3) (oI h.a.c * oJ h.a.c α1 α2 α3) κ' (x + y + x * y) (1 + x + y) g)
    (hR : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu p0.t1 p0.t2 p0.t3 ζ) (x : ℂ) (y : ℂ) v.w2 v.w3 z2 z3 A2 A3 α1 α2 α3) (hK : KilW h.a.c x y s b2 b3 A2 A3 v.w2 v.w3 α1 α2 α3 T)
    (hF : ∀ z, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → FlOk (L35.mu p0.t1 p0.t2 p0.t3 ζ) (fl z) T) {t : K40W.Tr × K40W.Tr × K40W.Tr × K40W.Tr} (ht : allH (hlK (hulO h.a.c R h.a.l1 h.a.l2) h.a.c R fl M N) h.g h.m t = true) : HulOk x y s b2 b3 A2 A3 v.w2 v.w3 h := by
  intro u z φ V t' hN' P hu hb
  refine allH_ok (P := fun u => ∀ z, CubAt h.a.c x y A2 A3 v.w2 v.w3 u z φ V → ‖z - lcV h.a.l1 h.a.l2‖ ≤ ‖lcV h.a.l1 h.a.l2‖ / 2 → False) (fun k n hk u hu z P hb => ?_) ht hu z P hb
  unfold hlK at hk
  cases h16 : Nat.ble 16384 k with
  | true =>
    rw [h16, bsel_t] at hk
    cases h128 : Nat.ble 128 (Nat.sub k 16384) with
    | true => rw [h128, bsel_t] at hk; exact msH_ok hx hy O a1 a2 a3 hR hk hu hN' P hb
    | false => rw [h128, bsel_f] at hk; exact gnH_ok hx hy O a1 a2 a3 hR hK (hF _) hk hu hN' P hb
  | false =>
    rw [h16, bsel_f] at hk
    obtain ⟨l, he⟩ := killT_out hk
    obtain ⟨σ1, σ2, σ3, f, hf, G⟩ := P.good hN'.φ_pos hx hy a1 a2 a3
    have hσ : DatO h.a.c x y s b2 b3 A2 A3 v.w2 v.w3 α1 α2 α3 u z ⟨oI h.a.c * oP h.a.c σ1 σ2 σ3, oI h.a.c * oQ h.a.c σ1 σ2 σ3, oI h.a.c * oJ h.a.c σ1 σ2 σ3, f, φ, V, t'⟩ := ⟨G.ord, hN', hf, P.u_ne, σ1, σ2, σ3, rfl, rfl, rfl, G⟩
    have k := evT_okK hx hy hz2 hz3 hg p0.h1 p0.h2 p0.h3 hM hN hR hK (hF k) he hu P.cubW P.v_ne (by rw [l1, l2]; exact hb) hσ
    rw [bit15] at k
    exact absurd k (by simp)

end Hl

/-! ## the map into a hull from general registers -/

/-- as `K40W.srcF`, from the registers of `u` and `v` -/
def srcG (U W : FR) (c : Fin 6) (h : Hul) : Option Bool :=
  bsel (Nat.beq h.a.c.val (kdA c).val) (invF U fun I => mulF W I fun Z => some (inH h.g h.m Z && inB h.a.l1 h.a.l2 I))
    (bsel (Nat.beq h.a.c.val (kdB c).val) (invF W fun I => mulF U I fun Z => some (inH h.g h.m Z && inB h.a.l1 h.a.l2 I)) (bsel (Nat.beq h.a.c.val (kdC c).val) (some (inH h.g h.m W && inB h.a.l1 h.a.l2 U)) none))

/-- **the image of a square lies in the hull**, general registers -/
def mapG (ko lo : Option FR) (c : Fin 6) (h : Hul) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => isT (unkN n fun U => nodM ka Lr U fun v _ _ _ _ _ => srcG U v c h)
  | _, _ => false

theorem mapG_ok {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {R : MR2} {p0 : Pnt} {v : MW} {L A2 A3 : ℂ} {l1 l2 : ℕ} (O : R.Ok (fun z => (fre p0 z).mu) v) (hL : L ^ 3 * wJ c v.w2 v.w3 = -wP c v.w2 v.w3) (hLc : ‖L - lcV l1 l2‖ ≤ ‖L‖ / 16) {h : Hul} {n : Nk}
    (hm : mapG (kapO c R) (rootO c R l1 l2) c h n = true) (H : HulOk x y s b2 b3 A2 A3 v.w2 v.w3 h) : NoUQ c x y s b2 b3 A2 A3 v.w2 v.w3 L (fun _ _ => True) {u | InL [n] u} := by
  intro u hu κ r hR _ φ V t hN P
  obtain ⟨m, hn, hu⟩ := hu
  rw [List.mem_singleton] at hn
  subst hn
  unfold mapG at hm
  split at hm
  swap
  · exact absurd hm (by simp)
  rename_i ka Lr hk hl
  obtain ⟨ka', hk, K1⟩ := kapN_ok (show kapN c R (fun ka => some ka) = some ka from hk)
  rw [Option.some.injEq] at hk
  subst hk
  obtain ⟨Lr', hl, K2⟩ := rootN_ok (show rootN c R l1 l2 (fun x => some x) = some Lr from hl)
  rw [Option.some.injEq] at hl
  subst hl
  obtain ⟨U, hm, H0⟩ := unkN_ok (isT_t hm)
  obtain ⟨vr, u2, v2, dp, dq, dj, heq, H1⟩ := nodM_ok hm
  obtain ⟨ζ, hζ, kU⟩ := H0 p0.h1 p0.h2 p0.h3 hu
  have hμ := L35.mo p0.h1 p0.h2 p0.h3 hζ
  have hμ' : ∀ z : {z : ℂ // ‖z‖ ≤ 1}, Mo L35.y (fre p0 z).mu := fun z => (fre p0 z).mo
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => L35.mu p0.t1 p0.t2 p0.t3 ζ) ()) := fun _ => hμ
  obtain ⟨kV, -⟩ := H1 _ hμ (K1 hμ' O hR.hκ ⟨ζ, hζ⟩) (K2 hμ' O hL hLc ⟨ζ, hζ⟩) kU hR.hr hR.r_re hR.g_re
  unfold srcG at heq
  cases a : Nat.beq h.a.c.val (kdA c).val with
  | true =>
    rw [a, bsel_t] at heq
    obtain ⟨I, heq, HI⟩ := invF_ok heq
    obtain ⟨W, heq, HW⟩ := mulF_ok heq
    rw [Option.some.injEq, Bool.and_eq_true] at heq
    obtain ⟨n0, i1⟩ := HI _ hU _ kU
    have w1 := HW _ hU _ _ kV i1
    have e : h.a.c = kdA c := Fin.ext (Nat.eq_of_beq_eq_true a)
    exact H _ _ φ V t hN (by rw [e]; exact cubAt_A P (n0 ())) (inH_ok heq.1 hU w1 ()) (inB_ok heq.2 hU i1 ())
  | false =>
    rw [a, bsel_f] at heq
    cases b : Nat.beq h.a.c.val (kdB c).val with
    | true =>
      rw [b, bsel_t] at heq
      obtain ⟨I, heq, HI⟩ := invF_ok heq
      obtain ⟨W, heq, HW⟩ := mulF_ok heq
      rw [Option.some.injEq, Bool.and_eq_true] at heq
      obtain ⟨n0, i1⟩ := HI _ hU _ kV
      have w1 := HW _ hU _ _ kU i1
      have e : h.a.c = kdB c := Fin.ext (Nat.eq_of_beq_eq_true b)
      exact H _ _ φ V t hN (by rw [e]; exact cubAt_B P (n0 ())) (inH_ok heq.1 hU w1 ()) (inB_ok heq.2 hU i1 ())
    | false =>
      rw [b, bsel_f] at heq
      cases d : Nat.beq h.a.c.val (kdC c).val with
      | true =>
        rw [d, bsel_t, Option.some.injEq, Bool.and_eq_true] at heq
        have e : h.a.c = kdC c := Fin.ext (Nat.eq_of_beq_eq_true d)
        exact H _ _ φ V t hN (by rw [e]; exact cubAt_C P) (inH_ok heq.1 hU kV ()) (inB_ok heq.2 hU kU ())
      | false => rw [d, bsel_f] at heq; exact absurd heq (by simp)

end K40SX

#print axioms K40SX.hulOk_ofY
#print axioms K40SX.mapG_ok

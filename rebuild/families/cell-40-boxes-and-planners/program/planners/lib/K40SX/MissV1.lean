import K40SX.LeafV1
import K40PD.TstV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SX.MissV1` (stripLow1, 2026-12-23): a leaf for squares where one of the three pair letters can not be made (two of the numbers `X1 ^ 2, X2 ^ 2, X3 ^ 2` may meet in the square)

The last equation of a datum is `Kp σp ^ 3 + Kq σq ^ 3 + Kj σj ^ 3 = 0`, `σ ^ 2 d = 1` for the three differences. If the letter `x` is missing, `|Kx| ^ 2 = |dx| ^ 3 |T ± T'| ^ 2` with the two other terms `T, T'`; the test shows by sizes that `|Kx| ^ 2` is smaller or larger for both signs
(`K40PD.feT`: no root and no inverse of `dx`, which may be 0). `nodM`, `msT`, **`msL`** (`w` = 0, 1, 2: the letter of `p`, `q`, `j` is missing); **`msL_ok`**: the test is `true` ⟹ `K40W.NoUQ` on the square.
-/

namespace K40SX

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G RGC.K40B.Curve

section Prg

variable {A : Type}

/-- the registers of a square without roots: `v, u ^ 2, v ^ 2` and the differences -/
def nodM (ka Lr U : FR) (K : FR → FR → FR → FR → FR → FR → Option A) : Option A :=
  mulF U U fun u2 => mulF u2 U fun u3 => mulF ka u3 fun z => addG z oneF fun g => cbS g fun r => mulF Lr r fun v => mulF v v fun v2 => subG v2 u2 fun dp => subG oneF v2 fun dq => subG u2 oneF fun dj => K v u2 v2 dp dq dj

/-- the coefficients of the last equation -/
def cofM (c : Fin 6) (R : MR2) (U v u2 v2 : FR) (K : FR → FR → FR → Option A) : Option A :=
  mulF (oJ c oneF R.A2 R.A3) v2 fun a1 => mulF (oQ c oneF R.A2 R.A3) u2 fun a2 => subG a1 a2 fun e1 => subG (oP c oneF R.A2 R.A3) a1 fun e2 => subG a2 (oP c oneF R.A2 R.A3) fun e3 => mulF U v fun uv =>
    mulF (slp c R) (oP c oneF R.A2 R.A3) fun x1 => mulF x1 e1 fun y1 => mulF y1 uv fun kp => mulF (slq c R) (oQ c oneF R.A2 R.A3) fun x2 => mulF x2 e2 fun y2 => mulF y2 v fun kq =>
      mulF (slj c R) (oJ c oneF R.A2 R.A3) fun x3 => mulF x3 e3 fun y3 => mulF y3 U fun kj => K kp kq kj

/-- `|z| ^ 2` is not `|d| ^ 3 |x ± y| ^ 2` -/
def thrT (x y z d : FR) : Option Bool := addG x y fun p => subG x y fun m => K40PD.feT p m z d

def msT (c : Fin 6) (R : MR2) (w : ℕ) (ka Lr U : FR) : Option Bool := nodM ka Lr U fun v u2 v2 dp dq dj => cofM c R U v u2 v2 fun kp kq kj =>
  bsel (Nat.beq w (nat_lit 0)) (isqF dq fun s2 => isqF dj fun s3 => cuL kq s2 fun x => cuL kj s3 fun y => thrT x y kp dp)
    (bsel (Nat.beq w (nat_lit 1)) (isqF dp fun s1 => isqF dj fun s3 => cuL kp s1 fun x => cuL kj s3 fun y => thrT x y kq dq) (isqF dp fun s1 => isqF dq fun s2 => cuL kp s1 fun x => cuL kq s2 fun y => thrT x y kj dj))

/-- **the leaf with one missing letter** -/
def msL (ko lo : Option FR) (c : Fin 6) (R : MR2) (w : ℕ) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => isT (unkN n fun U => msT c R w ka Lr U)
  | _, _ => false

variable {r : A}

theorem nodM_ok {ka Lr U : FR} {K : FR → FR → FR → FR → FR → FR → Option A} (h : nodM ka Lr U K = some r) : ∃ v u2 v2 dp dq dj : FR, K v u2 v2 dp dq dj = some r ∧ ∀ μ : ℕ → ℂ, Mo L35.y μ → ∀ {κ L u r : ℂ}, Ho μ ka κ → Ho μ Lr L → Ho μ U u →
    r ^ 3 = 1 + κ * u ^ 3 → 0 < r.re → 1 / 2 ≤ (1 + κ * u ^ 3).re → Ho μ v (L * r) ∧ Ho μ u2 (u ^ 2) ∧ Ho μ v2 ((L * r) ^ 2) ∧ Ho μ dp ((L * r) ^ 2 - u ^ 2) ∧ Ho μ dq (1 - (L * r) ^ 2) ∧ Ho μ dj (u ^ 2 - 1) := by
  unfold nodM at h
  obtain ⟨u2, h, H1⟩ := mulF_ok h
  obtain ⟨u3, h, H2⟩ := mulF_ok h
  obtain ⟨z, h, H3⟩ := mulF_ok h
  obtain ⟨g, h, H4⟩ := addG_ok h
  obtain ⟨rr, h, H5⟩ := cbS_ok h
  obtain ⟨vv, h, H6⟩ := mulF_ok h
  obtain ⟨v2, h, H7⟩ := mulF_ok h
  obtain ⟨dp, h, H9⟩ := subG_ok h
  obtain ⟨dq, h, H10⟩ := subG_ok h
  obtain ⟨dj, h, H11⟩ := subG_ok h
  refine ⟨_, _, _, _, _, _, h, fun μ hμ {κ L u r} k1 k2 k3 e1 e2 e3 => ?_⟩
  have m : ∀ _ : Unit, Mo L35.y μ := fun _ => hμ
  have g1 := H1 _ m _ _ k3 k3
  have g2 := H2 _ m _ _ g1 k3
  have g3 := H3 _ m _ _ k1 g2
  have g4 := H4 _ m _ _ g3 (oneH hμ)
  obtain ⟨t, et, st, g5⟩ := H5 μ hμ _ g4
  have er : t = r := cbp_unique (by rw [et, e1]; ring) st (sec_of e1 e2 e3)
  rw [er] at g5
  have g6 := H6 _ m _ _ k2 g5
  have g7 := H7 _ m _ _ g6 g6
  exact ⟨g6, g1.congr fun _ => by ring, g7.congr fun _ => by ring, (H9 _ m _ _ g7 g1).congr fun _ => by ring, (H10 _ m _ _ (oneH hμ) g7).congr fun _ => by ring, (H11 _ m _ _ g1 (oneH hμ)).congr fun _ => by ring⟩

theorem cofM_ok {c : Fin 6} {R : MR2} {U v u2 v2 : FR} {K : FR → FR → FR → Option A} (h : cofM c R U v u2 v2 K = some r) : ∃ kp kq kj : FR, K kp kq kj = some r ∧ ∀ μ : ℕ → ℂ, Mo L35.y μ → ∀ {A2 A3 a1 a2 a3 zu zv : ℂ}, Ho μ R.A2 A2 → Ho μ R.A3 A3 → Ho μ (slp c R) a1 → Ho μ (slq c R) a2 → Ho μ (slj c R) a3 →
    Ho μ U zu → Ho μ v zv → Ho μ u2 (zu ^ 2) → Ho μ v2 (zv ^ 2) → Ho μ kp (a1 * oP c 1 A2 A3 * (oJ c 1 A2 A3 * zv ^ 2 - oQ c 1 A2 A3 * zu ^ 2) * (zu * zv)) ∧ Ho μ kq (a2 * oQ c 1 A2 A3 * (oP c 1 A2 A3 - oJ c 1 A2 A3 * zv ^ 2) * zv) ∧
      Ho μ kj (a3 * oJ c 1 A2 A3 * (oQ c 1 A2 A3 * zu ^ 2 - oP c 1 A2 A3) * zu) := by
  unfold cofM at h
  obtain ⟨b1, h, H1⟩ := mulF_ok h
  obtain ⟨b2, h, H2⟩ := mulF_ok h
  obtain ⟨e1, h, H3⟩ := subG_ok h
  obtain ⟨e2, h, H4⟩ := subG_ok h
  obtain ⟨e3, h, H5⟩ := subG_ok h
  obtain ⟨uv, h, H6⟩ := mulF_ok h
  obtain ⟨x1, h, H7⟩ := mulF_ok h
  obtain ⟨y1, h, H8⟩ := mulF_ok h
  obtain ⟨kp, h, H9⟩ := mulF_ok h
  obtain ⟨x2, h, H10⟩ := mulF_ok h
  obtain ⟨y2, h, H11⟩ := mulF_ok h
  obtain ⟨kq, h, H12⟩ := mulF_ok h
  obtain ⟨x3, h, H13⟩ := mulF_ok h
  obtain ⟨y3, h, H14⟩ := mulF_ok h
  obtain ⟨kj, h, H15⟩ := mulF_ok h
  refine ⟨_, _, _, h, fun μ hμ {A2 A3 a1 a2 a3 zu zv} hA2 hA3 l1 l2 l3 hu hv hu2 hv2 => ?_⟩
  have m : ∀ _ : Unit, Mo L35.y μ := fun _ => hμ
  have oP' := oP_hol c (oneH hμ) hA2 hA3
  have oQ' := oQ_hol c (oneH hμ) hA2 hA3
  have oJ' := oJ_hol c (oneH hμ) hA2 hA3
  have g1 := H1 _ m _ _ oJ' hv2
  have g2 := H2 _ m _ _ oQ' hu2
  have g3 := H3 _ m _ _ g1 g2
  have g4 := H4 _ m _ _ oP' g1
  have g5 := H5 _ m _ _ g2 oP'
  have g6 := H6 _ m _ _ hu hv
  exact ⟨H9 _ m _ _ (H8 _ m _ _ (H7 _ m _ _ l1 oP') g3) g6, H12 _ m _ _ (H11 _ m _ _ (H10 _ m _ _ l2 oQ') g4) hv, H15 _ m _ _ (H14 _ m _ _ (H13 _ m _ _ l3 oJ') g5) hu⟩

end Prg

/-! ## the last equation with a missing letter -/

/-- two roots of the same number -/
theorem cub_pm {s σ d : ℂ} (h : s ^ 2 * d = 1) (h' : σ ^ 2 * d = 1) : σ ^ 3 = s ^ 3 ∨ σ ^ 3 = -s ^ 3 := by
  have nd : d ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
  have e : σ ^ 2 = s ^ 2 := mul_right_cancel₀ nd (h'.trans h.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by rw [e]; ring)

/-- the third term of a zero sum by its size -/
theorem thr_eq {X Y Z d σ : ℂ} (h : σ ^ 2 * d = 1) (e : X + Y + Z * σ ^ 3 = 0) : ‖Z‖ ^ 2 = ‖d‖ ^ 3 * ‖X + Y‖ ^ 2 := by
  have k : Z ^ 2 = d ^ 3 * (X + Y) ^ 2 := by
    have h3 : σ ^ 6 * d ^ 3 = 1 := by
      calc σ ^ 6 * d ^ 3 = (σ ^ 2 * d) ^ 3 := by ring
        _ = 1 := by rw [h, one_pow]
    have e' : X + Y = -(Z * σ ^ 3) := by linear_combination e
    rw [e']; linear_combination (-(Z ^ 2)) * h3
  have k' := congrArg norm k
  rwa [norm_pow, norm_mul, norm_pow, norm_pow] at k'

/-- **a zero sum of three terms with roots, two of them known up to the sign, contradicts the test** -/
theorem thrT_ok {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {x y z d : FR} {Ka Kb Kc sa sb σa σb σc da db dc : ℂ} (h : thrT x y z d = some true) (hx : Ho μ x (Ka * sa ^ 3)) (hy : Ho μ y (Kb * sb ^ 3)) (hz : Ho μ z Kc) (hd : Ho μ d dc)
    (ha : sa ^ 2 * da = 1) (ha' : σa ^ 2 * da = 1) (hb : sb ^ 2 * db = 1) (hb' : σb ^ 2 * db = 1) (hc : σc ^ 2 * dc = 1) (e : Ka * σa ^ 3 + Kb * σb ^ 3 + Kc * σc ^ 3 = 0) : False := by
  unfold thrT at h
  obtain ⟨p, h, H1⟩ := addG_ok h
  obtain ⟨n, h, H2⟩ := subG_ok h
  have m : ∀ _ : Unit, Mo L35.y μ := fun _ => hμ
  obtain ⟨n1, n2⟩ := K40PD.feT_ok hμ h (H1 _ m _ _ hx hy) (H2 _ m _ _ hx hy) hz hd
  have k := thr_eq hc e
  rcases cub_pm ha ha' with e1 | e1 <;> rcases cub_pm hb hb' with e2 | e2 <;> rw [e1, e2] at k
  · exact n1 k
  · refine n2 (by rw [k]; congr 3; ring)
  · refine n2 (k.trans ?_)
    rw [show Ka * -sa ^ 3 + Kb * sb ^ 3 = -(Ka * sa ^ 3 - Kb * sb ^ 3) by ring, norm_neg]
  · refine n1 (k.trans ?_)
    rw [show Ka * -sa ^ 3 + Kb * -sb ^ 3 = -(Ka * sa ^ 3 + Kb * sb ^ 3) by ring, norm_neg]

section Lf

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {R : MR2} {p0 : Pnt} {v : MW} {L : ℂ} {Q : ℂ → ℂ → Prop} {A2 A3 : ℂ}

/-- **the leaf with one missing letter is right** -/
theorem msL_ok {w l1 l2 : ℕ} (hx : 0 < x) (hy : 0 < y) (O : R.Ok (fun z => (fre p0 z).mu) v) {α1 α2 α3 z2 z3 : ℂ} (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (VL : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu p0.t1 p0.t2 p0.t3 ζ) (x : ℂ) (y : ℂ) v.w2 v.w3 z2 z3 A2 A3 α1 α2 α3)
    (hL : L ^ 3 * wJ c v.w2 v.w3 = -wP c v.w2 v.w3) (hLc : ‖L - lcV l1 l2‖ ≤ ‖L‖ / 16) {n : Nk} (h : msL (kapO c R) (rootO c R l1 l2) c R w n = true) : NoUQ c x y s b2 b3 A2 A3 v.w2 v.w3 L Q {u | InL [n] u} := by
  intro u hu κ r hR _ φ V t hN P
  obtain ⟨m, hm, hu⟩ := hu
  rw [List.mem_singleton] at hm
  subst hm
  unfold msL at h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i ka Lr hk hl
  obtain ⟨ka', hk, K1⟩ := kapN_ok (show kapN c R (fun ka => some ka) = some ka from hk)
  rw [Option.some.injEq] at hk
  subst hk
  obtain ⟨Lr', hl, K2⟩ := rootN_ok (show rootN c R l1 l2 (fun x => some x) = some Lr from hl)
  rw [Option.some.injEq] at hl
  subst hl
  obtain ⟨U, h, H⟩ := unkN_ok (isT_t h)
  unfold msT at h
  obtain ⟨vr, u2, v2, dp, dq, dj, h, H1⟩ := nodM_ok h
  obtain ⟨kp, kq, kj, h, H2⟩ := cofM_ok h
  obtain ⟨ζ, hζ, ru⟩ := H p0.h1 p0.h2 p0.h3 hu
  have hμ := L35.mo p0.h1 p0.h2 p0.h3 hζ
  have hμ' : ∀ z : {z : ℂ // ‖z‖ ≤ 1}, Mo L35.y (fre p0 z).mu := fun z => (fre p0 z).mo
  have U1 : ∀ _ : Unit, Mo L35.y (L35.mu p0.t1 p0.t2 p0.t3 ζ) := fun _ => hμ
  have V := VL ζ hζ
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := H1 _ hμ (K1 hμ' O hR.hκ ⟨ζ, hζ⟩) (K2 hμ' O hL hLc ⟨ζ, hζ⟩) ru hR.hr hR.r_re hR.g_re
  obtain ⟨q1, q2, q3⟩ := H2 _ hμ V.hA2 V.hA3 (slp_ok U1 V c) (slq_ok U1 V c) (slj_ok U1 V c) ru g1 g2 g3
  -- the datum
  obtain ⟨σ1, σ2, σ3, f, -, g⟩ := P.good hN.φ_pos hx hy a1 a2 a3
  obtain ⟨d1, d2, d3, row⟩ := g.ord
  have E : (oI c * oP c α1 α2 α3) * oP c 1 A2 A3 * (oJ c 1 A2 A3 * (L * r) ^ 2 - oQ c 1 A2 A3 * u ^ 2) * (u * (L * r)) * (oI c * oP c σ1 σ2 σ3) ^ 3 + (oI c * oQ c α1 α2 α3) * oQ c 1 A2 A3 * (oP c 1 A2 A3 - oJ c 1 A2 A3 * (L * r) ^ 2) * (L * r) * (oI c * oQ c σ1 σ2 σ3) ^ 3 +
      (oI c * oJ c α1 α2 α3) * oJ c 1 A2 A3 * (oQ c 1 A2 A3 * u ^ 2 - oP c 1 A2 A3) * u * (oI c * oJ c σ1 σ2 σ3) ^ 3 = 0 := by linear_combination oI c * row
  have m1 : ∀ _ : Unit, Mo L35.y (L35.mu p0.t1 p0.t2 p0.t3 ζ) := fun _ => hμ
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

end Lf

end K40SX

#print axioms K40SX.msL_ok

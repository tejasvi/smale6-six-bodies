import K40FE.PartZ1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SX.LeafV1` (stripLow1, 2026-12-23): two leaves of the tree run of cell 40 for small `η`, made with general registers

At small `η` the ratio `κ = w_q / w_p` of a chart is large and `|v|` may be small: the evaluation of the tree run (`K40W.Miss.ev3`) knows `κ / 2 ^ e` only roughly and has no value for `|v| < 1/8`. Here nothing of that evaluation is used:
* `unkN`: the register of the unknown `u` on a square; `kapN`: the register of `κ`; `rootN`: the register of the cube root `L` next to the rough value of a case;
* **the region leaf** `rgL`: `Re (κ u ^ 3) < - 1 / 2` on the whole square: no point of the chart's region; **`rgL_ok`**;
* **the general leaf** `gnL`: `v = L r` with the principal cube root `r` of `1 + κ u ^ 3`, the three roots, then ANY right filter with no dead pair before it: all four pairs must die; **`gnL_ok`**.
Both lemmas say: the test is `true` ⟹ `K40W.NoUQ` on the square (every property `Q`), so they fit into any run of trees as leaves with own numbers.
-/

namespace K40SX

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G RGC.K40B.Curve
open K40J.Sh (posRe posRe_ok)

/-! ## the registers -/

section Prg

variable {A : Type}

/-- the register of the unknown on a dyadic square -/
def unkN (n : Nk) (K : FR → Option A) : Option A :=
  onlyIf (Nat.ble n.k (nat_lit 30)) (fnat (kM n) fun um => onlyIf (Nat.beq (Nat.land um WM) (nat_lit 0)) (fnat (kA n) fun ua => fnat (kB n) fun ub => K ⟨ua, ub, um, 30⟩))

/-- the register of `κ = w_q / w_p` -/
def kapN (c : Fin 6) (R : MR2) (K : FR → Option A) : Option A := mulF (oQ c oneF R.w2 R.w3) (oP c oneF R.j2 R.j3) K

/-- the principal cube root -/
def cbS0 (x : FR) (K : FR → Option A) : Option A := cbF x fun r => onlyIf (posRe r) (onlyIf (sec60 r) (K r))
/-- the same for all sizes: `K40G.cbF` starts from a number of size 1.4 and does not arrive when `x` is larger than about 30 (`K40SE.cbS`): from 8 on (scale below 29) `x / 2 ^ (3 j)` first -/
def cbS (x : FR) (K : FR → Option A) : Option A := bsel (Nat.ble (nat_lit 29) x.q) (cbS0 x K)
  (frc (Nat.div (Nat.sub (nat_lit 31) x.q) (nat_lit 3)) fun j => cstF (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 0) (Nat.mul (nat_lit 3) j) fun c => mulF x c fun y => cbS0 y fun r => cstF (Nat.pow (nat_lit 2) j) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) fun d => mulF r d K)

/-- the register of the cube root `L` of `- w_p / w_j` next to the rough value `lcV l1 l2` -/
def rootN (c : Fin 6) (R : MR2) (l1 l2 : ℕ) (K : FR → Option A) : Option A :=
  cstF (Nat.sub l1 (nat_lit 8192)) (Nat.sub (nat_lit 8192) l1) (Nat.sub l2 (nat_lit 8192)) (Nat.sub (nat_lit 8192) l2) 10 fun C => mulF C C fun C2 => mulF C2 C fun C3 => invF C3 fun i => mulF (ngF (oP c oneF R.w2 R.w3)) (oJ c oneF R.j2 R.j3) fun G => mulF G i fun z => cbS z fun r => mulF C r K

variable {r : A}

theorem unkN_ok {n : Nk} {K : FR → Option A} (h : unkN n K = some r) : ∃ U : FR, K U = some r ∧ ∀ {t1 t2 t3 : ℝ}, |t1| ≤ 1 → |t2| ≤ 1 → |t3| ≤ 1 → ∀ {u : ℂ}, regK n u → ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ Ho (L35.mu t1 t2 t3 ζ) U u := by
  unfold unkN at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  rw [fnat_eq] at h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  rw [fnat_eq, fnat_eq] at h
  refine ⟨_, h, fun {t1 t2 t3} h1 h2 h3 {u} hu => ?_⟩
  obtain ⟨ζ, hζ, ru⟩ := nk_point1 h1 h2 h3 hu (Nat.le_of_ble_eq_true c1) (Nat.eq_of_beq_eq_true c2)
  exact ⟨ζ, hζ, fun _ => ⟨ru, Nat.eq_of_beq_eq_true c2⟩⟩

theorem wne (c : Fin 6) {v : MW} (G : v.Good) : wP c v.w2 v.w3 ≠ 0 ∧ wJ c v.w2 v.w3 ≠ 0 := by
  have one1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have n2 := G.n2
  have n3 := G.n3
  constructor <;> fin_cases c <;> assumption

theorem kapN_ok {c : Fin 6} {R : MR2} {K : FR → Option A} (h : kapN c R K = some r) : ∃ ka : FR, K ka = some r ∧ ∀ {P : Type} {μ : P → ℕ → ℂ}, (∀ p, Mo L35.y (μ p)) → ∀ {v : MW}, R.Ok μ v → ∀ {κ : ℂ}, wP c v.w2 v.w3 * κ = wQ c v.w2 v.w3 → ∀ p, Ho (μ p) ka κ := by
  unfold kapN at h
  obtain ⟨ka, h, N⟩ := mulF_ok h
  refine ⟨ka, h, fun {P μ} hμ {v} O {κ} hκ p => ?_⟩
  have o1 := oneF_ok hμ
  have k := N _ hμ _ _ (oQ_hol c o1 O.hw2 O.hw3) (oP_hol c o1 O.hj2 O.hj3)
  have nP := (wne c O.good).1
  have e : oQ c 1 v.w2 v.w3 * oP c 1 v.w2⁻¹ v.w3⁻¹ = κ := by rw [oP_inv, ← oP_w, ← oQ_w, ← hκ]; field_simp
  rw [← e]
  exact k.at p

theorem cbS0_ok {x : FR} {K : FR → Option A} (h : cbS0 x K = some r) : ∃ z : FR, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo L35.y μ → ∀ a : ℂ, Ho μ x a → ∃ s : ℂ, s ^ 3 = a ∧ Sec s ∧ Ho μ z s := by
  unfold cbS0 at h
  obtain ⟨z, h, H⟩ := cbF_ok h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  refine ⟨z, h, fun μ hμ a ha => ?_⟩
  obtain ⟨s, e, hs⟩ := H μ hμ a ha
  exact ⟨s, e, ⟨posRe_ok hμ hs c1, sec60_ok hμ hs c2⟩, hs⟩

theorem cbS_ok {x : FR} {K : FR → Option A} (h : cbS x K = some r) : ∃ z : FR, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo L35.y μ → ∀ a : ℂ, Ho μ x a → ∃ s : ℂ, s ^ 3 = a ∧ Sec s ∧ Ho μ z s := by
  unfold cbS at h
  cases c : Nat.ble (nat_lit 29) x.q with
  | true => rw [c, bsel_t] at h; exact cbS0_ok h
  | false =>
    rw [c, bsel_f, frc_eq] at h
    generalize Nat.div (Nat.sub (nat_lit 31) x.q) (nat_lit 3) = j at h
    obtain ⟨d1, h, H1⟩ := cstF_ok h
    obtain ⟨y1, h, H2⟩ := mulF_ok h
    obtain ⟨t, h, H3⟩ := cbS0_ok h
    obtain ⟨d2, h, H4⟩ := cstF_ok h
    obtain ⟨z, h, H5⟩ := mulF_ok h
    refine ⟨z, h, fun μ hμ a ha => ?_⟩
    have m : ∀ _ : Unit, Mo L35.y μ := fun _ => hμ
    have g1 := H1 (fun _ : Unit => μ) m
    have g2 := H2 (fun _ : Unit => μ) m _ _ ha g1
    obtain ⟨s, e, ⟨c1, c2⟩, hs⟩ := H3 μ hμ _ g2
    have g4 := H4 (fun _ : Unit => μ) m
    have g5 := H5 (fun _ : Unit => μ) m _ _ hs g4
    have v1 : cstV 1 0 0 0 (Nat.mul 3 j) = 1 / 2 ^ (3 * j) := by unfold cstV; rw [show Nat.mul 3 j = 3 * j from rfl]; push_cast; ring
    have v2 : cstV (Nat.pow 2 j) 0 0 0 0 = (((2 : ℝ) ^ j : ℝ) : ℂ) := by unfold cstV; rw [show Nat.pow 2 j = 2 ^ j from rfl]; push_cast; ring
    have pj : (0 : ℝ) < 2 ^ j := by positivity
    have e' : s ^ 3 = a * (1 / 2 ^ (3 * j)) := by rw [← v1]; exact e
    refine ⟨s * (((2 : ℝ) ^ j : ℝ) : ℂ), ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [mul_pow, e']; push_cast; rw [← pow_mul, mul_comm j 3]; field_simp
    · rw [Complex.re_mul_ofReal]; exact mul_pos c1 pj
    · rw [Complex.re_mul_ofReal, Complex.im_mul_ofReal, mul_pow, mul_pow]
      have := mul_lt_mul_of_pos_right c2 (by positivity : (0 : ℝ) < (2 ^ j) ^ 2)
      linarith
    · have k := g5; rw [v2] at k; exact k


/-- a number near 1 lies in the sector -/
theorem sec_near {z : ℂ} (h : ‖z⁻¹ - 1‖ ≤ 1 / 16) : Sec z := by
  obtain ⟨w, hw⟩ : ∃ w, w = z⁻¹ := ⟨_, rfl⟩
  rw [← hw] at h
  have h1 := (Complex.abs_re_le_norm _).trans h
  have h2 := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re, Complex.one_re, abs_le] at h1
  rw [Complex.sub_im, Complex.one_im, sub_zero, abs_le] at h2
  have w0 : 0 < Complex.normSq w := by rw [Complex.normSq_apply]; nlinarith [h1.1]
  have e : z = w⁻¹ := by rw [hw, inv_inv]
  have er : z.re = w.re / Complex.normSq w := by rw [e, Complex.inv_re]
  have ei : z.im = -w.im / Complex.normSq w := by rw [e, Complex.inv_im]
  refine ⟨by rw [er]; exact div_pos (by linarith [h1.1]) w0, ?_⟩
  rw [er, ei, div_pow, div_pow, ← mul_div_assoc]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  nlinarith [h1.1, h2.1, h2.2]

theorem rootN_ok {c : Fin 6} {R : MR2} {l1 l2 : ℕ} {K : FR → Option A} (h : rootN c R l1 l2 K = some r) : ∃ Lr : FR, K Lr = some r ∧ ∀ {P : Type} {μ : P → ℕ → ℂ}, (∀ p, Mo L35.y (μ p)) → ∀ {v : MW}, R.Ok μ v →
    ∀ {L : ℂ}, L ^ 3 * wJ c v.w2 v.w3 = -wP c v.w2 v.w3 → ‖L - lcV l1 l2‖ ≤ ‖L‖ / 16 → ∀ p, Ho (μ p) Lr L := by
  unfold rootN at h
  obtain ⟨C, h, H1⟩ := cstF_ok h
  obtain ⟨C2, h, H2⟩ := mulF_ok h
  obtain ⟨C3, h, H3⟩ := mulF_ok h
  obtain ⟨i, h, H4⟩ := invF_ok h
  obtain ⟨G, h, H5⟩ := mulF_ok h
  obtain ⟨z, h, H6⟩ := mulF_ok h
  obtain ⟨s, h, H7⟩ := cbS_ok h
  obtain ⟨Lr, h, H8⟩ := mulF_ok h
  refine ⟨Lr, h, fun {P μ} hμ {v} O {L} hL hLc p => ?_⟩
  have o1 := oneF_ok hμ
  obtain ⟨nP, nJ⟩ := wne c O.good
  have eC : cstV (Nat.sub l1 8192) (Nat.sub 8192 l1) (Nat.sub l2 8192) (Nat.sub 8192 l2) 10 = lcV l1 l2 := by
    have d (a : ℕ) : ((Nat.sub a 8192 : ℕ) : ℤ) - ((Nat.sub 8192 a : ℕ) : ℤ) = (a : ℤ) - 8192 := by
      show ((a - 8192 : ℕ) : ℤ) - ((8192 - a : ℕ) : ℤ) = (a : ℤ) - 8192
      omega
    unfold cstV lcV; rw [d, d]
  have g1 := H1 μ hμ
  have g2 := H2 μ hμ _ _ g1 g1
  have g3 := H3 μ hμ _ _ g2 g1
  obtain ⟨n3, g4⟩ := H4 μ hμ _ g3
  have g5 := H5 μ hμ _ _ (ngF_ok hμ (oP_hol c o1 O.hw2 O.hw3)) (oJ_hol c o1 O.hj2 O.hj3)
  have g6 := (H6 μ hμ _ _ g5 g4).at p
  obtain ⟨t, e, st, g7⟩ := H7 (μ p) (hμ p) _ g6
  have nC := n3 p
  rw [eC] at nC e g1
  have nC0 : lcV l1 l2 ≠ 0 := fun h0 => nC (by rw [h0, mul_zero])
  have nL : L ≠ 0 := fun h0 => nP (by have := hL; rw [h0] at this; linear_combination this)
  -- the root is `L / C`
  have e2 : (L / lcV l1 l2) ^ 3 = t ^ 3 := by
    rw [e, oJ_inv, ← oP_w, ← oJ_w]
    have : L ^ 3 = -wP c v.w2 v.w3 * (wJ c v.w2 v.w3)⁻¹ := by rw [← hL]; field_simp
    rw [div_pow, this]; field_simp
  have s2 : Sec (L / lcV l1 l2) := by
    refine sec_near ?_
    have e3 : (L / lcV l1 l2)⁻¹ - 1 = -((L - lcV l1 l2) / L) := by field_simp; ring
    rw [e3, norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.mpr nL)]; linarith
  have e4 := cbp_unique e2 s2 st
  have g8 := H8 (fun _ : Unit => μ p) (fun _ => hμ p) _ _ (fun _ => g1 p) g7
  have e5 : lcV l1 l2 * t = L := by rw [← e4]; field_simp
  exact g8.congr fun _ => e5

end Prg

/-! ## the region leaf -/

/-- `Re (κ u ^ 3) < - 1 / 2` on a square; `ka` = register of `κ` -/
def rgX (ka U : FR) : Option Bool := mulF U U fun u2 => mulF u2 U fun u3 => mulF ka u3 fun z => addG z z fun z2 => addG z2 oneF fun g => some (posRe (ngF g))

theorem rgX_ok {ka U : FR} (h : rgX ka U = some true) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {κ u : ℂ} (h1 : Ho μ ka κ) (h2 : Ho μ U u) : (1 + κ * u ^ 3).re < 1 / 2 := by
  unfold rgX at h
  obtain ⟨u2, h, H1⟩ := mulF_ok h
  obtain ⟨u3, h, H2⟩ := mulF_ok h
  obtain ⟨z, h, H3⟩ := mulF_ok h
  obtain ⟨z2, h, H4⟩ := addG_ok h
  obtain ⟨g, h, H5⟩ := addG_ok h
  have m : ∀ _ : Unit, Mo L35.y μ := fun _ => hμ
  have g1 := H1 _ m _ _ h2 h2
  have g2 := H2 _ m _ _ g1 h2
  have g3 := H3 _ m _ _ h1 g2
  have g4 := H4 _ m _ _ g3 g3
  have g5 := H5 _ m _ _ g4 (oneH hμ)
  have k := posRe_ok hμ (ngH hμ g5) (Option.some.inj h)
  have e : -(κ * (u * u * u) + κ * (u * u * u) + 1) = -(2 * (1 + κ * u ^ 3)) + 1 := by ring
  have k3 : (-(2 * (1 + κ * u ^ 3)) + 1).re = -(2 * (1 + κ * u ^ 3).re) + 1 := by
    have h2 : (2 : ℂ) * (1 + κ * u ^ 3) = (1 + κ * u ^ 3) + (1 + κ * u ^ 3) := by ring
    rw [h2, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.add_re]; ring
  rw [e, k3] at k
  linarith

/-- **the region leaf**: no point of the region of the chart in the square -/
def rgL (ko : Option FR) (n : Nk) : Bool := match ko with
  | none => false
  | some ka => isT (unkN n fun U => rgX ka U)

/-- the register of `κ` as a value -/
def kapO (c : Fin 6) (R : MR2) : Option FR := kapN c R fun ka => some ka
/-- the register of the root as a value -/
def rootO (c : Fin 6) (R : MR2) (l1 l2 : ℕ) : Option FR := rootN c R l1 l2 fun x => some x

section Lf

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {R : MR2} {p0 : Pnt} {v : MW} {L : ℂ} {Q : ℂ → ℂ → Prop} {A2 A3 : ℂ}

theorem isT_t {o : Option Bool} (h : isT o = true) : o = some true := by
  cases o with
  | none => exact absurd h (by simp [isT])
  | some b => cases b with
    | false => exact absurd h (by simp [isT])
    | true => rfl

/-- **the region leaf is right** -/
theorem rgL_ok (O : R.Ok (fun z => (fre p0 z).mu) v) {n : Nk} (h : rgL (kapO c R) n = true) : NoUQ c x y s b2 b3 A2 A3 v.w2 v.w3 L Q {u | InL [n] u} := by
  intro u hu κ r hR _ φ V t _ _
  obtain ⟨m, hm, hu⟩ := hu
  rw [List.mem_singleton] at hm
  subst hm
  unfold rgL at h
  split at h
  · exact absurd h (by simp)
  rename_i ka hk
  obtain ⟨ka', hk, K⟩ := kapN_ok (show kapN c R (fun ka => some ka) = some ka from hk)
  rw [Option.some.injEq] at hk
  subst hk
  obtain ⟨U, h, H⟩ := unkN_ok (isT_t h)
  obtain ⟨ζ, hζ, ru⟩ := H p0.h1 p0.h2 p0.h3 hu
  have hμ := L35.mo p0.h1 p0.h2 p0.h3 hζ
  have k := rgX_ok h hμ (K (fun z => (fre p0 z).mo) O hR.hκ ⟨ζ, hζ⟩) ru
  exact absurd hR.g_re (not_le.mpr k)

/-! ## the general leaf -/

/-- `l s ^ 3` -/
def cuL {A : Type} (l s : FR) (K : FR → Option A) : Option A := mulF s s fun s2 => mulF s2 s fun s3 => mulF l s3 K

theorem cuL_ok {A : Type} {r : A} {l s : FR} {K : FR → Option A} (h : cuL l s K = some r) : ∃ z : FR, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo L35.y μ → ∀ a b : ℂ, Ho μ l a → Ho μ s b → Ho μ z (a * b ^ 3) := by
  unfold cuL at h
  obtain ⟨s2, h, H1⟩ := mulF_ok h
  obtain ⟨s3, h, H2⟩ := mulF_ok h
  obtain ⟨z, h, H3⟩ := mulF_ok h
  refine ⟨z, h, fun μ hμ a b ha hb => ?_⟩
  have m : ∀ _ : Unit, Mo L35.y μ := fun _ => hμ
  exact (H3 _ m _ _ ha (H2 _ m _ _ (H1 _ m _ _ hb hb) hb)).congr fun _ => by ring

/-- the registers of a square: `ka` = `κ`, `Lr` = the cube root, `lp, lq, lj` = the constants of the three pairs -/
def nodG {A : Type} (ka Lr lp lq lj U : FR) (K : NR → Option A) : Option A :=
  mulF U U fun u2 => mulF u2 U fun u3 => mulF ka u3 fun z => addG z oneF fun g => cbS g fun r => mulF Lr r fun v => mulF v v fun v2 => mulF v2 v fun v3 =>
    subG v2 u2 fun dp => subG oneF v2 fun dq => subG u2 oneF fun dj => isqF dp fun sp => isqF dq fun sq => isqF dj fun sj =>
      cuL lp sp fun hp => cuL lq sq fun hq => cuL lj sj fun hj => K ⟨U, v, u2, v2, u3, v3, hp, hq, hj⟩

/-- the principal cube root of a number with real part at least 1/2 -/
theorem sec_of {r g : ℂ} (h : r ^ 3 = g) (h1 : 0 < r.re) (h2 : 1 / 2 ≤ g.re) : Sec r := by
  refine ⟨h1, ?_⟩
  have e : (r ^ 3).re = r.re * (r.re ^ 2 - 3 * r.im ^ 2) := by
    have : r ^ 3 = r * r * r := by ring
    rw [this, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
  rw [← h, e] at h2
  have : 0 < r.re ^ 2 - 3 * r.im ^ 2 := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.mp hn)
    linarith
  nlinarith [sq_nonneg r.im]

theorem nodG_ok {A : Type} {r : A} {ka Lr lp lq lj U : FR} {K : NR → Option A} (h : nodG ka Lr lp lq lj U K = some r) : ∃ N : NR, K N = some r ∧ ∀ μ : ℕ → ℂ, Mo L35.y μ → ∀ {κ L u r a1 a2 a3 : ℂ}, Ho μ ka κ → Ho μ Lr L → Ho μ U u → Ho μ lp a1 → Ho μ lq a2 → Ho μ lj a3 →
    r ^ 3 = 1 + κ * u ^ 3 → 0 < r.re → 1 / 2 ≤ (1 + κ * u ^ 3).re → ∃ s1 s2 s3 : ℂ, s1 ^ 2 * ((L * r) ^ 2 - u ^ 2) = 1 ∧ s2 ^ 2 * (1 - (L * r) ^ 2) = 1 ∧ s3 ^ 2 * (u ^ 2 - 1) = 1 ∧
      N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => L * r) (fun _ => a1 * s1 ^ 3) (fun _ => a2 * s2 ^ 3) (fun _ => a3 * s3 ^ 3) := by
  unfold nodG at h
  obtain ⟨u2, h, H1⟩ := mulF_ok h
  obtain ⟨u3, h, H2⟩ := mulF_ok h
  obtain ⟨z, h, H3⟩ := mulF_ok h
  obtain ⟨g, h, H4⟩ := addG_ok h
  obtain ⟨rr, h, H5⟩ := cbS_ok h
  obtain ⟨vv, h, H6⟩ := mulF_ok h
  obtain ⟨v2, h, H7⟩ := mulF_ok h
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
  refine ⟨_, h, fun μ hμ {κ L u r a1 a2 a3} k1 k2 k3 k4 k5 k6 e1 e2 e3 => ?_⟩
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
  have g8 := H8 _ m _ _ g7 g6
  have g9 := H9 _ m _ _ g7 g1
  have g10 := H10 _ m _ _ (oneH hμ) g7
  have g11 := H11 _ m _ _ g1 (oneH hμ)
  obtain ⟨q1, g12⟩ := H12 _ m _ g9
  obtain ⟨q2, g13⟩ := H13 _ m _ g10
  obtain ⟨q3, g14⟩ := H14 _ m _ g11
  refine ⟨_, _, _, ?_, ?_, ?_, ⟨k3, g6, g1.congr fun _ => by ring, g7.congr fun _ => by ring, g2.congr fun _ => by ring, g8.congr fun _ => by ring, H15 μ hμ _ _ k4 g12, H16 μ hμ _ _ k5 g13, H17 μ hμ _ _ k6 g14⟩⟩
  · have := q1 (); rw [show (L * r) ^ 2 - u ^ 2 = L * r * (L * r) - u * u by ring]; exact this
  · have := q2 (); rw [show 1 - (L * r) ^ 2 = 1 - L * r * (L * r) by ring]; exact this
  · have := q3 (); rw [show u ^ 2 - 1 = u * u - 1 by ring]; exact this

/-- **the general leaf**: every pair is dead by the filter `fl` on the registers of the square -/
def gnL (ko lo : Option FR) (c : Fin 6) (R : MR2) (fl : ℕ → NR → Option ℕ) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => isT (unkN n fun U => nodG ka Lr (slp c R) (slq c R) (slj c R) U fun N => some (match fl 0 N with | none => false | some m => Nat.beq (Nat.land m (nat_lit 15)) (nat_lit 15)))
  | _, _ => false

/-- a root is its own letter -/
theorem rootOf_self {s d : ℂ} (h : s ^ 2 * d = 1) : RootOf s d (s ^ 3) := by
  have ns : s ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
  have nd : d ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
  intro σ hσ
  have e : σ ^ 2 = s ^ 2 := mul_right_cancel₀ nd (hσ.trans h.symm)
  have pos : 0 < (s * (starRingEnd ℂ) s).re := by rw [Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_pos.mpr ns
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
  · have b : sb s σ = true := by unfold sb; rw [e]; exact decide_eq_true pos
    rw [b, e]; show s ^ 3 = 1 * s ^ 3; rw [one_mul]
  · have b : sb s σ = false := by unfold sb; rw [e]; refine decide_eq_false ?_; rw [neg_mul, Complex.neg_re]; linarith
    rw [b, e]; show (-s) ^ 3 = -1 * s ^ 3; ring

theorem bits15 {m : ℕ} (h : Nat.beq (Nat.land m 15) 15 = true) : ∀ i < 4, m.testBit i = true := by
  have h' : m &&& 15 = 15 := Nat.eq_of_beq_eq_true h
  intro i hi
  have k : (m &&& 15).testBit i = true := by rw [h']; interval_cases i <;> rfl
  rw [Nat.testBit_and, Bool.and_eq_true] at k
  exact k.1

/-- **the general leaf is right** for every filter `fl` with a statement `T` that kills the pairs (`K40FE.KilQ`; from `K40W.Kil` by `K40FE.kilQ_of`) -/
theorem gnL_ok {T : ℂ → ℂ → ℂ → ℂ → ℂ → Prop} {fl : ℕ → NR → Option ℕ} {l1 l2 : ℕ} (hx : 0 < x) (hy : 0 < y) (O : R.Ok (fun z => (fre p0 z).mu) v) {α1 α2 α3 z2 z3 : ℂ} (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (VL : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu p0.t1 p0.t2 p0.t3 ζ) (x : ℂ) (y : ℂ) v.w2 v.w3 z2 z3 A2 A3 α1 α2 α3) (hK : K40FE.KilQ c x y s b2 b3 A2 A3 v.w2 v.w3 L α1 α2 α3 Q T) (hF : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → FlOk (L35.mu p0.t1 p0.t2 p0.t3 ζ) fl T)
    (hL : L ^ 3 * wJ c v.w2 v.w3 = -wP c v.w2 v.w3) (hLc : ‖L - lcV l1 l2‖ ≤ ‖L‖ / 16) {n : Nk} (h : gnL (kapO c R) (rootO c R l1 l2) c R fl n = true) : NoUQ c x y s b2 b3 A2 A3 v.w2 v.w3 L Q {u | InL [n] u} := by
  intro u hu κ r hR hQ φ V t hN P
  obtain ⟨m, hm, hu⟩ := hu
  rw [List.mem_singleton] at hm
  subst hm
  unfold gnL at h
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
  obtain ⟨N, h, H'⟩ := nodG_ok h
  rw [Option.some.injEq] at h
  split at h
  · exact absurd h (by simp)
  rename_i m hf
  have B := bits15 h
  obtain ⟨ζ, hζ, ru⟩ := H p0.h1 p0.h2 p0.h3 hu
  have hμ := L35.mo p0.h1 p0.h2 p0.h3 hζ
  have hμ' : ∀ z : {z : ℂ // ‖z‖ ≤ 1}, Mo L35.y (fre p0 z).mu := fun z => (fre p0 z).mo
  have U1 : ∀ _ : Unit, Mo L35.y (L35.mu p0.t1 p0.t2 p0.t3 ζ) := fun _ => hμ
  obtain ⟨s1, s2, s3, e1, e2, e3, NN⟩ := H' _ hμ (K1 hμ' O hR.hκ ⟨ζ, hζ⟩) (K2 hμ' O hL hLc ⟨ζ, hζ⟩) ru (slp_ok U1 (VL ζ hζ) c) (slq_ok U1 (VL ζ hζ) c) (slj_ok U1 (VL ζ hζ) c) hR.hr hR.r_re hR.g_re
  -- the datum
  obtain ⟨σ1, σ2, σ3, f, hf', g⟩ := P.good hN.φ_pos hx hy a1 a2 a3
  have hσ : DatO c x y s b2 b3 A2 A3 v.w2 v.w3 α1 α2 α3 u (L * r) ⟨oI c * oP c σ1 σ2 σ3, oI c * oQ c σ1 σ2 σ3, oI c * oJ c σ1 σ2 σ3, f, φ, V, t⟩ := ⟨g.ord, hN, hf', P.u_ne, σ1, σ2, σ3, rfl, rfl, rfl, g⟩
  have nu : u ≠ 0 := P.u_ne
  have nP := (wne c O.good).1
  have nL : L ≠ 0 := fun h0 => nP (by have := hL; rw [h0] at this; linear_combination this)
  have nr : r ≠ 0 := fun h0 => by have := hR.r_re; rw [h0] at this; norm_num at this
  have NA := hF ζ hζ hf NN nu (mul_ne_zero nL nr) (pairOf ⟨s1, s2, s3⟩ ⟨oI c * oP c σ1 σ2 σ3, oI c * oQ c σ1 σ2 σ3, oI c * oJ c σ1 σ2 σ3, f, φ, V, t⟩).val (pairOf _ _).isLt (B _ (pairOf _ _).isLt)
  rw [e2_sgn, e3_sgn] at NA
  exact hK (l := ⟨s1, s2, s3⟩) hR hQ hσ (rootOf_self e1) (rootOf_self e2) (rootOf_self e3) NA rfl

end Lf

end K40SX

#print axioms K40SX.rgL_ok
#print axioms K40SX.gnL_ok

import K40W.MissV2
import K40W.MassV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FilV1` (k40Leaf1, 2026-12-23): registers of a node for the tests behind the driver, and tests for a real number

The driver leaves squares alive that T1 and T2 can not exclude. On those (few) squares slower tests run in the registers `FR` of `K40W.FltV1` (own scale for every number, one lemma for each operation).
* `letR`, `nodF`: the letters `h_k = α_k rho_k` and the powers of `u`, `v` of a node as `FR` registers, from the registers of `PT.T1b`; **`nodF_ok`**;
* `imT`: the number in the register is not real; `ngT`: it is not positive; `hoT`: the crude Hoelder inequality fails; **`imT_ok`**, **`ngT_ok`**, **`hoT_ok`**.
-/

namespace K40W.Flt

open PT PT.L35 PT.T1b

variable {A : Type}

/-! ## tests for a real number -/

def rwa (x : FR) : ℕ := ab (br x.a (nat_lit 0))
def rwb (x : FR) : ℕ := ab (br x.b (nat_lit 0))
/-- the variation of the imaginary and of the real part, in sixteenths -/
def rSI (x : FR) : ℕ := sgI (rwb x) (mx (rwa x) (rwb x)) x.m
def rSR (x : FR) : ℕ := sgI (rwa x) (mx (rwa x) (rwb x)) x.m
/-- the number is not real -/
def imT (x : FR) : Bool := Nat.ble (Nat.succ (rSI x)) (Nat.mul (nat_lit 16) (L35.lo (rwb x)))
def uVr (x : FR) : ℕ := Nat.add (Nat.mul (nat_lit 16) (L35.lo (br x.a (nat_lit 0)))) (rSR x)
/-- the real part is not positive -/
def ngT (x : FR) : Bool := Nat.ble (uVr x) (nat_lit 0x800000000000000000000)
/-- the Hoelder inequality fails for `|f|` in the register `x` and `V` in the register `z` -/
def hoT (S0 K0 K1 M0 M1 P0 : ℕ) (x z : FR) : Bool :=
  an (Nat.ble x.q (nat_lit 68)) (an (Nat.ble z.q (nat_lit 128)) (hoB S0 K0 K1 M0 M1 P0 (Nat.shiftLeft (Nat.sub (Nat.mul (nat_lit 16) (L35.lo (rwa x))) (rSR x)) (Nat.sub (nat_lit 68) x.q))
    (Nat.shiftLeft (Nat.add (Nat.mul (nat_lit 16) (Nat.succ (L35.lo (rwa x)))) (rSR x)) (Nat.sub (nat_lit 68) x.q)) (Nat.shiftLeft (Nat.sub (uVr z) (nat_lit 0x800000000000000000000)) (Nat.sub (nat_lit 128) z.q))))

section Real

variable {μ : ℕ → ℂ} (h : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) {x z : FR} {r V : ℝ}

include h hpr in
theorem imT_ok (hx : Rg L35.y μ 1 x.q x.a x.b x.m (r : ℂ)) (ht : imT x = true) : False := by
  obtain ⟨f0, g0, -, -, e3, e4, -⟩ := L35.sgn h hpr hx (by norm_num)
  rw [Complex.ofReal_im] at e4
  exact im_ne e4 (by rw [← e3]; exact ht)

include h hpr in
theorem up_ok' (hx : Rg L35.y μ 1 x.q x.a x.b x.m (V : ℂ)) : 16 * (V * 2 ^ x.q) ≤ ((uVr x : ℕ) : ℝ) - (((nat_lit 0x800000000000000000000) : ℕ) : ℝ) := by
  obtain ⟨f0, g0, e1, -, -, -, e5⟩ := L35.sgn h hpr hx (by norm_num)
  rw [Complex.ofReal_re] at e5
  have up := re_up (B := 2 ^ 79) e5 (by rw [e1]; push_cast; ring)
  have eB : (16 : ℝ) * ((2 ^ 79 : ℕ) : ℝ) = (((nat_lit 0x800000000000000000000) : ℕ) : ℝ) := by norm_num
  rw [eB] at up
  exact up

include h hpr in
theorem ngT_ok (hx : Rg L35.y μ 1 x.q x.a x.b x.m (V : ℂ)) (hV : 0 < V) (ht : ngT x = true) : False := by
  have up := up_ok' h hpr hx
  have t1 : uVr x ≤ (nat_lit 0x800000000000000000000) := Nat.le_of_ble_eq_true ht
  have t2 : ((uVr x : ℕ) : ℝ) ≤ (((nat_lit 0x800000000000000000000) : ℕ) : ℝ) := by exact_mod_cast t1
  have t4 : 0 < V * 2 ^ x.q := by positivity
  linarith

include h hpr in
/-- **the Hoelder test**: `f` real in `x`, `V >= 0` in `z` -/
theorem hoT_ok {S0 K0 K1 M0 M1 P0 : ℕ} (hx : Rg L35.y μ 1 x.q x.a x.b x.m (r : ℂ)) (hz : Rg L35.y μ 1 z.q z.a z.b z.m (V : ℂ)) (hV : 0 ≤ V) (ht : hoT S0 K0 K1 M0 M1 P0 x z = true) {S K M P : ℝ}
    (hS : (S0 : ℝ) ≤ S * 2 ^ 20) (hK0 : (K0 : ℝ) ≤ K * 2 ^ 20) (hK1 : K * 2 ^ 20 ≤ K1) (hM0 : (M0 : ℝ) ≤ M * 2 ^ 20) (hM1 : M * 2 ^ 20 ≤ M1) (hP : (P0 : ℝ) ≤ P * 2 ^ 20) : ¬ HoelB S K M P |r| V := by
  obtain ⟨q1, ht⟩ := an_t ht
  obtain ⟨q2, ht⟩ := an_t ht
  have q1' : x.q ≤ 68 := Nat.le_of_ble_eq_true q1
  have q2' : z.q ≤ 128 := Nat.le_of_ble_eq_true q2
  obtain ⟨f0, g0, -, e2, -, -, e5⟩ := L35.sgn h hpr hx (by norm_num)
  rw [Complex.ofReal_re] at e5
  have lo1 := abs_lo e5
  have up1 := abs_up e5
  have up2 := up_ok' h hpr hz
  have p68 : (2 : ℝ) ^ 72 = 16 * (2 ^ x.q * 2 ^ (68 - x.q)) := by rw [← pow_add, Nat.add_sub_cancel' q1']; norm_num
  have p128 : (2 : ℝ) ^ 132 = 16 * (2 ^ z.q * 2 ^ (128 - z.q)) := by rw [← pow_add, Nat.add_sub_cancel' q2']; norm_num
  refine hoB_ok ht hS hK0 hK1 hM0 hM1 hP ?_ ?_ hV ?_
  · have e : ((Nat.shiftLeft (Nat.sub (Nat.mul (nat_lit 16) (L35.lo (rwa x))) (rSR x)) (Nat.sub (nat_lit 68) x.q) : ℕ) : ℝ) = ((Nat.sub (Nat.mul (nat_lit 16) (ab1 f0)) (rSR x) : ℕ) : ℝ) * 2 ^ (68 - x.q) := by
      rw [show L35.lo (rwa x) = ab1 f0 from e2, Nat.shiftLeft_eq', Nat.shiftLeft_eq]; push_cast; rfl
    rw [e, p68]
    calc _ ≤ 16 * (|r| * 2 ^ x.q) * 2 ^ (68 - x.q) := mul_le_mul_of_nonneg_right lo1 (by positivity)
      _ = _ := by ring
  · have e : ((Nat.shiftLeft (Nat.add (Nat.mul (nat_lit 16) (Nat.succ (L35.lo (rwa x)))) (rSR x)) (Nat.sub (nat_lit 68) x.q) : ℕ) : ℝ) = ((Nat.add (Nat.mul (nat_lit 16) (Nat.succ (ab1 f0))) (rSR x) : ℕ) : ℝ) * 2 ^ (68 - x.q) := by
      rw [show L35.lo (rwa x) = ab1 f0 from e2, Nat.shiftLeft_eq', Nat.shiftLeft_eq]; push_cast; rfl
    rw [e, p68]
    calc _ = 16 * (|r| * 2 ^ x.q) * 2 ^ (68 - x.q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right up1 (by positivity)
  · have e : ((Nat.shiftLeft (Nat.sub (uVr z) (nat_lit 0x800000000000000000000)) (Nat.sub (nat_lit 128) z.q) : ℕ) : ℝ) = ((Nat.sub (uVr z) (nat_lit 0x800000000000000000000) : ℕ) : ℝ) * 2 ^ (128 - z.q) := by
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]; push_cast; rfl
    rw [e, p128]
    calc _ = 16 * (V * 2 ^ z.q) * 2 ^ (128 - z.q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (up2.trans (sub_ge _ _)) (by positivity)

end Real

/-! ## the letters of a node -/

/-- a register of the scale 32 with large digits as an `FR` register -/
def nrF (a b m : ℕ) (K : FR → Option A) : Option A :=
  onlyIf (Nat.beq (Nat.land m WM) 0) (frc (rd36 (Nat.mul a oneF.a) (Nat.mul b oneF.b)) fun a' =>
    frc (rd36 (Nat.mul (Nat.add a b) (Nat.add oneF.a oneF.b)) (Nat.add (Nat.mul a oneF.a) (Nat.mul b oneF.b))) fun b' => frc (rm36 (mm m oneF.m)) fun m' => onlyIf (Nat.beq (Nat.land m' WM) 0) (K ⟨a', b', m', 27⟩))

theorem nrF_ok {a b m : ℕ} {K : FR → Option A} {r : A} (h : nrF a b m K = some r) : ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, (∀ p, Rg y (μ p) 51 32 a b m (f p)) → HolF μ z f := by
  unfold nrF at h
  obtain ⟨w, h⟩ := onlyIf_ok h
  rw [frc_eq, frc_eq, frc_eq] at h
  obtain ⟨w', h⟩ := onlyIf_ok h
  refine ⟨_, h, fun μ hμ f hf p => ⟨?_, Nat.eq_of_beq_eq_true w'⟩⟩
  have o := oneF_ok hμ p
  have := mul36 (hμ p) (hf p) o.1 (Nat.eq_of_beq_eq_true w) o.2 (by norm_num) (by norm_num) (by norm_num) (q'' := 27) rfl
  rw [mul_one] at this
  exact this

/-- the cube of the constant of a letter as a constant register -/
theorem cb_val {l1 l2 c1 c2 : ℕ} {lam : ℂ} (h1 : l1 ≤ 2 * 8192) (h2 : l2 ≤ 2 * 8192)
    (e1 : c1 = s3r (nat_lit 0x20000000000) (Nat.add l1 (nat_lit 0xffffffffffffe000)) (Nat.mul (Nat.add l1 (nat_lit 0xffffffffffffe000)) (Nat.add l1 (nat_lit 0xffffffffffffe000))) (Nat.mul (Nat.add l2 (nat_lit 0xffffffffffffe000)) (Nat.add l2 (nat_lit 0xffffffffffffe000))))
    (e2 : c2 = s3i (nat_lit 0x20000000000) (Nat.add l2 (nat_lit 0xffffffffffffe000)) (Nat.mul (Nat.add l1 (nat_lit 0xffffffffffffe000)) (Nat.add l1 (nat_lit 0xffffffffffffe000))) (Nat.mul (Nat.add l2 (nat_lit 0xffffffffffffe000)) (Nat.add l2 (nat_lit 0xffffffffffffe000))))
    (hl : lam * 2 ^ 8 = (((l1 : ℤ) - (8192 : ℕ) : ℤ) : ℂ) + (((l2 : ℤ) - (8192 : ℕ) : ℤ) : ℂ) * Complex.I) :
    cstV (Nat.sub c1 (nat_lit 0x20000000000)) (Nat.sub (nat_lit 0x20000000000) c1) (Nat.sub c2 (nat_lit 0x20000000000)) (Nat.sub (nat_lit 0x20000000000) c2) 24 = lam ^ 3 := by
  obtain ⟨X, Y, Za, Zb, Zc, Zd, Ze, Zf, Zg⟩ := cb_sc (l1 := l1) (l2 := l2) (H := 8192) (Hm := (nat_lit 0xffffffffffffe000)) (H3 := (nat_lit 0x20000000000)) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) e1 e2
  have k (c : ℕ) (X : ℤ) (h : (c : ℤ) = ((nat_lit 0x20000000000 : ℕ) : ℤ) + X) : ((Nat.sub c (nat_lit 0x20000000000) : ℕ) : ℤ) - ((Nat.sub (nat_lit 0x20000000000) c : ℕ) : ℤ) = X := by
    show ((c - 0x20000000000 : ℕ) : ℤ) - ((0x20000000000 - c : ℕ) : ℤ) = X
    have h' : (c : ℤ) = 0x20000000000 + X := by exact_mod_cast h
    omega
  unfold cstV
  rw [k c1 X Za, k c2 Y Zb, Zg, ← hl]
  have : (2 : ℂ) ^ 24 ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [div_eq_iff this]; ring

/-- a letter `l (lam r)^3` -/
def letR (a b m c1 c2 : ℕ) (l : FR) (K : FR → Option A) : Option A :=
  nrF a b m fun r => cstF (Nat.sub c1 (nat_lit 0x20000000000)) (Nat.sub (nat_lit 0x20000000000) c1) (Nat.sub c2 (nat_lit 0x20000000000)) (Nat.sub (nat_lit 0x20000000000) c2) 24 fun c => mulF c r fun t => mulF l t K

theorem letR_ok {a b m c1 c2 : ℕ} {l : FR} {K : FR → Option A} {r : A} (h : letR a b m c1 c2 l K = some r) : ∃ z : FR, K z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ (f g : P → ℂ) (lam : ℂ), (∀ p, Rg y (μ p) 51 32 a b m (f p ^ 3)) → HolF μ l g →
      cstV (Nat.sub c1 (nat_lit 0x20000000000)) (Nat.sub (nat_lit 0x20000000000) c1) (Nat.sub c2 (nat_lit 0x20000000000)) (Nat.sub (nat_lit 0x20000000000) c2) 24 = lam ^ 3 → HolF μ z (fun p => g p * (lam * f p) ^ 3) := by
  unfold letR at h
  obtain ⟨r1, h, H1⟩ := nrF_ok h
  obtain ⟨c, h, H2⟩ := cstF_ok h
  obtain ⟨t, h, H3⟩ := mulF_ok h
  obtain ⟨z, h, H4⟩ := mulF_ok h
  refine ⟨z, h, fun μ hμ f g lam hf hl hc => ?_⟩
  have k2 := H2 μ hμ
  rw [hc] at k2
  exact (H4 μ hμ _ _ hl (H3 μ hμ _ _ k2 (H1 μ hμ _ hf))).congr fun p => by ring

/-- the registers of a node -/
structure NR where
  u : FR
  v : FR
  u2 : FR
  v2 : FR
  u3 : FR
  v3 : FR
  hp : FR
  hq : FR
  hj : FR

/-- what they hold -/
structure NR.Ok {P : Type} (μ : P → ℕ → ℂ) (N : NR) (fu fv fp fq fj : P → ℂ) : Prop where
  u : HolF μ N.u fu
  v : HolF μ N.v fv
  u2 : HolF μ N.u2 (fun p => fu p ^ 2)
  v2 : HolF μ N.v2 (fun p => fv p ^ 2)
  u3 : HolF μ N.u3 (fun p => fu p ^ 3)
  v3 : HolF μ N.v3 (fun p => fv p ^ 3)
  hp : HolF μ N.hp fp
  hq : HolF μ N.hq fq
  hj : HolF μ N.hj fj

/-- **the registers of a node** in which all three letters can be made -/
def nodF (x : T1I) (lp lq lj : FR) (K : NR → Option A) : Option A :=
  onlyIf (ck0 x) (onlyIf (an (ckp x) (an (ckq x) (ckj x))) (letR (rp0a x) (rp0b x) (rpm x) (cp1 x) (cp2 x) lp fun hp => letR (rq0a x) (rq0b x) (rqm x) (cq1 x) (cq2 x) lq fun hq => letR (rj0a x) (rj0b x) (rjm x) (cj1 x) (cj2 x) lj fun hj =>
    mulF ⟨v2a x, v2b x, v2m x, 30⟩ ⟨va x, vb x, vm x, 30⟩ fun v3 =>
      K ⟨⟨T1I.ua x, T1I.ub x, T1I.um x, 30⟩, ⟨va x, vb x, vm x, 30⟩, ⟨u2a x, u2b x, u2m x, 30⟩, ⟨v2a x, v2b x, v2m x, 30⟩, ⟨u3a x, u3b x, u3m x, 30⟩, v3, hp, hq, hj⟩))

theorem nodF_ok {x : T1I} {lp lq lj : FR} {K : NR → Option A} {r : A} (h : nodF x lp lq lj K = some r) : ∃ N : NR, K N = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ fu fv ap aq aj : P → ℂ, (∀ p, Pre x (μ p) (fu p) (fv p ^ 3) (fv p)) → HolF μ lp ap → HolF μ lq aq → HolF μ lj aj →
      N.Ok μ fu fv (fun p => ap p * rho (lamp x) (fv p ^ 2 - fu p ^ 2)) (fun p => aq p * rho (lamq x) (1 - fv p ^ 2)) (fun p => aj p * rho (lamj x) (fu p ^ 2 - 1)) := by
  unfold nodF at h
  obtain ⟨c0, h⟩ := onlyIf_ok h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨cp, c1⟩ := an_t c1
  obtain ⟨cq, cj⟩ := an_t c1
  obtain ⟨zp, h, Hp⟩ := letR_ok h
  obtain ⟨zq, h, Hq⟩ := letR_ok h
  obtain ⟨zj, h, Hj⟩ := letR_ok h
  obtain ⟨v3, h, H3⟩ := mulF_ok h
  refine ⟨_, h, fun μ hμ fu fv ap aq aj HP lp' lq' lj' => ?_⟩
  have kv : HolF μ ⟨va x, vb x, vm x, 30⟩ fv := fun p => ⟨(HP p).hv, (HP p).wv⟩
  have kv2 : HolF μ ⟨v2a x, v2b x, v2m x, 30⟩ (fun p => fv p ^ 2) := fun p => ⟨(HP p).hv2, (HP p).wv2⟩
  exact ⟨fun p => ⟨(HP p).hu, (HP p).wu⟩, kv, fun p => ⟨(HP p).hu2, (HP p).wu2⟩, kv2, fun p => ⟨(HP p).hu3, (HP p).wu3⟩, (H3 μ hμ _ _ kv2 kv).congr fun p => by ring,
    Hp μ hμ _ _ (lamp x) (fun p => (let_p cp (hμ p) (HP p)).2) lp' (cb_val (l1 := lp1 x) (l2 := lp2 x) (land_le _) (land_le _) rfl rfl (by unfold lamp; push_cast; ring)),
    Hq μ hμ _ _ (lamq x) (fun p => (let_q cq (hμ p) (HP p)).2) lq' (cb_val (l1 := lq1 x) (l2 := lq2 x) (land_le _) (land_le _) rfl rfl (by unfold lamq; push_cast; ring)),
    Hj μ hμ _ _ (lamj x) (fun p => (let_j cj (hμ p) (HP p)).2) lj' (cb_val (l1 := lj1 x) (l2 := lj2 x) (land_le _) (land_le _) rfl rfl (by unfold lamj; push_cast; ring))⟩

end K40W.Flt

#print axioms K40W.Flt.nodF_ok
#print axioms K40W.Flt.hoT_ok

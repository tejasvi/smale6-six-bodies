import PT.Cst0
import PT.I35
import K40W.NodeV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FltV1` (k40Leaf1, 2026-12-23): registers with their own scale ("floating" registers) on the library of k40Tm4

For the constants of a mass box, which range over many powers of two. Layout `PT.L35`.
* `FR`: digits `a, b`, bound word `m`, scale `q`; `HolF μ x f`: at every point `p` the register holds the value `f p`, count 1, all bounds inside the window;
* every operation is a function that hands its result (numerals, total between `2 ^ 31` and `2 ^ 32`) to the rest of the program, or stops with `none`:
  `cstF` (complex dyadic number), `varF` (`t1, t2, t3`), `mulF`, `addF`, `subF`, `dnF` (smaller scale), `invF` (`1 / v`), `isqF` (`w` with `w ^ 2 v = 1`);
* for each a lemma `..._ok`: if the whole program gives a result, there is a register `z` for the rest of the program, and it holds the product, sum, ... whenever the inputs hold their values
  (so the registers do not depend on the point, only on the box).
-/

namespace K40W.Flt

open PT PT.L35 Finset

/-! ## 1. registers -/

/-- hand on the VALUE of `n` (compiled code: just `k n`) -/
def frN {A : Type} (n : ℕ) (k : ℕ → A) : A := k n
@[implemented_by frN] def frc {A : Type} (n : ℕ) (k : ℕ → A) : A := @Nat.rec (fun _ => A) (k 0) (fun m _ => k m) (Nat.succ n)
theorem frc_eq {A : Type} (n : ℕ) (k : ℕ → A) : frc n k = k n := rfl

/-- a register with its own scale -/
structure FR where
  a : ℕ
  b : ℕ
  m : ℕ
  q : ℕ

/-- **the register holds `f`** -/
def HolF {P : Type} (μ : P → ℕ → ℂ) (x : FR) (f : P → ℂ) : Prop := ∀ p, Rg y (μ p) 1 x.q x.a x.b x.m (f p) ∧ Nat.land x.m WM = 0

theorem HolF.congr {P : Type} {μ : P → ℕ → ℂ} {x : FR} {f g : P → ℂ} (h : HolF μ x f) (e : ∀ p, f p = g p) : HolF μ x g := fun p => by rw [← e p]; exact h p

/-- `if c then t else e`; compiled code evaluates only the branch that is taken -/
@[macro_inline] def bsel {A : Type} (c : Bool) (t e : A) : A := cond c t e

theorem bsel_t {A : Type} (t e : A) : bsel true t e = t := rfl
theorem bsel_f {A : Type} (t e : A) : bsel false t e = e := rfl

/-- `if c then k else none`; compiled code evaluates `k` only if `c` holds -/
@[macro_inline] def onlyIf {A : Type} (c : Bool) (k : Option A) : Option A := cond c k none
theorem onlyIf_ok {A : Type} {c : Bool} {k : Option A} {r : A} (h : onlyIf c k = some r) : c = true ∧ k = some r := by
  cases c with
  | false => exact absurd h (by simp [onlyIf])
  | true => exact ⟨rfl, h⟩

theorem juF {j : ℕ} (hj : j ≤ 2 ^ 16) : j * 2 ^ y.u ≤ 2 ^ y.W := juW hj

theorem yu : y.u = 64 := rfl
theorem yW : y.W = 80 := rfl
theorem yL : y.L = 130 := rfl
theorem yD : y.D = 3 := rfl
theorem yk : y.k = 33 := rfl
theorem N1eq : N1 = NN0 - 1 := by decide +kernel
theorem pwN : (2 ^ y.W) ^ y.L = NN0 := by decide +kernel
theorem NN0_pos : 0 < NN0 := by decide +kernel
theorem J2eq : Nat.pow 2 10401 = 1 * (2 * y.N) := by decide +kernel

theorem land_N1 (a : ℕ) : Nat.land a N1 = a % NN0 := by rw [N1eq]; exact Nat.and_two_pow_sub_one_eq_mod a 10400

/-- **more digits**: all digits times `2 ^ e`, count back to 1 -/
theorem up_ok {μ : ℕ → ℂ} {j q a b M e : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) (hj : j ≤ 2 ^ 16) (w : Nat.land M WM = 0) (he : e ≤ 31) :
    Rg y μ 1 (Nat.add q e) (Nat.land (Nat.shiftLeft a e) N1) (Nat.land (Nat.shiftLeft b e) N1) (Nat.shiftLeft M e) z := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, -, -⟩ := r
  have w1 := win_eq (W := y.W) (n := y.D + 2) lc.hk lc.hWM (m := m) (fun d hd => (s4 d hd).trans_le (juF hj)) (by rw [← s3]; exact w)
  have ea : Nat.shiftLeft a e = 2 ^ e * a := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_comm]
  have eb : Nat.shiftLeft b e = 2 ^ e * b := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_comm]
  have eM : Nat.shiftLeft M e = 2 ^ e * M := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_comm]
  have pw : ((2 : ℤ) ^ y.W) ^ y.L = ((NN0 : ℕ) : ℤ) := by rw [← pwN, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have mo1 : ∀ {c : ℕ} {f : ℕ → ℤ}, (c : ℤ) ≡ PT.ev (2 ^ y.W) y.L f [ZMOD (2 ^ y.W) ^ y.L] → ((2 ^ e * c % NN0 : ℕ) : ℤ) ≡ PT.ev (2 ^ y.W) y.L (fun s => ((2 ^ e : ℕ) : ℤ) * f s) [ZMOD (2 ^ y.W) ^ y.L] := by
    intro c f h
    rw [ev_smul, pw, Int.natCast_mod]
    refine (Int.mod_modEq _ _).trans ?_
    rw [pw] at h
    rw [Nat.cast_mul]
    exact h.mul_left _
  have hpos : 0 < NN0 := NN0_pos
  have y2 : NN0 ≤ 1 * (2 * y.N) := by
    rw [yN, one_mul]; exact Nat.le_mul_of_pos_left _ (by norm_num)
  refine ⟨⟨fun s => ((2 ^ e : ℕ) : ℤ) * f s, fun s => ((2 ^ e : ℕ) : ℤ) * g s, fun d => 2 ^ e * m d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [cx_nat]; exact sup_smul s0 _
  · rw [land_N1, ea]; exact mo1 s1
  · rw [land_N1, eb]; exact mo1 s2
  · rw [eM, s3, nd_smul]
  · intro d hd
    have h1 := w1 d hd
    have h2 : 2 ^ e ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) he
    calc 2 ^ e * m d < 2 ^ e * 2 ^ y.k := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos _)
      _ ≤ 2 ^ 31 * 2 ^ 33 := Nat.mul_le_mul_right _ h2
      _ = 1 * 2 ^ y.u := by rw [yu, ← pow_add, one_mul]
  · intro d hd
    rw [cx_nat, cn_smul, Complex.norm_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left (s5 d hd) (by positivity)
  · show ‖z * 2 ^ (q + e) - _‖ ≤ _
    rw [cx_nat, val_smul]
    have : z * 2 ^ (q + e) - ((2 ^ e : ℕ) : ℂ) * PT.val y μ (cx f g) = ((2 ^ e : ℕ) : ℂ) * (z * 2 ^ q - PT.val y μ (cx f g)) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left s6 (by positivity)
  · rw [land_N1]; exact (Nat.mod_lt _ hpos).trans_le y2
  · rw [land_N1]; exact (Nat.mod_lt _ hpos).trans_le y2

/-- the same number with `d <= 32` digits less, statement about registers -/
theorem dn32 {μ : ℕ → ℂ} (h : Mo y μ) {q a b M d n : ℕ} {z : ℂ} (r : Rg y μ 1 q a b M z) (w : Nat.land M WM = 0) (hd : d ≤ 32) (hq : d ≤ q) (hn : n = 2 ^ (32 - d)) :
    Rg y μ 1 (Nat.sub q d) (rd32 (Nat.mul n a) 0) (rd32 (Nat.mul n b) 0) (rm32 (Nat.mul n M)) z := by
  have h32 : (2 : ℂ) ^ 32 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hle : n ≤ 2 ^ 32 := by rw [hn]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the same digits, read as `z / 2 ^ 32` at the scale `q + 32`
  have r2 : Rg y μ 1 (q + 32) a b M (z / 2 ^ 32) := r.cast (by rw [pow_add]; field_simp)
  have r3 := r2.sca lc.hWM lc.hk (juW (by norm_num)) w (l1 := n) (l2 := 0) (H := 0) (n := n) (HB := 2 ^ 32) (x := (n : ℤ)) (x' := 0) (by simp) (by simp) hle (Nat.zero_le _) (Nat.zero_le _)
    (by simp) ((Nat.mul_le_mul_right _ hle).trans (by decide +kernel)) (by decide +kernel)
  have r4 := r3.rd h rc32 (q' := q) rfl (by norm_num)
  have r5 := r4.cast (q' := q - d) (z' := z) (by
    have e1 : (2 : ℂ) ^ q = 2 ^ (q - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
    have e2 : (2 : ℂ) ^ 32 = 2 ^ (32 - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
    have e3 : (((n : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) * (z / 2 ^ 32) * 2 ^ q = z * 2 ^ (q - d) * ((2 ^ (32 - d) * 2 ^ d) / 2 ^ 32) := by rw [hn, e1]; push_cast; ring
    rw [e3, ← e2, div_self h32, mul_one])
  have ea : ∀ u v : ℕ, Nat.add (Nat.mul n u) (Nat.mul 0 v) = Nat.mul n u := fun u v => by simp
  have eb : ∀ u v : ℕ, Nat.add (Nat.mul 0 u) (Nat.mul 0 v) = 0 := fun u v => by simp
  rw [ea, ea, eb] at r5
  rw [rd32_eq, rd32_eq, rm32_eq]
  exact r5

/-- the same number with `d <= 32` digits less -/
def dnF {A : Type} (x : FR) (d : ℕ) (k : FR → Option A) : Option A :=
  onlyIf (Nat.ble d (nat_lit 32)) (onlyIf (Nat.ble d x.q) (frc (Nat.shiftLeft (nat_lit 1) (Nat.sub (nat_lit 32) d)) fun n =>
    frc (rd32 (Nat.mul n x.a) (nat_lit 0)) fun a => frc (rd32 (Nat.mul n x.b) (nat_lit 0)) fun b => frc (rm32 (Nat.mul n x.m)) fun m => frc (Nat.sub x.q d) fun q =>
      onlyIf (Nat.beq (Nat.land m WM) (nat_lit 0)) (k ⟨a, b, m, q⟩)))

theorem dnF_ok {A : Type} {x : FR} {d : ℕ} {k : FR → Option A} {r : A} (h : dnF x d k = some r) : ∃ z : FR, k z = some r ∧ z.q = x.q - d ∧ d ≤ x.q ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, HolF μ x f → HolF μ z f := by
  unfold dnF at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  have hd : d ≤ 32 := Nat.le_of_ble_eq_true c1
  have hq : d ≤ x.q := Nat.le_of_ble_eq_true c2
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.shiftLeft (nat_lit 1) (Nat.sub (nat_lit 32) d) := ⟨_, rfl⟩
  rw [← hn, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  have hn' : n = 2 ^ (32 - d) := by
    rw [hn]
    show Nat.shiftLeft 1 (32 - d) = 2 ^ (32 - d)
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
  obtain ⟨m, hm⟩ : ∃ m, m = rm32 (Nat.mul n x.m) := ⟨_, rfl⟩
  rw [← hm] at h
  obtain ⟨c3, h⟩ := onlyIf_ok h
  refine ⟨_, h, rfl, hq, fun μ hμ f hf p => ⟨?_, Nat.eq_of_beq_eq_true c3⟩⟩
  obtain ⟨r1, w1⟩ := hf p
  have r2 := dn32 (hμ p) r1 w1 hd hq hn'
  rw [← hm] at r2
  exact r2

/-- the number of digits by which `t < 2 ^ 32` may be scaled up to lie between `2 ^ 31` and `2 ^ 32` (`Nat.log2` is slow in the kernel; no proof needed, the result is tested) -/
def upE (t : ℕ) : ℕ :=
  frc (bsel (Nat.ble (nat_lit 65536) t) (nat_lit 0) (nat_lit 16)) fun e1 => frc (Nat.shiftLeft t e1) fun t => frc (bsel (Nat.ble (nat_lit 16777216) t) (nat_lit 0) (nat_lit 8)) fun e2 =>
    frc (Nat.shiftLeft t e2) fun t => frc (bsel (Nat.ble (nat_lit 268435456) t) (nat_lit 0) (nat_lit 4)) fun e3 => frc (Nat.shiftLeft t e3) fun t =>
      frc (bsel (Nat.ble (nat_lit 1073741824) t) (nat_lit 0) (nat_lit 2)) fun e4 => frc (Nat.shiftLeft t e4) fun t => frc (bsel (Nat.ble (nat_lit 2147483648) t) (nat_lit 0) (nat_lit 1)) fun e5 =>
        Nat.add (Nat.add (Nat.add e1 e2) (Nat.add e3 e4)) e5

/-- the number of digits by which `t >= 2 ^ 32` is scaled down -/
def dnE (t : ℕ) : ℕ := bsel (Nat.ble t (nat_lit 0x1ffffffff)) (nat_lit 1) (bsel (Nat.ble t (nat_lit 0x3ffffffff)) (nat_lit 2) (bsel (Nat.ble t (nat_lit 0x7ffffffff)) (nat_lit 3) (nat_lit 4)))

/-- **the end of every operation**: tight bounds, total between `2 ^ 31` and `2 ^ 32` (digits scaled up exactly, or down with rounding), window -/
def finF {A : Type} (a b M q : ℕ) (k : FR → Option A) : Option A :=
  frc a fun a => frc b fun b => frc M fun M => frc (rs (wd a b) M) fun m => frc (tm m) fun L =>
    onlyIf (Nat.beq (Nat.land m WM) (nat_lit 0)) (bsel (Nat.ble L (nat_lit 0xffffffff))
      (frc (upE L) fun e => onlyIf (Nat.ble e (nat_lit 31)) <| frc (Nat.shiftLeft m e) fun m' => onlyIf (Nat.beq (Nat.land m' WM) (nat_lit 0))
        (frc (Nat.land (Nat.shiftLeft a e) N1) fun a' => frc (Nat.land (Nat.shiftLeft b e) N1) fun b' => frc (Nat.add q e) fun q' => k ⟨a', b', m', q'⟩))
      (frc (Nat.land a N1) fun a' => frc (Nat.land b N1) fun b' => frc (dnE L) fun d => dnF ⟨a', b', m, q⟩ d k))

theorem finF_ok {A : Type} {a b M q : ℕ} {k : FR → Option A} {r : A} (h : finF a b M q k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ (j : ℕ) (f : P → ℂ), 1 ≤ j → j ≤ 1024 → (∀ p, Rg y (μ p) j q a b M (f p)) → HolF μ z f := by
  unfold finF at h
  rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨m, hm⟩ : ∃ m, m = rs (wd a b) M := ⟨_, rfl⟩
  rw [← hm, frc_eq] at h
  obtain ⟨L, hL⟩ : ∃ L, L = tm m := ⟨_, rfl⟩
  rw [← hL] at h
  clear hL
  obtain ⟨c1, h⟩ := onlyIf_ok h
  cases hc : Nat.ble L 0xffffffff with
  | true =>
    rw [hc, bsel_t, frc_eq] at h
    obtain ⟨e, he⟩ : ∃ e, e = upE L := ⟨_, rfl⟩
    rw [← he] at h
    clear he
    obtain ⟨c3, h⟩ := onlyIf_ok h
    have he' : e ≤ 31 := Nat.le_of_ble_eq_true c3
    rw [frc_eq] at h
    obtain ⟨c2, h⟩ := onlyIf_ok h
    rw [frc_eq, frc_eq, frc_eq] at h
    refine ⟨_, h, fun μ hμ j f hj1 hj H p => ⟨?_, Nat.eq_of_beq_eq_true c2⟩⟩
    have h1 := rea (hμ p) (H p) hj1 hj
    rw [← hm] at h1
    exact up_ok (e := e) h1 (by omega) (Nat.eq_of_beq_eq_true c1) he'
  | false =>
    rw [hc, bsel_f, frc_eq, frc_eq, frc_eq] at h
    obtain ⟨z, hz, -, -, H⟩ := dnF_ok h
    refine ⟨z, hz, fun μ hμ j f hj1 hj H0 => H μ hμ f fun p => ⟨?_, Nat.eq_of_beq_eq_true c1⟩⟩
    have h1 := rea (hμ p) (H0 p) hj1 hj
    rw [← hm] at h1
    have h2 := up_ok (e := 0) h1 (by omega) (Nat.eq_of_beq_eq_true c1) (by norm_num)
    exact h2

/-! ## 2. product, sum, difference, smaller scale -/

/-- product, shift 32 (as `PT.L35.mul30`) -/
theorem mul32 {μ : ℕ → ℂ} (h : Mo y μ) {q a b M : ℕ} {z : ℂ} {q' a' b' M' : ℕ} {z' : ℂ} (r : Rg y μ 1 q a b M z) (r' : Rg y μ 1 q' a' b' M' z') (w : Nat.land M WM = 0) (w' : Nat.land M' WM = 0)
    (hq : 32 ≤ q + q') :
    Rg y μ 1 (Nat.sub (Nat.add q q') 32) (rd32 (Nat.mul a a') (Nat.mul b b')) (rd32 (Nat.mul (Nat.add a b) (Nat.add a' b')) (Nat.add (Nat.mul a a') (Nat.mul b b'))) (rm32 (mm M M')) (z * z') := by
  obtain ⟨q'', e⟩ : ∃ q'', q + q' = q'' + 32 := ⟨q + q' - 32, by omega⟩
  have e' : Nat.sub (Nat.add q q') 32 = q'' := by show q + q' - 32 = q''; omega
  rw [e', rd32_eq, rd32_eq, rm32_eq, mm_eq]
  exact (r.mul3 h lc r' w w' (juW (by norm_num)) (juW (by norm_num)) (by norm_num)).rd h rc32 e (by norm_num)

/-- **the end of a product**: the bounds of the product are kept (not read again) if their total lies between `2 ^ 28` and `2 ^ 32`; else as `finF` -/
def finQ {A : Type} (a b M q : ℕ) (k : FR → Option A) : Option A :=
  frc M fun M => frc (tm M) fun L => bsel (Nat.ble (nat_lit 0x10000000) L && (Nat.ble L (nat_lit 0xffffffff) && Nat.beq (Nat.land M WM) (nat_lit 0)))
    (frc a fun a => frc b fun b => frc q fun q => k ⟨a, b, M, q⟩) (finF a b M q k)

theorem finQ_ok {A : Type} {a b M q : ℕ} {k : FR → Option A} {r : A} (h : finQ a b M q k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, (∀ p, Rg y (μ p) 1 q a b M (f p)) → HolF μ z f := by
  unfold finQ at h
  rw [frc_eq, frc_eq] at h
  obtain ⟨L, hL⟩ : ∃ L, L = tm M := ⟨_, rfl⟩
  rw [← hL] at h
  clear hL
  cases hc : (Nat.ble (nat_lit 0x10000000) L && (Nat.ble L (nat_lit 0xffffffff) && Nat.beq (Nat.land M WM) (nat_lit 0))) with
  | true =>
    rw [hc, bsel_t, frc_eq, frc_eq, frc_eq] at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact ⟨_, h, fun μ _ f H p => ⟨H p, Nat.eq_of_beq_eq_true hc.2.2⟩⟩
  | false =>
    rw [hc, bsel_f] at h
    obtain ⟨z, hz, H⟩ := finF_ok h
    exact ⟨z, hz, fun μ hμ f H0 => H μ hμ 1 f le_rfl (by norm_num) H0⟩

/-- product -/
def mulF {A : Type} (x x' : FR) (k : FR → Option A) : Option A :=
  onlyIf (Nat.ble (nat_lit 32) (Nat.add x.q x'.q)) (frc (Nat.mul x.a x'.a) fun p => frc (Nat.mul x.b x'.b) fun r =>
    finQ (rd32 p r) (rd32 (Nat.mul (Nat.add x.a x.b) (Nat.add x'.a x'.b)) (Nat.add p r)) (rm32 (mm x.m x'.m)) (Nat.sub (Nat.add x.q x'.q) (nat_lit 32)) k)

theorem mulF_ok {A : Type} {x x' : FR} {k : FR → Option A} {r : A} (h : mulF x x' k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f g : P → ℂ, HolF μ x f → HolF μ x' g → HolF μ z (fun p => f p * g p) := by
  unfold mulF at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  rw [frc_eq, frc_eq] at h
  obtain ⟨z, hz, H⟩ := finQ_ok h
  have hq : 32 ≤ x.q + x'.q := Nat.le_of_ble_eq_true c1
  refine ⟨z, hz, fun μ hμ f g hf hg => H μ hμ _ fun p => ?_⟩
  obtain ⟨r1, w1⟩ := hf p
  obtain ⟨r2, w2⟩ := hg p
  exact mul32 (hμ p) r1 r2 w1 w2 hq

/-- two registers at the smaller one of their scales -/
def alF {A : Type} (x x' : FR) (k : FR → FR → Option A) : Option A :=
  bsel (Nat.ble x.q x'.q) (bsel (Nat.beq x.q x'.q) (k x x') (dnF x' (Nat.sub x'.q x.q) fun z => k x z)) (dnF x (Nat.sub x.q x'.q) fun z => k z x')

theorem alF_ok {A : Type} {x x' : FR} {k : FR → FR → Option A} {r : A} (h : alF x x' k = some r) : ∃ z z' : FR, k z z' = some r ∧ z.q = z'.q ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f g : P → ℂ, HolF μ x f → HolF μ x' g → HolF μ z f ∧ HolF μ z' g := by
  unfold alF at h
  cases c : Nat.ble x.q x'.q with
  | true =>
    rw [c, bsel_t] at h
    cases c' : Nat.beq x.q x'.q with
    | true => rw [c', bsel_t] at h; exact ⟨x, x', h, Nat.eq_of_beq_eq_true c', fun μ _ f g hf hg => ⟨hf, hg⟩⟩
    | false =>
      rw [c', bsel_f] at h
      obtain ⟨z, hz, hq, hle, H⟩ := dnF_ok h
      have := Nat.le_of_ble_eq_true c
      have e : Nat.sub x'.q x.q = x'.q - x.q := rfl
      exact ⟨x, z, hz, by rw [hq, e]; omega, fun μ hμ f g hf hg => ⟨hf, H μ hμ g hg⟩⟩
  | false =>
    rw [c, bsel_f] at h
    obtain ⟨z, hz, hq, hle, H⟩ := dnF_ok h
    have hn : ¬ x.q ≤ x'.q := fun h' => by rw [Nat.ble_eq_true_of_le h'] at c; exact Bool.noConfusion c
    have e : Nat.sub x.q x'.q = x.q - x'.q := rfl
    exact ⟨z, x', hz, by rw [hq, e]; omega, fun μ hμ f g hf hg => ⟨H μ hμ f hf, hg⟩⟩

/-- sum -/
def addF {A : Type} (x x' : FR) (k : FR → Option A) : Option A := alF x x' fun z z' => finF (Nat.add z.a z'.a) (Nat.add z.b z'.b) (Nat.add z.m z'.m) z.q k

theorem addF_ok {A : Type} {x x' : FR} {k : FR → Option A} {r : A} (h : addF x x' k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f g : P → ℂ, HolF μ x f → HolF μ x' g → HolF μ z (fun p => f p + g p) := by
  unfold addF at h
  obtain ⟨u, u', h, hq, H1⟩ := alF_ok h
  obtain ⟨z, hz, H⟩ := finF_ok h
  refine ⟨z, hz, fun μ hμ f g hf hg => H μ hμ 2 _ (by norm_num) (by norm_num) fun p => ?_⟩
  obtain ⟨a1, a2⟩ := H1 μ hμ f g hf hg
  have r2 := (a2 p).1
  rw [← hq] at r2
  exact (a1 p).1.add r2

/-- difference -/
def subF {A : Type} (x x' : FR) (k : FR → Option A) : Option A :=
  alF x x' fun z z' => finF (Nat.sub (Nat.add z.a (Nat.pow 2 10401)) z'.a) (Nat.sub (Nat.add z.b (Nat.pow 2 10401)) z'.b) (Nat.add z.m z'.m) z.q k

theorem subF_ok {A : Type} {x x' : FR} {k : FR → Option A} {r : A} (h : subF x x' k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f g : P → ℂ, HolF μ x f → HolF μ x' g → HolF μ z (fun p => f p - g p) := by
  unfold subF at h
  obtain ⟨u, u', h, hq, H1⟩ := alF_ok h
  obtain ⟨z, hz, H⟩ := finF_ok h
  refine ⟨z, hz, fun μ hμ f g hf hg => H μ hμ 2 _ (by norm_num) (by norm_num) fun p => ?_⟩
  obtain ⟨a1, a2⟩ := H1 μ hμ f g hf hg
  have r2 := (a2 p).1
  rw [← hq] at r2
  exact (a1 p).1.sub r2 J2eq le_rfl

end K40W.Flt

import PT.Ser

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Fast (k40Tm4, 2026-12-23): packed Taylor evaluator, part 12: product with three multiplications, square with two, bundled constants, layouts from tables -/

namespace PT

open Finset

/-! ## other names of the same raw register -/

theorem Rw.re {y : Ly} {μ : ℕ → ℂ} {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) {A1' A2' B1' B2' : ℕ} (hA : (A1' : ℤ) - A2' ≡ A1 - A2 [ZMOD (2 ^ y.W) ^ y.L]) (hB : (B1' : ℤ) - B2' ≡ B1 - B2 [ZMOD (2 ^ y.W) ^ y.L])
    (a1 : A1' ≤ j * (8192 * y.N ^ 2)) (a2 : A2' ≤ j * (8192 * y.N ^ 2)) (b1 : B1' ≤ j * (8192 * y.N ^ 2)) (b2 : B2' ≤ j * (8192 * y.N ^ 2)) : Rw y μ j q A1' A2' B1' B2' M z := by
  obtain ⟨⟨f, g, m, s1, s2, s⟩, -, -⟩ := r
  exact ⟨⟨f, g, m, hA.trans s1, hB.trans s2, s⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩

/-- the constants of a layout -/
structure LC (y : Ly) (WM NZ : ℕ) : Prop where
  hWM : WM = nd (2 ^ y.W) (y.D + 2) (fun _ => 2 ^ y.W - 2 ^ y.k)
  hNZ : NZ = (2 ^ y.W) ^ (y.D + 2) - (2 ^ y.W) ^ (y.D + 1)
  hk : y.k ≤ y.W
  hT : y.T + 1 < 2 ^ y.W
  hN : 1 ≤ y.N

/-- **product, three multiplications** -/
theorem Rg.mul3 {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {WM NZ : ℕ} (c : LC y WM NZ) {j q a b M : ℕ} {z : ℂ} {j' q' a' b' M' : ℕ} {z' : ℂ} (r : Rg y μ j q a b M z) (r' : Rg y μ j' q' a' b' M' z')
    (w : Nat.land M WM = 0) (w' : Nat.land M' WM = 0) (hu : j * 2 ^ y.u ≤ 2 ^ y.W) (hu' : j' * 2 ^ y.u ≤ 2 ^ y.W) (hj : j * j' ≤ 512) :
    Rw y μ 1 (q + q') (Nat.mul a a') (Nat.mul b b') (Nat.mul (Nat.add a b) (Nat.add a' b')) (Nat.add (Nat.mul a a') (Nat.mul b b')) (Nat.mod (Nat.mul M M') NZ) (z * z') := by
  have m := Rg.mul h r r' c.hWM c.hNZ c.hk c.hT hu hu' hj w w'
  obtain ⟨-, ha, hb⟩ := r
  obtain ⟨-, ha', hb'⟩ := r'
  have N2 : ∀ {x x' : ℕ}, x ≤ j * (2 * y.N) → x' ≤ j' * (2 * y.N) → x * x' ≤ 2048 * y.N ^ 2 := fun hx hx' => by
    refine (Nat.mul_le_mul hx hx').trans ?_
    calc j * (2 * y.N) * (j' * (2 * y.N)) = j * j' * (4 * y.N ^ 2) := by ring
      _ ≤ 512 * (4 * y.N ^ 2) := Nat.mul_le_mul_right _ hj
      _ = 2048 * y.N ^ 2 := by ring
  have p1 := N2 ha.le ha'.le
  have p2 := N2 hb.le hb'.le
  have p3 := N2 ha.le hb'.le
  have p4 := N2 hb.le ha'.le
  refine m.re (Int.ModEq.refl _) ?_ ?_ ?_ ?_ ?_
  · show (((a + b) * (a' + b') : ℕ) : ℤ) - ((a * a' + b * b' : ℕ) : ℤ) ≡ ((a * b' + b * a' : ℕ) : ℤ) - ((0 : ℕ) : ℤ) [ZMOD _]
    have : (((a + b) * (a' + b') : ℕ) : ℤ) - ((a * a' + b * b' : ℕ) : ℤ) = ((a * b' + b * a' : ℕ) : ℤ) - ((0 : ℕ) : ℤ) := by push_cast; ring
    rw [this]
  · show a * a' ≤ _; omega
  · show b * b' ≤ _; omega
  · show (a + b) * (a' + b') ≤ _
    have : (a + b) * (a' + b') = a * a' + a * b' + b * a' + b * b' := by ring
    omega
  · show a * a' + b * b' ≤ _; omega

/-- **square, two multiplications** (`J` = `2 i` times the modulus, above `b`) -/
theorem Rg.sqr {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {WM NZ : ℕ} (c : LC y WM NZ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) (w : Nat.land M WM = 0) (hu : j * 2 ^ y.u ≤ 2 ^ y.W) {J i : ℕ} (hJ : J = i * (2 * y.N)) (hi : j ≤ i)
    (hj : i * i ≤ 256) : Rw y μ 1 (q + q) (Nat.mul (Nat.add a b) (Nat.sub (Nat.add a J) b)) 0 (Nat.mul (Nat.add a a) b) 0 (Nat.mod (Nat.mul M M) NZ) (z * z) := by
  have m := Rg.mul h r r c.hWM c.hNZ c.hk c.hT hu hu (by nlinarith) w w
  obtain ⟨-, ha, hb⟩ := r
  have hjn : j * (2 * y.N) ≤ i * (2 * y.N) := Nat.mul_le_mul_right _ hi
  have ha1 : a ≤ i * (2 * y.N) := by omega
  have hb1 : b ≤ i * (2 * y.N) := by omega
  have hle : b ≤ a + J := by omega
  have N2 : ∀ {x x' : ℕ}, x ≤ i * (2 * y.N) → x' ≤ i * (2 * y.N) → x * x' ≤ 1024 * y.N ^ 2 := fun hx hx' => by
    refine (Nat.mul_le_mul hx hx').trans ?_
    calc i * (2 * y.N) * (i * (2 * y.N)) = i * i * (4 * y.N ^ 2) := by ring
      _ ≤ 256 * (4 * y.N ^ 2) := Nat.mul_le_mul_right _ hj
      _ = 1024 * y.N ^ 2 := by ring
  refine m.re ?_ ?_ ?_ (Nat.zero_le _) ?_ (Nat.zero_le _)
  · show (((a + b) * (a + J - b) : ℕ) : ℤ) - ((0 : ℕ) : ℤ) ≡ ((a * a : ℕ) : ℤ) - ((b * b : ℕ) : ℤ) [ZMOD _]
    rw [Nat.cast_mul, Nat.cast_sub hle]
    refine Int.modEq_iff_dvd.mpr ⟨-((a + b) * (i * 2) : ℤ), ?_⟩
    rw [hJ]; unfold Ly.N; push_cast; rw [pow_mul]; ring
  · show (((a + a) * b : ℕ) : ℤ) - ((0 : ℕ) : ℤ) ≡ ((a * b + b * a : ℕ) : ℤ) - ((0 : ℕ) : ℤ) [ZMOD _]
    have : (((a + a) * b : ℕ) : ℤ) = ((a * b + b * a : ℕ) : ℤ) := by push_cast; ring
    rw [this]
  · show (a + b) * (a + J - b) ≤ _
    have h1 : a + J - b ≤ a + J := Nat.sub_le _ _
    have h2 := N2 ha1 ha1
    have h3 := N2 hb1 ha1
    have h4 := N2 ha1 (hJ.le)
    have h5 := N2 hb1 (hJ.le)
    calc (a + b) * (a + J - b) ≤ (a + b) * (a + J) := Nat.mul_le_mul_left _ h1
      _ = a * a + b * a + a * J + b * J := by ring
      _ ≤ _ := by omega
  · show (a + a) * b ≤ _
    have h2 := N2 ha1 hb1
    have : (a + a) * b = a * b + a * b := by ring
    omega

/-- the constants of a rounding by `2^σ` (up to eight raw registers added) -/
structure RC (y : Ly) (σ C BC MK UN RD MM ρ : ℕ) : Prop where
  hc : Rnc y.W y.L σ y.K C BC MK UN
  hm : Rmc y.W (y.D + 2) σ ρ RD MM
  hρ : y.np ≤ ρ
  hC : 8 * (8192 * y.N ^ 2) ≤ C
  hT : 8 * y.T + (ρ + 1) * 2 ^ σ ≤ 2 ^ (y.W - 1)
  hu : y.W ≤ y.u + σ

theorem Rw.rd {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {σ C BC MK UN RD MM ρ : ℕ} (c : RC y σ C BC MK UN RD MM ρ) {j q q' A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) (hq : q = q' + σ) (hj : j ≤ 8) :
    Rg y μ 1 q' (PT.rnd BC σ MK UN A1 A2) (PT.rnd BC σ MK UN B1 B2) (rnm RD σ MM M) z := by
  subst hq
  exact r.rnd h c.hc c.hm c.hρ ((Nat.mul_le_mul_right _ hj).trans c.hC) ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _).trans c.hT) c.hu

/-! ## sums over places as recursions, for the kernel -/

/-- `nd` by recursion -/
def ndr (X : ℕ) (d : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i r => Nat.add r (Nat.mul (d i) (Nat.pow X i))) n
theorem ndr_eq (X : ℕ) (d : ℕ → ℕ) : ∀ n, nd X n d = ndr X d n
  | 0 => nd_zero X d
  | n + 1 => by
      have h : nd X (n + 1) d = nd X n d + d n * X ^ n := by unfold nd; rw [sum_range_succ]
      rw [h, ndr_eq X d n]; rfl
/-- all numbers below `n` -/
def allN (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i r => @Bool.rec (fun _ => Bool) false r (p i)) n
theorem allN_spec {p : ℕ → Bool} : ∀ {n : ℕ}, allN n p = true → ∀ i < n, p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
      have h' : @Bool.rec (fun _ => Bool) false (allN n p) (p n) = true := h
      cases hp : p n with
      | false => rw [hp] at h'; exact absurd h' Bool.false_ne_true
      | true =>
        rw [hp] at h'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
        · exact allN_spec h' i h1
        · rw [h1]; exact hp
/-- the number of kept places by recursion -/
def npr (K : ℕ → Bool) (n : ℕ) : ℕ := Nat.rec 0 (fun i r => @Bool.rec (fun _ => ℕ) r (Nat.succ r) (K i)) n
theorem npr_eq (y : Ly) : y.np = npr y.K y.L := by
  have : ∀ n, (∑ s ∈ range n, if y.K s = true then 1 else 0) = npr y.K n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ, ih]
      show _ = @Bool.rec (fun _ => ℕ) (npr y.K n) (Nat.succ (npr y.K n)) (y.K n)
      cases y.K n <;> rfl
  exact this y.L

/-! ## layouts from tables -/

/-- a layout given by tables: `KT` kept places (bits), `CT` classes (4 bits each), `ET` exponents of the four variables (4 bits each) -/
def tK (KT s : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight KT s) 1) 1
def tC (CT s : ℕ) : ℕ := Nat.land (Nat.shiftRight CT (Nat.mul 4 s)) 15
def tE (ET i s : ℕ) : ℕ := Nat.land (Nat.shiftRight ET (Nat.add (Nat.mul 16 s) (Nat.mul 4 i))) 15
/-- the values of the monomials `t1^e1 t2^e2 t3^e3 z^e4` -/
noncomputable def mon (ET : ℕ) (t1 t2 t3 : ℝ) (z : ℂ) (s : ℕ) : ℂ := (t1 : ℂ) ^ tE ET 0 s * (t2 : ℂ) ^ tE ET 1 s * (t3 : ℂ) ^ tE ET 2 s * z ^ tE ET 3 s

/-- `a → b` -/
def imp (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) true b a
/-- `if c then t else e` -/
def ite3 (c t e : Bool) : Bool := @Bool.rec (fun _ => Bool) e t c

/-- the check of one pair of places -/
def pairOK (KT CT ET L D a b : ℕ) : Bool :=
  imp (tK KT b) (ite3 (Bool.and (Nat.ble (Nat.succ (Nat.add a b)) L) (tK KT (Nat.add a b)))
    (Bool.and (Nat.beq (tC CT (Nat.add a b)) (Nat.add (tC CT a) (tC CT b))) (Bool.and (Nat.beq (tE ET 0 (Nat.add a b)) (Nat.add (tE ET 0 a) (tE ET 0 b))) (Bool.and (Nat.beq (tE ET 1 (Nat.add a b)) (Nat.add (tE ET 1 a) (tE ET 1 b)))
      (Bool.and (Nat.beq (tE ET 2 (Nat.add a b)) (Nat.add (tE ET 2 a) (tE ET 2 b))) (Nat.beq (tE ET 3 (Nat.add a b)) (Nat.add (tE ET 3 a) (tE ET 3 b)))))))
    (Nat.ble (Nat.succ D) (Nat.add (tC CT a) (tC CT b))))
/-- **the check of a layout** -/
def layOK (KT CT ET L D : ℕ) : Bool :=
  Bool.and (Bool.and (Nat.ble 1 L) (Bool.and (tK KT 0) (Bool.and (Nat.beq (tC CT 0) 0) (Bool.and (Nat.beq (tE ET 0 0) 0) (Bool.and (Nat.beq (tE ET 1 0) 0) (Bool.and (Nat.beq (tE ET 2 0) 0) (Nat.beq (tE ET 3 0) 0)))))))
    (Bool.and (allN L fun a => imp (tK KT a) (Bool.and (Nat.ble (tC CT a) D) (Nat.ble (tC CT a) a))) (allN L fun a => imp (tK KT a) (allN L fun b => pairOK KT CT ET L D a b)))

theorem and_t {a b : Bool} (h : Bool.and a b = true) : a = true ∧ b = true := by cases a <;> cases b <;> simp_all

theorem mo_of_layOK {KT CT ET L D W k u : ℕ} (h : layOK KT CT ET L D = true) {t1 t2 t3 : ℝ} {z : ℂ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (hz : ‖z‖ ≤ 1) :
    Mo ⟨W, L, D, k, u, tK KT, tC CT⟩ (mon ET t1 t2 t3 z) ∧ ∀ s < L, tK KT s = true → tC CT s ≤ s := by
  obtain ⟨p, q⟩ := and_t h
  obtain ⟨p1, p⟩ := and_t p
  obtain ⟨p2, p⟩ := and_t p
  obtain ⟨p3, p⟩ := and_t p
  obtain ⟨p4, p⟩ := and_t p
  obtain ⟨p5, p⟩ := and_t p
  obtain ⟨p6, p7⟩ := and_t p
  obtain ⟨q1, q2⟩ := and_t q
  have q1' : ∀ a < L, tK KT a = true → tC CT a ≤ D ∧ tC CT a ≤ a := fun a ha hK => by
    have := allN_spec q1 a ha
    beta_reduce at this
    rw [hK] at this
    obtain ⟨x, x'⟩ := and_t this
    exact ⟨Nat.le_of_ble_eq_true x, Nat.le_of_ble_eq_true x'⟩
  have q2' : ∀ a < L, tK KT a = true → ∀ b < L, tK KT b = true → pairOK KT CT ET L D a b = true := fun a ha hK b hb _ => by
    have := allN_spec q2 a ha
    beta_reduce at this
    rw [hK] at this
    exact allN_spec this b hb
  have nn : ∀ {t : ℝ}, |t| ≤ 1 → ∀ n : ℕ, ‖(t : ℂ) ^ n‖ ≤ 1 := fun ht n => by rw [norm_pow, Complex.norm_real]; exact pow_le_one₀ (norm_nonneg _) ht
  refine ⟨⟨⟨Nat.le_of_ble_eq_true p1, p2, Nat.eq_of_beq_eq_true p3, ?_⟩, ?_, fun s hs hK => (q1' s hs hK).1, ?_, ?_⟩, fun s hs hK => (q1' s hs hK).2⟩
  · unfold mon; rw [Nat.eq_of_beq_eq_true p4, Nat.eq_of_beq_eq_true p5, Nat.eq_of_beq_eq_true p6, Nat.eq_of_beq_eq_true p7]; simp
  · intro s; unfold mon
    rw [norm_mul, norm_mul, norm_mul]
    have a4 : ‖z ^ tE ET 3 s‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (nn h1 _) (norm_nonneg _) (nn h2 _)) (norm_nonneg _) (nn h3 _)) (norm_nonneg _) a4
  · intro a ha b hb ka kb hab kab
    have e := q2' a ha ka b hb kb
    have ha' : (Bool.and (Nat.ble (Nat.succ (Nat.add a b)) L) (tK KT (Nat.add a b))) = true := by
      have e1 : Nat.ble (Nat.succ (Nat.add a b)) L = true := Nat.ble_eq.mpr hab
      have e2 : tK KT (Nat.add a b) = true := kab
      rw [e1, e2]; rfl
    have kb' : tK KT b = true := kb
    unfold pairOK at e
    rw [kb', ha'] at e
    obtain ⟨x1, e⟩ := and_t e
    obtain ⟨x2, e⟩ := and_t e
    obtain ⟨x3, e⟩ := and_t e
    obtain ⟨x4, x5⟩ := and_t e
    refine ⟨Nat.eq_of_beq_eq_true x1, ?_⟩
    have y2 : tE ET 0 (a + b) = tE ET 0 a + tE ET 0 b := Nat.eq_of_beq_eq_true x2
    have y3 : tE ET 1 (a + b) = tE ET 1 a + tE ET 1 b := Nat.eq_of_beq_eq_true x3
    have y4 : tE ET 2 (a + b) = tE ET 2 a + tE ET 2 b := Nat.eq_of_beq_eq_true x4
    have y5 : tE ET 3 (a + b) = tE ET 3 a + tE ET 3 b := Nat.eq_of_beq_eq_true x5
    unfold mon
    rw [y2, y3, y4, y5, pow_add, pow_add, pow_add, pow_add]; ring
  · intro a ha b hb ka kb hab
    have e := q2' a ha ka b hb kb
    have ha' : (Bool.and (Nat.ble (Nat.succ (Nat.add a b)) L) (tK KT (Nat.add a b))) = false := by
      by_contra hne
      have ht : (Bool.and (Nat.ble (Nat.succ (Nat.add a b)) L) (tK KT (Nat.add a b))) = true := by simpa using hne
      obtain ⟨x1, x2⟩ := and_t ht
      exact hab ⟨Nat.le_of_ble_eq_true x1, x2⟩
    have kb' : tK KT b = true := kb
    unfold pairOK at e
    rw [kb', ha'] at e
    exact Nat.le_of_ble_eq_true e

end PT
#print axioms PT.Rg.mul3
#print axioms PT.Rg.sqr
#print axioms PT.Rw.rd
#print axioms PT.mo_of_layOK

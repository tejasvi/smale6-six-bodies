import Q2SM.CloseV2

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.SizeDV1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **THE SIZE RULE WITH THE SMALL WEIGHT DIVIDED OUT**

`F2NG.sizJ` (f2CenRun1) asks for `Q = (|L| t)^6 - (u |W|^3 |X|^2)^2 > 0`.  On chart sml `rho2' = r` is small, `rho3' = 1 - mu r`, the mass of body 5 is `r nu`, and `Q = 64 r (l3 - R1)` with
`L = 2 + r L1`, `W = 1 + r W1`, `X = 2 + r X1`, `t = 1 + r T1`, `u = 2 + r U1`: the factor `r` is common to both sides and all the rest stays of size one down to `r = 0`.
* `odO`, `cubO`, `szD`: the number `l3 - R1` over any arithmetic; `szD_rel`; **`szD_pos`**: positive gives `Q > 0`;
* `sizD`: the test on a packed input; **`size_blkD`**: accepted gives `SizeOKb κ b` (proof as `F2NG.size_blk`, f2CenRun1).
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge ComplexConjugate

noncomputable section

section
variable {α β : Type}

/-- `((1 + r x) (1 + r y) - 1) / r` -/
def odO (O : Ops α) (r x y : α) : α := O.add (O.add x y) (O.mul r (O.mul x y))
/-- `((1 + r x)^3 - 1) / r` -/
def cubO (O : Ops α) (r x : α) : α := O.add (O.mul (O.cst 3626777458843887524118528 0) x) (O.mul r (O.add (O.mul (O.cst 3626777458843887524118528 0) (O.mul x x)) (O.mul r (O.mul x (O.mul x x)))))
/-- `z conj z`, real -/
def nnO (O : Ops α) (cj re : α → α) (z : α) : α := re (O.mul z (cj z))

/-- `(Q / 64) / r` -/
def szD (O : Ops α) (cj re : α → α) (i : Inp α) (mu nu : α) : α :=
  let k := O.cst 1208925819614629174706176 0
  let k2 := O.cst 2417851639229258349412352 0
  let q4 := O.cst 302231454903657293676544 0
  let r := i.r2
  let km := O.sub k mu
  let s := O.add k2 (O.mul r km)
  let a := O.mul i.ia2 i.ia2
  let L1 := O.sub a mu
  let L := O.add k2 (O.mul r L1)
  let W1 := O.sub (O.sub (O.mul i.r3 a) mu) (O.mul (O.mul L (O.mul i.d13 i.d13)) (O.sub a (O.mul i.ie i.ie)))
  let id := O.inv i.d13
  let g := O.mul i.d12 id
  let X1 := O.add (O.add L1 (O.mul (O.sub k a) (O.mul g (O.mul g g)))) (O.mul nu (O.mul id (O.mul id id)))
  let T1 := O.add (O.add km i.r3) (O.mul s nu)
  let U1 := O.add km nu
  let l1 := O.add (re L1) (O.mul r (O.mul q4 (nnO O cj re L1)))
  let t2 := O.add (O.mul k2 T1) (O.mul r (O.mul T1 T1))
  let u1 := O.add U1 (O.mul r (O.mul q4 (O.mul U1 U1)))
  let w1 := O.add (O.mul k2 (re W1)) (O.mul r (nnO O cj re W1))
  let x1 := O.add (re X1) (O.mul r (O.mul q4 (nnO O cj re X1)))
  let x2 := O.add (O.mul k2 x1) (O.mul r (O.mul x1 x1))
  O.sub (cubO O r (odO O r l1 t2)) (odO O r (odO O r u1 (cubO O r w1)) x2)

theorem odO_rel {O : Ops α} {P : Ops β} {R : α → β → Prop} (H : OpsR O P R) {r x y : α} {r' x' y' : β} (hr : R r r') (hx : R x x') (hy : R y y') : R (odO O r x y) (odO P r' x' y') := H.add (H.add hx hy) (H.mul hr (H.mul hx hy))
theorem cubO_rel {O : Ops α} {P : Ops β} {R : α → β → Prop} (H : OpsR O P R) {r x : α} {r' x' : β} (hr : R r r') (hx : R x x') : R (cubO O r x) (cubO P r' x') :=
  H.add (H.mul (H.cst _ 0) hx) (H.mul hr (H.add (H.mul (H.cst _ 0) (H.mul hx hx)) (H.mul hr (H.mul hx (H.mul hx hx)))))

theorem szD_rel {O : Ops α} {P : Ops β} {R : α → β → Prop} (H : OpsR O P R) {cj re : α → α} {cj' re' : β → β} (hc : ∀ {x : α} {x' : β}, R x x' → R (cj x) (cj' x')) (hr : ∀ {x : α} {x' : β}, R x x' → R (re x) (re' x'))
    {i : Inp α} {i' : Inp β} (hi : InpR R i i') {mu : α} {mu' : β} (hmu : R mu mu') {nu : α} {nu' : β} (hnu : R nu nu') : R (szD O cj re i mu nu) (szD P cj' re' i' mu' nu') := by
  have k := H.cst 1208925819614629174706176 0
  have k2 := H.cst 2417851639229258349412352 0
  have q4 := H.cst 302231454903657293676544 0
  have r := hi.r2
  have km := H.sub k hmu
  have s := H.add k2 (H.mul r km)
  have a := H.mul hi.ia2 hi.ia2
  have L1 := H.sub a hmu
  have L := H.add k2 (H.mul r L1)
  have W1 := H.sub (H.sub (H.mul hi.r3 a) hmu) (H.mul (H.mul L (H.mul hi.d13 hi.d13)) (H.sub a (H.mul hi.ie hi.ie)))
  have id := H.inv hi.d13
  have g := H.mul hi.d12 id
  have X1 := H.add (H.add L1 (H.mul (H.sub k a) (H.mul g (H.mul g g)))) (H.mul hnu (H.mul id (H.mul id id)))
  have T1 := H.add (H.add km hi.r3) (H.mul s hnu)
  have U1 := H.add km hnu
  have l1 := H.add (hr L1) (H.mul r (H.mul q4 (hr (H.mul L1 (hc L1)))))
  have t2 := H.add (H.mul k2 T1) (H.mul r (H.mul T1 T1))
  have u1 := H.add U1 (H.mul r (H.mul q4 (H.mul U1 U1)))
  have w1 := H.add (H.mul k2 (hr W1)) (H.mul r (hr (H.mul W1 (hc W1))))
  have x1 := H.add (hr X1) (H.mul r (H.mul q4 (hr (H.mul X1 (hc X1)))))
  have x2 := H.add (H.mul k2 x1) (H.mul r (H.mul x1 x1))
  exact H.sub (cubO_rel H r (odO_rel H r l1 t2)) (odO_rel H r (odO_rel H r u1 (cubO_rel H r w1)) x2)

end

/-! ## the value at a point -/

def odR (r x y : ℝ) : ℝ := x + y + r * (x * y)
def cubR (r x : ℝ) : ℝ := 3 * x + r * (3 * (x * x) + r * (x * (x * x)))
theorem odO_val (r x y : ℝ) : odO opsC (r : ℂ) (x : ℂ) (y : ℂ) = ((odR r x y : ℝ) : ℂ) := by unfold odO odR; simp only [opsC]; push_cast; ring
theorem cubO_val (r x : ℝ) : cubO opsC (r : ℂ) (x : ℂ) = ((cubR r x : ℝ) : ℂ) := by unfold cubO cubR; simp only [opsC, K3]; push_cast; ring
theorem K14 : cval 302231454903657293676544 0 = ((1 / 4 : ℝ) : ℂ) := by
  have hS : ((SC : Int) : ℝ) = 1208925819614629174706176 := by norm_num [L8B.F1.Iv.SC]
  apply Complex.ext
  · show ((302231454903657293676544 : Int) : ℝ) / ((SC : Int) : ℝ) = _; rw [Complex.ofReal_re, hS]; norm_num
  · show ((0 : Int) : ℝ) / ((SC : Int) : ℝ) = _; rw [Complex.ofReal_im]; simp

/-- the value of `szD` from the numbers `Re, | |^2` of `L1, W1, X1` and `T1, U1` -/
def valD (r l n T U w v x y : ℝ) : ℝ :=
  cubR r (odR r (l + r * (1 / 4 * n)) (2 * T + r * (T * T))) - odR r (odR r (U + r * (1 / 4 * (U * U))) (cubR r (2 * w + r * v))) (2 * (x + r * (1 / 4 * y)) + r * ((x + r * (1 / 4 * y)) * (x + r * (1 / 4 * y))))

theorem valD_eq (r l n T U w v x y : ℝ) : (4 * (1 + r * (l + r * (1 / 4 * n))) * ((1 + r * T) * (1 + r * T))) ^ 3 - ((2 + r * U) * (2 + r * U)) * (1 + r * (2 * w + r * v)) ^ 3 * (4 * (1 + r * (x + r * (1 / 4 * y)))) ^ 2 = 64 * r * valD r l n T U w v x y := by
  have c (a : ℝ) : 1 + r * cubR r a = (1 + r * a) ^ 3 := by unfold cubR; ring
  have o (a b : ℝ) : 1 + r * odR r a b = (1 + r * a) * (1 + r * b) := by unfold odR; ring
  obtain ⟨l1, h1⟩ : ∃ l1, l1 = l + r * (1 / 4 * n) := ⟨_, rfl⟩
  obtain ⟨x1, h2⟩ : ∃ x1, x1 = x + r * (1 / 4 * y) := ⟨_, rfl⟩
  obtain ⟨w1, h3⟩ : ∃ w1, w1 = 2 * w + r * v := ⟨_, rfl⟩
  have e : r * valD r l n T U w v x y = (1 + r * cubR r (odR r l1 (2 * T + r * (T * T)))) - (1 + r * odR r (odR r (U + r * (1 / 4 * (U * U))) (cubR r w1)) (2 * x1 + r * (x1 * x1))) := by unfold valD; rw [← h1, ← h2, ← h3]; ring
  have e64 : 64 * r * valD r l n T U w v x y = 64 * (r * valD r l n T U w v x y) := by ring
  rw [e64, e, c, o, o, o, c, ← h1, ← h2, ← h3]
  ring

theorem nsq2 (r : ℝ) (z : ℂ) : Complex.normSq (2 + (r : ℂ) * z) = 4 * (1 + r * (z.re + r * (1 / 4 * Complex.normSq z))) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
theorem nsq1 (r : ℝ) (z : ℂ) : Complex.normSq (1 + (r : ℂ) * z) = 1 + r * (2 * z.re + r * Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; ring

/-- **`szD > 0` gives `Q > 0`** -/
theorem szD_pos {i : Inp ℂ} {r mu nu : ℝ} {A E d1 d2 : ℂ} (e1 : i.r2 = (r : ℂ)) (e2 : i.r3 = ((1 - mu * r : ℝ) : ℂ)) (e3 : i.ia2 = A⁻¹) (e4 : i.ie = E⁻¹) (e5 : i.d12 = d1) (e6 : i.d13 = d2) (hr : 0 < r)
    (h : 0 < (szD opsC (fun z => conj z) reC i (mu : ℂ) (nu : ℂ)).re) :
    0 < (Complex.normSq (Lq r (1 - mu * r) A) * ((r + (1 - mu * r) + r * (1 - mu * r) + (1 + (r + (1 - mu * r))) * (r * nu)) * (r + (1 - mu * r) + r * (1 - mu * r) + (1 + (r + (1 - mu * r))) * (r * nu)))) ^ 3 -
      ((1 + (r + (1 - mu * r)) + r * nu) * (1 + (r + (1 - mu * r)) + r * nu)) * Complex.normSq (Wq r (1 - mu * r) A E d2) ^ 3 * Complex.normSq (Xq r (1 - mu * r) A d1 d2 (r * nu)) ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = A⁻¹ * A⁻¹ := ⟨_, rfl⟩
  have a1 : (1 : ℂ) / A ^ 2 = a := by rw [ha, one_div, pow_two, mul_inv]
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℂ, L1 = a - (mu : ℂ) := ⟨_, rfl⟩
  have hL : Lq r (1 - mu * r) A = 2 + (r : ℂ) * L1 := by
    have : Lq r (1 - mu * r) A = 1 + ((1 - mu * r : ℝ) : ℂ) + (r : ℂ) * (1 / A ^ 2) := by unfold Lq; push_cast; ring
    rw [this, a1, hL1]; push_cast; ring
  obtain ⟨W1, hW1⟩ : ∃ W1 : ℂ, W1 = ((1 - mu * r : ℝ) : ℂ) * a - (mu : ℂ) - (2 + (r : ℂ) * L1) * (d2 * d2) * (a - E⁻¹ * E⁻¹) := ⟨_, rfl⟩
  have hW : Wq r (1 - mu * r) A E d2 = 1 + (r : ℂ) * W1 := by
    have : Wq r (1 - mu * r) A E d2 = ((1 - mu * r : ℝ) : ℂ) + (r : ℂ) * (((1 - mu * r : ℝ) : ℂ) * (1 / A ^ 2) - Lq r (1 - mu * r) A * (d2 * d2) * (1 / A ^ 2 - E⁻¹ * E⁻¹)) := by
      unfold Wq Lq; simp only [one_div, pow_two, mul_inv]
    rw [this, a1, hL, hW1]; push_cast; ring
  obtain ⟨X1, hX1⟩ : ∃ X1 : ℂ, X1 = L1 + (1 - a) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + (nu : ℂ) * (d2⁻¹ * (d2⁻¹ * d2⁻¹)) := ⟨_, rfl⟩
  have hX : Xq r (1 - mu * r) A d1 d2 (r * nu) = 2 + (r : ℂ) * X1 := by
    have a2 : (d1 / d2) ^ 3 = d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹)) := by rw [div_eq_mul_inv]; ring
    have a3 : (1 : ℂ) / d2 ^ 3 = d2⁻¹ * (d2⁻¹ * d2⁻¹) := by rw [one_div, ← inv_pow]; ring
    have : Xq r (1 - mu * r) A d1 d2 (r * nu) = 1 + ((1 - mu * r : ℝ) : ℂ) + (r : ℂ) * (1 / A ^ 2 + (1 - 1 / A ^ 2) * (d1 / d2) ^ 3) + ((r * nu : ℝ) : ℂ) * (1 / d2 ^ 3) := by unfold Xq; push_cast; ring
    rw [this, a1, a2, a3, hX1, hL1]; push_cast; ring
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℝ, T1 = (1 - mu) + (1 - mu * r) + (2 + r * (1 - mu)) * nu := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ U1 : ℝ, U1 = (1 - mu) + nu := ⟨_, rfl⟩
  have hT : r + (1 - mu * r) + r * (1 - mu * r) + (1 + (r + (1 - mu * r))) * (r * nu) = 1 + r * T1 := by rw [hT1]; ring
  have hU : 1 + (r + (1 - mu * r)) + r * nu = 2 + r * U1 := by rw [hU1]; ring
  have V : szD opsC (fun z => conj z) reC i (mu : ℂ) (nu : ℂ) = ((valD r L1.re (Complex.normSq L1) T1 U1 W1.re (Complex.normSq W1) X1.re (Complex.normSq X1) : ℝ) : ℂ) := by
    have n (z : ℂ) : nnO opsC (fun z => conj z) reC z = ((Complex.normSq z : ℝ) : ℂ) := nn_val z
    have hW' : ((1 - mu * r : ℝ) : ℂ) * (A⁻¹ * A⁻¹) - (mu : ℂ) - (2 + (r : ℂ) * L1) * (d2 * d2) * (A⁻¹ * A⁻¹ - E⁻¹ * E⁻¹) = W1 := by rw [hW1, ha]
    have hX' : L1 + (1 - A⁻¹ * A⁻¹) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + (nu : ℂ) * (d2⁻¹ * (d2⁻¹ * d2⁻¹)) = X1 := by rw [hX1, ha]
    have hL' : A⁻¹ * A⁻¹ - (mu : ℂ) = L1 := by rw [hL1, ha]
    have hT' : (1 : ℂ) - (mu : ℂ) + ((1 - mu * r : ℝ) : ℂ) + (2 + (r : ℂ) * (1 - (mu : ℂ))) * (nu : ℂ) = ((T1 : ℝ) : ℂ) := by rw [hT1]; push_cast; ring
    have hU' : (1 : ℂ) - (mu : ℂ) + (nu : ℂ) = ((U1 : ℝ) : ℂ) := by rw [hU1]; push_cast; ring
    have f3 (x y : ℝ) : (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) := (Complex.ofReal_mul x y).symm
    have f4 (x y : ℝ) : (x : ℂ) + (y : ℂ) = ((x + y : ℝ) : ℂ) := (Complex.ofReal_add x y).symm
    have f6 (x y : ℝ) : (x : ℂ) - (y : ℂ) = ((x - y : ℝ) : ℂ) := (Complex.ofReal_sub x y).symm
    have f5 : (2 : ℂ) = ((2 : ℝ) : ℂ) := (Complex.ofReal_ofNat 2).symm
    show opsC.sub (cubO opsC i.r2 (odO opsC i.r2 _ _)) (odO opsC i.r2 (odO opsC i.r2 _ (cubO opsC i.r2 _)) _) = _
    simp only [n]
    simp only [e1, e2, e3, e4, e5, e6]
    show cubO opsC (r : ℂ) (odO opsC (r : ℂ) (reC (A⁻¹ * A⁻¹ - (mu : ℂ)) + (r : ℂ) * (cval 302231454903657293676544 0 * ((Complex.normSq (A⁻¹ * A⁻¹ - (mu : ℂ)) : ℝ) : ℂ)))
        (cval 2417851639229258349412352 0 * (cval 1208925819614629174706176 0 - (mu : ℂ) + ((1 - mu * r : ℝ) : ℂ) + (cval 2417851639229258349412352 0 + (r : ℂ) * (cval 1208925819614629174706176 0 - (mu : ℂ))) * (nu : ℂ)) +
          (r : ℂ) * ((cval 1208925819614629174706176 0 - (mu : ℂ) + ((1 - mu * r : ℝ) : ℂ) + (cval 2417851639229258349412352 0 + (r : ℂ) * (cval 1208925819614629174706176 0 - (mu : ℂ))) * (nu : ℂ)) *
            (cval 1208925819614629174706176 0 - (mu : ℂ) + ((1 - mu * r : ℝ) : ℂ) + (cval 2417851639229258349412352 0 + (r : ℂ) * (cval 1208925819614629174706176 0 - (mu : ℂ))) * (nu : ℂ))))) -
      odO opsC (r : ℂ) (odO opsC (r : ℂ) (cval 1208925819614629174706176 0 - (mu : ℂ) + (nu : ℂ) + (r : ℂ) * (cval 302231454903657293676544 0 * ((cval 1208925819614629174706176 0 - (mu : ℂ) + (nu : ℂ)) * (cval 1208925819614629174706176 0 - (mu : ℂ) + (nu : ℂ)))))
          (cubO opsC (r : ℂ) (cval 2417851639229258349412352 0 * reC (((1 - mu * r : ℝ) : ℂ) * (A⁻¹ * A⁻¹) - (mu : ℂ) - (cval 2417851639229258349412352 0 + (r : ℂ) * (A⁻¹ * A⁻¹ - (mu : ℂ))) * (d2 * d2) * (A⁻¹ * A⁻¹ - E⁻¹ * E⁻¹)) +
            (r : ℂ) * ((Complex.normSq (((1 - mu * r : ℝ) : ℂ) * (A⁻¹ * A⁻¹) - (mu : ℂ) - (cval 2417851639229258349412352 0 + (r : ℂ) * (A⁻¹ * A⁻¹ - (mu : ℂ))) * (d2 * d2) * (A⁻¹ * A⁻¹ - E⁻¹ * E⁻¹)) : ℝ) : ℂ))))
        (cval 2417851639229258349412352 0 * (reC (A⁻¹ * A⁻¹ - (mu : ℂ) + (cval 1208925819614629174706176 0 - A⁻¹ * A⁻¹) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + (nu : ℂ) * (d2⁻¹ * (d2⁻¹ * d2⁻¹))) +
              (r : ℂ) * (cval 302231454903657293676544 0 * ((Complex.normSq (A⁻¹ * A⁻¹ - (mu : ℂ) + (cval 1208925819614629174706176 0 - A⁻¹ * A⁻¹) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + (nu : ℂ) * (d2⁻¹ * (d2⁻¹ * d2⁻¹))) : ℝ) : ℂ))) +
          (r : ℂ) * ((reC (A⁻¹ * A⁻¹ - (mu : ℂ) + (cval 1208925819614629174706176 0 - A⁻¹ * A⁻¹) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + (nu : ℂ) * (d2⁻¹ * (d2⁻¹ * d2⁻¹))) +
              (r : ℂ) * (cval 302231454903657293676544 0 * ((Complex.normSq (A⁻¹ * A⁻¹ - (mu : ℂ) + (cval 1208925819614629174706176 0 - A⁻¹ * A⁻¹) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + (nu : ℂ) * (d2⁻¹ * (d2⁻¹ * d2⁻¹))) : ℝ) : ℂ))) *
            (reC (A⁻¹ * A⁻¹ - (mu : ℂ) + (cval 1208925819614629174706176 0 - A⁻¹ * A⁻¹) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + (nu : ℂ) * (d2⁻¹ * (d2⁻¹ * d2⁻¹))) +
              (r : ℂ) * (cval 302231454903657293676544 0 * ((Complex.normSq (A⁻¹ * A⁻¹ - (mu : ℂ) + (cval 1208925819614629174706176 0 - A⁻¹ * A⁻¹) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + (nu : ℂ) * (d2⁻¹ * (d2⁻¹ * d2⁻¹))) : ℝ) : ℂ)))))
      = _
    rw [K1, K2, K14, hL', hW', hX', hT', hU']
    unfold reC valD
    rw [f5]
    simp only [f3, f4, odO_val, cubO_val, f6]
  rw [V, Complex.ofReal_re] at h
  rw [hT, hU, hL, hW, hX, nsq2, nsq2, nsq1, valD_eq]
  positivity

/-! ## the test on a packed input -/

/-- the size test with `r` divided out: `v1` packs `mu`; flags of the mass formula, bound of the share as `c = κ / (1 - κ)` over `2^80` -/
def sizD (B : Bx) (i : Inp WV) (v1 : WV) (F : Fl) (cc : Int) : Bool :=
  let M := masses (opsW B) (edges (opsW B) i F) F
  andB (okM M.iD.a) (andB (rpB B.w (szK (opsW B) i (reW M.mu) cc)) (rpB B.w (szD (opsW B) cjW reW i v1 (reW ((opsW B).mul M.mu i.ir2)))))

/-- **an accepted size test: the block has the size facts** (proof of `F2NG.size_blk`, f2CenRun1, with `szD`) -/
theorem size_blkD {b : RG.BK} {r2 r3 : ℝ} {A Pp E S d1 d2 d3 : ℂ} (H : F2HD.ChD b r2 r3 A Pp E S d1 d2 d3) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} {σ r : ℝ} (Q : Pt B h q σ r) {i : Inp WV} {a3 : ℂ}
    (hI : (RCLOC.relabel12 b).Rel → BlkIn σ r q i (RCLOC.relabel12 b) ((r3 : ℝ) : ℂ) A a3) {v1 : WV} {mu : ℝ} (hv1 : WH σ r q v1 ((mu : ℝ) : ℂ)) (hmu3 : r3 = 1 - mu * r2) (F : Fl) (cc : Int) {κ : ℚ} (hκ : (κ : ℝ) ≤ 1) (hc : ((cc : Int) : ℝ) / ((SC : Int) : ℝ) * (1 - (κ : ℝ)) ≤ (κ : ℝ))
    (ok : sizD B i v1 F cc = true) : SizeOKb (κ : ℝ) b := by
  intro hR hIm hr5
  obtain ⟨hM, e1, e3⟩ := masses_of_chart H hR
  have hr3 : ((r3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H.h3.ne'
  have hρ : b.rho2 ≠ 0 := by rw [H.rho]; exact one_div_ne_zero H.h2.ne'
  have hE3 : E ^ 3 - 1 ≠ 0 := by
    intro h0
    have h1 : b.k3 = 0 := by
      unfold RG.BK.k3
      have h2 : E ^ 3 = 1 := by linear_combination h0
      rw [H.d25, div_pow, h2]
      simp
    have h2 : b.bm3 = 0 := by unfold RG.BK.bm3; rw [h1, mul_zero]
    rw [e3] at h2
    exact mul_ne_zero hr3 hM h2
  obtain ⟨μ, hμ, hMq, hH, hK⟩ := dev_of_chart H hR hIm hr5 hE3
  have hRr := RCLOC.rel_relabel12 b hρ hR
  have I := hI hRr
  obtain ⟨p, hp, hpY⟩ : ∃ p : RG.GPt, p.1 = RCLOC.relabel12 b ∧ p.2.1 = p.1.Y1 :=
    ⟨(RCLOC.relabel12 b, (RCLOC.relabel12 b).Y1, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0), rfl, rfl⟩
  have hi := I.inp p hp
  have hE0 := H.hE
  have f2 : (RCLOC.relabel12 b).rho2 = r2 := by show 1 / b.rho2 = r2; rw [H.rho, one_div_one_div]
  have f25 : (RCLOC.relabel12 b).d25 = E := by show 1 / b.d25 = E; rw [H.d25, one_div_one_div]
  have f12 : (RCLOC.relabel12 b).d12 = d1 := by show b.d12 / b.d25 = d1; rw [H.d12, H.d25]; field_simp
  have f13 : (RCLOC.relabel12 b).d13 = d2 := by show b.d23 / b.d25 = d2; rw [H.d23, H.d25]; field_simp
  have f23 : (RCLOC.relabel12 b).d23 = d3 := by show b.d13 / b.d25 = d3; rw [H.d13, H.d25]; field_simp
  have hb5 : (RCLOC.relabel12 b).bm5 ≠ 0 := by
    have h5 := RCLOC.relabel12_r5 b hρ hR
    intro h0
    have h6 : (RCLOC.relabel12 b).r5 = 0 := by unfold RG.BK.r5; rw [h0, zero_div]; rfl
    rw [h6] at h5
    have h7 : 0 < b.r5 / b.rho2 := div_pos hr5 (by rw [H.rho]; exact one_div_pos.mpr H.h2)
    linarith
  have hOk : (bvOf p ((r3 : ℝ) : ℂ)).Ok := by
    have k := blkH_of_rel hRr (((RCLOC.relabel12 b).rho2 : ℝ) : ℂ) ((r3 : ℝ) : ℂ) I.h2 I.h3 hb5 I.rho I.r30
    show BlkH ((p.1.rho2 : ℝ) : ℂ) ((r3 : ℝ) : ℂ) p.1.x2 p.1.x3 p.1.y2 p.1.y3 p.1.d25 p.1.d35 p.1.d12 p.1.d13 p.1.d23 p.1.bm1 p.1.bm5 p.2.1
    rw [hpY, hp]
    exact k
  have g2 : (bvOf p ((r3 : ℝ) : ℂ)).x2 * A ^ 2 = 1 := by show p.1.x2 * A ^ 2 = 1; rw [hp]; exact I.g2
  have g3 : (bvOf p ((r3 : ℝ) : ℂ)).x3 * a3 ^ 2 = 1 := by show p.1.x3 * a3 ^ 2 = 1; rw [hp]; exact I.g3
  have HO := opsR Q
  have hEd := edges_rel HO hi F
  rw [edges_val hOk g2 g3 F] at hEd
  have hMs := masses_rel HO hEd F
  obtain ⟨ok1, ok23⟩ := andB_spec (show andB (okM (masses (opsW B) (edges (opsW B) i F) F).iD.a) (andB (rpB B.w (szK (opsW B) i (reW (masses (opsW B) (edges (opsW B) i F) F).mu) cc))
    (rpB B.w (szD (opsW B) cjW reW i v1 (reW ((opsW B).mul (masses (opsW B) (edges (opsW B) i F) F).mu i.ir2))))) = true from ok)
  obtain ⟨ok2, ok3⟩ := andB_spec ok23
  have hden : denMu (bvOf p ((r3 : ℝ) : ℂ)) F.mu ≠ 0 := by
    have h1 := masses_iD_inv HO (Q := fun v => okM v.a = true) (T := fun z => z ≠ 0) (fun hxx hok => inv_ne_zero (wh_ne Q hxx hok)) hEd F ok1
    rw [masses_iD] at h1
    exact fun h0 => h1 (by rw [h0, inv_zero])
  rw [masses_val hOk g2 g3 F hden] at hMs
  -- the mass of body 5
  have hmu : (msC (bvOf p ((r3 : ℝ) : ℂ)) (denMu (bvOf p ((r3 : ℝ) : ℂ)) F.mu)).mu = ((μ : ℝ) : ℂ) := by
    have U := unit_of hOk
    have u1 : (p.1.bm1)⁻¹ = ((p.1.rho2 : ℝ) : ℂ) * p.1.d12 ^ 3 * (1 - p.1.x2) + ((r3 : ℝ) : ℂ) * p.1.d13 ^ 3 * (1 - p.1.x3) + p.1.bm5 / p.1.bm1 := U.u1
    have u2 : (p.1.bm1)⁻¹ * p.1.x2 = -(p.1.d12 ^ 3 * (1 - p.1.x2)) + ((r3 : ℝ) : ℂ) * p.1.d23 ^ 3 * (p.1.x2 - p.1.x3) + p.1.bm5 / p.1.bm1 * p.1.d25 ^ 3 * p.1.x2 := U.u2
    have u3 : 1 + ((p.1.rho2 : ℝ) : ℂ) * p.1.x2 + ((r3 : ℝ) : ℂ) * p.1.x3 = 0 := U.com
    have g2' : p.1.x2 * A ^ 2 = 1 := g2
    show p.1.bm5 / p.1.bm1 = ((μ : ℝ) : ℂ)
    rw [hp, f2, f12, f13] at u1
    rw [hp, f12, f23, f25] at u2
    rw [hp, f2] at u3
    rw [hp] at g2' ⊢
    rw [hMq]
    obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (RCLOC.relabel12 b).x2 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℂ, y = (RCLOC.relabel12 b).x3 := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℂ, m = (RCLOC.relabel12 b).bm5 / (RCLOC.relabel12 b).bm1 := ⟨_, rfl⟩
    obtain ⟨la, hla⟩ : ∃ la : ℂ, la = ((RCLOC.relabel12 b).bm1)⁻¹ := ⟨_, rfl⟩
    rw [← ha, ← hy, ← hm, ← hla] at u1 u2
    rw [← ha, ← hy] at u3
    rw [← ha] at g2'
    rw [← hm]
    have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 H.hA
    have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at g2'; exact zero_ne_one g2'
    have h1A : 1 / A ^ 2 = a := by rw [eq_comm, eq_div_iff hA2]; exact g2'
    obtain ⟨N1, hN1⟩ : ∃ N1 : ℂ, N1 = (1 + (r3 : ℂ)) * d2 ^ 3 + (A ^ 2 - 1) * d1 ^ 3 - (A ^ 2 + (r2 : ℂ) + (r3 : ℂ)) * d3 ^ 3 := ⟨_, rfl⟩
    obtain ⟨N2, hN2⟩ : ∃ N2 : ℂ, N2 = d2 ^ 3 + (A ^ 2 - 1) * d1 ^ 3 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : ℂ, D = E ^ 3 - 1 := ⟨_, rfl⟩
    have e4 : Mq r2 r3 A E d1 d2 d3 = N1 / D + (r2 : ℂ) * (a * (N2 / D)) := by unfold Mq; rw [h1A, ← hN1, ← hN2, ← hD]
    rw [← hD] at hE3
    have q1 : N1 / D * D = N1 := div_mul_cancel₀ _ hE3
    have q2 : N2 / D * D = N2 := div_mul_cancel₀ _ hE3
    apply mul_right_cancel₀ (mul_ne_zero hE3 ha0)
    rw [e4]
    have e5 : (N1 / D + (r2 : ℂ) * (a * (N2 / D))) * (D * a) = a * N1 + (r2 : ℂ) * a * a * N2 := by linear_combination a * q1 + (r2 : ℂ) * a * a * q2
    rw [e5, hN1, hN2, hD]
    linear_combination a * u1 - u2 + (d3 ^ 3 - a * d2 ^ 3) * u3 - (d1 ^ 3 - d3 ^ 3 + (r2 : ℂ) * a * d1 ^ 3) * g2'
  have hn0 := HO.mul hMs.mu hi.ir2
  have ii : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).ir2 = ((r2 : ℝ) : ℂ)⁻¹ := by show (((p.1.rho2 : ℝ) : ℂ))⁻¹ = _; rw [hp, f2]
  rw [hmu, ii] at hn0
  have hn1 := wh_re hn0
  have hrn : reC (opsC.mul ((μ : ℝ) : ℂ) ((r2 : ℝ) : ℂ)⁻¹) = ((μ / r2 : ℝ) : ℂ) := by
    show ((((μ : ℝ) : ℂ) * ((r2 : ℝ) : ℂ)⁻¹).re : ℂ) = _
    rw [show ((μ : ℝ) : ℂ) * ((r2 : ℝ) : ℂ)⁻¹ = ((μ / r2 : ℝ) : ℂ) by push_cast; rw [div_eq_mul_inv], Complex.ofReal_re]
  rw [hrn] at hn1
  have hm := wh_re hMs.mu
  have hrm : reC ((μ : ℝ) : ℂ) = ((μ : ℝ) : ℂ) := by unfold reC; rw [Complex.ofReal_re]
  rw [hmu, hrm] at hm
  have i1 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).r2 = ((r2 : ℝ) : ℂ) := by show ((p.1.rho2 : ℝ) : ℂ) = _; rw [hp, f2]
  have i4 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).ie = E⁻¹ := by show (p.1.d25)⁻¹ = _; rw [hp, f25]
  have i5 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).d12 = d1 := by show p.1.d12 = _; rw [hp, f12]
  have i6 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).d13 = d2 := by show p.1.d13 = _; rw [hp, f13]
  have k1 := rp_ok Q.fr Q.hσ Q.hr (szK_rel HO hi hm cc) ok2
  have k2 := rp_ok Q.fr Q.hσ Q.hr (szD_rel HO (cj' := fun z => conj z) (re' := reC) (fun hx => wh_cj Q hx) (fun hx => wh_re hx) hi hv1 hn1) ok3
  rw [szK_val i1 rfl cc, Complex.ofReal_re] at k1
  have i2 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).r3 = ((1 - mu * r2 : ℝ) : ℂ) := by rw [← hmu3]; rfl
  have k2 := szD_pos i1 i2 rfl i4 i5 i6 H.h2 (nu := μ / r2) k2
  rw [← hmu3, mul_div_cancel₀ _ H.h2.ne', Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at k2
  have p2 := H.h2
  have p3 := H.h3
  have hU : 0 < 1 + (r2 + r3) + μ := by positivity
  have hT : 0 < r2 + r3 + r2 * r3 + (1 + (r2 + r3)) * μ := by positivity
  obtain ⟨l0, key⟩ := size_alg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hT hU k2
  refine ⟨hH _ l0 le_rfl ?_, hK _ ?_⟩
  · have a1 : 1 + r2 + r3 + μ = 1 + (r2 + r3) + μ := by ring
    have a2 : r2 + r3 + r2 * r3 + (1 + r2 + r3) * μ = r2 + r3 + r2 * r3 + (1 + (r2 + r3)) * μ := by ring
    rw [a1, a2]
    exact key
  · have hs : 0 < 1 + (r2 + r3) := by positivity
    have c1 : (1 - (κ : ℝ)) * μ ≤ (1 - (κ : ℝ)) * (((cc : Int) : ℝ) / ((SC : Int) : ℝ) * (1 + (r2 + r3))) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have c2 := mul_le_mul_of_nonneg_right hc hs.le
    nlinarith

end

end Q2SM

#print axioms Q2SM.szD_pos
#print axioms Q2SM.size_blkD

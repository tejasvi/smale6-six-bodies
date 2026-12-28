import K40W.RelV1

set_option autoImplicit false

/-!
# `K40W.ChartAlgV1` (k40Leaf1, 2026-12-23): the shape chart, algebra

Step 3 of the Lean side of a leaf (cell 40), the part that holds over every commutative ring. The bodies are named `j, p, q` (a cyclic shift of `1, 2, 3`), the shape is
`e_j = k ^ 2`, `e_p = 1`, `e_q = -(1 + k ^ 2)`. Root letters: `αi ^ 2 ai ^ 3 = 1`, `W ^ 2 (1 + k ^ 2) = 1`, `ρi ^ 2 Xi ^ 3 = 1`; `σ ^ 2 = -1` holds the sign of the chart.
Conventions of the count programs kd8 / kc1:
* `sG = G_q = α_q σ W ^ 3`, `G_p = α_p`, `G_j k ^ 3 = α_j`; `sL = k L`, `sl = l`;
* `Xp = k H_p`, `Xq = k H_q`, `Xj = k ^ 3 H_j`; `sN = k ^ 3 N`: polynomials in the letters, also at `k = 0`;
* `Shape`: relations of a leaf at the shape `k`; `Shape.N`, `Shape.cp`, `Shape.cq`, `Shape.cj`: the heights in terms of the `X`;
* `Shape.tp2`, `Shape.tq2`, `Shape.tj2`: the squares of the `t` with one common factor `(k N) ^ 3`;
* `sQ`: the sum in the energy, `n_p k ^ 2 - n_j`.
-/

namespace K40W

section Ring

variable {R : Type} [CommRing R]

/-! ## 1. the expressions of the chart -/

/-- `G_q` -/
def sG (αq σ W : R) : R := αq * σ * W ^ 3

/-- `k L` -/
def sL (Aj Ap Aq αj αp αq k σ W : R) : R := Aj * αj + k * (Ap * αp - Aq * αq * σ * W)

/-- `l` -/
def sl (Aj Ap Aq k : R) : R := (Ap - Aq) - (Aq - Aj) * k ^ 2

/-- `k H_p` -/
def Xp (Aj Ap Aq αj αp αq k σ W : R) : R := sL Aj Ap Aq αj αp αq k σ W - k * sl Aj Ap Aq k * αp

/-- `k H_q` -/
def Xq (Aj Ap Aq αj αp αq k σ W : R) : R := sL Aj Ap Aq αj αp αq k σ W - k * sl Aj Ap Aq k * sG αq σ W

/-- `k ^ 3 H_j` -/
def Xj (Aj Ap Aq αj αp αq k σ W : R) : R := k ^ 2 * sL Aj Ap Aq αj αp αq k σ W - sl Aj Ap Aq k * αj

/-- `k ^ 3 N` -/
def sN (Aj Ap Aq αj αp αq k σ W : R) : R := Aj * (Ap - Aq) * αj + k ^ 3 * (Ap * (Aq - Aj) * αp + Aq * (Aj - Ap) * sG αq σ W)

/-- the sum in the energy: `n_p k ^ 2 - n_j` -/
def sQ (mj mp Aj Ap k : R) : R := mp * Ap * k ^ 2 - mj * Aj

/-! ## 2. the relations at a shape -/

/-- **the relations of a leaf in the shape chart** with the smallest edge at `j` -/
structure Shape (mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W : R) : Prop where
  rel : Rel mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V
  ej : cp - cq = k ^ 2
  ep : cq - cj = 1
  gj : Gj * k ^ 3 = αj
  gp : Gp = αp
  gq : Gq = sG αq σ W
  hW : W ^ 2 * (1 + k ^ 2) = 1

variable {mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W : R}

theorem Shape.eq (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) : cj - cp = -(1 + k ^ 2) := by
  linear_combination -h.ej - h.ep

/-- `k ^ 3 N` -/
theorem Shape.N (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) :
    k ^ 3 * NN Aj Ap Aq Gj Gp Gq = sN Aj Ap Aq αj αp αq k σ W := by
  unfold NN sN
  rw [h.gp, h.gq]
  linear_combination Aj * (Ap - Aq) * h.gj

/-- `k L` -/
theorem Shape.L (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) :
    k * LL Aj Ap Aq (cp - cq) (cq - cj) (cj - cp) Gj Gp Gq = sL Aj Ap Aq αj αp αq k σ W := by
  unfold LL sL
  rw [h.ej, h.ep, h.eq, h.gp, h.gq, sG]
  linear_combination Aj * h.gj - k * Aq * αq * σ * W * h.hW

/-- `l` -/
theorem Shape.l (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) :
    ll Aj Ap Aq (cp - cq) (cq - cj) (cj - cp) = sl Aj Ap Aq k := by
  unfold ll sl
  rw [h.ej, h.ep, h.eq]; ring

/-- **the height of body `p`** -/
theorem Shape.cp' (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) :
    cp * (k * NN Aj Ap Aq Gj Gp Gq) = Ap * Xp Aj Ap Aq αj αp αq k σ W := by
  unfold Xp
  rw [← h.L, ← h.l]
  linear_combination k * h.rel.h2 - k * Ap * ll Aj Ap Aq (cp - cq) (cq - cj) (cj - cp) * h.gp

/-- **the height of body `q`** -/
theorem Shape.cq' (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) :
    cq * (k * NN Aj Ap Aq Gj Gp Gq) = Aq * Xq Aj Ap Aq αj αp αq k σ W := by
  unfold Xq
  rw [← h.L, ← h.l]
  linear_combination k * h.rel.h3 - k * Aq * ll Aj Ap Aq (cp - cq) (cq - cj) (cj - cp) * h.gq

/-- **the height of body `j`** -/
theorem Shape.cj' (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) :
    cj * (k ^ 3 * NN Aj Ap Aq Gj Gp Gq) = Aj * Xj Aj Ap Aq αj αp αq k σ W := by
  unfold Xj
  rw [← h.L, ← h.l]
  linear_combination k ^ 3 * h.rel.h1 - Aj * ll Aj Ap Aq (cp - cq) (cq - cj) (cj - cp) * h.gj

/-- **the sum in the energy** -/
theorem Shape.Q (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) :
    mj * Aj * cj + mp * Ap * cp + mq * Aq * cq = sQ mj mp Aj Ap k := by
  rw [h.rel.Q3, h.ej, h.ep, sQ]; ring

/-! ## 3. the squares of the `t` -/

/-- one light edge: from `t ^ 2 A c ^ 3 = m ^ 2`, `c z = A X`, `ρ ^ 2 X ^ 3 = 1` -/
theorem t_sq {t A c m z X ρ i : R} (h : t ^ 2 * (A * c ^ 3) = m ^ 2) (hc : c * z = A * X) (hρ : ρ ^ 2 * X ^ 3 = 1) (hi : A * i = 1) : t ^ 2 = (m * i ^ 2 * ρ) ^ 2 * z ^ 3 := by
  have a : t ^ 2 * A ^ 4 * X ^ 3 = m ^ 2 * z ^ 3 := by
    calc t ^ 2 * A ^ 4 * X ^ 3 = t ^ 2 * A * (A * X) ^ 3 := by ring
      _ = t ^ 2 * A * (c * z) ^ 3 := by rw [hc]
      _ = t ^ 2 * (A * c ^ 3) * z ^ 3 := by ring
      _ = m ^ 2 * z ^ 3 := by rw [h]
  calc t ^ 2 = t ^ 2 * (A * i) ^ 4 * (ρ ^ 2 * X ^ 3) := by rw [hi, hρ]; ring
    _ = (t ^ 2 * A ^ 4 * X ^ 3) * (i ^ 4 * ρ ^ 2) := by ring
    _ = (m * i ^ 2 * ρ) ^ 2 * z ^ 3 := by rw [a]; ring

theorem Shape.tp2 (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) {ρ i : R} (hρ : ρ ^ 2 * Xp Aj Ap Aq αj αp αq k σ W ^ 3 = 1)
    (hi : Ap * i = 1) : tp ^ 2 = (mp * i ^ 2 * ρ) ^ 2 * (k * NN Aj Ap Aq Gj Gp Gq) ^ 3 := t_sq h.rel.s2 h.cp' hρ hi

theorem Shape.tq2 (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) {ρ i : R} (hρ : ρ ^ 2 * Xq Aj Ap Aq αj αp αq k σ W ^ 3 = 1)
    (hi : Aq * i = 1) : tq ^ 2 = (mq * i ^ 2 * ρ) ^ 2 * (k * NN Aj Ap Aq Gj Gp Gq) ^ 3 := t_sq h.rel.s3 h.cq' hρ hi

theorem Shape.tj2 (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) {ρ i : R} (hρ : ρ ^ 2 * Xj Aj Ap Aq αj αp αq k σ W ^ 3 = 1)
    (hi : Aj * i = 1) : tj ^ 2 = (mj * i ^ 2 * k ^ 3 * ρ) ^ 2 * (k * NN Aj Ap Aq Gj Gp Gq) ^ 3 := by
  rw [t_sq h.rel.s1 h.cj' hρ hi]; ring

/-! ## 4. the tests -/

/-- `h1 = (m_p G_q a_q - m_q G_p a_p) / A_j`, the part of the multiplier without `m5` -/
def sh (mp mq Aj Ap Aq αp αq σ W i : R) : R := (mp * sG αq σ W * (Aj - Ap) - mq * αp * (Aq - Aj)) * i

/-- the determinants `n_q t_p - n_p t_q`, `n_j t_q - n_q t_j`, `n_p t_j - n_j t_p`: equal when `t_j + t_p + t_q = 0` and `n_j + n_p + n_q = 0` -/
def D1 (mp mq Ap Aq tp tq : R) : R := mq * Aq * tp - mp * Ap * tq

theorem D1_shift {mj mp mq Aj Ap Aq tj tp tq : R} (hc : mj * Aj + mp * Ap + mq * Aq = 0) (hS : tj + tp + tq = 0) : D1 mp mq Ap Aq tp tq = D1 mq mj Aq Aj tq tj := by
  unfold D1
  linear_combination mq * Aq * hS - tq * hc

/-- **`m5` from the determinant**: with the common factor `ζ`, `ζ ^ 2 = (k N) ^ 3`, taken out of the `t`: `f ^ 2 (k ^ 3 N) D ^ 2 = (m_j m_p m_q) ^ 2` up to the factor `N ^ 2` -/
theorem Shape.F_sq (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) {ζ up uq : R} (hζ : ζ ^ 2 = (k * NN Aj Ap Aq Gj Gp Gq) ^ 3)
    (ep : tp = up * ζ) (eq : tq = uq * ζ) :
    NN Aj Ap Aq Gj Gp Gq ^ 2 * (f ^ 2 * (sN Aj Ap Aq αj αp αq k σ W * D1 mp mq Ap Aq up uq ^ 2)) = NN Aj Ap Aq Gj Gp Gq ^ 2 * (mj * mp * mq) ^ 2 := by
  have e : f * (D1 mp mq Ap Aq up uq * ζ) = mj * mp * mq * NN Aj Ap Aq Gj Gp Gq := by
    rw [← h.rel.F1, ep, eq, D1]; ring
  rw [← h.N]
  calc NN Aj Ap Aq Gj Gp Gq ^ 2 * (f ^ 2 * (k ^ 3 * NN Aj Ap Aq Gj Gp Gq * D1 mp mq Ap Aq up uq ^ 2))
      = f ^ 2 * D1 mp mq Ap Aq up uq ^ 2 * (k * NN Aj Ap Aq Gj Gp Gq) ^ 3 := by ring
    _ = (f * (D1 mp mq Ap Aq up uq * ζ)) ^ 2 := by rw [← hζ]; ring
    _ = NN Aj Ap Aq Gj Gp Gq ^ 2 * (mj * mp * mq) ^ 2 := by rw [e]; ring

/-- **the multiplier over `m5`** with the common factor taken out: `th N = f ζ b`, `b = h1 D / (m_j m_p m_q) + k ^ 3 N g`, where `t_j = m_j A_j k ^ 3 g ζ` -/
theorem Shape.th_b (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq f th V αj αp αq k σ W) {ζ up uq g i iM im : R}
    (ep : tp = up * ζ) (eq : tq = uq * ζ) (ej : tj = mj * Aj * (k ^ 3 * g) * ζ) (hi : Aj * i = 1) (hM : mj * mp * mq * iM = 1) (hm : mj * im = 1) :
    f * ζ * (sh mp mq Aj Ap Aq αp αq σ W i * (D1 mp mq Ap Aq up uq * iM) + sN Aj Ap Aq αj αp αq k σ W * g) = NN Aj Ap Aq Gj Gp Gq * th := by
  have e : f * (D1 mp mq Ap Aq up uq * ζ) = mj * mp * mq * NN Aj Ap Aq Gj Gp Gq := by
    rw [← h.rel.F1, ep, eq, D1]; ring
  have t := h.rel.th1
  rw [h.gp, h.gq, ej] at t
  have t' : th = sh mp mq Aj Ap Aq αp αq σ W i + f * (k ^ 3 * g) * ζ := by
    unfold sh
    linear_combination (im * i) * t - (Aj * i) * (th - f * (k ^ 3 * g) * ζ) * hm - (th - f * (k ^ 3 * g) * ζ) * hi +
      (i * (mp * sG αq σ W * (Aj - Ap) - mq * αp * (Aq - Aj))) * hm
  rw [t', ← h.N]
  linear_combination (sh mp mq Aj Ap Aq αp αq σ W i * iM) * e + sh mp mq Aj Ap Aq αp αq σ W i * NN Aj Ap Aq Gj Gp Gq * hM

end Ring

end K40W

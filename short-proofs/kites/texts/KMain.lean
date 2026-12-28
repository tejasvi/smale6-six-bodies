import KES5
import L1

set_option autoImplicit false

/-!
# KMain.lean: from the covers and the links to every kite with a T1 relation

`CovR rel`: the five trees of boxes of one relation, `Covers`: all 40. `all_ends : AllEnds` (KEnd.lean) puts the root boxes (`ChartDom`), the links of the charts and the link after the charts together.
-/

namespace KS

/-- the root boxes of the charts, units `2^-40` -/
def R1 : Bx := ⟨0, -3298534883328, 171798691840, 1924145348608, 3298534883328, 171798691840⟩
def R3 : Bx := ⟨412316860416, 1649267441664, 171798691840, 412316860416, 1924145348608, 171798691840⟩
def R4 : Bx := ⟨824633720832, 171798691840, 171798691840, 824633720832, 171798691840, 171798691840⟩

/-- the covers of the trees of one relation: chart 1, and the charts 3 and 4 for both signs of `T` -/
structure CovR (rel : ℕ) : Prop where
  s : (rel ∈ ({1, 2, 7, 8} : Set ℕ) ∧ Cov (AtS rel) R1) ∨ Cov (At1 rel) R1
  c3 : ∀ ep : Bool, Cov (AtC false ep rel) R3
  c4 : ∀ ep : Bool, Cov (AtC true ep rel) R4

/-- the covers of the 40 trees -/
structure Covers : Prop where
  h1 : CovR 1
  h2 : CovR 2
  h3 : CovR 3
  h4 : CovR 4
  h5 : CovR 5
  h7 : CovR 7
  h8 : CovR 8
  h9 : CovR 9

theorem S22_pos (k : KD) : 0 < k.S22 := by
  have h1 := k.xw_neg
  have h2 : (k.n * k.t3) ^ 2 * ((k.x2 - k.x3) * (k.W2 - k.W3)) = 4 * k.u ^ 2 * (k.X2 * k.Y2) := by
    linear_combination (k.n * k.t3 * (k.W2 - k.W3)) * k.r2z - (2 * k.u * k.X2) * k.r2w
  have h3 : 0 < (k.n * k.t3) ^ 2 := by have := mul_ne_zero k.hn.ne' k.t3_ne; positivity
  have h4 : 0 < 4 * k.u ^ 2 := by have := k.hu; positivity
  have h5 : k.X2 * k.Y2 < 0 := by
    have h6 : 4 * k.u ^ 2 * (k.X2 * k.Y2) < 0 := by rw [← h2]; exact mul_neg_of_pos_of_neg h3 h1
    by_contra h7
    have := mul_nonneg h4.le (not_lt.mp h7)
    linarith
  unfold KD.S22
  exact div_pos (by linarith) k.K_pos

/-- points of the root boxes -/
theorem inR1 {T a b : ℝ} (hT : T ^ 2 < 3) (h1 : -6 < a) (h2 : a < 0) (h3 : 0 < b) (h4 : b < 5 / 16) : InB R1 T a b := by
  have hT' : |T| ≤ 7 / 4 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith
  obtain ⟨h5, h6⟩ := abs_le.mp hT'
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num [R1] <;> linarith
theorem inR3 {x y b : ℝ} (h1 : 0 < x) (h2 : x < 3 / 4) (h3 : -(1 / 4) ≤ y) (h4 : y ≤ 13 / 4) (h5 : 0 < b) (h6 : b < 5 / 16) : InB R3 x y b := by
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num [R3] <;> linarith
theorem inR4 {x y b : ℝ} (h1 : 0 < x) (h2 : x ≤ 3 / 2) (h3 : 0 < y) (h4 : y < 5 / 16) (h5 : 0 < b) (h6 : b < 5 / 16) : InB R4 x y b := by
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num [R4] <;> linarith

/-- the statement of a leaf at a kite in the numbers of the program -/
def Prg (rel : ℕ) (k : KD) : Prop := ∃ (md : ℕ) (ng : Bool) (q : SKit ℝ) (l : SKitE ℝ), 1 ≤ md ∧ md ≤ 5 ∧ IsKit k q ∧ IsKitE k l ∧ rest numR rel md ng q l

/-- `RestLink` with the information that only mode 5 is possible (proved as `rest_link5` in RF.lean) -/
def RestLink5 : Prop :=
  ∀ (k : KT) (rel md : ℕ) (ng : Bool) (q : SKit ℝ) (l : SKitE ℝ), Tyr k.toKD → 0 < k.pi → IsKit k.toKD q → IsKitE k.toKD l →
    rel ∈ ({1, 2, 3, 4, 5, 7, 8} : Set ℕ) → RelP rel k → 1 ≤ md → md ≤ 5 → rest numR rel md ng q l → md = 5 ∧ EndR rel k

theorem prg1 (h1L : Chart1Link) {k : KD} (hT : Tyr k) (hp : 9 / 16 ≤ k.pp) {rel : ℕ} (h : At1 rel k.T k.ta k.tb) : Prg rel k := by
  obtain ⟨md, hmd, h1, h2⟩ := h
  obtain ⟨l1, l2⟩ := h1L k hT hp
  by_cases h0 : md = 0
  · exact absurd (h1 h0) l1
  · obtain ⟨hc, h3⟩ := h2 h0 _ _ _ rfl rfl rfl
    obtain ⟨h4, h5⟩ := l2 _ _ _ rfl rfl rfl hc
    have h6 : 0 < (chA numR (k.T * k.T) k.ta k.tb (body numR (k.T * k.T) k.ta) (body numR (k.T * k.T) k.tb)).S22 := by
      have h7 : (chA numR (k.T * k.T) k.ta k.tb (body numR (k.T * k.T) k.ta) (body numR (k.T * k.T) k.tb)).S22 = k.S22 := h4.S22
      rw [h7]; exact S22_pos k
    exact ⟨md, false, _, _, Nat.one_le_iff_ne_zero.mpr h0, hmd, h4, h5, h3 h6⟩

theorem prgC (hCL : ChartCLink) {k : KD} (hT : Tyr k) (hp : k.pp < 9 / 16) {rel : ℕ} {ch : Bool} {x y : ℝ} (hx : 0 < x) (hy : ch = true → 0 < y)
    (e1 : pC ch x y = k.pp) (e2 : dC ch x y = k.dk) (h : AtC ch (decide (k.T < 0)) rel x y k.tb) : Prg rel k := by
  obtain ⟨md, hmd, h1⟩ := h hx hy
  obtain ⟨h2, h3⟩ := h1 _ rfl
  rw [e1, e2] at h2 h3
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = chZ numR k.pp k.dk k.tb := ⟨_, rfl⟩
  rw [← eZ] at h2 h3
  obtain ⟨s2, es2⟩ : ∃ s2 : ℝ, s2 = (if k.T < 0 then Real.sqrt Z.d2 else -Real.sqrt Z.d2) := ⟨_, rfl⟩
  have hs2 : s2 = cond (decide (k.T < 0)) (Real.sqrt Z.d2) (-Real.sqrt Z.d2) := by
    rw [es2]; by_cases h5 : k.T < 0 <;> simp [h5]
  obtain ⟨c, ec⟩ : ∃ c, c = chC numR Z k.pp s2 := ⟨_, rfl⟩
  obtain ⟨u, eu⟩ : ∃ u, u = body numR c.s k.tb := ⟨_, rfl⟩
  obtain ⟨d, ed⟩ : ∃ d, d = chD numR Z c k.dk k.tb u := ⟨_, rfl⟩
  obtain ⟨l1, l2, l3⟩ := hCL k hT hp Z s2 c u d eZ es2 ec eu ed
  by_cases h0 : md = 0
  · rcases h2 h0 with ⟨-, h4⟩ | h4
    · exact absurd h4 (not_lt.mpr hp.le)
    · exact absurd h4 (not_lt.mpr l1)
  · have h6 : 0 < d.S22 := by
      have h7 : d.S22 = k.S22 := l2.S22
      rw [h7]; exact S22_pos k
    exact ⟨md, decide (k.T < 0), _, _, Nat.one_le_iff_ne_zero.mpr h0, hmd, l2, l3, h3 h0 s2 c u d hs2 ec eu ed h6⟩

/-- the part of the plane where the charts 3 and 4 are used -/
theorem prg_small (hCL : ChartCLink) {k : KD} (hT : Tyr k) (hp : k.pp < 9 / 16) (hp0 : 0 < k.pp) (hd1 : -(k.pp / 4) ≤ k.dk) (hd2 : k.dk ≤ 9 / 4)
    (hb1 : 0 < k.tb) (hb2 : k.tb < 5 / 16) {rel : ℕ} (hC : CovR rel) : Prg rel k := by
  rcases le_or_gt k.dk (13 / 4 * k.pp) with h | h
  · have hx : 0 < Real.sqrt k.pp := Real.sqrt_pos.mpr hp0
    have hx2 : Real.sqrt k.pp * Real.sqrt k.pp = k.pp := Real.mul_self_sqrt hp0.le
    have hx3 : Real.sqrt k.pp < 3 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hp
    have hy : k.pp * (k.dk / k.pp) = k.dk := mul_div_cancel₀ _ hp0.ne'
    have hy1 : -(1 / 4) ≤ k.dk / k.pp := by rw [le_div_iff₀ hp0]; linarith
    have hy2 : k.dk / k.pp ≤ 13 / 4 := by rw [div_le_iff₀ hp0]; exact h
    have e2 : dC false (Real.sqrt k.pp) (k.dk / k.pp) = k.dk := by
      show Real.sqrt k.pp * Real.sqrt k.pp * (k.dk / k.pp) = k.dk
      rw [hx2]; exact hy
    have e1 : pC false (Real.sqrt k.pp) (k.dk / k.pp) = k.pp := hx2
    exact prgC (ch := false) hCL hT hp hx (fun h => absurd h (by simp)) e1 e2 (hC.c3 _ _ _ _ (inR3 hx hx3 hy1 hy2 hb1 hb2))
  · have hd0 : 0 < k.dk := by nlinarith
    have hx : 0 < Real.sqrt k.dk := Real.sqrt_pos.mpr hd0
    have hx2 : Real.sqrt k.dk * Real.sqrt k.dk = k.dk := Real.mul_self_sqrt hd0.le
    have hx3 : Real.sqrt k.dk ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
    have hy0 : 0 < k.pp / k.dk := div_pos hp0 hd0
    have hy1 : k.pp / k.dk < 5 / 16 := by rw [div_lt_iff₀ hd0]; nlinarith
    have e1 : pC true (Real.sqrt k.dk) (k.pp / k.dk) = k.pp := by
      show Real.sqrt k.dk * Real.sqrt k.dk * (k.pp / k.dk) = k.pp
      rw [hx2]; exact mul_div_cancel₀ _ hd0.ne'
    have e2 : dC true (Real.sqrt k.dk) (k.pp / k.dk) = k.dk := hx2
    exact prgC (ch := true) hCL hT hp hx (fun _ => hy0) e1 e2 (hC.c4 _ _ _ _ (inR4 hx hx3 hy0 hy1 hb1 hb2))

theorem pp_pos {k : KD} (hT : Tyr k) : 0 < k.pp := by
  have := hT.a2
  exact Real.sqrt_pos.mpr (by positivity)

/-- the last test at a kite with `H = 0` contains the tests of mode 6 -/
theorem spot_end (h1L : Chart1Link) (hR : RestLink) (K : KT) (hT : Tyr K.toKD) (hp0 : 9 / 16 ≤ K.toKD.pp) (hp : 0 < K.pi) {rel : ℕ}
    (hrel : rel ∈ ({1, 2, 3, 4, 5, 7, 8} : Set ℕ)) (h : RelP rel K) (hs : Spot rel K.T K.toKD.ta K.toKD.tb) : EndR6 rel K := by
  obtain ⟨h1, -⟩ := hs
  obtain ⟨-, l2⟩ := h1L K.toKD hT hp0
  obtain ⟨hc, h3⟩ := h1.2 (by norm_num) _ _ _ rfl rfl rfl
  obtain ⟨h4, h5⟩ := l2 _ _ _ rfl rfl rfl hc
  have h6 : 0 < (chA numR (K.T * K.T) K.toKD.ta K.toKD.tb (body numR (K.T * K.T) K.toKD.ta) (body numR (K.T * K.T) K.toKD.tb)).S22 := by
    have h7 : (chA numR (K.T * K.T) K.toKD.ta K.toKD.tb (body numR (K.T * K.T) K.toKD.ta) (body numR (K.T * K.T) K.toKD.tb)).S22 = K.toKD.S22 := h4.S22
    rw [h7]; exact S22_pos K.toKD
  exact (hR K rel 6 false _ _ hT hp h4 h5 hrel h (h3 h6)).2 (by norm_num)

/-- **every kite with `x3 < x2`, `pi > 0` and a T1 relation is at the end of its curve** -/
theorem kite_end {rel : ℕ} (hC : CovR rel) (hD : ChartDom) (h1L : Chart1Link) (hCL : ChartCLink) (hR : RestLink) (hR5 : RestLink5) (K : KT) (hx : K.x3 < K.x2)
    (hp : 0 < K.pi) (hrel : rel ∈ ({1, 2, 3, 4, 5, 7, 8} : Set ℕ)) (h : RelP rel K) : End rel K := by
  obtain ⟨hT, hT3, ha, hb1, hb2, hd1, hd2⟩ := hD K.toKD hx
  have fin : Prg rel K.toKD → End rel K := by
    rintro ⟨md, ng, q, l, h1, h2, h3, h4, h5⟩
    exact Or.inl (hR5 K rel md ng q l hT hp h3 h4 hrel h h1 h2 h5).2
  rcases le_or_gt (9 / 16) K.toKD.pp with h0 | h0
  · have hin := inR1 hT3 (hd1 h0) ha hb1 hb2
    rcases hC.s with ⟨h2, h3⟩ | h3
    · rcases h3 _ _ _ hin with h1 | h1
      · exact fin (prg1 h1L hT h0 h1)
      · exact Or.inr ⟨h2, h0, spot_end h1L hR K hT h0 hp hrel h h1, h1.2⟩
    · exact fin (prg1 h1L hT h0 (h3 _ _ _ hin))
  · obtain ⟨h1, h2⟩ := hd2 h0
    exact fin (prg_small hCL hT h0 (pp_pos hT) h1 h2 hb1 hb2 hC)

/-- **`pi < 0`: `n y3` is larger than all the rest, so there is no T1 relation** -/
theorem kite_neg (hC : CovR 9) (hD : ChartDom) (h1L : Chart1Link) (hCL : ChartCLink) (hR9 : RestLink9) (K : KT) (hx : K.x3 < K.x2) (hp : K.pi < 0) :
    K.m * K.y2 + 2 * K.p - 2 * K.q < K.n * K.y3 := by
  obtain ⟨hT, hT3, ha, hb1, hb2, hd1, hd2⟩ := hD K.toKD hx
  have fin : Prg 9 K.toKD → K.m * K.y2 + 2 * K.p - 2 * K.q < K.n * K.y3 := by
    rintro ⟨md, ng, q, l, -, -, h3, h4, h5⟩
    exact hR9 K md ng q l hT hp h3 h5
  rcases le_or_gt (9 / 16) K.toKD.pp with h0 | h0
  · have hin := inR1 hT3 (hd1 h0) ha hb1 hb2
    rcases hC.s with ⟨h2, -⟩ | h3
    · exact absurd h2 (by simp)
    · exact fin (prg1 h1L hT h0 (h3 _ _ _ hin))
  · obtain ⟨h1, h2⟩ := hd2 h0
    exact fin (prg_small hCL hT h0 (pp_pos hT) h1 h2 hb1 hb2 hC)

theorem Covers.of (hC : Covers) {rel : ℕ} (h : rel ∈ ({1, 2, 3, 4, 5, 7, 8} : Set ℕ)) : CovR rel := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hC.h1, hC.h2, hC.h3, hC.h4, hC.h5, hC.h7, hC.h8]

theorem all_ends (hC : Covers) (hD : ChartDom) (h1L : Chart1Link) (hCL : ChartCLink) (hR : RestLink) (hR5 : RestLink5) (hR9 : RestLink9) : AllEnds :=
  fun K hx => ⟨kite_neg hC.h9 hD h1L hCL hR9 K hx, fun hp _ hrel h => ⟨(hD K.toKD hx).1, kite_end (hC.of hrel) hD h1L hCL hR hR5 K hx hp hrel h⟩⟩

end KS

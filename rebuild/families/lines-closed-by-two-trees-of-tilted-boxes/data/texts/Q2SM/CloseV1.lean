import Q2SM.ChartV2
import E1L2KT.CertP

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.CloseV1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **A FINER SET CLOSED BY TWO TREES OF TILTED BOXES**

* `Dof cl L`: the start tube of a line `L` as a record of the tilted trees (`HA1.GK.TM2.KDataT`), `okL L`: its numbers are in range and the three divisors `1 / a2`, `d25`, `d35` do not vanish on the tube;
* `tube_of_near`, `ne_of_tube`;  **`side_G`**: an accepted tree (end tests `Q2AF.raK`: all rules with relation K) holds at every block of `Q2SM.GSet`;
* **`inKW_G`**: both sides give `RTHD1.InKW p (GSet (clsP p) L)`;  `inKW_neg`: the same for the sign partner.
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF

noncomputable section

/-! ## the record of a line -/

def ltr (L : Ln) : ℕ → Lt
  | 0 => L.l0
  | 1 => L.l1
  | 2 => L.l2
  | 3 => L.l3
  | 4 => L.l4
  | _ => L.l5
def ppr (L : Ln) : ℕ → ℤ
  | 0 => L.p0
  | 1 => L.p1
  | _ => L.p2
def hpr (L : Ln) : ℕ → ℤ
  | 0 => L.h0
  | 1 => L.h1
  | _ => L.h2
/-- slope per unit of the parameter, times `2^80` -/
def slp (a h : ℤ) : ℤ := a * 1208925819614629174706176 / h
def cre (l : Lt) : ℕ → ℤ
  | 0 => l.a1
  | 1 => l.a2
  | _ => l.a3
def cim (l : Lt) : ℕ → ℤ
  | 0 => l.b1
  | 1 => l.b2
  | _ => l.b3

def Dof (cl : Bool) (L : Ln) : KDataT where
  k := 3
  n := 6
  F := fF cl
  pc := fun t => ppr L t * 65536
  h := fun t => hpr L t * 65536
  cR := fun j => (ltr L j).a0 * 65536
  cI := fun j => (ltr L j).b0 * 65536
  V := fun j t => if j < 6 then slp (cre (ltr L j) t) (hpr L t) else slp (cim (ltr L (j - 6)) t) (hpr L t)
  rR := fun j => ((ltr L j).rr : ℤ) * 65536 + 8
  rI := fun j => ((ltr L j).ri : ℤ) * 65536 + 8
  Y := fun _ _ => 0
  Y1 := fun _ _ _ => 0

/-- a letter is not zero on its tube -/
def nzB (l : Lt) : Bool := decide (|l.a1| + |l.a2| + |l.a3| + (l.rr : ℤ) + 2 < |l.a0|) || decide (|l.b1| + |l.b2| + |l.b3| + (l.ri : ℤ) + 2 < |l.b0|)
def okL (L : Ln) : Bool := decide (0 < L.h0 ∧ L.h0 ≤ 2 ^ 65 ∧ 0 < L.h1 ∧ L.h1 ≤ 2 ^ 65 ∧ 0 < L.h2 ∧ L.h2 ≤ 2 ^ 65) && (nzB L.l0 && (nzB L.l1 && nzB L.l2))

theorem okL_h {L : Ln} (h : okL L = true) : ∀ t < 3, 0 < hpr L t ∧ hpr L t ≤ 2 ^ 65 := by
  unfold okL at h
  rw [Bool.and_eq_true] at h
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := of_decide_eq_true h.1
  intro t ht
  interval_cases t
  · exact ⟨a0, a1⟩
  · exact ⟨b0, b1⟩
  · exact ⟨c0, c1⟩

/-- the rounded slope times the way in the box -/
theorem slp_err {a h : ℤ} {q : ℝ} (h0 : 0 < h) (h1 : h ≤ 2 ^ 65) (hq : |q| ≤ 1) : |((slp a h : ℤ) : ℝ) / 2 ^ 80 * ((h : ℝ) * q / 2 ^ 64) - (a : ℝ) * q / 2 ^ 64| ≤ 2 / 2 ^ 80 := by
  have hR : (0 : ℝ) < h := by exact_mod_cast h0
  have hR1 : (h : ℝ) ≤ 2 ^ 65 := by exact_mod_cast h1
  have e1 := Int.emod_add_mul_ediv (a * 1208925819614629174706176) h
  have e2 := Int.emod_nonneg (a * 1208925819614629174706176) h0.ne'
  have e3 := Int.emod_lt_of_pos (a * 1208925819614629174706176) h0
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = a * 1208925819614629174706176 % h := ⟨_, rfl⟩
  rw [← hr] at e1 e2 e3
  have e4 : (r : ℝ) + (h : ℝ) * ((slp a h : ℤ) : ℝ) = (a : ℝ) * 1208925819614629174706176 := by unfold slp; exact_mod_cast e1
  have r0 : (0 : ℝ) ≤ r := by exact_mod_cast e2
  have r1 : (r : ℝ) ≤ h := by exact_mod_cast e3.le
  have k : ((slp a h : ℤ) : ℝ) / 2 ^ 80 * ((h : ℝ) * q / 2 ^ 64) - (a : ℝ) * q / 2 ^ 64 = -((r : ℝ) * q) / 2 ^ 144 := by
    have : (h : ℝ) * ((slp a h : ℤ) : ℝ) = (a : ℝ) * 1208925819614629174706176 - r := by linarith
    have e : ((slp a h : ℤ) : ℝ) / 2 ^ 80 * ((h : ℝ) * q / 2 ^ 64) = ((h : ℝ) * ((slp a h : ℤ) : ℝ)) * q / 2 ^ 144 := by ring
    rw [e, this]; ring
  rw [k, abs_div, abs_neg, abs_mul, abs_of_nonneg r0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 144)]
  have : (r : ℝ) * |q| ≤ 2 ^ 65 * 1 := mul_le_mul (r1.trans hR1) hq (abs_nonneg _) (by norm_num)
  calc (r : ℝ) * |q| / 2 ^ 144 ≤ 2 ^ 65 * 1 / 2 ^ 144 := div_le_div_of_nonneg_right this (by positivity)
    _ = 2 / 2 ^ 80 := by norm_num

/-- the three slopes together: the tube of the record against the affine function of the line -/
theorem lin_err {a : ℕ → ℤ} {h : ℕ → ℤ} {q : ℕ → ℝ} (h0 : ∀ t < 3, 0 < h t ∧ h t ≤ 2 ^ 65) (hq : ∀ t < 3, |q t| ≤ 1) {d : ℕ → ℝ} (hd : ∀ t < 3, d t = (h t : ℝ) * q t / 2 ^ 64) :
    |lin 3 (fun t => slp (a t) (h t)) d - ((a 0 : ℝ) * q 0 + (a 1 : ℝ) * q 1 + (a 2 : ℝ) * q 2) / 2 ^ 64| ≤ 6 / 2 ^ 80 := by
  have eS : ((SC : Int) : ℝ) = 2 ^ 80 := by norm_num [L8B.F1.Iv.SC]
  have e : lin 3 (fun t => slp (a t) (h t)) d - ((a 0 : ℝ) * q 0 + (a 1 : ℝ) * q 1 + (a 2 : ℝ) * q 2) / 2 ^ 64 =
      (((slp (a 0) (h 0) : ℤ) : ℝ) / 2 ^ 80 * ((h 0 : ℝ) * q 0 / 2 ^ 64) - (a 0 : ℝ) * q 0 / 2 ^ 64) + (((slp (a 1) (h 1) : ℤ) : ℝ) / 2 ^ 80 * ((h 1 : ℝ) * q 1 / 2 ^ 64) - (a 1 : ℝ) * q 1 / 2 ^ 64) +
      (((slp (a 2) (h 2) : ℤ) : ℝ) / 2 ^ 80 * ((h 2 : ℝ) * q 2 / 2 ^ 64) - (a 2 : ℝ) * q 2 / 2 ^ 64) := by
    unfold lin
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [eS, hd 0 (by norm_num), hd 1 (by norm_num), hd 2 (by norm_num)]; ring
  rw [e]
  have x0 := slp_err (a := a 0) (h0 0 (by norm_num)).1 (h0 0 (by norm_num)).2 (hq 0 (by norm_num))
  have x1 := slp_err (a := a 1) (h0 1 (by norm_num)).1 (h0 1 (by norm_num)).2 (hq 1 (by norm_num))
  have x2 := slp_err (a := a 2) (h0 2 (by norm_num)).1 (h0 2 (by norm_num)).2 (hq 2 (by norm_num))
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add x0 x1)) x2).trans ?_)
  norm_num

/-- the way in the box from the normalized parameter -/
theorem dev_of {p h : ℤ} {x q : ℝ} (e : 2 ^ 64 * x = (p : ℝ) + (h : ℝ) * q) : x - ((p * 65536 : ℤ) : ℝ) / ((SC : Int) : ℝ) = (h : ℝ) * q / 2 ^ 64 := by
  have eS : ((SC : Int) : ℝ) = 2 ^ 80 := by norm_num [L8B.F1.Iv.SC]
  rw [eS]; push_cast
  have : x = ((p : ℝ) + (h : ℝ) * q) / 2 ^ 64 := by rw [← e]; field_simp
  rw [this]; field_simp; ring

theorem inX_iff (cl : Bool) (L : Ln) (d : ℕ → ℝ) {j : ℕ} (hj : j < 6) (w : ℂ) : (Dof cl L).toKDataA.inX d j w ↔
    |w.re - (((ltr L j).a0 * 65536 : ℤ) / ((SC : Int) : ℝ) + lin 3 (fun t => slp (cre (ltr L j) t) (hpr L t)) d)| ≤ ((((ltr L j).rr : ℤ) * 65536 + 8 : ℤ) : ℝ) / ((SC : Int) : ℝ) ∧
    |w.im - (((ltr L j).b0 * 65536 : ℤ) / ((SC : Int) : ℝ) + lin 3 (fun t => slp (cim (ltr L j) t) (hpr L t)) d)| ≤ ((((ltr L j).ri : ℤ) * 65536 + 8 : ℤ) : ℝ) / ((SC : Int) : ℝ) := by
  have h1 : (Dof cl L).V j = fun t => slp (cre (ltr L j) t) (hpr L t) := by funext t; show (if j < 6 then _ else _) = _; rw [if_pos hj]
  have h2 : (Dof cl L).V (6 + j) = fun t => slp (cim (ltr L j) t) (hpr L t) := by
    funext t; show (if 6 + j < 6 then _ else _) = _; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  show memA 3 ⟨(ltr L j).a0 * 65536, (Dof cl L).V j, ((ltr L j).rr : ℤ) * 65536 + 8⟩ d w.re ∧ memA 3 ⟨(ltr L j).b0 * 65536, (Dof cl L).V (6 + j), ((ltr L j).ri : ℤ) * 65536 + 8⟩ d w.im ↔ _
  rw [h1, h2]; rfl

/-- **a letter within the radii of the line lies in the tube of the record** -/
theorem tube_of_near (cl : Bool) {L : Ln} (hL : okL L = true) {x q : ℕ → ℝ} (hq : ∀ i, |q i| ≤ 1) (hx : ∀ t < 3, 2 ^ 64 * x t = (ppr L t : ℝ) + (hpr L t : ℝ) * q t) {j : ℕ} (hj : j < 6) {w : ℂ} (h : Near (ltr L j) q w) :
    (Dof cl L).toKDataA.inX (devqK (Dof cl L) x) j w := by
  have eS : ((SC : Int) : ℝ) = 2 ^ 80 := by norm_num [L8B.F1.Iv.SC]
  have hd : ∀ t < 3, devqK (Dof cl L) x t = (hpr L t : ℝ) * q t / 2 ^ 64 := fun t ht => dev_of (hx t ht)
  have H := okL_h hL
  rw [inX_iff cl L _ hj]
  obtain ⟨h1, h2⟩ := h
  constructor
  · have k := lin_err (a := cre (ltr L j)) H (fun t _ => hq t) hd
    have h1' : |2 ^ 64 * w.re - (((ltr L j).a0 : ℝ) + (cre (ltr L j) 0 : ℝ) * q 0 + (cre (ltr L j) 1 : ℝ) * q 1 + (cre (ltr L j) 2 : ℝ) * q 2)| ≤ ((ltr L j).rr : ℝ) := h1
    obtain ⟨u1, u2⟩ := abs_le.mp h1'
    obtain ⟨v1, v2⟩ := abs_le.mp k
    rw [eS, abs_le]; push_cast
    constructor <;> nlinarith
  · have k := lin_err (a := cim (ltr L j)) H (fun t _ => hq t) hd
    have h2' : |2 ^ 64 * w.im - (((ltr L j).b0 : ℝ) + (cim (ltr L j) 0 : ℝ) * q 0 + (cim (ltr L j) 1 : ℝ) * q 1 + (cim (ltr L j) 2 : ℝ) * q 2)| ≤ ((ltr L j).ri : ℝ) := h2
    obtain ⟨u1, u2⟩ := abs_le.mp h2'
    obtain ⟨v1, v2⟩ := abs_le.mp k
    rw [eS, abs_le]; push_cast
    constructor <;> nlinarith

theorem far_zero {a0 a1 a2 a3 r : ℤ} {q0 q1 q2 u : ℝ} (h0 : |q0| ≤ 1) (h1 : |q1| ≤ 1) (h2 : |q2| ≤ 1) (h : |a1| + |a2| + |a3| + r + 2 < |a0|)
    (hu : |2 ^ 64 * u - ((a0 : ℝ) + (a1 : ℝ) * q0 + (a2 : ℝ) * q1 + (a3 : ℝ) * q2)| ≤ (r : ℝ) + 1) : u ≠ 0 := by
  rintro rfl
  have h' : |(a1 : ℝ)| + |(a2 : ℝ)| + |(a3 : ℝ)| + (r : ℝ) + 2 < |(a0 : ℝ)| := by exact_mod_cast h
  have b (a : ℤ) (q : ℝ) (hq : |q| ≤ 1) : |(a : ℝ) * q| ≤ |(a : ℝ)| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hq
  have k1 := b a1 q0 h0; have k2 := b a2 q1 h1; have k3 := b a3 q2 h2
  have e : (a0 : ℝ) = -(2 ^ 64 * 0 - ((a0 : ℝ) + (a1 : ℝ) * q0 + (a2 : ℝ) * q1 + (a3 : ℝ) * q2)) - ((a1 : ℝ) * q0 + (a2 : ℝ) * q1 + (a3 : ℝ) * q2) := by ring
  have : |(a0 : ℝ)| ≤ ((r : ℝ) + 1) + (|(a1 : ℝ)| + |(a2 : ℝ)| + |(a3 : ℝ)|) := by
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg]; exact hu
    · exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k3)
  linarith

/-- the three divisors do not vanish on the tube over the box -/
theorem ne_of_tube (cl : Bool) {L : Ln} (hL : okL L = true) {x : ℕ → ℝ} (hx : ∀ t < 3, |2 ^ 64 * x t - (ppr L t : ℝ)| ≤ (hpr L t : ℝ)) {j : ℕ} (hj : j < 3) {w : ℂ} (h : (Dof cl L).toKDataA.inX (devqK (Dof cl L) x) j w) : w ≠ 0 := by
  have eS : ((SC : Int) : ℝ) = 2 ^ 80 := by norm_num [L8B.F1.Iv.SC]
  have H := okL_h hL
  obtain ⟨q, hqd⟩ : ∃ q : ℕ → ℝ, q = fun t => (2 ^ 64 * x t - (ppr L t : ℝ)) / (hpr L t : ℝ) := ⟨_, rfl⟩
  have hq : ∀ t < 3, |q t| ≤ 1 := by
    intro t ht
    have p : (0 : ℝ) < (hpr L t : ℝ) := by exact_mod_cast (H t ht).1
    rw [hqd]; show |(2 ^ 64 * x t - (ppr L t : ℝ)) / (hpr L t : ℝ)| ≤ 1
    rw [abs_div, abs_of_pos p, div_le_one p]; exact hx t ht
  have hxq : ∀ t < 3, 2 ^ 64 * x t = (ppr L t : ℝ) + (hpr L t : ℝ) * q t := by
    intro t ht
    have p : (hpr L t : ℝ) ≠ 0 := by exact_mod_cast (H t ht).1.ne'
    rw [hqd]; show _ = (ppr L t : ℝ) + (hpr L t : ℝ) * ((2 ^ 64 * x t - (ppr L t : ℝ)) / (hpr L t : ℝ))
    field_simp; ring
  have hd : ∀ t < 3, devqK (Dof cl L) x t = (hpr L t : ℝ) * q t / 2 ^ 64 := fun t ht => dev_of (hxq t ht)
  rw [inX_iff cl L _ (by omega)] at h
  obtain ⟨h1, h2⟩ := h
  have nz : nzB (ltr L j) = true := by
    unfold okL at hL
    simp only [Bool.and_eq_true] at hL
    obtain ⟨-, n0, n1, n2⟩ := hL
    interval_cases j
    · exact n0
    · exact n1
    · exact n2
  unfold nzB at nz
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at nz
  rcases nz with nz | nz
  · have k := lin_err (a := cre (ltr L j)) H hq hd
    have g : |2 ^ 64 * w.re - (((ltr L j).a0 : ℝ) + (cre (ltr L j) 0 : ℝ) * q 0 + (cre (ltr L j) 1 : ℝ) * q 1 + (cre (ltr L j) 2 : ℝ) * q 2)| ≤ (((ltr L j).rr : ℤ) : ℝ) + 1 := by
      rw [eS] at h1; push_cast at h1 ⊢
      obtain ⟨u1, u2⟩ := abs_le.mp h1
      obtain ⟨v1, v2⟩ := abs_le.mp k
      rw [abs_le]; constructor <;> nlinarith
    have := far_zero (hq 0 (by norm_num)) (hq 1 (by norm_num)) (hq 2 (by norm_num)) nz g
    rintro rfl; exact this rfl
  · have k := lin_err (a := cim (ltr L j)) H hq hd
    have g : |2 ^ 64 * w.im - (((ltr L j).b0 : ℝ) + (cim (ltr L j) 0 : ℝ) * q 0 + (cim (ltr L j) 1 : ℝ) * q 1 + (cim (ltr L j) 2 : ℝ) * q 2)| ≤ (((ltr L j).ri : ℤ) : ℝ) + 1 := by
      rw [eS] at h2; push_cast at h2 ⊢
      obtain ⟨u1, u2⟩ := abs_le.mp h2
      obtain ⟨v1, v2⟩ := abs_le.mp k
      rw [abs_le]; constructor <;> nlinarith
    have := far_zero (hq 0 (by norm_num)) (hq 1 (by norm_num)) (hq 2 (by norm_num)) nz g
    rintro rfl; exact this rfl

/-! ## one side -/

/-- the box of the line -/
def LBof (L : Ln) : LBoxK := ⟨fun t => (ppr L t - hpr L t) * 65536, fun t => (ppr L t + hpr L t) * 65536⟩

theorem box_mem {L : Ln} {x : ℕ → ℝ} : (LBof L).mem 3 x ↔ ∀ t < 3, |2 ^ 64 * x t - (ppr L t : ℝ)| ≤ (hpr L t : ℝ) := by
  have eS : ((SC : Int) : ℝ) = 2 ^ 80 := by norm_num [L8B.F1.Iv.SC]
  constructor
  · intro h t ht
    obtain ⟨a, b⟩ := h t ht
    have a' : ((((ppr L t - hpr L t) * 65536 : ℤ)) : ℝ) / ((SC : Int) : ℝ) ≤ x t := a
    have b' : x t ≤ ((((ppr L t + hpr L t) * 65536 : ℤ)) : ℝ) / ((SC : Int) : ℝ) := b
    rw [eS] at a' b'; push_cast at a' b'
    rw [abs_le]; constructor <;> nlinarith
  · intro h t ht
    obtain ⟨a, b⟩ := abs_le.mp (h t ht)
    show ((((ppr L t - hpr L t) * 65536 : ℤ)) : ℝ) / ((SC : Int) : ℝ) ≤ x t ∧ x t ≤ ((((ppr L t + hpr L t) * 65536 : ℤ)) : ℝ) / ((SC : Int) : ℝ)
    rw [eS]; push_cast
    constructor <;> nlinarith

theorem sol_G (cl : Bool) {L : Ln} (hL : okL L = true) (sg : Bool) (Good : RG.BK → Prop) : SolH (smlC cl) (blkGP (smlC cl)) (Dof cl L) (LBof L) sg Good := by
  intro x z hd hm hz h0
  have hb := box_mem.mp hm
  have e0 : ∀ t < 3, (Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z t = (x t : ℂ) := by
    intro t ht
    show (if t < 3 then ((((Dof cl L).pc t : ℤ) : ℝ) / ((SC : Int) : ℝ) + devqK (Dof cl L) x t : ℝ) else _ : ℂ) = _
    rw [if_pos ht]; congr 1; unfold devqK; ring
  have e1 : ∀ j < 6, (Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z (3 + j) = z j := by
    intro j hj
    show (if 3 + j < 3 then _ else if 3 + j < 3 + 6 then z (3 + j - 3) else 0 : ℂ) = _
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have nA := ne_of_tube cl hL hb (j := 0) (by norm_num) (hz 0 (by norm_num))
  have nZ := ne_of_tube cl hL hb (j := 1) (by norm_num) (hz 1 (by norm_num))
  have nf := ne_of_tube cl hL hb (j := 2) (by norm_num) (hz 2 (by norm_num))
  refine Or.inr ⟨⟨hd, e0, h0, ?_, ?_, ?_, ?_⟩, rfl⟩
  · show 0 < (((Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 3 * (Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 4) * (starRingEnd ℂ) ((Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 3 * (Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 4)).re
    rw [e1 0 (by norm_num), e1 1 (by norm_num)]; exact conj_pos (mul_ne_zero nA nZ)
  · show 0 < ((Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 3 * (starRingEnd ℂ) ((Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 3)).re
    rw [e1 0 (by norm_num)]; exact conj_pos nA
  · show 0 < ((Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 4 * (starRingEnd ℂ) ((Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 4)).re
    rw [e1 1 (by norm_num)]; exact conj_pos nZ
  · show 0 < ((Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 5 * (starRingEnd ℂ) ((Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z 5)).re
    rw [e1 2 (by norm_num)]; exact conj_pos nf

/-- one side of a line: the Bool of its tree -/
def naG {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (cl : Bool) (p : MPos) (L : Ln) (sg sw : Bool) (t : AT (RK κ) (Fl × Nat)) : Bool :=
  atB (Dof cl L) 4 (raK ar pt (smlG cl) sg (clsP p)) (zmV (smlG cl) sg) zmK (rLo (Dof cl L)) (rHi (Dof cl L)) t (idA sw) (prL sw (rLo (Dof cl L))) (prL sw (rHi (Dof cl L)))

/-- **an accepted tree holds at every block of the finer set** -/
theorem side_G {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {sg sw : Bool} {t : AT (RK κ) (Fl × Nat)} (h : naG ar pt cl p L sg sw t = true) :
    ∀ b ∈ GSet (clsP p) L, GoodN p (sgB sg b) := by
  rintro b ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, d12, d13, d23, hσ, h2, h3, hq, ⟨p0, p1, p2⟩, hM, hl, ⟨na, ne, ns⟩, ⟨n0, n1, n2, n3, n4, n5⟩, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = zOf σ a2 e s d12 d13 d23 := ⟨_, rfl⟩
  have hxq : ∀ t < 3, 2 ^ 64 * x t = (ppr L t : ℝ) + (hpr L t : ℝ) * q t := by
    intro t ht; rw [hx]; interval_cases t
    · exact p0
    · exact p1
    · exact p2
  have H := okL_h hL
  have hb : (LBof L).mem 3 x := by
    refine box_mem.mpr (fun t ht => ?_)
    have p : (0 : ℝ) < (hpr L t : ℝ) := by exact_mod_cast (H t ht).1
    rw [hxq t ht, add_sub_cancel_left, abs_mul, abs_of_pos p]
    exact mul_le_of_le_one_right p.le (hq t)
  have hzT : ∀ j < 6, (Dof cl L).toKDataA.inX (devqK (Dof cl L) x) j (z j) := by
    intro j hj
    refine tube_of_near cl hL hq hxq hj ?_
    rw [hz]; interval_cases j
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
  have e0 : ∀ t < 3, (Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z t = (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) t : ℂ) := by
    intro t ht
    show (if t < 3 then ((((Dof cl L).pc t : ℤ) : ℝ) / ((SC : Int) : ℝ) + devqK (Dof cl L) x t : ℝ) else _ : ℂ) = _
    rw [if_pos ht, ← hx]; congr 1; unfold devqK; ring
  have e1 : ∀ j < 6, (Dof cl L).toKDataA.envR (devqK (Dof cl L) x) z (3 + j) = zOf σ a2 e s d12 d13 d23 j := by
    intro j hj
    show (if 3 + j < 3 then _ else if 3 + j < 3 + 6 then z (3 + j - 3) else 0 : ℂ) = _
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hz]
  rw [← hp] at hl
  obtain ⟨hd, hF, hB⟩ := point_ok cl hσ h2 h3 hM hl na ne ns e0 e1
  rw [← hx] at hd hB
  rw [hB]
  exact side_af (C := smlC cl) (BL := blkGP (smlC cl)) (eU := 4) (D := Dof cl L) (L := LBof L) (by norm_num) sig4 rfl rfl (raK_ok ar pt (smlL cl) hp sg) (zm_sound (smlL cl) sg _) good_unreal (sol_G cl hL sg (GoodN p))
    (fun y hy => inBx_rec (D := Dof cl L) rfl (by
      unfold boxInK
      rw [List.all_eq_true]; intro t ht
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · show ppr L t * 65536 - hpr L t * 65536 ≤ (ppr L t - hpr L t) * 65536; exact le_of_eq (by ring)
      · show (ppr L t + hpr L t) * 65536 ≤ ppr L t * 65536 + hpr L t * 65536; exact le_of_eq (by ring)) hy) (fun _ _ => trivial) h x z hd hb hzT hF

/-! ## the closed set -/

theorem goodN_KW (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) {p : MPos} {b : RG.BK} (h : GoodN p b) : b ∈ HDFIN.KW p := RTKC.goodW_KW hEq (Or.inl h)

/-- **both sides close the finer set** -/
theorem inKW_G {κ κ' : Type} {ar : κ → AriS BRec3} {ar' : κ' → AriS BRec3} {pt pt' : PFl → Prg} (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {wS wN : Bool} {tS : AT (RK κ) (Fl × Nat)} {tN : AT (RK κ') (Fl × Nat)}
    (hS : naG ar pt cl p L true wS tS = true) (hN : naG ar' pt' cl p L false wN tN = true) : RTHD1.InKW p (GSet (clsP p) L) := by
  refine ⟨fun b hb => goodN_KW hEq (side_G ar pt hp hL hS b hb), fun b hb => ?_⟩
  have h := goodN_KW hEq (side_G ar' pt' hp hL hN _ (show K03HG.Cover.negBK b ∈ GSet (clsP p) L from hb))
  rw [show sgB false (K03HG.Cover.negBK b) = b from negBK_negBK b] at h
  exact h

/-- the same for the sign partner -/
theorem inKW_neg {p : MPos} {cls : Fin 3} {L : Ln} (h : RTHD1.InKW p (GSet cls L)) : RTHD1.InKW p (GSet cls (negLn L)) := by
  have e : K03HG.Cover.negSet (GSet cls (negLn L)) = GSet cls L := by rw [negSet_GSet, negLn_negLn]
  exact ⟨by rw [← negSet_GSet]; exact h.2, by rw [e]; exact h.1⟩

end

end Q2SM

#print axioms Q2SM.side_G
#print axioms Q2SM.inKW_G
#print axioms Q2SM.inKW_neg

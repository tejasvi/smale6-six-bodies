import FWT3.TriG
import FWT3.TriW

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! # FWT3.TriS (esc3Chart1, 2026-12-24; input 33b, region A1): THREE-ZERO BOXES IN THE GENERATED FILES

* `vK`, `wK`, `pk3K`: the constants `1`, `0`, `2` of the triple as the programs hold them (`FWSG.K.kc`), so that the trace of the kill program closes by computation;
* `sb_h3`, `sb_t1`, `sb_t2`, `sb_t3`: a three-zero box in the join of two groups at one point (as `FWSG.X.sb_h2`, `sb_l`, `sb_r`), after `FWT3.tri_of_three`.
Standard axioms only. -/

namespace FWT3

open Set Filter Topology MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG FWSG.Z FWSG.K FWSG.X C143CORNR.NK.ZeroPart
open GBC127A1.TP hiding mU
open NKTube.DC hiding rowZ
open N3

noncomputable section

/-! ### 1. the constants of the programs -/

theorem kc_one : kc 1 0 = 1 := by rw [kc_z]; norm_num
theorem kc_nul : kc 0 0 = 0 := by rw [kc_z]; norm_num
theorem kc_two : kc 2 0 = 2 := by rw [kc_z]; norm_num

def vK (J : ℕ) (y : ℕ → ℂ) : ℕ → ℂ := fun j => if j < 10 then (if j < J then y (10 + j) else if j = J then kc 1 0 else y (9 + j)) else 0
theorem vK_eq (J : ℕ) (y : ℕ → ℂ) : vOf J y = vK J y := by unfold vOf vK; rw [kc_one]
def wK (J : ℕ) (y : ℕ → ℂ) : ℕ → ℂ := fun j => if j < 10 then (if j < J then y (19 + j) else if j = J then kc 0 0 else y (18 + j)) else 0
theorem wK_eq (J : ℕ) (y : ℕ → ℂ) : wOf J y = wK J y := by unfold wOf wK; rw [kc_nul]

variable {K : KD}

/-- `pk3` with the constant `2` of the programs -/
def pk3K {O : KO K} {Fk : KF O} (F3 : KF3 Fk) (M : Fin 4 → ℂ) (x : ℕ → N3) (P Q μ ρ : ℂ) (i : ℕ) : ℂ :=
  if i < O.n then kc (Fk.F.getD i (0, 0, 0, 0)).1 0 * Fk.S M + kc (Fk.F.getD i (0, 0, 0, 0)).2.1 (Fk.F.getD i (0, 0, 0, 0)).2.2.1 * (F3.TN3 P Q M x).a +
      kc (-(Fk.F.getD i (0, 0, 0, 0)).2.2.2) 0 * (μ * μ * Fk.S M)
  else if i < O.n + 8 then octK (μ * μ * Fk.S M * (μ * μ * Fk.S M)) (kc 2 0 * ρ * (F3.TN3 P Q M x).b * (kc 2 0 * ρ * (F3.TN3 P Q M x).b)) (i - O.n)
  else if i < O.n + 16 then octK (μ * μ * Fk.S M * (μ * μ * Fk.S M)) (kc 2 0 * ρ * ρ * (F3.TN3 P Q M x).d * (kc 2 0 * ρ * ρ * (F3.TN3 P Q M x).d)) (i - (O.n + 8))
  else if i < O.n + 24 then octK (ρ * ρ * (ρ * ρ)) (kc 2 0 * P * (kc 2 0 * P)) (i - (O.n + 16))
  else octK (ρ * ρ * ρ * (ρ * ρ * ρ)) (kc 2 0 * Q * (kc 2 0 * Q)) (i - (O.n + 24))

theorem pk3K_eq {O : KO K} {Fk : KF O} (F3 : KF3 Fk) (M : Fin 4 → ℂ) (x : ℕ → N3) (P Q μ ρ : ℂ) (i : ℕ) : pk3 F3 M x P Q μ ρ i = pk3K F3 M x P Q μ ρ i := by
  unfold pk3 pk3K; rw [kc_two]

/-! ### 2. a three-zero box in the join of two groups -/

variable {C : CD} {KL : (Fin 3 → ℝ) × (Fin 10 → ℂ) → Prop} {qs : List (PcQ K C KL)} {r : Fin 3 → ℝ} {H1 H2 H3 Z : Set ((Fin 3 → ℝ) × (ℕ → ℂ))}

theorem sb_h3 (h : EqAt (H1 ∪ H2 ∪ H3) Z r) (s1 : Sb H1 qs r) (s2 : Sb H2 qs r) (s3 : Sb H3 qs r) : Sb Z qs r := fun x hx => by
  rcases (h x).mpr hx with (a | a) | a
  · exact s1 x a
  · exact s2 x a
  · exact s3 x a
theorem sb_t1 {q : PcQ K C KL} (h : EqAt (H1 ∪ H2 ∪ H3) q.Z r) (hq : q ∈ qs) : Sb H1 qs r := fun x hx => ⟨q, hq, (h x).mp (Or.inl (Or.inl hx))⟩
theorem sb_t2 {q : PcQ K C KL} (h : EqAt (H1 ∪ H2 ∪ H3) q.Z r) (hq : q ∈ qs) : Sb H2 qs r := fun x hx => ⟨q, hq, (h x).mp (Or.inl (Or.inr hx))⟩
theorem sb_t3 {q : PcQ K C KL} (h : EqAt (H1 ∪ H2 ∪ H3) q.Z r) (hq : q ∈ qs) : Sb H3 qs r := fun x hx => ⟨q, hq, (h x).mp (Or.inr hx)⟩

end

end FWT3

#print axioms FWT3.pk3K_eq
#print axioms FWT3.sb_h3
#print axioms FWT3.sb_t3

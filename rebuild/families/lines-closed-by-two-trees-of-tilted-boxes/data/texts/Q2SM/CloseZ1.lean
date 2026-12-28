import Q2SM.CloseV3
import Q2AF.RootTV1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.CloseZ1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **A LINE CLOSED BY TREES WITH CUTS OF ITS START TUBE** (`Q2AF.ZT`), AND A LINE IN A WIDER ONE

* `naZ`, **`side_Z`**, **`inKW_Z`**: as `Q2SM.CloseV3` with trees `ZT` (cuts of one letter, real or imaginary part, in two halves that cover it);
* `leL`, `incS`, **`gset_subS`**: a line whose functions are near those of another one with larger radii: `GSet cls L ⊆ GSet cls L'`;  **`inKW_ofS`**.
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF

noncomputable section

/-- one side of a line: the Bool of its tree of cuts -/
def naZ {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) (cl : Bool) (p : MPos) (L : Ln) (sg : Bool) (t : ZT (RJ κ) (Fl × Nat)) : Bool :=
  ztB 4 (raJ ar pt (smlG cl) sg (clsP p)) (zmV (smlG cl) sg) zmK (rLo (Dof cl L)) (rHi (Dof cl L)) t (Dof cl L)

/-- **an accepted tree holds at every block of the finer set** -/
theorem side_Z {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {sg : Bool} {t : ZT (RJ κ) (Fl × Nat)} (h : naZ ar pt cl p L sg t = true) :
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
  exact zt_side (C := smlC cl) (BL := blkGP (smlC cl)) (eU := 4) (L := LBof L) (by norm_num) sig4 (raJ_ok ar pt hp sg) (zm_sound (smlL cl) sg _) good_unreal (fun _ _ => trivial) t (Dof cl L) rfl rfl (sol_G cl hL sg (GoodN p))
    (fun y hy => inBx_rec (D := Dof cl L) rfl (by
      unfold boxInK
      rw [List.all_eq_true]; intro t ht
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · show ppr L t * 65536 - hpr L t * 65536 ≤ (ppr L t - hpr L t) * 65536; exact le_of_eq (by ring)
      · show (ppr L t + hpr L t) * 65536 ≤ ppr L t * 65536 + hpr L t * 65536; exact le_of_eq (by ring)) hy) h x z hd hb hzT hF

/-- **both sides close the finer set** -/
theorem inKW_Z {κ κ' : Type} {ar : κ → AriS BRec3} {ar' : κ' → AriS BRec3} {pt pt' : PFl → Prg} (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) {cl : Bool} {p : MPos} (hp : cond cl 2 1 = clsP p) {L : Ln} (hL : okL L = true) {tS : ZT (RJ κ) (Fl × Nat)} {tN : ZT (RJ κ') (Fl × Nat)}
    (hS : naZ ar pt cl p L true tS = true) (hN : naZ ar' pt' cl p L false tN = true) : RTHD1.InKW p (GSet (clsP p) L) := by
  refine ⟨fun b hb => goodN_KW hEq (side_Z ar pt hp hL hS b hb), fun b hb => ?_⟩
  have h := goodN_KW hEq (side_Z ar' pt' hp hL hN _ (show K03HG.Cover.negBK b ∈ GSet (clsP p) L from hb))
  rw [show sgB false (K03HG.Cover.negBK b) = b from negBK_negBK b] at h
  exact h

end

/-! ## a wider line -/

/-- the letter `l'` contains the letter `l` -/
def leL (l l' : Lt) : Bool :=
  decide (|l.a0 - l'.a0| + |l.a1 - l'.a1| + |l.a2 - l'.a2| + |l.a3 - l'.a3| + (l.rr : ℤ) ≤ (l'.rr : ℤ)) && decide (|l.b0 - l'.b0| + |l.b1 - l'.b1| + |l.b2 - l'.b2| + |l.b3 - l'.b3| + (l.ri : ℤ) ≤ (l'.ri : ℤ))

theorem aff_le {a0 a1 a2 a3 c0 c1 c2 c3 r r' : ℤ} (h : |a0 - c0| + |a1 - c1| + |a2 - c2| + |a3 - c3| + r ≤ r') {u q0 q1 q2 : ℝ} (h0 : |q0| ≤ 1) (h1 : |q1| ≤ 1) (h2 : |q2| ≤ 1)
    (hu : |u - ((a0 : ℝ) + (a1 : ℝ) * q0 + (a2 : ℝ) * q1 + (a3 : ℝ) * q2)| ≤ (r : ℝ)) : |u - ((c0 : ℝ) + (c1 : ℝ) * q0 + (c2 : ℝ) * q1 + (c3 : ℝ) * q2)| ≤ (r' : ℝ) := by
  have h' : |(a0 : ℝ) - c0| + |(a1 : ℝ) - c1| + |(a2 : ℝ) - c2| + |(a3 : ℝ) - c3| + (r : ℝ) ≤ (r' : ℝ) := by exact_mod_cast h
  have b (d q : ℝ) (hq : |q| ≤ 1) : |d * q| ≤ |d| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hq
  have e : u - ((c0 : ℝ) + (c1 : ℝ) * q0 + (c2 : ℝ) * q1 + (c3 : ℝ) * q2) = (u - ((a0 : ℝ) + (a1 : ℝ) * q0 + (a2 : ℝ) * q1 + (a3 : ℝ) * q2)) + (((a0 : ℝ) - c0) + ((a1 : ℝ) - c1) * q0 + ((a2 : ℝ) - c2) * q1 + ((a3 : ℝ) - c3) * q2) := by ring
  rw [e]
  have k1 := b ((a1 : ℝ) - c1) q0 h0
  have k2 := b ((a2 : ℝ) - c2) q1 h1
  have k3 := b ((a3 : ℝ) - c3) q2 h2
  have s : |((a0 : ℝ) - c0) + ((a1 : ℝ) - c1) * q0 + ((a2 : ℝ) - c2) * q1 + ((a3 : ℝ) - c3) * q2| ≤ |(a0 : ℝ) - c0| + |(a1 : ℝ) - c1| + |(a2 : ℝ) - c2| + |(a3 : ℝ) - c3| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl k1)) k2)) k3)
  exact (abs_add_le _ _).trans (by linarith)

theorem near_le {l l' : Lt} (h : leL l l' = true) {q : ℕ → ℝ} (hq : ∀ i, |q i| ≤ 1) {w : ℂ} (hw : Near l q w) : Near l' q w := by
  unfold leL at h
  rw [Bool.and_eq_true] at h
  have h1 := of_decide_eq_true h.1
  have h2 := of_decide_eq_true h.2
  exact ⟨by have := aff_le h1 (hq 0) (hq 1) (hq 2) (u := 2 ^ 64 * w.re) (by exact_mod_cast hw.1); exact_mod_cast this, by have := aff_le h2 (hq 0) (hq 1) (hq 2) (u := 2 ^ 64 * w.im) (by exact_mod_cast hw.2); exact_mod_cast this⟩

def incS (L L' : Ln) : Bool :=
  decide (L.p0 = L'.p0 ∧ L.p1 = L'.p1 ∧ L.p2 = L'.p2 ∧ L.h0 = L'.h0 ∧ L.h1 = L'.h1 ∧ L.h2 = L'.h2) && (leL L.l0 L'.l0 && (leL L.l1 L'.l1 && (leL L.l2 L'.l2 && (leL L.l3 L'.l3 && (leL L.l4 L'.l4 && leL L.l5 L'.l5)))))

/-- **the set of a line lies in the set of a wider line** -/
theorem gset_subS {cls : Fin 3} {L L' : Ln} (h : incS L L' = true) : GSet cls L ⊆ GSet cls L' := by
  unfold incS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨e1, e2, e3, e4, e5, e6⟩, k0, k1, k2, k3, k4, k5⟩ := h
  rintro b ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, d12, d13, d23, hσ, h2, h3, hq, hp, hM, hl, hne, ⟨n0, n1, n2, n3, n4, n5⟩, rfl⟩
  rw [e1, e2, e3, e4, e5, e6] at hp
  exact ⟨σ, ρ2, ρ3, τ, q, a2, Pv, e, s, d12, d13, d23, hσ, h2, h3, hq, hp, hM, hl, hne, ⟨near_le k0 hq n0, near_le k1 hq n1, near_le k2 hq n2, near_le k3 hq n3, near_le k4 hq n4, near_le k5 hq n5⟩, rfl⟩

theorem inKW_ofS {p : MPos} {cls : Fin 3} {L L' : Ln} (h : incS L L' = true) (H : RTHD1.InKW p (GSet cls L')) : RTHD1.InKW p (GSet cls L) := ⟨fun _ hb => H.1 (gset_subS h hb), fun _ hb => H.2 (gset_subS h hb)⟩

end Q2SM

#print axioms Q2SM.side_Z
#print axioms Q2SM.inKW_Z
#print axioms Q2SM.inKW_ofS

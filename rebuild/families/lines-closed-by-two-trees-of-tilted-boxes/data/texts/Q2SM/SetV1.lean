import FPK.FSS
import Q2SM.SetD

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3200000

/-!
# Q2SM.SetV1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **THE LEAF BODIES OF CHART SML WITH THE FINER SET `Q2SM.GSet`, ALSO FOR BOXES THAT BEGIN AT `sigma = 0`**

c143rc3L2's `FPK.FS.lineS` divides by `sigma`. Here the letters are `1 / a2`, `d25 / sigma`, `d35 / d25`, `d12 / d25`, `d23 / d25`, `d13 / d25`: no quotient by `sigma`. `lineG KR KC .. L`: on the Taylor models of an SML leaf certificate the three normalized
parameters of the line `L` (its box may be larger than the box of the certificate) and the six letters against the affine functions of `L`. `lineG_sound`, **`bodyG_sml1`**, **`bodyG_sml2`** (as `FPK.FS.bodyF_sml1 / 2`). Separation data unchanged. Standard axioms only. -/

namespace Q2SM

open MIXC K03HG.Count T85BP1 C143L1 GBQ1E1C RCLOC MixTM5 MixTMS A2FL2.KT A2FL2.KR A2FL2.MB A2FL2.K2C A2FL2.K2H A2FL2.K2H2 A2FL2.K2H5 EDGETRH1.TileRect EDGETRH1.TileLeaf A2FL2.T0S MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG HugeL1.Side HD45.PHD HDP1 HDP1.KL2 FPK.K1 FPK.FS

noncomputable section

/-- a letter in the form of `FPK.FS.chkP` -/
def cpOf (l : Lt) : CP := ⟨[l.a0, l.a1, l.a2, l.a3], [l.b0, l.b1, l.b2, l.b3], l.rr, l.ri⟩

/-- the plan of the three first powers -/
def plan1 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3)]
def E1 : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- the six letters against the line -/
def lettersG (K : PK) (Z0 Z1 Z2 Z3 Z4 Z5 : CT) (Ms : List CT) (L : Ln) : Bool :=
  invT K Z0 fun A => chkP K Ms (cpOf L.l0) A && invT K Z1 fun E => chkP K Ms (cpOf L.l1) Z1 && fCT (cmulC K Z2 E) fun u2 => chkP K Ms (cpOf L.l2) u2 &&
    fCT (cmulC K Z3 E) fun u3 => chkP K Ms (cpOf L.l3) u3 && fCT (cmulC K Z5 E) fun u4 => chkP K Ms (cpOf L.l4) u4 && fCT (cmulC K Z4 E) fun u5 => chkP K Ms (cpOf L.l5) u5

/-- **the check of one line on one SML leaf certificate** -/
def lineG (KR KC : PK) (pc h : List ℤ) (rR rI : List ℕ) (Xc : List CT) (L : Ln) : Bool :=
  fL (envMof KR KR 6 pc h rR rI (xR KR KC Xc)) fun E =>
  parQ KR (E.getD 0 czero) L.p0 L.h0 (2 ^ 128 / L.h0) 64 fun Q0 => parQ KR (E.getD 1 czero) L.p1 L.h1 (2 ^ 128 / L.h1) 64 fun Q1 => parQ KR (E.getD 2 czero) L.p2 L.h2 (2 ^ 128 / L.h2) 64 fun Q2 =>
  bC KR Q0 Q1 Q2 plan1 0 [ccstD KR 1 0 0] fun Ms => lettersG KR (E.getD 3 czero) (E.getD 4 czero) (E.getD 5 czero) (E.getD 6 czero) (E.getD 7 czero) (E.getD 8 czero) Ms L

end

theorem expR_plan1 : expR plan1 0 [(0, 0, 0)] = E1 := by decide

section
variable {K : PK} (hK : LOK K) (hS : K.S = 64) {x : ℕ → ℝ}

include hK hS in
/-- one letter against an affine function -/
theorem chkA_spec {y : ℕ → ℝ} {Ms : List CT} (hMs : List.Forall₂ (fun f t => CMem K f x ((mono y t : ℝ) : ℂ)) Ms E1) {l : Lt} {U : CT} {u : ℂ} (hU : CMem K U x u) (hb : chkP K Ms (cpOf l) U = true) : Near l y u := by
  unfold chkP at hb
  rw [Bool.and_eq_true] at hb
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨S, hS1, b3⟩ := sumT_spec hK hMs (cpOf l).re (cpOf l).im czero 0 _ (Nat.eq_of_beq_eq_true b1) (mZero hK) b2
  rw [fCT_eq, Bool.and_eq_true] at b3
  rw [zero_add] at hS1
  have hD := mSub hK hS1 (mKmul hK (2 ^ 64) 0 hU)
  have r1 := magRe hK hD
  have r2 := magIm hK hD
  have c1 : ((mag1 K (csub K S (ckmul K U (2 ^ 64) 0)).1 : ℕ) : ℝ) ≤ ((cpOf l).rr : ℝ) * 2 ^ 64 := by exact_mod_cast Nat.le_of_ble_eq_true b3.1
  have c2 : ((mag1 K (csub K S (ckmul K U (2 ^ 64) 0)).2 : ℕ) : ℝ) ≤ ((cpOf l).ri : ℝ) * 2 ^ 64 := by exact_mod_cast Nat.le_of_ble_eq_true b3.2
  rw [hS] at r1 r2
  have p : (0 : ℝ) < 2 ^ 64 := by positivity
  have k1 : pvLr y E1 (cpOf l).re = (l.a0 : ℝ) + (l.a1 : ℝ) * y 0 + (l.a2 : ℝ) * y 1 + (l.a3 : ℝ) * y 2 := by simp [pvLr, E1, cpOf, mono]; ring
  have k2 : pvLr y E1 (cpOf l).im = (l.b0 : ℝ) + (l.b1 : ℝ) * y 0 + (l.b2 : ℝ) * y 1 + (l.b3 : ℝ) * y 2 := by simp [pvLr, E1, cpOf, mono]; ring
  have e1 : ((⟨pvLr y E1 (cpOf l).re, pvLr y E1 (cpOf l).im⟩ : ℂ) - (⟨((2 ^ 64 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) * u).re = pvLr y E1 (cpOf l).re - 2 ^ 64 * u.re := by simp; norm_num
  have e2 : ((⟨pvLr y E1 (cpOf l).re, pvLr y E1 (cpOf l).im⟩ : ℂ) - (⟨((2 ^ 64 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) * u).im = pvLr y E1 (cpOf l).im - 2 ^ 64 * u.im := by simp; norm_num
  rw [e1, k1] at r1
  rw [e2, k2] at r2
  unfold Near
  rw [abs_sub_comm (2 ^ 64 * u.re), abs_sub_comm (2 ^ 64 * u.im)]
  exact ⟨r1.trans (by rw [div_le_iff₀ p]; exact c1), r2.trans (by rw [div_le_iff₀ p]; exact c2)⟩

include hK hS in
theorem lettersG_spec {y : ℕ → ℝ} {Ms : List CT} (hMs : List.Forall₂ (fun f t => CMem K f x ((mono y t : ℝ) : ℂ)) Ms E1) {Z0 Z1 Z2 Z3 Z4 Z5 : CT} {Z : ℕ → ℂ}
    (m0 : CMem K Z0 x (Z 0)) (m1 : CMem K Z1 x (Z 1)) (m2 : CMem K Z2 x (Z 2)) (m3 : CMem K Z3 x (Z 3)) (m4 : CMem K Z4 x (Z 4)) (m5 : CMem K Z5 x (Z 5)) {L : Ln}
    (hb : lettersG K Z0 Z1 Z2 Z3 Z4 Z5 Ms L = true) :
    Near L.l0 y (Z 0)⁻¹ ∧ Near L.l1 y (Z 1) ∧ Near L.l2 y (Z 2 * (Z 1)⁻¹) ∧ Near L.l3 y (Z 3 * (Z 1)⁻¹) ∧ Near L.l4 y (Z 5 * (Z 1)⁻¹) ∧ Near L.l5 y (Z 4 * (Z 1)⁻¹) := by
  unfold lettersG invT at hb
  simp only [fCT_eq, Bool.and_eq_true] at hb
  obtain ⟨i0, c0, i1, c1, c2, c3, c4, c5⟩ := hb
  have mA := mInv hK i0 m0
  have mE := mInv hK i1 m1
  exact ⟨chkA_spec hK hS hMs mA c0, chkA_spec hK hS hMs m1 c1, chkA_spec hK hS hMs (mMul hK m2 mE) c2, chkA_spec hK hS hMs (mMul hK m3 mE) c3, chkA_spec hK hS hMs (mMul hK m5 mE) c4, chkA_spec hK hS hMs (mMul hK m4 mE) c5⟩

end

/-- a point of a box in its normalized parameter -/
theorem unit_of {w q : ℝ} {c h : ℤ} (e : 2 ^ 64 * w = (c : ℝ) + (h : ℝ) * q) (h0 : (0 : ℝ) < h) (b1 : (c : ℝ) - (h : ℝ) ≤ 2 ^ 64 * w) (b2 : 2 ^ 64 * w ≤ (c : ℝ) + (h : ℝ)) : |q| ≤ 1 := by
  rw [e] at b1 b2
  rw [abs_le]
  constructor
  · have : (h : ℝ) * (-1) ≤ (h : ℝ) * q := by linarith
    exact le_of_mul_le_mul_left this h0
  · have : (h : ℝ) * q ≤ (h : ℝ) * 1 := by linarith
    exact le_of_mul_le_mul_left this h0

/-- **the check of a line on an SML leaf certificate** -/
theorem lineG_sound {KR KC : PK} (hR : LOK KR) (hS : KR.S = 64) {pc h : List ℤ} {rR rI : List ℕ} {Xc : List CT} {L : Ln} (hb : lineG KR KC pc h rR rI Xc L = true) {x : ℕ → ℝ} {par Z : ℕ → ℂ}
    (henv : ∀ i, CMem KR ((envMof KR KR 6 pc h rR rI (xR KR KC Xc)).getD i czero) x (envOf 3 6 par Z i)) {σ μ v : ℝ} (p0 : par 0 = (σ : ℂ)) (p1 : par 1 = (μ : ℂ)) (p2 : par 2 = (v : ℂ))
    (a0 : (L.p0 : ℝ) - (L.h0 : ℝ) ≤ 2 ^ 64 * σ) (a0' : 2 ^ 64 * σ ≤ (L.p0 : ℝ) + (L.h0 : ℝ)) (a1 : (L.p1 : ℝ) - (L.h1 : ℝ) ≤ 2 ^ 64 * μ) (a1' : 2 ^ 64 * μ ≤ (L.p1 : ℝ) + (L.h1 : ℝ))
    (a2 : (L.p2 : ℝ) - (L.h2 : ℝ) ≤ 2 ^ 64 * v) (a2' : 2 ^ 64 * v ≤ (L.p2 : ℝ) + (L.h2 : ℝ)) :
    ∃ q : ℕ → ℝ, (∀ i, |q i| ≤ 1) ∧ (2 ^ 64 * σ = (L.p0 : ℝ) + (L.h0 : ℝ) * q 0 ∧ 2 ^ 64 * μ = (L.p1 : ℝ) + (L.h1 : ℝ) * q 1 ∧ 2 ^ 64 * v = (L.p2 : ℝ) + (L.h2 : ℝ) * q 2) ∧
      Near L.l0 q (Z 0)⁻¹ ∧ Near L.l1 q (Z 1) ∧ Near L.l2 q (Z 2 * (Z 1)⁻¹) ∧ Near L.l3 q (Z 3 * (Z 1)⁻¹) ∧ Near L.l4 q (Z 5 * (Z 1)⁻¹) ∧ Near L.l5 q (Z 4 * (Z 1)⁻¹) := by
  unfold lineG at hb
  rw [fL_eq] at hb
  have hE : ∀ i, i < 3 → envOf 3 6 par Z i = par i := fun i hi => by simp [envOf, hi]
  have ms := henv 0
  have mm := henv 1
  have ml := henv 2
  rw [hE 0 (by norm_num), p0] at ms
  rw [hE 1 (by norm_num), p1] at mm
  rw [hE 2 (by norm_num), p2] at ml
  obtain ⟨q0, Q0, e0, H0, c0, -, hb⟩ := parQ_spec hR hS ms hb
  obtain ⟨q1, Q1, e1, H1, c1, -, hb⟩ := parQ_spec hR hS mm hb
  obtain ⟨q2, Q2, e2, H2, c2, -, hb⟩ := parQ_spec hR hS ml hb
  have u0 := unit_of e0 H0 a0 a0'
  have u1 := unit_of e1 H1 a1 a1'
  have u2 := unit_of e2 H2 a2 a2'
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, q = fun i => if i = 0 then q0 else if i = 1 then q1 else if i = 2 then q2 else 0 := ⟨_, rfl⟩
  have k0 : q 0 = q0 := by rw [hq]; rfl
  have k1 : q 1 = q1 := by rw [hq]; rfl
  have k2 : q 2 = q2 := by rw [hq]; rfl
  have mQ0 := c0 u0
  have mQ1 := c1 u1
  have mQ2 := c2 u2
  rw [← k0] at mQ0 e0
  rw [← k1] at mQ1 e1
  rw [← k2] at mQ2 e2
  obtain ⟨Ms, hMs, hl⟩ := bC_spec hR mQ0 mQ1 mQ2 plan1 (by decide) 0 [ccstD KR 1 0 0] [(0, 0, 0)] _
    (.cons (by
      have e : ((mono q (0, 0, 0) : ℝ) : ℂ) = MixHoTM.Sem.dyC 1 0 0 := by rw [mono_zero, dyC_real]; push_cast; norm_num
      rw [e]; exact mCst hR 1 0 0) .nil) hb
  rw [expR_plan1] at hMs
  refine ⟨q, ?_, ⟨e0, e1, e2⟩, lettersG_spec hR hS hMs (henv 3) (henv 4) (henv 5) (henv 6) (henv 7) (henv 8) hl⟩
  intro i
  rw [hq]
  beta_reduce
  split_ifs
  · exact u0
  · exact u1
  · exact u2
  · simp

/-- the box of a certificate lies in the box of the line -/
def InL (Bx : QB) (L : Ln) : Prop :=
  ((L.p0 - L.h0 : ℤ) : ℚ) ≤ 2 ^ 64 * Bx.tl ∧ 2 ^ 64 * Bx.th ≤ ((L.p0 + L.h0 : ℤ) : ℚ) ∧ ((L.p1 - L.h1 : ℤ) : ℚ) ≤ 2 ^ 64 * Bx.wl ∧ 2 ^ 64 * Bx.wh ≤ ((L.p1 + L.h1 : ℤ) : ℚ) ∧
  ((L.p2 - L.h2 : ℤ) : ℚ) ≤ 2 ^ 64 * Bx.al ∧ 2 ^ 64 * Bx.ah ≤ ((L.p2 + L.h2 : ℤ) : ℚ)

instance (Bx : QB) (L : Ln) : Decidable (InL Bx L) := by unfold InL; infer_instance

theorem inL_spec {Bx : QB} {L : Ln} (h : InL Bx L) {s w a : ℝ} (hm : Bx.mem s w a) :
    ((L.p0 : ℝ) - (L.h0 : ℝ) ≤ 2 ^ 64 * s ∧ 2 ^ 64 * s ≤ (L.p0 : ℝ) + (L.h0 : ℝ)) ∧ ((L.p1 : ℝ) - (L.h1 : ℝ) ≤ 2 ^ 64 * w ∧ 2 ^ 64 * w ≤ (L.p1 : ℝ) + (L.h1 : ℝ)) ∧
    ((L.p2 : ℝ) - (L.h2 : ℝ) ≤ 2 ^ 64 * a ∧ 2 ^ 64 * a ≤ (L.p2 : ℝ) + (L.h2 : ℝ)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm
  have G1 := (Rat.cast_le (K := ℝ)).mpr g1
  have G2 := (Rat.cast_le (K := ℝ)).mpr g2
  have G3 := (Rat.cast_le (K := ℝ)).mpr g3
  have G4 := (Rat.cast_le (K := ℝ)).mpr g4
  have G5 := (Rat.cast_le (K := ℝ)).mpr g5
  have G6 := (Rat.cast_le (K := ℝ)).mpr g6
  push_cast at G1 G2 G3 G4 G5 G6
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- the block of the certified zero lies in the set of the line -/
theorem mem_G (mx1 : Bool) {L : Ln} {ρ2 ρ3 τ : ℝ} (h2 : 0 < ρ2) (h3 : 0 < ρ3) {Pv : ℂ} {Z : ℕ → ℂ} {q : ℕ → ℝ} (hq : ∀ i, |q i| ≤ 1)
    (hp : 2 ^ 64 * sig3 ρ2 = (L.p0 : ℝ) + (L.h0 : ℝ) * q 0 ∧ 2 ^ 64 * (ρ2 - ρ3) = (L.p1 : ℝ) + (L.h1 : ℝ) * q 1 ∧ 2 ^ 64 * (ρ2 * (1 - τ)) = (L.p2 : ℝ) + (L.h2 : ℝ) * q 2)
    (hL : Near L.l0 q (Z 0)⁻¹ ∧ Near L.l1 q (Z 1) ∧ Near L.l2 q (Z 2 * (Z 1)⁻¹) ∧ Near L.l3 q (Z 3 * (Z 1)⁻¹) ∧ Near L.l4 q (Z 5 * (Z 1)⁻¹) ∧ Near L.l5 q (Z 4 * (Z 1)⁻¹))
    (hM : MixRows ρ2 ρ3 (Z 0) Pv ((sig3 ρ2 : ℂ) * Z 1) ((sig3 ρ2 : ℂ) * Z 2) ((sig3 ρ2 : ℂ) * Z 3) ((sig3 ρ2 : ℂ) * Z 4) ((sig3 ρ2 : ℂ) * Z 5))
    (law : (wt (clsOf mx1) τ).2.2 * Pv = (wt (clsOf mx1) τ).1 + (wt (clsOf mx1) τ).2.1 * (ρ2 : ℂ) * Z 0) (n1 : Z 1 ≠ 0) (n2 : Z 2 ≠ 0) :
    bkOf ρ2 (Z 0) (-Pv / (ρ3 : ℂ)) ((sig3 ρ2 : ℂ) * Z 1) ((sig3 ρ2 : ℂ) * Z 2) ((sig3 ρ2 : ℂ) * Z 3) ((sig3 ρ2 : ℂ) * Z 4) ((sig3 ρ2 : ℂ) * Z 5) ∈ GSet (clsOf mx1) L := by
  have s0 := sig3_pos h2
  have hσ : (sig3 ρ2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s0.ne'
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hL
  have hd : ∀ w : ℂ, (sig3 ρ2 : ℂ) * w / ((sig3 ρ2 : ℂ) * Z 1) = w * (Z 1)⁻¹ := by intro w; field_simp
  refine ⟨sig3 ρ2, ρ2, ρ3, τ, q, Z 0, Pv, _, _, _, _, _, s0, ?_, h3, hq, hp, hM, law, ⟨a2_ne mx1 h2 hM law, mul_ne_zero hσ n1, mul_ne_zero hσ n2⟩, ⟨g0, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [sig3_cube h2]; field_simp
  · rw [mul_div_cancel_left₀ _ hσ]; exact g1
  · rw [hd]; exact g2
  · rw [hd]; exact g3
  · rw [hd]; exact g4
  · rw [hd]; exact g5

/-- **sml1 body with the finer set, also from `sigma = 0`** -/
theorem bodyG_sml1 (KR KM KC KY : PK) (hR : LOK KR) (hM : LOK KM) (hw : KR.L.w = KM.L.w) (hS : KR.S = KM.S) (hS64 : KR.S = 64)
    (pc h : List ℤ) (rR rI : List ℕ) (X : List CT) (Y : List (List CT)) (r0 r1 r2 r3 r4 r5 : A2FL2.RS.RB) (E : ℕ)
    (hb : A2FL2.T0L.leafSml1 KR KM KC KY hR hM pc h rR rI X Y r0 r1 r2 r3 r4 r5 E = true)
    (B : WT1L.BrFam) (b : Fin 4) (S : Set RG.BK) (L : List T0Dat) (Bx : QB) (hbox : boxIn64 Bx pc h = true)
    (h0 : (0 : ℚ) ≤ Bx.tl) (he : rNe0 r1 = true) (hs : rNe0 r2 = true)
    (hbr : ∀ ρ2 ρ3 τ : ℝ, ∀ a2 : ℂ, A2FL2.RS.InR r0 E a2 → B b ρ2 ρ3 τ a2)
    (N : Ln) (hk : lineG KR KC pc h rR rI X N = true) (hN : InL Bx N) (hOK : GSet 1 N ⊆ S)
    (hmem : ⟨T0K.sml, Bx.tl ^ 3, Bx.th ^ 3, Bx.wl, Bx.wh, A2FL2.SS.box5 r1 r2 r3 r4 r5 E,
      box5Ps Bx.tl Bx.th r1 r2 r3 r4 r5 E, 0⟩ ∈ L) :
    ∀ ρ2 ρ3 τ : ℝ, 0 < ρ2 → 0 < ρ3 → Bx.mem (sig3 ρ2) (ρ2 - ρ3) (ρ2 * (1 - τ)) →
      Body 1 B b S (SepT0 L) ρ2 ρ3 τ := by
  intro ρ2 ρ3 τ h2 h3 hm
  have hp : A2FL1.BoxPt.PtIn KR.S pc h (sig3 ρ2) (ρ2 - ρ3) (ρ2 * (1 - τ)) := by
    rw [hS64]; exact ptIn_of_boxIn Bx pc h hbox _ _ _ hm
  have hb' := hb
  unfold A2FL2.T0L.leafSml1 at hb'
  rw [Bool.and_eq_true] at hb'
  obtain ⟨x, hx, hx0, hx1, q, Z, henv, ⟨hq0, hq1, hq2⟩, hF, ⟨i0, i1, i2, i3, i4, i5⟩, henvR⟩ :=
    leaf_tube2 A2FL2.T0L.prog_ok_sml1 KR KM KC KY hR hM hw hS hS64 pc h rR rI X Y r0 r1 r2 r3 r4 r5 E hb'.1 hb'.2 _ _ _ hp
  have hcan := A2FC1.T0Map.canon_of_sml_C1 q Z hF
  have hspos : 0 < sig3 ρ2 := sig3_pos h2
  have hs0 : (sig3 ρ2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
  have hqS0 : A2FC1.T0Map.qS q 0 = ((1 / ρ2 : ℝ) : ℂ) := by
    rw [A2FC1.T0Map.qS_0, hq0, ← sig3_cube h2]; push_cast; rfl
  have hqS1 : A2FC1.T0Map.qS q 1 = ((ρ2 - ρ3 : ℝ) : ℂ) := by rw [A2FC1.T0Map.qS_1, hq1]
  have hqS2 : A2FC1.T0Map.qS q 2 = ((ρ2 * (1 - τ) : ℝ) : ℂ) := by rw [A2FC1.T0Map.qS_2, hq2]
  obtain ⟨hp0, hp1, hp2⟩ := pTml_plain ρ2 ρ3 τ h2 _ hqS0 hqS1 hqS2
  have hmr := A2FL2.K1G.rows1 ρ2 ρ3 τ h2 _ _ hp0 hp1 hp2 hcan
  have hlaw := A2FL2.K1G.law1 ρ2 τ (A2FC1.T0Map.zS q Z 0)
  have h0r : (0 : ℝ) ≤ (Bx.tl : ℝ) := by exact_mod_cast h0
  have ht1 : ((Bx.tl ^ 3 : ℚ) : ℝ) ≤ 1 / ρ2 := by
    rw [← sig3_cube h2, Rat.cast_pow]; exact pow_le_pow_left₀ h0r hm.1 3
  have ht2 : 1 / ρ2 ≤ ((Bx.th ^ 3 : ℚ) : ℝ) := by
    rw [← sig3_cube h2, Rat.cast_pow]; exact pow_le_pow_left₀ hspos.le hm.2.1 3
  have hdiv : ∀ w : ℂ, ((sig3 ρ2 : ℂ) * w) / (sig3 ρ2 : ℂ) = w := fun w => mul_div_cancel_left₀ w hs0
  have hraw : InBox5 (A2FL2.SS.box5 r1 r2 r3 r4 r5 E)
      (unscale0 T0K.sml ρ2 (A2FC1.T0Map.zS q Z 1, (A2FC1.T0Map.zS q Z 2, A2FC1.T0Map.zS q Z 3,
        A2FC1.T0Map.zS q Z 4, A2FC1.T0Map.zS q Z 5))) := by
    simp only [unscale0, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0, hdiv]
    exact A2FL2.SS.inBox5_of r1 r2 r3 r4 r5 E (Z 1) (Z 2) (Z 3) (Z 4) (Z 5) i1 i2 i3 i4 i5
  have hcan5 : InBox5 (box5Ps Bx.tl Bx.th r1 r2 r3 r4 r5 E)
      (A2FC1.T0Map.zS q Z 1, (A2FC1.T0Map.zS q Z 2, A2FC1.T0Map.zS q Z 3, A2FC1.T0Map.zS q Z 4, A2FC1.T0Map.zS q Z 5)) := by
    simp only [InBox5, box5Ps, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0]
    exact ⟨inRect_srect _ _ h0 r1 E _ hm.1 hm.2.1 _ i1, inRect_srect _ _ h0 r2 E _ hm.1 hm.2.1 _ i2,
      inRect_srect _ _ h0 r3 E _ hm.1 hm.2.1 _ i3, inRect_srect _ _ h0 r4 E _ hm.1 hm.2.1 _ i4,
      inRect_srect _ _ h0 r5 E _ hm.1 hm.2.1 _ i5⟩
  have hne : A2FC1.T0Map.zS q Z 1 ≠ 0 := by rw [A2FC1.T0Map.zS_1, hq0]; exact mul_ne_zero hs0 (ne_of_rNe0 r1 E (Z 1) i1 he)
  have hns : A2FC1.T0Map.zS q Z 2 ≠ 0 := by rw [A2FC1.T0Map.zS_2, hq0]; exact mul_ne_zero hs0 (ne_of_rNe0 r2 E (Z 2) i2 hs)
  have ha2 : A2FC1.T0Map.zS q Z 0 = Z 0 := A2FC1.T0Map.zS_0 q Z
  refine ⟨_, A2FL2.K1G.Pv1 ρ2 τ _, _, _, _, _, _, hmr, hlaw, by rw [ha2]; exact hbr ρ2 ρ3 τ (Z 0) i0, hne, hns, ?_, ?_⟩
  · obtain ⟨⟨b0, b0'⟩, ⟨b1, b1'⟩, ⟨b2, b2'⟩⟩ := inL_spec hN hm
    obtain ⟨y, hy, hpy, hLs⟩ := lineG_sound hR hS64 hk henvR hq0 hq1 hq2 b0 b0' b1 b1' b2 b2'
    have hmr' := hmr
    have hlaw' := hlaw
    simp only [A2FC1.T0Map.zS_0, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0] at hmr' hlaw'
    have := hOK (mem_G true h2 h3 hy hpy hLs hmr' hlaw' (ne_of_rNe0 r1 E (Z 1) i1 he) (ne_of_rNe0 r2 E (Z 2) i2 hs))
    simpa only [A2FC1.T0Map.zS_0, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0] using this
  · exact ⟨_, hmem, ⟨ht1, ht2, hm.2.2.1, hm.2.2.2.1⟩, hraw, fun _ => hcan5, fun h => T0K.noConfusion h⟩

/-- **sml2 body with the finer set, also from `sigma = 0`** -/
theorem bodyG_sml2 (KR KM KC KY : PK) (hR : LOK KR) (hM : LOK KM) (hw : KR.L.w = KM.L.w) (hS : KR.S = KM.S) (hS64 : KR.S = 64)
    (pc h : List ℤ) (rR rI : List ℕ) (X : List CT) (Y : List (List CT)) (r0 r1 r2 r3 r4 r5 : A2FL2.RS.RB) (E : ℕ)
    (hb : A2FL2.T0L.leafSml2 KR KM KC KY hR hM pc h rR rI X Y r0 r1 r2 r3 r4 r5 E = true)
    (B : WT1L.BrFam) (b : Fin 4) (S : Set RG.BK) (L : List T0Dat) (Bx : QB) (hbox : boxIn64 Bx pc h = true)
    (h0 : (0 : ℚ) ≤ Bx.tl) (he : rNe0 r1 = true) (hs : rNe0 r2 = true)
    (hbr : ∀ ρ2 ρ3 τ : ℝ, ∀ a2 : ℂ, A2FL2.RS.InR r0 E a2 → B b ρ2 ρ3 τ a2)
    (N : Ln) (hk : lineG KR KC pc h rR rI X N = true) (hN : InL Bx N) (hOK : GSet 2 N ⊆ S)
    (hmem : ⟨T0K.sml, Bx.tl ^ 3, Bx.th ^ 3, Bx.wl, Bx.wh, A2FL2.SS.box5 r1 r2 r3 r4 r5 E,
      box5Ps Bx.tl Bx.th r1 r2 r3 r4 r5 E, 0⟩ ∈ L) :
    ∀ ρ2 ρ3 τ : ℝ, 0 < ρ2 → 0 < ρ3 → Bx.mem (sig3 ρ2) (ρ2 - ρ3) (ρ2 * (1 - τ)) →
      Body 2 B b S (SepT0 L) ρ2 ρ3 τ := by
  intro ρ2 ρ3 τ h2 h3 hm
  have hp : A2FL1.BoxPt.PtIn KR.S pc h (sig3 ρ2) (ρ2 - ρ3) (ρ2 * (1 - τ)) := by
    rw [hS64]; exact ptIn_of_boxIn Bx pc h hbox _ _ _ hm
  have hb' := hb
  unfold A2FL2.T0L.leafSml2 at hb'
  rw [Bool.and_eq_true] at hb'
  obtain ⟨x, hx, hx0, hx1, q, Z, henv, ⟨hq0, hq1, hq2⟩, hF, ⟨i0, i1, i2, i3, i4, i5⟩, henvR⟩ :=
    leaf_tube2 A2FL2.T0L.prog_ok_sml2 KR KM KC KY hR hM hw hS hS64 pc h rR rI X Y r0 r1 r2 r3 r4 r5 E hb'.1 hb'.2 _ _ _ hp
  have hcan := A2FC1.T0Map.canon_of_sml_C2 q Z hF
  have hspos : 0 < sig3 ρ2 := sig3_pos h2
  have hs0 : (sig3 ρ2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
  have hqS0 : A2FC1.T0Map.qS q 0 = ((1 / ρ2 : ℝ) : ℂ) := by
    rw [A2FC1.T0Map.qS_0, hq0, ← sig3_cube h2]; push_cast; rfl
  have hqS1 : A2FC1.T0Map.qS q 1 = ((ρ2 - ρ3 : ℝ) : ℂ) := by rw [A2FC1.T0Map.qS_1, hq1]
  have hqS2 : A2FC1.T0Map.qS q 2 = ((ρ2 * (1 - τ) : ℝ) : ℂ) := by rw [A2FC1.T0Map.qS_2, hq2]
  obtain ⟨hp0, hp1, hp2⟩ := pTml_plain ρ2 ρ3 τ h2 _ hqS0 hqS1 hqS2
  have hmr := A2FL2.K1G.rows2 ρ2 ρ3 τ h2 _ _ hp0 hp1 hp2 hcan
  have hlaw := A2FL2.K1G.law2 ρ2 τ (A2FC1.T0Map.zS q Z 0)
  have h0r : (0 : ℝ) ≤ (Bx.tl : ℝ) := by exact_mod_cast h0
  have ht1 : ((Bx.tl ^ 3 : ℚ) : ℝ) ≤ 1 / ρ2 := by
    rw [← sig3_cube h2, Rat.cast_pow]; exact pow_le_pow_left₀ h0r hm.1 3
  have ht2 : 1 / ρ2 ≤ ((Bx.th ^ 3 : ℚ) : ℝ) := by
    rw [← sig3_cube h2, Rat.cast_pow]; exact pow_le_pow_left₀ hspos.le hm.2.1 3
  have hdiv : ∀ w : ℂ, ((sig3 ρ2 : ℂ) * w) / (sig3 ρ2 : ℂ) = w := fun w => mul_div_cancel_left₀ w hs0
  have hraw : InBox5 (A2FL2.SS.box5 r1 r2 r3 r4 r5 E)
      (unscale0 T0K.sml ρ2 (A2FC1.T0Map.zS q Z 1, (A2FC1.T0Map.zS q Z 2, A2FC1.T0Map.zS q Z 3,
        A2FC1.T0Map.zS q Z 4, A2FC1.T0Map.zS q Z 5))) := by
    simp only [unscale0, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0, hdiv]
    exact A2FL2.SS.inBox5_of r1 r2 r3 r4 r5 E (Z 1) (Z 2) (Z 3) (Z 4) (Z 5) i1 i2 i3 i4 i5
  have hcan5 : InBox5 (box5Ps Bx.tl Bx.th r1 r2 r3 r4 r5 E)
      (A2FC1.T0Map.zS q Z 1, (A2FC1.T0Map.zS q Z 2, A2FC1.T0Map.zS q Z 3, A2FC1.T0Map.zS q Z 4, A2FC1.T0Map.zS q Z 5)) := by
    simp only [InBox5, box5Ps, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0]
    exact ⟨inRect_srect _ _ h0 r1 E _ hm.1 hm.2.1 _ i1, inRect_srect _ _ h0 r2 E _ hm.1 hm.2.1 _ i2,
      inRect_srect _ _ h0 r3 E _ hm.1 hm.2.1 _ i3, inRect_srect _ _ h0 r4 E _ hm.1 hm.2.1 _ i4,
      inRect_srect _ _ h0 r5 E _ hm.1 hm.2.1 _ i5⟩
  have hne : A2FC1.T0Map.zS q Z 1 ≠ 0 := by rw [A2FC1.T0Map.zS_1, hq0]; exact mul_ne_zero hs0 (ne_of_rNe0 r1 E (Z 1) i1 he)
  have hns : A2FC1.T0Map.zS q Z 2 ≠ 0 := by rw [A2FC1.T0Map.zS_2, hq0]; exact mul_ne_zero hs0 (ne_of_rNe0 r2 E (Z 2) i2 hs)
  have ha2 : A2FC1.T0Map.zS q Z 0 = Z 0 := A2FC1.T0Map.zS_0 q Z
  refine ⟨_, A2FL2.K1G.Pv2 ρ2 τ _, _, _, _, _, _, hmr, hlaw, by rw [ha2]; exact hbr ρ2 ρ3 τ (Z 0) i0, hne, hns, ?_, ?_⟩
  · obtain ⟨⟨b0, b0'⟩, ⟨b1, b1'⟩, ⟨b2, b2'⟩⟩ := inL_spec hN hm
    obtain ⟨y, hy, hpy, hLs⟩ := lineG_sound hR hS64 hk henvR hq0 hq1 hq2 b0 b0' b1 b1' b2 b2'
    have hmr' := hmr
    have hlaw' := hlaw
    simp only [A2FC1.T0Map.zS_0, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0] at hmr' hlaw'
    have := hOK (mem_G false h2 h3 hy hpy hLs hmr' hlaw' (ne_of_rNe0 r1 E (Z 1) i1 he) (ne_of_rNe0 r2 E (Z 2) i2 hs))
    simpa only [A2FC1.T0Map.zS_0, A2FC1.T0Map.zS_1, A2FC1.T0Map.zS_2, A2FC1.T0Map.zS_3, A2FC1.T0Map.zS_4, A2FC1.T0Map.zS_5, hq0] using this
  · exact ⟨_, hmem, ⟨ht1, ht2, hm.2.2.1, hm.2.2.2.1⟩, hraw, fun _ => hcan5, fun h => T0K.noConfusion h⟩

end Q2SM

#print axioms Q2SM.lineG_sound
#print axioms Q2SM.bodyG_sml1
#print axioms Q2SM.bodyG_sml2

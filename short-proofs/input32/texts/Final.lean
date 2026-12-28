import Goal
import FinalKit
import RealC
import StripHyp
noncomputable section

set_option autoImplicit false

/-!
# Final (INPUT 32): the last theorem from the three goals of the boxes

`config_of_main`: the premises of the case give a real configuration `q` with `InC q` (`Act q`, all signs `1` or `-1`, `T` in `[-1, 1]`, `v > 0`, `u > 0`, `S ≠ 0`),
`v ≤ 443/5000`, HoldR (`RNH < 0`) and, when the linear layer has at most one solution, a solution with `H = 0` and, in the real classes,
`mu = 1`, the letters `Geo`, `RCls` and the two orders `RealOrd`.
`caseOnF_of_goals`: the three goals of `Goal.lean` give `CaseOnF` over the definitions of the full proof.
-/

namespace P32F
open P32T P32L Complex

section
variable {T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3 : ℝ}

/-- a point of the strip with T1 is a configuration of the boxes -/
theorem inC_of (h : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) (k : P32S.T1eq S v R l2 l3 t u y0 y1 y2 y3 mu s2 s3 t2 t3) :
    InC (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3) := by
  obtain ⟨T0, T1⟩ := abs_lt.mp h.T1
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, -, -⟩ :=
    P32S.actQ_out (q := P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3) rfl h
  refine ⟨⟨P32S.actQ_posF h k, P32S.actQ_balls rfl h k, ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    k.hs2, k.hs3, k.ht2, k.ht3, T0.le, T1.le, h.v0, h.u0, h.S0⟩
  · exact h.v0.le
  · show v ≤ 9/100
    linarith [h.v1]
  · show 59/100 ≤ t
    linarith [h.t0]
  · show t ≤ 71/100
    linarith [h.t1]
  · show -3/100 ≤ u
    linarith [h.u0]
  · show u ≤ 1/10
    linarith [u_le h]
  · exact h.x12p
  · exact h.x13p
  · exact h.x02p
  · exact h.x03p
  · exact k.y2p
  · exact k.y3p

/-- the first order of `orders_of_main` in the letters of the tile -/
theorem ls_of (h : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) {z : Un ℂ}
    (hl : Lin (ptR S c v L R t u x12 x13 x02 x03 J).toC (rhs1 (ptR S c v L R t u x12 x13 x02 x03 J).toC.om
      (Q0 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) (Q2 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) (Q3 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3))) z)
    (hh : HH (ptR S c v L R t u x12 x13 x02 x03 J).toC z (Q0 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3))
      (Q2 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) (Q3 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) = 0) :
    Ls (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3) z ∧
      H0 (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3) z = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, o9, o10⟩ :=
    P32S.actQ_out (q := P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3) rfl h
  have hr : (u+v)^2*c^3 ≠ 0 := (mul_pos (pow_pos (add_pos h.u0 h.v0) 2) (pow_pos h.c0 3)).ne'
  have hrC : (ptR S c v L R t u x12 x13 x02 x03 J).toC.om = (((u+v)^2*c^3 : ℝ) : ℂ) := toC_om _
  have hom : (ptR S c v L R t u x12 x13 x02 x03 J).toC.om ≠ 0 := by
    rw [hrC]
    exact ofReal_ne_zero.mpr hr
  have m2 : m2C (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3) = (l2 : ℂ) := by
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) o9
    simp only [ofReal_mul, ofReal_pow] at h1
    exact h1.symm
  have m3 : m3C (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3) = (l3 : ℂ) := by
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) o10
    simp only [ofReal_mul, ofReal_pow] at h1
    exact h1.symm
  have g2 : PH2 (qC (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3))
      (m3C (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3)) = Q2 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3) := by
    rw [m3]
    rfl
  have g3 : PH3 (qC (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3))
      (m2C (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3)) = Q3 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3) := by
    rw [m2]
    rfl
  have hat : ∀ x : ℝ, (ptR S c v L R t u x12 x13 x02 x03 J).toC.om * (((x-1)/((u+v)^2*c^3) : ℝ) : ℂ) = (x : ℂ) - 1 := by
    intro x
    rw [hrC, ← ofReal_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hr, ofReal_sub, ofReal_one]
  have h2 : (ptR S c v L R t u x12 x13 x02 x03 J).toC.om * (ptR S c v L R t u x12 x13 x02 x03 J).toC.ve2 = (l2 : ℂ) := by
    have h1 := toC_l2 (ptR S c v L R t u x12 x13 x02 x03 J)
    rw [strip_l2 h] at h1
    exact h1
  have h3 : (ptR S c v L R t u x12 x13 x02 x03 J).toC.om * (ptR S c v L R t u x12 x13 x02 x03 J).toC.ue3 = (l3 : ℂ) := by
    have h1 := toC_l3 (ptR S c v L R t u x12 x13 x02 x03 J)
    rw [strip_l3 h] at h1
    exact h1
  have g0 : (ptR S c v L R t u x12 x13 x02 x03 J).toC.om * PH0 (qC (P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3)) =
      Q0 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3) :=
    ph0_alg (hat y0) (hat y1) (hat mu) h2 h3
  constructor
  · show Lin (ptR S c v L R t u x12 x13 x02 x03 J).toC (rhsH _ _ _) z
    rw [← rhs_glue _ _ hom, g0, g2, g3]
    exact hl
  · show HH (ptR S c v L R t u x12 x13 x02 x03 J).toC z ((ptR S c v L R t u x12 x13 x02 x03 J).toC.om * _) _ _ = 0
    rw [g0, g2, g3]
    exact hh
/-- `q.Mp = R + 1 + l2 + l3` -/
theorem mp_of (h : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) : R + 1 + l2 + l3 = (ptR S c v L R t u x12 x13 x02 x03 J).Mp := by
  unfold Pt.Mp
  rw [strip_l2 h, strip_l3 h]
  rfl

/-- the strip gives `Geo` (as `geo_of_strip` of T4Near.lean) -/
theorem geo_of (h : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) : P32N.Geo (ptR S c v L R t u x12 x13 x02 x03 J) where
  good := ⟨h.pos.E1, h.pos.E2, h.hJ, h.S0, h.c0.ne', (add_pos h.u0 h.v0).ne', by show t ≠ 0; have := h.t0; intro h0; linarith⟩
  sc := h.sc
  q12 := h.pos.q12
  q13 := h.pos.q13
  q02 := h.pos.q02
  q03 := h.pos.q03
  hL := h.hL

/-- T1 with `mu = 1` gives `RCls` (as `rcls_of_cls` of T4Near.lean) -/
theorem rcls_of (h : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J)
    (C : Cls R l2 l3 (t - u*(1+S)) (t + v*(1+S)) 1 y0 y1 y2 y3 s2 s3 t2 t3) :
    P32N.RCls (ptR S c v L R t u x12 x13 x02 x03 J) y0 y1 y2 y3 s2 s3 := by
  have e2 := strip_l2 h
  have e3 := strip_l3 h
  constructor
  · rw [e2, e3]; exact C.e0
  · rw [e2, e3]; exact C.e1
  · rw [e2, e3]; exact C.e2
  · rw [e2, e3]; exact C.e3
  · rw [e2, e3]
    show y1 + l2*(s2*y2) + l3*(s3*y3) = R*y0
    linear_combination -C.E1
end

/-- **The premises of the case give a configuration of the boxes** (all signs `1` or `-1`, `T` in `[-1, 1]`, see `InC`). -/
theorem config_of_main {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 sig : ℝ}
    (hD : C127Asm.MinkChainData C127Asm.epsMT_pmmppp A B m P lam c0) (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hH : C127Asm.HoldR m P)
    (hT : C127Asm.T1Poly m A) (hDz : ∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * C127Asm.Del A B k * C127Asm.Del A B l)
    (hty : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * 1 * C127Asm.Del A B 0 ∧ 0 < ε * (-1) * C127Asm.Del A B 1 ∧
      0 < ε * 1 * C127Asm.Del A B 2 ∧ 0 < ε * 1 * C127Asm.Del A B 3)
    (hsK : 0 < (-1) * sig) (hL : MinkK2.Vx.CoreLinkF A B m P c0) :
    ∃ q : TL ℝ, InC q ∧ q.v ≤ 443/5000 ∧ RNH q.toPt < 0 ∧
      (Uq q → (∃ z : Un ℂ, Ls q z ∧ H0 q z = 0) ∧
        (q.s2c = q.t2c → q.s3c = q.t3c → q.mu = 1 ∧ q.Mp = q.toPt.Mp ∧ P32N.Geo q.toPt ∧
          P32N.RCls q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c ∧ ∃ (k : ℝ) (al be al2 be2 : Fin 4 → ℝ), 0 < k ∧
            RealOrd q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c k al be al2 be2)) := by
  obtain ⟨h01, h12, h23, hm, hc0, hsym, hQ, heps, hrA, hrB, -⟩ := id hD
  have H : P32A.Hyp A B m P lam c0 sig :=
    P32A.hyp_of_main (D := C127Asm.Del A B) (del_eq A B) h01 h12 h23 hm hc0 hQ heps hlam hT hDz hty hsK
  obtain ⟨T, S, c, v, L, R, l2, l3, t, u, x12, x13, x02, x03, J, hs, hr⟩ := P32S.strip_of_rows H hsym hrA hrB
  obtain ⟨mu, y0, y1, y2, y3, s2, s3, t2, t3, hk, ho⟩ := orders_of_main hs hr hlam hD hL (P32A.partA_inner H).2.2.2.1
  have k : P32S.T1eq S v R l2 l3 t u y0 y1 y2 y3 mu s2 s3 t2 t3 :=
    ⟨hk.y0p, hk.y1p, hk.y2p, hk.y3p, hk.mup, hk.hs2, hk.hs3, hk.ht2, hk.ht3, hk.e0, hk.e1, hk.e2, hk.e3, hk.E1, hk.E2⟩
  refine ⟨P32S.actQ T S c v L R l2 l3 t u x12 x13 x02 x03 J y0 y1 y2 y3 mu s2 s3 t2 t3, inC_of hs k, ?_, rnh_neg H hH hr hs, ?_⟩
  · show v ≤ 443/5000
    linarith [hs.v1]
  · intro hu
    obtain ⟨⟨z, h1, h2⟩, h3⟩ := ho hu
    refine ⟨⟨z, ls_of hs h1 h2⟩, fun e2 e3 => ?_⟩
    obtain ⟨hmu, k', al, be, al2, be2, hk', hO⟩ := h3 e2 e3
    subst hmu
    exact ⟨rfl, mp_of hs, geo_of hs, rcls_of hs hk, k', al, be, al2, be2, hk', hO⟩

/-- **INPUT 32 from the three goals of the boxes**, over the definitions of the full proof. -/
theorem caseOnF_of_goals (hC : P32F.GoalC) (hX : P32F.GoalX) (hR : P32F.GoalR) :
    MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1) (fun _ => True) := by
  intro A B m P lam c0 sig hD hlam hH hT hDz hty hsK hL _
  obtain ⟨q, hq, hv, hn, hz⟩ := config_of_main hD hlam hH hT hDz hty hsK hL
  rcases le_total q.v (27263/524288) with h | h
  · by_cases hs : q.s2c = q.t2c ∧ q.s3c = q.t3c
    · obtain ⟨hu, hg⟩ := hR q hq hs.1 hs.2 h
      obtain ⟨hmu, hM, hG, hK, k, al, be, al2, be2, hk, ho⟩ := (hz hu).2 hs.1 hs.2
      exact hg hmu hM hG hK k al be al2 be2 hk ho
    · obtain ⟨hu, hg⟩ := hC q hq hs h
      obtain ⟨⟨z, h1, h2⟩, -⟩ := hz hu
      exact hg z h1 h2
  · have h1 := hX q hq h (hv.trans (by norm_num))
    have h2 : nhv q.toPt = 250 * RNH q.toPt - 1000 * q.v + 52 := rfl
    rw [h2] at h1
    linarith

end P32F

#print axioms P32F.config_of_main
#print axioms P32F.caseOnF_of_goals

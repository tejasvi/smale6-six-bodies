import K40W.FilV1
import K40W.CubCstV6

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FilV2` (k40Leaf1, 2026-12-23): the MIXED PAIR test next to `u = 0` and `v = 0` (cubic chart)

Found by cell40lead3. Next to `u = 0` the light mass from the row of `q` is `0 / 0`; but the light mass `f` from the row of `p` is regular there, and so is the row `q` of the energy with `u` taken out:
`V = (Cq v^3 h_p - Eq h_j + f Wq)^2 (QH / v^2)^3`, `QH = np u^2 v^2 + nq v^2 + nj u^2`. The same next to `v = 0` with the row of `j`. All three rows hold at every datum (`K40W.DatO.three`), so any pair may be mixed.
* `CC.NoA`: no datum with the three letters `h_p, h_q, h_j`;
* `masF`: the light mass from the row of `p`; `enQ`, `enJ`: the numbers of the energy; `clsF`: the tests of one class; `mixF`: dead classes as bits (order of `PT.T2c.e2`, `e3`);
* **`mixF_ok`**.
-/

namespace K40W

/-- **no datum with the three letters** -/
def CC.NoA (C : CC) (S M g : ℝ) (u v hp hq hj : ℂ) : Prop := ∀ (f V : ℝ) (th : ℂ), NumF S M g f V → C.KP u v hq hj f V th → C.KQ u v hj hp f V th → C.KJ u v hp hq f V th → False

namespace Flt

open PT PT.L35 PT.T1b K40F K40COV

variable {A : Type}

/-- the light mass from the row of `p`: `f = e3 fj - e2 fq`; also `u^2 v^2` -/
def masF (c : Fin 6) (R : MR2) (N : NR) (K : FR → FR → FR → Option A) : Option A :=
  mulF (sP1 c R) N.v2 fun a => mulF (sP2 c R) N.u2 fun b => subF a b fun B => mulF (sD1 c R) N.u3 fun d => subF (sD0 c R) d fun D => mulF B D fun den => invF den fun i =>
    mulF N.u2 N.v2 fun w => mulF (sap c R) w fun g1 => mulF (saq c R) N.v2 fun g2 => mulF (saj c R) N.u2 fun g3 => addF g1 g2 fun g4 => addF g4 g3 fun g => mulF g i fun G =>
      mulF N.u3 N.hj fun tj => mulF N.v3 N.hq fun tq => mulF G tj fun fj => mulF G tq fun fq => K w fj fq

/-- `QH = np u^2 v^2 + nq v^2 + nj u^2` -/
def qhF (c : Fin 6) (R : MR2) (N : NR) (w : FR) (K : FR → Option A) : Option A :=
  mulF (snp c R) w fun n1 => mulF (snq c R) N.v2 fun n2 => mulF (snj c R) N.u2 fun n3 => addF n1 n2 fun n4 => addF n4 n3 K

/-- `(Q / x)^3` -/
def cubQ (Q x : FR) (K : FR → Option A) : Option A := invF x fun i => mulF Q i fun q => mulF q q fun q2 => mulF q2 q K

/-- the energy from the row of `q`: `V = (k1 - e2 m2 + e3 m3)^2 q3` -/
def enQ (c : Fin 6) (R : MR2) (N : NR) (Q fj fq : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  mulF N.v3 N.hp fun kp => mulF (sCq c R) kp fun k1 => mulF (sWq c R) fj fun a => mulF (sEq c R) N.hj fun b => subF a b fun m3 => mulF (sWq c R) fq fun m2 => cubQ Q N.v2 fun q3 => K k1 m2 m3 q3

/-- the energy from the row of `j` -/
def enJ (c : Fin 6) (R : MR2) (N : NR) (Q fj fq : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  mulF N.u3 N.hp fun kp => mulF (sEj c R) kp fun k1 => mulF (sWj c R) fq fun a => mulF (sCj c R) N.hq fun b => subF b a fun m2 => mulF (sWj c R) fj fun m3 => cubQ Q N.u2 fun q3 => K k1 m2 (ngF m3) q3

/-- the class `i` is dead already -/
def ddB (d i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight d i) 1) 1

/-- the tests of one class; `s`: skip it -/
def clsF (H : HNum) (s : Bool) (f k q : FR) (K : Bool → Option A) : Option A :=
  bsel s (K false) <| bsel (imT f) (K true) (mulF k k fun k2 => mulF k2 q fun V => K (orB (imT V) (orB (ngT V) (hoT H.S0 H.K0 H.K1 H.M0 H.M1 H.P0 f V))))

/-- the four classes; `d` = classes that are dead already -/
def fouF (H : HNum) (d : ℕ) (fj fq k1 m2 m3 q3 : FR) : Option ℕ :=
  subF fj fq fun fm => addF fj fq fun fp => subF k1 m2 fun sA => addF k1 m2 fun sB =>
    addF sA m3 fun K0 => clsF H (ddB d 0) fm K0 q3 fun b0 => addF sB m3 fun K1 => clsF H (ddB d 1) fp K1 q3 fun b1 => subF sA m3 fun K2 => clsF H (ddB d 2) fp K2 q3 fun b2 => subF sB m3 fun K3 => clsF H (ddB d 3) fm K3 q3 fun b3 => some (bits b0 b1 b2 b3)

/-- `|x| <= 1/8` -/
def sm8 (x : FR) : Bool := Nat.ble (Nat.mul 8 (tm x.m)) (Nat.shiftLeft 1 x.q)

/-- **the mixed pair**, only next to `u = 0` or `v = 0` -/
def mixF (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  bsel (sm8 N.u) (masF c R N fun w fj fq => qhF c R N w fun Q => enQ c R N Q fj fq fun k1 m2 m3 q3 => fouF H d fj fq k1 m2 m3 q3)
    (bsel (sm8 N.v) (masF c R N fun w fj fq => qhF c R N w fun Q => enJ c R N Q fj fq fun k1 m2 m3 q3 => fouF H d fj fq k1 m2 m3 q3) (some 0))

/-! ## the algebra -/

section Alg

variable {C : CC} {u v hp hq hj Fj Fq eq ej : ℂ} {f V : ℝ} {th : ℂ}

/-- the denominator and the factor of the light mass, row `p` -/
noncomputable def dnV (C : CC) (u v : ℂ) : ℂ := (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) * (-(C.mq * C.Aq * C.wp / (C.M * (C.Ap * C.Aq * C.Aj))) - -(C.mp * C.Ap * C.wq / (C.M * (C.Ap * C.Aq * C.Aj))) * u ^ 3)
def gnV (C : CC) (u v : ℂ) : ℂ := (C.Aq - C.Aj) * (u ^ 2 * v ^ 2) + (C.Aj - C.Ap) * v ^ 2 + (C.Ap - C.Aq) * u ^ 2
/-- `QH` -/
def qhV (C : CC) (u v : ℂ) : ℂ := C.mp * C.Ap * (u ^ 2 * v ^ 2) + C.mq * C.Aq * v ^ 2 + C.mj * C.Aj * u ^ 2

/-- **the light mass from the row of `p`** -/
theorem f_val (nM : C.M ≠ 0) (np : C.Ap ≠ 0) (nq : C.Aq ≠ 0) (nj : C.Aj ≠ 0) (nd : dnV C u v ≠ 0) (h1 : Fj * dnV C u v = gnV C u v * (u ^ 3 * hj)) (h2 : Fq * dnV C u v = gnV C u v * (v ^ 3 * hq))
    (P : C.KP u v (eq * hq) (ej * hj) f V th) : (f : ℂ) = ej * Fj - eq * Fq := by
  have e := P.e1 _ (Or.inr (Or.inr rfl))
  refine mul_right_cancel₀ nd ?_
  have k : (f : ℂ) * dnV C u v = -((f : ℂ) * ((C.Aj * v ^ 2 - C.Aq * u ^ 2) * C.Dj u v)) / (C.M * (C.Aq * C.Aj)) := by unfold dnV CC.Dj; field_simp; try ring
  rw [k, e]
  have k2 : (ej * Fj - eq * Fq) * dnV C u v = ej * (gnV C u v * (u ^ 3 * hj)) - eq * (gnV C u v * (v ^ 3 * hq)) := by rw [← h1, ← h2]; ring
  rw [k2]
  unfold CC.L0 gnV; field_simp; try ring

/-- **the energy from the row of `q`** -/
theorem V_q (nq : C.Aq ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0) (hf : (f : ℂ) = ej * Fj - eq * Fq) (Q : C.KQ u v (ej * hj) hp f V th) :
    (V : ℂ) = (C.mj * (C.Aq - C.Aj) / C.Aq * (v ^ 3 * hp) - eq * (C.zq / C.Aq * Fq) + ej * (C.zq / C.Aq * Fj - C.mp * (C.Ap - C.Aq) / C.Aq * hj)) ^ 2 * (qhV C u v * (v ^ 2)⁻¹) ^ 3 := by
  have e := Q.en (1 / u ^ 2) (1 / v ^ 2) (mul_one_div_cancel (pow_ne_zero 2 nu)) (mul_one_div_cancel (pow_ne_zero 2 nv))
  have t : th = u ^ 3 * (C.mj * (C.Aq - C.Aj) / C.Aq * (v ^ 3 * hp) - eq * (C.zq / C.Aq * Fq) + ej * (C.zq / C.Aq * Fj - C.mp * (C.Ap - C.Aq) / C.Aq * hj)) := by
    have := Q.e2
    rw [hf] at this
    refine mul_right_cancel₀ nq ?_
    rw [this]; field_simp; try ring
  have q : C.Q (1 / u ^ 2) (1 / v ^ 2) = qhV C u v * (v ^ 2)⁻¹ * (u ^ 2)⁻¹ := by unfold CC.Q qhV; field_simp
  rw [e, t, q]
  field_simp

/-- **the energy from the row of `j`** -/
theorem V_j (nj : C.Aj ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0) (hf : (f : ℂ) = ej * Fj - eq * Fq) (J : C.KJ u v hp (eq * hq) f V th) :
    (V : ℂ) = (C.mq * (C.Aq - C.Aj) / C.Aj * (u ^ 3 * hp) - eq * (C.mp * (C.Aj - C.Ap) / C.Aj * hq - C.zj / C.Aj * Fq) + ej * -(C.zj / C.Aj * Fj)) ^ 2 * (qhV C u v * (u ^ 2)⁻¹) ^ 3 := by
  have e := J.en (1 / u ^ 2) (1 / v ^ 2) (mul_one_div_cancel (pow_ne_zero 2 nu)) (mul_one_div_cancel (pow_ne_zero 2 nv))
  have t : th = -(v ^ 3 * (C.mq * (C.Aq - C.Aj) / C.Aj * (u ^ 3 * hp) - eq * (C.mp * (C.Aj - C.Ap) / C.Aj * hq - C.zj / C.Aj * Fq) + ej * -(C.zj / C.Aj * Fj))) := by
    have := J.e2
    rw [hf] at this
    refine mul_right_cancel₀ nj ?_
    rw [this]; field_simp; try ring
  have q : C.Q (1 / u ^ 2) (1 / v ^ 2) = qhV C u v * (u ^ 2)⁻¹ * (v ^ 2)⁻¹ := by unfold CC.Q qhV; field_simp
  rw [e, t, q]
  field_simp

end Alg

/-! ## what the program computes -/

section Snd

variable {c : Fin 6} {R : MR2} {N : NR} {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 : ℂ}

/-- values of the light mass at a point -/
structure MasV (C : CC) (u v hq hj Fj Fq : ℂ) : Prop where
  nd : dnV C u v ≠ 0
  h1 : Fj * dnV C u v = gnV C u v * (u ^ 3 * hj)
  h2 : Fq * dnV C u v = gnV C u v * (v ^ 3 * hq)

theorem masF_ok {K : FR → FR → FR → Option A} {r : A} (h : masF c R N K = some r) : ∃ w fj fq : FR, K w fj fq = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → R.Vl μ x y w2 w3 z2 z3 A2 A3 α1 α2 α3 → ∀ fu fv gp gq gj : P → ℂ, N.Ok μ fu fv gp gq gj →
      HolF μ w (fun p => fu p ^ 2 * fv p ^ 2) ∧ ∃ Fj Fq : P → ℂ, HolF μ fj Fj ∧ HolF μ fq Fq ∧ ∀ p, MasV (ccOf c x y w2 w3 z2 z3 A2 A3) (fu p) (fv p) (gq p) (gj p) (Fj p) (Fq p) := by
  unfold masF at h
  obtain ⟨a, h, H1⟩ := mulF_ok h
  obtain ⟨b, h, H2⟩ := mulF_ok h
  obtain ⟨B, h, H3⟩ := subF_ok h
  obtain ⟨d, h, H4⟩ := mulF_ok h
  obtain ⟨D, h, H5⟩ := subF_ok h
  obtain ⟨den, h, H6⟩ := mulF_ok h
  obtain ⟨i, h, H7⟩ := invF_ok h
  obtain ⟨w, h, H8⟩ := mulF_ok h
  obtain ⟨g1, h, H9⟩ := mulF_ok h
  obtain ⟨g2, h, H10⟩ := mulF_ok h
  obtain ⟨g3, h, H11⟩ := mulF_ok h
  obtain ⟨g4, h, H12⟩ := addF_ok h
  obtain ⟨g, h, H13⟩ := addF_ok h
  obtain ⟨G, h, H14⟩ := mulF_ok h
  obtain ⟨tj, h, H15⟩ := mulF_ok h
  obtain ⟨tq, h, H16⟩ := mulF_ok h
  obtain ⟨fj, h, H17⟩ := mulF_ok h
  obtain ⟨fq, h, H18⟩ := mulF_ok h
  refine ⟨w, fj, fq, h, fun μ hμ V fu fv gp gq gj O => ?_⟩
  have k1 := H1 μ hμ _ _ (sP1_ok hμ V c) O.v2
  have k2 := H2 μ hμ _ _ (sP2_ok hμ V c) O.u2
  have k3 := H3 μ hμ _ _ k1 k2
  have k4 := H4 μ hμ _ _ (sD1_ok hμ V c) O.u3
  have k5 := H5 μ hμ _ _ (sD0_ok hμ V c) k4
  have k6 := H6 μ hμ _ _ k3 k5
  obtain ⟨nd, k7⟩ := H7 μ hμ _ k6
  have k8 := H8 μ hμ _ _ O.u2 O.v2
  have k9 := H9 μ hμ _ _ (sap_ok hμ V c) k8
  have k10 := H10 μ hμ _ _ (saq_ok hμ V c) O.v2
  have k11 := H11 μ hμ _ _ (saj_ok hμ V c) O.u2
  have k13 := H13 μ hμ _ _ (H12 μ hμ _ _ k9 k10) k11
  have k14 := H14 μ hμ _ _ k13 k7
  have k17 := H17 μ hμ _ _ k14 (H15 μ hμ _ _ O.u3 O.hj)
  have k18 := H18 μ hμ _ _ k14 (H16 μ hμ _ _ O.v3 O.hq)
  have aux (g d t : ℂ) (n : d ≠ 0) : g * d⁻¹ * t * d = g * t := by rw [mul_right_comm, inv_mul_cancel_right₀ n]
  exact ⟨k8, _, _, k17, k18, fun p => ⟨nd p, aux _ _ _ (nd p), aux _ _ _ (nd p)⟩⟩

theorem qhF_ok {w : FR} {K : FR → Option A} {r : A} (h : qhF c R N w K = some r) : ∃ Q : FR, K Q = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → R.Vl μ x y w2 w3 z2 z3 A2 A3 α1 α2 α3 → ∀ fu fv gp gq gj : P → ℂ, N.Ok μ fu fv gp gq gj → HolF μ w (fun p => fu p ^ 2 * fv p ^ 2) →
      HolF μ Q (fun p => qhV (ccOf c x y w2 w3 z2 z3 A2 A3) (fu p) (fv p)) := by
  unfold qhF at h
  obtain ⟨n1, h, H1⟩ := mulF_ok h
  obtain ⟨n2, h, H2⟩ := mulF_ok h
  obtain ⟨n3, h, H3⟩ := mulF_ok h
  obtain ⟨n4, h, H4⟩ := addF_ok h
  obtain ⟨Q, h, H5⟩ := addF_ok h
  refine ⟨Q, h, fun μ hμ V fu fv gp gq gj O hw => ?_⟩
  exact H5 μ hμ _ _ (H4 μ hμ _ _ (H1 μ hμ _ _ (snp_ok hμ V c) hw) (H2 μ hμ _ _ (snq_ok hμ V c) O.v2)) (H3 μ hμ _ _ (snj_ok hμ V c) O.u2)

theorem cubQ_ok {Q z : FR} {K : FR → Option A} {r : A} (h : cubQ Q z K = some r) : ∃ q : FR, K q = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ f g : P → ℂ, HolF μ Q f → HolF μ z g → (∀ p, g p ≠ 0) ∧ HolF μ q (fun p => (f p * (g p)⁻¹) ^ 3) := by
  unfold cubQ at h
  obtain ⟨i, h, H1⟩ := invF_ok h
  obtain ⟨q, h, H2⟩ := mulF_ok h
  obtain ⟨q2, h, H3⟩ := mulF_ok h
  obtain ⟨q3, h, H4⟩ := mulF_ok h
  refine ⟨q3, h, fun μ hμ f g hf hg => ?_⟩
  obtain ⟨n, k⟩ := H1 μ hμ _ hg
  have k2 := H2 μ hμ _ _ hf k
  exact ⟨n, (H4 μ hμ _ _ (H3 μ hμ _ _ k2 k2) k2).congr fun p => by ring⟩

/-- the numbers of the energy at a point: `V = (k1 - e2 m2 + e3 m3)^2 q3` for the letters with signs -/
def EnV (C : CC) (u v hp hq hj Fj Fq k1 m2 m3 q3 : ℂ) : Prop := ∀ (eq ej : ℂ) (f V : ℝ) (th : ℂ), (f : ℂ) = ej * Fj - eq * Fq → C.KQ u v (ej * hj) hp f V th → C.KJ u v hp (eq * hq) f V th →
  (V : ℂ) = (k1 - eq * m2 + ej * m3) ^ 2 * q3

theorem enQ_ok {Q fj fq : FR} {K : FR → FR → FR → FR → Option A} {r : A} (h : enQ c R N Q fj fq K = some r) : ∃ k1 m2 m3 q3 : FR, K k1 m2 m3 q3 = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → R.Vl μ x y w2 w3 z2 z3 A2 A3 α1 α2 α3 → ∀ fu fv gp gq gj Fj Fq : P → ℂ, N.Ok μ fu fv gp gq gj → (∀ p, fu p ≠ 0) → HolF μ fj Fj → HolF μ fq Fq →
      HolF μ Q (fun p => qhV (ccOf c x y w2 w3 z2 z3 A2 A3) (fu p) (fv p)) → ∃ a1 a2 a3 a4 : P → ℂ, HolF μ k1 a1 ∧ HolF μ m2 a2 ∧ HolF μ m3 a3 ∧ HolF μ q3 a4 ∧
        ∀ p, EnV (ccOf c x y w2 w3 z2 z3 A2 A3) (fu p) (fv p) (gp p) (gq p) (gj p) (Fj p) (Fq p) (a1 p) (a2 p) (a3 p) (a4 p) := by
  unfold enQ at h
  obtain ⟨kp, h, H1⟩ := mulF_ok h
  obtain ⟨k1, h, H2⟩ := mulF_ok h
  obtain ⟨a, h, H3⟩ := mulF_ok h
  obtain ⟨b, h, H4⟩ := mulF_ok h
  obtain ⟨m3, h, H5⟩ := subF_ok h
  obtain ⟨m2, h, H6⟩ := mulF_ok h
  obtain ⟨q3, h, H7⟩ := cubQ_ok h
  refine ⟨k1, m2, m3, q3, h, fun μ hμ V fu fv gp gq gj Fj Fq O nu hj hq hQ => ?_⟩
  have s1 := H2 μ hμ _ _ (sCq_ok hμ V c) (H1 μ hμ _ _ O.v3 O.hp)
  have s2 := H6 μ hμ _ _ (sWq_ok hμ V c) hq
  have s3 := H5 μ hμ _ _ (H3 μ hμ _ _ (sWq_ok hμ V c) hj) (H4 μ hμ _ _ (sEq_ok hμ V c) O.hj)
  obtain ⟨nv, s4⟩ := H7 μ hμ _ _ hQ O.v2
  have na : (ccOf c x y w2 w3 z2 z3 A2 A3).Aq ≠ 0 := by have := V.nA2; have := V.nA3; fin_cases c <;> first | assumption | exact one_ne_zero
  exact ⟨_, _, _, _, s1, s2, s3, s4, fun p eq ej f W th hf kQ _ => V_q na (nu p) (fun h0 => nv p (by rw [h0]; norm_num)) hf kQ⟩

theorem enJ_ok {Q fj fq : FR} {K : FR → FR → FR → FR → Option A} {r : A} (h : enJ c R N Q fj fq K = some r) : ∃ k1 m2 m3 q3 : FR, K k1 m2 m3 q3 = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → R.Vl μ x y w2 w3 z2 z3 A2 A3 α1 α2 α3 → ∀ fu fv gp gq gj Fj Fq : P → ℂ, N.Ok μ fu fv gp gq gj → (∀ p, fv p ≠ 0) → HolF μ fj Fj → HolF μ fq Fq →
      HolF μ Q (fun p => qhV (ccOf c x y w2 w3 z2 z3 A2 A3) (fu p) (fv p)) → ∃ a1 a2 a3 a4 : P → ℂ, HolF μ k1 a1 ∧ HolF μ m2 a2 ∧ HolF μ m3 a3 ∧ HolF μ q3 a4 ∧
        ∀ p, EnV (ccOf c x y w2 w3 z2 z3 A2 A3) (fu p) (fv p) (gp p) (gq p) (gj p) (Fj p) (Fq p) (a1 p) (a2 p) (a3 p) (a4 p) := by
  unfold enJ at h
  obtain ⟨kp, h, H1⟩ := mulF_ok h
  obtain ⟨k1, h, H2⟩ := mulF_ok h
  obtain ⟨a, h, H3⟩ := mulF_ok h
  obtain ⟨b, h, H4⟩ := mulF_ok h
  obtain ⟨m2, h, H5⟩ := subF_ok h
  obtain ⟨m3, h, H6⟩ := mulF_ok h
  obtain ⟨q3, h, H7⟩ := cubQ_ok h
  refine ⟨k1, m2, ngF m3, q3, h, fun μ hμ V fu fv gp gq gj Fj Fq O nv hj hq hQ => ?_⟩
  have s1 := H2 μ hμ _ _ (sEj_ok hμ V c) (H1 μ hμ _ _ O.u3 O.hp)
  have s2 := H5 μ hμ _ _ (H4 μ hμ _ _ (sCj_ok hμ V c) O.hq) (H3 μ hμ _ _ (sWj_ok hμ V c) hq)
  have s3 := ngF_ok hμ (H6 μ hμ _ _ (sWj_ok hμ V c) hj)
  obtain ⟨nu, s4⟩ := H7 μ hμ _ _ hQ O.u2
  have na : (ccOf c x y w2 w3 z2 z3 A2 A3).Aj ≠ 0 := by have := V.nA2; have := V.nA3; fin_cases c <;> first | assumption | exact one_ne_zero
  exact ⟨_, _, _, _, s1, s2, s3, s4, fun p eq ej f W th hf _ kJ => V_j na (fun h0 => nu p (by rw [h0]; norm_num)) (nv p) hf kJ⟩

/-- the tests of one class at a point -/
theorem clsF_ok {H : HNum} {s : Bool} {f k q : FR} {K : Bool → Option A} {r : A} (h : clsF H s f k q K = some r) : ∃ b : Bool, K b = some r ∧
    (b = true → ∀ {μ : ℕ → ℂ}, Mo L35.y μ → (∀ s, pr s = true → (μ s).im = 0) → ∀ (F V : ℝ) (a b : ℂ) (S N g : ℝ), HolF (fun _ : Unit => μ) f (fun _ => ((F : ℝ) : ℂ)) → HolF (fun _ : Unit => μ) k (fun _ => a) → HolF (fun _ : Unit => μ) q (fun _ => b) →
      (V : ℂ) = a ^ 2 * b → H.Ok S N g → ¬ (0 < V ∧ HoelB S (1 + g ^ 3) N (g ^ 4 + g ^ 3) |F| V)) := by
  unfold clsF at h
  cases s with
  | true => exact ⟨false, h, fun h0 => absurd h0 (by simp)⟩
  | false =>
    rw [bsel_f] at h
    cases hi : imT f with
    | true => rw [hi, bsel_t] at h; exact ⟨true, h, fun _ μ hμ hpr F V a b S N g hf _ _ _ _ _ => imT_ok hμ hpr (hf ()).1 hi⟩
    | false =>
      rw [hi, bsel_f] at h
      obtain ⟨k2, h, H1⟩ := mulF_ok h
      obtain ⟨W, h, H2⟩ := mulF_ok h
      refine ⟨_, h, fun ht μ hμ hpr F V a b S N g hf hk hq hV HO hh => ?_⟩
      have w := H2 (fun _ : Unit => μ) (fun _ => hμ) _ _ (H1 (fun _ : Unit => μ) (fun _ => hμ) _ _ hk hk) hq
      have w' : Rg L35.y μ 1 W.q W.a W.b W.m (V : ℂ) := by have := (w ()).1; rw [hV, pow_two]; exact this
      rcases orB_t ht with t | t
      · exact imT_ok hμ hpr w' t
      · rcases orB_t t with t | t
        · exact ngT_ok hμ hpr w' hh.1 t
        · exact hoT_ok hμ hpr (hf ()).1 w' hh.1.le t HO.S0 HO.K0 HO.K1 HO.M0 HO.M1 HO.P0 hh.2

/-- the four classes -/
theorem fouF_ok {H : HNum} {d m : ℕ} {fj fq k1 m2 m3 q3 : FR} (h : fouF H d fj fq k1 m2 m3 q3 = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) {C : CC} {u v hp hq hj Fj Fq a1 a2 a3 a4 : ℂ} {S N' g : ℝ}
    (jj : HolF (fun _ : Unit => μ) fj (fun _ => Fj)) (jq : HolF (fun _ : Unit => μ) fq (fun _ => Fq)) (j1 : HolF (fun _ : Unit => μ) k1 (fun _ => a1)) (j2 : HolF (fun _ : Unit => μ) m2 (fun _ => a2)) (j3 : HolF (fun _ : Unit => μ) m3 (fun _ => a3))
    (j4 : HolF (fun _ : Unit => μ) q3 (fun _ => a4)) (nM : C.M ≠ 0) (np : C.Ap ≠ 0) (nq : C.Aq ≠ 0) (nj : C.Aj ≠ 0) (MV : MasV C u v hq hj Fj Fq) (EV : EnV C u v hp hq hj Fj Fq a1 a2 a3 a4) (HO : H.Ok S N' g) :
    ∀ i < 4, m.testBit i = true → C.NoA S N' g u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) := by
  unfold fouF at h
  obtain ⟨fm, h, G1⟩ := subF_ok h
  obtain ⟨fp, h, G2⟩ := addF_ok h
  obtain ⟨sA, h, G3⟩ := subF_ok h
  obtain ⟨sB, h, G4⟩ := addF_ok h
  obtain ⟨K0, h, G5⟩ := addF_ok h
  obtain ⟨b0, h, B0⟩ := clsF_ok h
  obtain ⟨K1, h, G6⟩ := addF_ok h
  obtain ⟨b1, h, B1⟩ := clsF_ok h
  obtain ⟨K2, h, G7⟩ := subF_ok h
  obtain ⟨b2, h, B2⟩ := clsF_ok h
  obtain ⟨K3, h, G8⟩ := subF_ok h
  obtain ⟨b3, h, B3⟩ := clsF_ok h
  rw [Option.some.injEq] at h
  obtain ⟨d0, d1, d2, d3⟩ := bits_ok b0 b1 b2 b3
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  have w1 := G1 (fun _ : Unit => μ) hU _ _ jj jq
  have w2 := G2 (fun _ : Unit => μ) hU _ _ jj jq
  have wA := G3 (fun _ : Unit => μ) hU _ _ j1 j2
  have wB := G4 (fun _ : Unit => μ) hU _ _ j1 j2
  have k0 := G5 (fun _ : Unit => μ) hU _ _ wA j3
  have k1' := G6 (fun _ : Unit => μ) hU _ _ wB j3
  have k2 := G7 (fun _ : Unit => μ) hU _ _ wA j3
  have k3 := G8 (fun _ : Unit => μ) hU _ _ wB j3
  -- one class: signs, register of `± f`, register of the sum
  have key : ∀ (eq ej : ℂ) (F K : FR) (b : Bool) (vF vK : ℂ) (sg : ℝ), (b = true → ∀ {μ : ℕ → ℂ}, Mo L35.y μ → (∀ s, pr s = true → (μ s).im = 0) → ∀ (F' V : ℝ) (a b : ℂ) (S N g : ℝ), HolF (fun _ : Unit => μ) F (fun _ => ((F' : ℝ) : ℂ)) →
      HolF (fun _ : Unit => μ) K (fun _ => a) → HolF (fun _ : Unit => μ) q3 (fun _ => b) → (V : ℂ) = a ^ 2 * b → H.Ok S N g → ¬ (0 < V ∧ HoelB S (1 + g ^ 3) N (g ^ 4 + g ^ 3) |F'| V)) →
      HolF (fun _ : Unit => μ) F (fun _ => vF) → HolF (fun _ : Unit => μ) K (fun _ => vK) → |sg| = 1 → (sg : ℂ) * (ej * Fj - eq * Fq) = vF → a1 - eq * a2 + ej * a3 = vK → b = true → C.NoA S N' g u v hp (eq * hq) (ej * hj) := by
    intro eq ej F K b vF vK sg HB hF hK hsg e1 e2 hb f V th hN kP kQ kJ
    have ef := f_val nM np nq nj MV.nd MV.h1 MV.h2 kP
    have eV := EV eq ej f V th ef kQ kJ
    rw [e2] at eV
    refine HB hb hμ hpr (sg * f) V vK a4 S N' g (hF.congr fun _ => ?_) hK j4 eV HO ⟨hN.pos, ?_⟩
    · rw [← e1]; push_cast; rw [ef]
    · rw [abs_mul, hsg, one_mul]; exact hN.hoel
  rw [← h]
  refine T2c.lt4 ?_ ?_ ?_ ?_
  · intro hi; rw [d0] at hi
    exact key _ _ fm K0 b0 _ _ 1 B0 w1 k0 (by norm_num) (by unfold T2c.e2 T2c.e3; norm_num) (by unfold T2c.e2 T2c.e3; norm_num) hi
  · intro hi; rw [d1] at hi
    exact key _ _ fp K1 b1 _ _ 1 B1 w2 k1' (by norm_num) (by unfold T2c.e2 T2c.e3; norm_num) (by unfold T2c.e2 T2c.e3; norm_num) hi
  · intro hi; rw [d2] at hi
    exact key _ _ fp K2 b2 _ _ (-1) B2 w2 k2 (by norm_num) (by unfold T2c.e2 T2c.e3; norm_num; ring) (by unfold T2c.e2 T2c.e3; norm_num; ring) hi
  · intro hi; rw [d3] at hi
    exact key _ _ fm K3 b3 _ _ (-1) B3 w1 k3 (by norm_num) (by unfold T2c.e2 T2c.e3; norm_num; ring) (by unfold T2c.e2 T2c.e3; norm_num; ring) hi

/-- **the mixed pair test** at a point of a node -/
theorem mixF_ok {H : HNum} {d m : ℕ} (h : mixF c R H d N = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) {u v hp hq hj : ℂ}
    (O : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) (nu : u ≠ 0) (nv : v ≠ 0) {S N' g : ℝ} (HO : H.Ok S N' g) :
    ∀ i < 4, m.testBit i = true → (ccOf c x y w2 w3 z2 z3 A2 A3).NoA S N' g u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) := by
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  have nM : (ccOf c x y w2 w3 z2 z3 A2 A3).M ≠ 0 := mul_ne_zero V.nx V.ny
  have nA : (ccOf c x y w2 w3 z2 z3 A2 A3).Ap ≠ 0 ∧ (ccOf c x y w2 w3 z2 z3 A2 A3).Aq ≠ 0 ∧ (ccOf c x y w2 w3 z2 z3 A2 A3).Aj ≠ 0 := by
    have := V.nA2; have := V.nA3; fin_cases c <;> refine ⟨?_, ?_, ?_⟩ <;> first | assumption | exact one_ne_zero
  unfold mixF at h
  cases h1 : sm8 N.u with
  | true =>
    rw [h1, bsel_t] at h
    obtain ⟨w, fj, fq, h, HM⟩ := masF_ok h
    obtain ⟨Q, h, HQ⟩ := qhF_ok h
    obtain ⟨k1, m2, m3, q3, h, HE⟩ := enQ_ok h
    obtain ⟨hw, Fj, Fq, jj, jq, MV⟩ := HM _ hU V _ _ _ _ _ O
    have hQ := HQ _ hU V _ _ _ _ _ O hw
    obtain ⟨a1, a2, a3, a4, j1, j2, j3, j4, EV⟩ := HE _ hU V _ _ _ _ _ _ _ O (fun _ => nu) jj jq hQ
    exact fouF_ok h hμ hpr jj jq j1 j2 j3 j4 nM nA.1 nA.2.1 nA.2.2 (MV ()) (EV ()) HO
  | false =>
    rw [h1, bsel_f] at h
    cases h2 : sm8 N.v with
    | true =>
      rw [h2, bsel_t] at h
      obtain ⟨w, fj, fq, h, HM⟩ := masF_ok h
      obtain ⟨Q, h, HQ⟩ := qhF_ok h
      obtain ⟨k1, m2, m3, q3, h, HE⟩ := enJ_ok h
      obtain ⟨hw, Fj, Fq, jj, jq, MV⟩ := HM _ hU V _ _ _ _ _ O
      have hQ := HQ _ hU V _ _ _ _ _ O hw
      obtain ⟨a1, a2, a3, a4, j1, j2, j3, j4, EV⟩ := HE _ hU V _ _ _ _ _ _ _ O (fun _ => nv) jj jq hQ
      exact fouF_ok h hμ hpr jj jq j1 j2 j3 j4 nM nA.1 nA.2.1 nA.2.2 (MV ()) (EV ()) HO
    | false =>
      rw [h2, bsel_f, Option.some.injEq] at h
      intro i _ hi
      rw [← h, Nat.zero_testBit] at hi
      exact absurd hi (by simp)

end Snd

end Flt

end K40W

#print axioms K40W.Flt.mixF_ok

import K40W.FilV8
import K40SZ.LeafP3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `SCLK.FolS3` (`SCLK.FolS2` with the SHEAR: where the fold number `J` of a class is not away from 0, `J - l R` is tested, `R` = the relation of the class, which is 0 at a datum, `l` = quotient of the digits of the unknown, `folN_ok`: `J` or `R` is not 0; name space `SCLK.V3`): the FOLD test for constants of any size

`K40W.Flt.folF` gives nothing where the constants `D0`, `D1` of the denominator of the light mass are large (about `10 ^ 7` at the open squares of class 6): the products leave the window of the registers.
The fold number `jC` is homogeneous of degree 2 in `(D0, D1)` (they stand in the denominator and in the second direction). So both are multiplied by ONE power of 2, `tS c R = 2 ^ m / 2 ^ 31`, `m` = the smaller of
their two scales, and the number is tested with `K40SZ.nzS`.
* `reF_ho`: a register with another scale; `wiS`: the two numbers with their new scales; `sC C t`: the constants with `M / t`, that is `D0 t`, `D1 t`; **`jC_sC`**: `jC (sC C t) = t ^ 2 jC C`;
* `fcN`: the constants of a chart (`K40W.Flt.fcG`); `polN`: the polynomials (`polF`); `folK`, **`folN`**: the test; **`folN_ok`**: the statement of `folF_ok`;
* `setS z`: the set of tests of `K40W.setG` with `folN` for the number 32; **`setS_ok`**.
-/

namespace SCLK.V3

open PT PT.L35 PT.T1b K40F K40COV K40W K40W.Flt K40SZ

variable {A : Type}

/-! ## scales -/

/-- a register read with another scale -/
theorem reF_ho {μ : ℕ → ℂ} {x : FR} {z : ℂ} (h : Ho μ x z) (q : ℕ) : Ho μ (reF x q) (z * 2 ^ x.q / 2 ^ q) := by
  intro p
  obtain ⟨r, w⟩ := h p
  refine ⟨r.cast ?_, w⟩
  have : (2 : ℂ) ^ q ≠ 0 := pow_ne_zero _ two_ne_zero
  show z * 2 ^ x.q / 2 ^ q * 2 ^ q = z * 2 ^ x.q
  rw [div_mul_cancel₀ _ this]

theorem nzS_ho {x : FR} {K : Bool → Option A} {r : A} (h : nzS x K = some r) : ∃ b : Bool, K b = some r ∧ (b = true → ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {a : ℂ}, Ho μ x a → a ≠ 0) := by
  unfold nzS at h
  obtain ⟨b, h, H⟩ := nzH h
  refine ⟨b, h, fun hb μ hμ a ha h0 => H hb hμ (reF_ho ha 32) ?_⟩
  rw [h0, zero_mul, zero_div]

/-- the smaller scale of `D0`, `D1` -/
def dQ (c : Fin 6) (R : MR2) : ℕ := bsel (Nat.ble (sD0 c R).q (sD1 c R).q) (sD0 c R).q (sD1 c R).q
theorem dQ_le0 (c : Fin 6) (R : MR2) : dQ c R ≤ (sD0 c R).q := by
  unfold dQ
  cases h : Nat.ble (sD0 c R).q (sD1 c R).q with
  | true => exact le_rfl
  | false =>
    rw [bsel_f]
    have : ¬ (sD0 c R).q ≤ (sD1 c R).q := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; exact absurd h (by simp)
    omega
theorem dQ_le1 (c : Fin 6) (R : MR2) : dQ c R ≤ (sD1 c R).q := by
  unfold dQ
  cases h : Nat.ble (sD0 c R).q (sD1 c R).q with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact le_rfl

/-- the common factor -/
noncomputable def tS (c : Fin 6) (R : MR2) : ℂ := 2 ^ dQ c R / 2 ^ 31
theorem tS_ne (c : Fin 6) (R : MR2) : tS c R ≠ 0 := div_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero)

/-- `D0`, `D1` with the sizes about 1 (the larger one) -/
def wiS (c : Fin 6) (R : MR2) (K : FR → FR → Option A) : Option A :=
  frc (dQ c R) fun m => frc (Nat.sub (Nat.add (sD0 c R).q (nat_lit 31)) m) fun p => frc (Nat.sub (Nat.add (sD1 c R).q (nat_lit 31)) m) fun q => K (reF (sD0 c R) p) (reF (sD1 c R) q)

theorem sc_eq {m q : ℕ} (h : m ≤ q) (z : ℂ) : z * 2 ^ q / 2 ^ (Nat.sub (Nat.add q 31) m) = z * (2 ^ m / 2 ^ 31) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : Nat.sub (Nat.add (m + k) 31) m = k + 31 := by show m + k + 31 - m = k + 31; omega
  rw [e, pow_add, pow_add]
  have h1 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : (2 : ℂ) ^ 31 ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

theorem wiS_ok {c : Fin 6} {R : MR2} {K : FR → FR → Option A} {r : A} (h : wiS c R K = some r) : ∃ D0 D1 : FR, K D0 D1 = some r ∧ ∀ {μ : ℕ → ℂ} {a b : ℂ}, Ho μ (sD0 c R) a → Ho μ (sD1 c R) b → Ho μ D0 (a * tS c R) ∧ Ho μ D1 (b * tS c R) := by
  unfold wiS at h
  rw [frc_eq, frc_eq, frc_eq] at h
  exact ⟨_, _, h, fun ha hb => ⟨(reF_ho ha _).cg (sc_eq (dQ_le0 c R) _), (reF_ho hb _).cg (sc_eq (dQ_le1 c R) _)⟩⟩

/-! ## the constants with another `M` -/

/-- the constants with `D0 t`, `D1 t` in place of `D0`, `D1` -/
noncomputable def sC (C : CC) (t : ℂ) : CC := { C with M := C.M * t⁻¹ }
theorem D0_sC (C : CC) (t : ℂ) : (sC C t).D0 = C.D0 * t := by
  show -(C.mq * C.Aq * C.wp / (C.M * t⁻¹ * (C.Ap * C.Aq * C.Aj))) = -(C.mq * C.Aq * C.wp / (C.M * (C.Ap * C.Aq * C.Aj))) * t
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring
theorem D1_sC (C : CC) (t : ℂ) : (sC C t).D1 = C.D1 * t := by
  show -(C.mp * C.Ap * C.wq / (C.M * t⁻¹ * (C.Ap * C.Aq * C.Aj))) = -(C.mp * C.Ap * C.wq / (C.M * (C.Ap * C.Aq * C.Aj))) * t
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- the relation along a direction, all numbers times `t` -/
theorem rdV_t (B Bq Bj u v hp hq hj t : ℂ) (E E' : DV) (h1 : E'.B1 = E.B1 * t) (h2 : E'.Bq1 = E.Bq1 * t) (h3 : E'.Bj1 = E.Bj1 * t) (h4 : E'.ku = E.ku * t) (h5 : E'.kv = E.kv * t) (h6 : E'.lp = E.lp * t) (h7 : E'.lq = E.lq * t) (h8 : E'.lj = E.lj * t) :
    rdV B Bq Bj u v hp hq hj E' = t * rdV B Bq Bj u v hp hq hj E := by
  unfold rdV; rw [h1, h2, h3, h4, h5, h6, h7, h8]; ring
/-- the light mass along a direction: the numbers times `t`, the denominator times `s` -/
theorem fdV_t (B g D u v hq hj t s : ℂ) (E E' : DV) (h1 : E'.B1 = E.B1 * t) (h2 : E'.g1 = E.g1 * t) (h3 : E'.D1 = E.D1 * (s * t)) (h4 : E'.ku = E.ku * t) (h5 : E'.kv = E.kv * t) (h7 : E'.lq = E.lq * t) (h8 : E'.lj = E.lj * t) :
    fdV B g (D * s) u v hq hj E' = s * t * fdV B g D u v hq hj E := by
  unfold fdV; rw [h1, h2, h3, h4, h5, h7, h8]; ring

/-- **the fold number is homogeneous in `(D0, D1)`** -/
theorem jC_sC (C : CC) (t δp δq δj lap laq laj u v hp hq hj : ℂ) : jC (sC C t) δp δq δj lap laq laj u v hp hq hj = t ^ 2 * jC C δp δq δj lap laq laj u v hp hq hj := by
  have eD : (sC C t).D0 - (sC C t).D1 * u ^ 3 = (C.D0 - C.D1 * u ^ 3) * t := by rw [D0_sC, D1_sC]; ring
  have r1 := rdV_t (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) (C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) u v hp hq hj 1 (C.E1 δp δq δj lap laq laj u v) ((sC C t).E1 δp δq δj lap laq laj u v)
    (by rw [mul_one]; rfl) (by rw [mul_one]; rfl) (by rw [mul_one]; rfl) (by rw [mul_one]; rfl) (by rw [mul_one]; rfl) (by rw [mul_one]; rfl) (by rw [mul_one]; rfl) (by rw [mul_one]; rfl)
  have f1 := fdV_t (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (gO C.Ap C.Aq C.Aj u v) (C.D0 - C.D1 * u ^ 3) u v hq hj 1 t (C.E1 δp δq δj lap laq laj u v) ((sC C t).E1 δp δq δj lap laq laj u v)
    (by rw [mul_one]; rfl) (by rw [mul_one]; rfl) (by unfold CC.E1 dvG; simp only; rw [D0_sC, D1_sC]; ring) (by rw [mul_one]; rfl) (by rw [mul_one]; rfl) (by rw [mul_one]; rfl) (by rw [mul_one]; rfl)
  have k1 : (-((sC C t).D0 * ((sC C t).mp * (sC C t).Ap) + (sC C t).D1 * ((sC C t).mq * (sC C t).Aq) * u ^ 3)) = -(C.D0 * (C.mp * C.Ap) + C.D1 * (C.mq * C.Aq) * u ^ 3) * t := by
    rw [D0_sC, D1_sC]; show -(C.D0 * t * (C.mp * C.Ap) + C.D1 * t * (C.mq * C.Aq) * u ^ 3) = _; ring
  have k2 : (-((sC C t).D1 * ((sC C t).mq * (sC C t).Aq) * u ^ 3)) = -(C.D1 * (C.mq * C.Aq) * u ^ 3) * t := by
    rw [D1_sC]; show -(C.D1 * t * (C.mq * C.Aq) * u ^ 3) = _; ring
  have r2 := rdV_t (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) (C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) u v hp hq hj t (C.E2 δp δq δj lap laq laj u v) ((sC C t).E2 δp δq δj lap laq laj u v)
    (by unfold CC.E2 dvG; simp only; rw [k1, k2]; show C.Ap * C.Aj * _ * v ^ 2 - C.Ap * C.Aq * _ * u ^ 2 = _; ring) (by unfold CC.E2 dvG; simp only; rw [k2]; show C.Ap * C.Aq * _ - C.Aq * C.Aj * _ * v ^ 2 = _; ring)
    (by unfold CC.E2 dvG; simp only; rw [k1]; show C.Aq * C.Aj * _ * u ^ 2 - C.Ap * C.Aj * _ = _; ring) (by unfold CC.E2 dvG; simp only; rw [k1]) (by unfold CC.E2 dvG; simp only; rw [k2])
    (by unfold CC.E2 dvG; simp only; rw [k1, k2]; ring) (by unfold CC.E2 dvG; simp only; rw [k2]; ring) (by unfold CC.E2 dvG; simp only; rw [k1]; ring)
  have f2 := fdV_t (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (gO C.Ap C.Aq C.Aj u v) (C.D0 - C.D1 * u ^ 3) u v hq hj t t (C.E2 δp δq δj lap laq laj u v) ((sC C t).E2 δp δq δj lap laq laj u v)
    (by unfold CC.E2 dvG; simp only; rw [k1, k2]; show C.Ap * C.Aj * _ * v ^ 2 - C.Ap * C.Aq * _ * u ^ 2 = _; ring)
    (by unfold CC.E2 dvG; simp only; rw [k1, k2]; show (_ * (_ * C.Aq - _ * C.Aj) + 2 * _ * (C.Aq - C.Aj)) * _ + (_ * (_ * C.Aj - _ * C.Ap) + 2 * _ * (C.Aj - C.Ap)) * _ + (_ * (_ * C.Ap - _ * C.Aq) + 2 * _ * (C.Ap - C.Aq)) * _ = _; ring)
    (by unfold CC.E2 dvG; simp only; rw [k1, D0_sC, D1_sC]; ring) (by unfold CC.E2 dvG; simp only; rw [k1]) (by unfold CC.E2 dvG; simp only; rw [k2])
    (by unfold CC.E2 dvG; simp only; rw [k2]; ring) (by unfold CC.E2 dvG; simp only; rw [k1]; ring)
  show rdV (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) (C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) u v hp hq hj ((sC C t).E1 δp δq δj lap laq laj u v) *
      fdV (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (gO C.Ap C.Aq C.Aj u v) ((sC C t).D0 - (sC C t).D1 * u ^ 3) u v hq hj ((sC C t).E2 δp δq δj lap laq laj u v) -
    rdV (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) (C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) u v hp hq hj ((sC C t).E2 δp δq δj lap laq laj u v) *
      fdV (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (gO C.Ap C.Aq C.Aj u v) ((sC C t).D0 - (sC C t).D1 * u ^ 3) u v hq hj ((sC C t).E1 δp δq δj lap laq laj u v) = t ^ 2 * jC C δp δq δj lap laq laj u v hp hq hj
  rw [eD, r1, f1, r2, f2]
  unfold jC jG
  ring

/-! ## the constants of a chart -/

/-- as `K40W.Flt.fcG`, with the two numbers of `wiS` -/
def fcN (c : Fin 6) (R : MR2) (F : FB) (K : FC → Option A) : Option A :=
  wiS c R fun D0 D1 => fcA (oP c zeF F.d2 F.d3) (oQ c zeF F.d2 F.d3) (oJ c zeF F.d2 F.d3) fun k1 k2 a6 b6 e6 t1 t2 p3 => fcB (sP1 c R) (sP2 c R) (sP3 c R) D0 D1 a6 b6 e6 t1 t2 p3 fun P1s P2s P3v P3u P2d P1d D0d D1s =>
    fcD (oP c zeF F.y1 F.x1) (oQ c zeF F.y1 F.x1) (oJ c zeF F.y1 F.x1) (sap c R) (saq c R) (saj c R) t1 t2 fun aps aqs ajs => smF 9 (oP c F.g1 F.g2 F.g3) fun lp => smF 9 (oQ c F.g1 F.g2 F.g3) fun lq => smF 9 (oJ c F.g1 F.g2 F.g3) fun lj =>
      mulF D1 (snq c R) fun U1 => mulF D0 (snp c R) fun W0 => smF 2 (sP1 c R) fun P1t => smF 2 (sP2 c R) fun P2t => smF 2 (sP3 c R) fun P3t => smF 3 D1 fun D1t => smF 2 (sap c R) fun apt => smF 2 (saq c R) fun aqt => smF 2 (saj c R) fun ajt =>
        K ⟨P1s, P2s, P3v, P3u, P2d, P1d, D0d, D1s, aps, aqs, ajs, lp, lq, lj, k1, k2, U1, W0, P1t, P2t, P3t, D1t, apt, aqt, ajt⟩

theorem fcN_ok {c : Fin 6} {R : MR2} {F : FB} {K : FC → Option A} {r : A} (h : fcN c R F K = some r) : ∃ G : FC, K G = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 δ2 δ3 la1 la2 la3 : ℂ},
    R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3 → FS x y A2 A3 δ2 δ3 la1 la2 la3 → F.Ok μ x y δ2 δ3 la1 la2 la3 →
      G.Ok μ (sC (ccOf c x y w2 w3 z2 z3 A2 A3) (tS c R)) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3) := by
  unfold fcN at h
  obtain ⟨D0, D1, h, H0⟩ := wiS_ok h
  obtain ⟨k1, k2, a6, b6, e6, t1, t2, p3, h, H1⟩ := fcA_ok h
  obtain ⟨P1s, P2s, P3v, P3u, P2d, P1d, D0d, D1s, h, H2⟩ := fcB_ok h
  obtain ⟨aps, aqs, ajs, h, H3⟩ := fcD_ok h
  obtain ⟨lp, h, H4⟩ := smH h
  obtain ⟨lq, h, H5⟩ := smH h
  obtain ⟨lj, h, H6⟩ := smH h
  obtain ⟨U1, h, H7⟩ := mulH h
  obtain ⟨W0, h, H8⟩ := mulH h
  obtain ⟨P1t, h, H9⟩ := smH h
  obtain ⟨P2t, h, H10⟩ := smH h
  obtain ⟨P3t, h, H11⟩ := smH h
  obtain ⟨D1t, h, H12⟩ := smH h
  obtain ⟨apt, h, H13⟩ := smH h
  obtain ⟨aqt, h, H14⟩ := smH h
  obtain ⟨ajt, h, H15⟩ := smH h
  refine ⟨_, h, fun {μ} hμ {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 δ2 δ3 la1 la2 la3} V S O => ?_⟩
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  obtain ⟨o1, o2, o3⟩ := oH (zeH hμ) O.d2 O.d3 c
  obtain ⟨y1, y2, y3⟩ := oH (zeH hμ) O.y1 O.x1 c
  obtain ⟨e1, e2, e3⟩ := S.der c
  rw [e1] at y1; rw [e2] at y2; rw [e3] at y3
  obtain ⟨g1, g2, g3⟩ := oH O.g1 O.g2 O.g3 c
  have p1 := sP1_ok hU V c
  have p2 := sP2_ok hU V c
  have p3' := sP3_ok hU V c
  obtain ⟨d0', d1'⟩ := H0 (sD0_ok hU V c) (sD1_ok hU V c)
  have d0 : Ho μ D0 (sC (ccOf c x y w2 w3 z2 z3 A2 A3) (tS c R)).D0 := d0'.cg (D0_sC (ccOf c x y w2 w3 z2 z3 A2 A3) (tS c R)).symm
  have d1 : Ho μ D1 (sC (ccOf c x y w2 w3 z2 z3 A2 A3) (tS c R)).D1 := d1'.cg (D1_sC (ccOf c x y w2 w3 z2 z3 A2 A3) (tS c R)).symm
  have a1 := sap_ok hU V c
  have a2 := saq_ok hU V c
  have a3 := saj_ok hU V c
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := H1 hμ o1 o2 o3
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := H2 hμ p1 p2 p3' d0 d1 i3 i4 i5 i6 i7 i8
  obtain ⟨q1, q2, q3⟩ := H3 hμ y1 y2 y3 a1 a2 a3 i6 i7
  exact ⟨j1, j2, j3, j4, j5, j6, j7, j8, q1, q2, q3, H4 hμ g1, H5 hμ g2, H6 hμ g3, i1, i2, H7 hμ d1 (snq_ok hU V c), H8 hμ d0 (snp_ok hU V c), H9 hμ p1, H10 hμ p2, H11 hμ p3', H12 hμ d1, H13 hμ a1, H14 hμ a2, H15 hμ a3⟩

/-! ## the polynomials of a node -/

/-- as `K40W.Flt.polF`, with given numbers `D0`, `D1` -/
def polN (c : Fin 6) (R : MR2) (D0 D1 : FR) (N : NR) (K : PR → Option A) : Option A :=
  plA N fun tp tq tj Tq Tj => plB (sP1 c R) (sP2 c R) (sP3 c R) (sap c R) (saq c R) (saj c R) D0 D1 N fun w B Bq Bj g D BD gBD => plC N fun ip vq uj => K ⟨tp, tq, tj, Tq, Tj, w, B, Bq, Bj, g, D, BD, gBD, ip, vq, uj⟩

theorem polN_ok {c : Fin 6} {R : MR2} {D0 D1 : FR} {N : NR} {K : PR → Option A} {r : A} (h : polN c R D0 D1 N K = some r) : ∃ P : PR, K P = some r ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 u v hp hq hj t : ℂ},
    R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3 → Ho μ D0 (sC (ccOf c x y w2 w3 z2 z3 A2 A3) t).D0 → Ho μ D1 (sC (ccOf c x y w2 w3 z2 z3 A2 A3) t).D1 →
      N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj) → P.Ok μ (sC (ccOf c x y w2 w3 z2 z3 A2 A3) t) u v hp hq hj := by
  unfold polN plA plB plC at h
  obtain ⟨_, h, A1⟩ := mulH h
  obtain ⟨_, h, A2⟩ := mulH h
  obtain ⟨_, h, A3⟩ := mulH h
  obtain ⟨_, h, A4⟩ := mulH h
  obtain ⟨_, h, A5⟩ := mulH h
  obtain ⟨_, h, A6⟩ := mulH h
  obtain ⟨_, h, B1⟩ := mulH h
  obtain ⟨_, h, B2⟩ := mulH h
  obtain ⟨_, h, B3⟩ := subH h
  obtain ⟨_, h, B4⟩ := mulH h
  obtain ⟨_, h, B5⟩ := subH h
  obtain ⟨_, h, B6⟩ := mulH h
  obtain ⟨_, h, B7⟩ := subH h
  obtain ⟨_, h, B8⟩ := mulH h
  obtain ⟨_, h, B9⟩ := mulH h
  obtain ⟨_, h, B10⟩ := mulH h
  obtain ⟨_, h, B11⟩ := mulH h
  obtain ⟨_, h, B12⟩ := addH h
  obtain ⟨_, h, B13⟩ := addH h
  obtain ⟨_, h, B14⟩ := mulH h
  obtain ⟨_, h, B15⟩ := subH h
  obtain ⟨_, h, B16⟩ := mulH h
  obtain ⟨_, h, B17⟩ := mulH h
  obtain ⟨_, h, C1⟩ := subH h
  obtain ⟨_, h, C2⟩ := invH h
  obtain ⟨_, h, C3⟩ := subH h
  obtain ⟨_, h, C4⟩ := invH h
  obtain ⟨_, h, C5⟩ := subH h
  obtain ⟨_, h, C6⟩ := invH h
  obtain ⟨_, h, C7⟩ := mulH h
  obtain ⟨_, h, C8⟩ := mulH h
  refine ⟨_, h, fun {μ} hμ {x y w2 w3 z2 z3 a2 a3 α1 α2 α3 u v hp hq hj t} V d0 d1 O => ?_⟩
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  have o1 : Ho μ N.u u := O.u
  have o2 : Ho μ N.v v := O.v
  have o3 : Ho μ N.u2 (u ^ 2) := O.u2
  have o4 : Ho μ N.v2 (v ^ 2) := O.v2
  have o5 : Ho μ N.u3 (u ^ 3) := O.u3
  have o6 : Ho μ N.hp hp := O.hp
  have o7 : Ho μ N.hq hq := O.hq
  have o8 : Ho μ N.hj hj := O.hj
  have p1 := sP1_ok hU V c
  have p2 := sP2_ok hU V c
  have p3 := sP3_ok hU V c
  have k3 := B3 hμ (B1 hμ p1 o4) (B2 hμ p2 o3)
  have k8 := B8 hμ o3 o4
  have k13 := B13 hμ (B12 hμ (B9 hμ (sap_ok hU V c) k8) (B10 hμ (saq_ok hU V c) o4)) (B11 hμ (saj_ok hU V c) o3)
  have k15 := B15 hμ d0 (B14 hμ d1 o5)
  have k16 := B16 hμ k3 k15
  exact ⟨A2 hμ o1 (A1 hμ o2 o6), A3 hμ o2 o7, A4 hμ o1 o8, A5 hμ o4 (A3 hμ o2 o7), A6 hμ o3 (A4 hμ o1 o8), k8, k3, B5 hμ p2 (B4 hμ p3 o4), B7 hμ (B6 hμ p3 o3) p1, k13, k15, k16, B17 hμ k13 k16,
    (C2 hμ (C1 hμ o4 o3)).2, C7 hμ o4 (C4 hμ (C3 hμ (oneH hμ) o4)).2, C8 hμ o3 (C6 hμ (C5 hμ o3 (oneH hμ))).2⟩

/-! ## the test -/

/-- the digit of the unknown (place 43, 80 bits) in a digit word, moved by `2 ^ 79` -/
def dgU (a : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.add a BB) (nat_lit 3440)) (nat_lit 0xffffffffffffffffffff)
/-- its positive and its negative part -/
def dgP (a : ℕ) : ℕ := Nat.sub (dgU a) (nat_lit 0x80000000000000000000)
def dgN (a : ℕ) : ℕ := Nat.sub (nat_lit 0x80000000000000000000) (dgU a)

/-- `j - l r` with `l` = quotient of the digits of the unknown (`K40CN.PB.shJ` of part B): the first order in the unknown drops out; no property of `l` is used -/
def shJ (j r : FR) (K : FR → Option A) : Option A :=
  frc (dgP j.a) fun p1 => frc (dgN j.a) fun n1 => frc (dgP j.b) fun p2 => frc (dgN j.b) fun n2 => frc (dgP r.a) fun u1 => frc (dgN r.a) fun v1 => frc (dgP r.b) fun u2 => frc (dgN r.b) fun v2 =>
  frc (Nat.add (Nat.add (Nat.mul p1 u1) (Nat.mul n1 v1)) (Nat.add (Nat.mul p2 u2) (Nat.mul n2 v2))) fun x1 => frc (Nat.add (Nat.add (Nat.mul p1 v1) (Nat.mul n1 u1)) (Nat.add (Nat.mul p2 v2) (Nat.mul n2 u2))) fun x2 =>
  frc (Nat.add (Nat.add (Nat.mul p2 u1) (Nat.mul n2 v1)) (Nat.add (Nat.mul p1 v2) (Nat.mul n1 u2))) fun y1 => frc (Nat.add (Nat.add (Nat.mul p2 v1) (Nat.mul n2 u1)) (Nat.add (Nat.mul p1 u2) (Nat.mul n1 v2))) fun y2 =>
  frc (Nat.succ (Nat.shiftLeft (Nat.add (Nat.mul (Nat.add u1 v1) (Nat.add u1 v1)) (Nat.mul (Nat.add u2 v2) (Nat.add u2 v2))) j.q)) fun d =>
  frc (Nat.sub x1 x2) fun a1 => frc (Nat.sub x2 x1) fun a2 => frc (Nat.sub y1 y2) fun b1 => frc (Nat.sub y2 y1) fun b2 =>
  frc (Nat.sub (nat_lit 29) (Nat.log2 (Nat.succ (Nat.div (Nat.shiftLeft (Nat.add (Nat.add a1 a2) (Nat.add b1 b2)) r.q) d)))) fun s => frc (Nat.add r.q s) fun h =>
  cstF (Nat.div (Nat.shiftLeft a1 h) d) (Nat.div (Nat.shiftLeft a2 h) d) (Nat.div (Nat.shiftLeft b1 h) d) (Nat.div (Nat.shiftLeft b2 h) d) s fun l => mulF l r fun p => K40G.subG j p K

theorem frc_ex {n : ℕ} {k : ℕ → Option A} {t : A} (h : frc n k = some t) : ∃ m, k m = some t := ⟨n, h⟩

theorem shJ_ok {j r : FR} {K : FR → Option A} {t : A} (h : shJ j r K = some t) : ∃ z : FR, K z = some t ∧ ∀ {μ : ℕ → ℂ}, Mo L35.y μ → ∀ {J : ℂ}, Ho μ j J → Ho μ r 0 → Ho μ z J := by
  unfold shJ at h
  obtain ⟨m0, h⟩ := frc_ex h
  obtain ⟨m1, h⟩ := frc_ex h
  obtain ⟨m2, h⟩ := frc_ex h
  obtain ⟨m3, h⟩ := frc_ex h
  obtain ⟨m4, h⟩ := frc_ex h
  obtain ⟨m5, h⟩ := frc_ex h
  obtain ⟨m6, h⟩ := frc_ex h
  obtain ⟨m7, h⟩ := frc_ex h
  obtain ⟨m8, h⟩ := frc_ex h
  obtain ⟨m9, h⟩ := frc_ex h
  obtain ⟨m10, h⟩ := frc_ex h
  obtain ⟨m11, h⟩ := frc_ex h
  obtain ⟨m12, h⟩ := frc_ex h
  obtain ⟨m13, h⟩ := frc_ex h
  obtain ⟨m14, h⟩ := frc_ex h
  obtain ⟨m15, h⟩ := frc_ex h
  obtain ⟨m16, h⟩ := frc_ex h
  obtain ⟨m17, h⟩ := frc_ex h
  obtain ⟨m18, h⟩ := frc_ex h
  obtain ⟨l, h, H1⟩ := cstF_ok h
  obtain ⟨p, h, H2⟩ := mulF_ok h
  obtain ⟨z, h, H3⟩ := K40G.subG_ok h
  refine ⟨z, h, fun {μ} hμ {J} hj hr => ?_⟩
  have g2 := H2 (fun _ : Unit => μ) (fun _ => hμ) _ _ (H1 (fun _ : Unit => μ) (fun _ => hμ)) hr
  have g3 := H3 (fun _ : Unit => μ) (fun _ => hμ) _ _ hj g2
  exact g3.congr fun _ => by rw [mul_zero, sub_zero]

/-- one class: the fold number, or the fold number minus a multiple of the relation, is not 0 (`none`: no register) -/
def folK1 (s2 s3 : Bool) (r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 : FR) : Option Bool :=
  pmF s2 p1 q1 fun a => pmF s3 a j1 fun R1 => pmF s2 p2 q2 fun a => pmF s3 a j2 fun R2 => pmF (s2 == s3) fj1 (ngF fq1) fun F1 => pmF (s2 == s3) fj2 (ngF fq2) fun F2 =>
    mulF R1 F2 fun a => mulF R2 F1 fun b => subF a b fun J => nzS J fun b => bsel b (some true) (pmF s2 r0 r1 fun a => pmF s3 a r2 fun r => shJ (reF J (nat_lit 32)) r fun z => nzS z fun b => some b)

theorem folK1_ok {s2 s3 : Bool} {r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 : FR} (h : folK1 s2 s3 r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 = some true) : ∀ {μ : ℕ → ℂ}, Mo L35.y μ →
    ∀ {x0 x1 x2 a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : ℂ}, Ho μ r0 x0 → Ho μ r1 x1 → Ho μ r2 x2 → Ho μ p1 a1 → Ho μ q1 b1 → Ho μ j1 c1 → Ho μ fj1 d1 → Ho μ fq1 e1 → Ho μ p2 a2 → Ho μ q2 b2 → Ho μ j2 c2 → Ho μ fj2 d2 → Ho μ fq2 e2 →
      (a1 + sgn s2 * b1 + sgn s3 * c1) * (sgn s3 * d2 - sgn s2 * e2) - (a2 + sgn s2 * b2 + sgn s3 * c2) * (sgn s3 * d1 - sgn s2 * e1) ≠ 0 ∨ x0 + sgn s2 * x1 + sgn s3 * x2 ≠ 0 := by
  unfold folK1 at h
  obtain ⟨_, h, A1⟩ := pmH h
  obtain ⟨_, h, A2⟩ := pmH h
  obtain ⟨_, h, A3⟩ := pmH h
  obtain ⟨_, h, A4⟩ := pmH h
  obtain ⟨_, h, A5⟩ := pmH h
  obtain ⟨_, h, A6⟩ := pmH h
  obtain ⟨_, h, A7⟩ := mulH h
  obtain ⟨_, h, A8⟩ := mulH h
  obtain ⟨J, h, A9⟩ := subH h
  obtain ⟨b, h, A10⟩ := nzS_ho h
  intro μ hμ x0 x1 x2 a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 g0 g1 g2 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
  have hJ := A9 hμ (A7 hμ (A2 hμ (A1 hμ k1 k2) k3) (A6 hμ k9 (ngH hμ k10))) (A8 hμ (A4 hμ (A3 hμ k6 k7) k8) (A5 hμ k4 (ngH hμ k5)))
  have e : sgn (s2 == s3) = sgn s2 * sgn s3 := (sgn_mul s2 s3).symm
  have sq := sgn_sq s3
  -- the number in the register is the determinant times the sign of `s3`
  have dt : (a1 + sgn s2 * b1 + sgn s3 * c1) * (sgn s3 * d2 - sgn s2 * e2) - (a2 + sgn s2 * b2 + sgn s3 * c2) * (sgn s3 * d1 - sgn s2 * e1) = 0 →
      (a1 + sgn s2 * b1 + sgn s3 * c1) * (d2 + sgn (s2 == s3) * -e2) - (a2 + sgn s2 * b2 + sgn s3 * c2) * (d1 + sgn (s2 == s3) * -e1) = 0 := fun h0 => by
    rw [e]
    linear_combination sgn s3 * h0 - ((a1 + sgn s2 * b1 + sgn s3 * c1) * d2 - (a2 + sgn s2 * b2 + sgn s3 * c2) * d1) * sq
  cases b with
  | true => exact Or.inl fun h0 => A10 rfl hμ hJ (dt h0)
  | false =>
    rw [bsel_f] at h
    obtain ⟨_, h, B1⟩ := pmH h
    obtain ⟨r, h, B2⟩ := pmH h
    obtain ⟨z, h, B3⟩ := shJ_ok h
    obtain ⟨b, h, B4⟩ := nzS_ho h
    rw [Option.some.injEq] at h
    by_cases hr : x0 + sgn s2 * x1 + sgn s3 * x2 = 0
    · refine Or.inl fun h0 => ?_
      refine B4 h hμ (B3 hμ (reF_ho hJ 32) ((B2 hμ (B1 hμ g0 g1) g2).cg hr)) ?_
      rw [dt h0, zero_mul, zero_div]
    · exact Or.inr hr

/-- one class; a class without a register is alive -/
def folK (s s2 s3 : Bool) (r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 : FR) (K : Bool → Option A) : Option A :=
  bsel s (K false) (match folK1 s2 s3 r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 with
    | none => K false
    | some b => K b)

theorem folK_ok {s s2 s3 : Bool} {r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 : FR} {K : Bool → Option A} {r : A} (h : folK s s2 s3 r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 K = some r) : ∃ b : Bool, K b = some r ∧ (b = true → ∀ {μ : ℕ → ℂ}, Mo L35.y μ →
    ∀ {x0 x1 x2 a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : ℂ}, Ho μ r0 x0 → Ho μ r1 x1 → Ho μ r2 x2 → Ho μ p1 a1 → Ho μ q1 b1 → Ho μ j1 c1 → Ho μ fj1 d1 → Ho μ fq1 e1 → Ho μ p2 a2 → Ho μ q2 b2 → Ho μ j2 c2 → Ho μ fj2 d2 → Ho μ fq2 e2 →
      (a1 + sgn s2 * b1 + sgn s3 * c1) * (sgn s3 * d2 - sgn s2 * e2) - (a2 + sgn s2 * b2 + sgn s3 * c2) * (sgn s3 * d1 - sgn s2 * e1) ≠ 0 ∨ x0 + sgn s2 * x1 + sgn s3 * x2 ≠ 0) := by
  unfold folK at h
  cases s with
  | true => rw [bsel_t] at h; exact ⟨false, h, fun h0 => absurd h0 (by simp)⟩
  | false =>
    rw [bsel_f] at h
    cases c : folK1 s2 s3 r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 with
    | none => rw [c] at h; exact ⟨false, h, fun h0 => absurd h0 (by simp)⟩
    | some b => rw [c] at h; exact ⟨b, h, fun hb => folK1_ok (by rw [c, hb])⟩

/-- **the fold test for constants of any size**; `d` = classes that are dead already -/
def folN (c : Fin 6) (R : MR2) (F : FC) (d : ℕ) (N : NR) : Option ℕ :=
  wiS c R fun D0 D1 => polN c R D0 D1 N fun P => mulF P.B P.tp fun r0 => mulF P.Bq P.tq fun r1 => mulF P.Bj P.tj fun r2 => dir1F F N P fun d1 => dirF P d1 fun p1 q1 j1 fj1 fq1 => dir2F F N P fun d2 => dirF P d2 fun p2 q2 j2 fj2 fq2 =>
    folK (ddB d 0) true true r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 fun b0 => folK (ddB d 1) false true r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 fun b1 =>
      folK (ddB d 2) true false r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 fun b2 => folK (ddB d 3) false false r0 r1 r2 p1 q1 j1 fj1 fq1 p2 q2 j2 fj2 fq2 fun b3 => some (bits b0 b1 b2 b3)

/-- **the fold test** at a point of a node -/
theorem folN_ok {c : Fin 6} {R : MR2} {F : FC} {d m : ℕ} {N : NR} (h : folN c R F d N = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 u v hp hq hj δp δq δj lap laq laj : ℂ}
    (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) (O : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) (G : F.Ok μ (sC (ccOf c x y w2 w3 z2 z3 A2 A3) (tS c R)) δp δq δj lap laq laj) :
    ∀ i < 4, m.testBit i = true → jC (ccOf c x y w2 w3 z2 z3 A2 A3) δp δq δj lap laq laj u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) ≠ 0 ∨ relV (ccOf c x y w2 w3 z2 z3 A2 A3) u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) ≠ 0 := by
  unfold folN at h
  obtain ⟨D0, D1, h, H0⟩ := wiS_ok h
  obtain ⟨P, h, H1⟩ := polN_ok h
  obtain ⟨r0, h, R0⟩ := mulH h
  obtain ⟨r1, h, R1⟩ := mulH h
  obtain ⟨r2, h, R2⟩ := mulH h
  obtain ⟨d1, h, H2⟩ := dir1F_ok h
  obtain ⟨p1, q1, j1, fj1, fq1, h, H3⟩ := dirF_ok h
  obtain ⟨d2, h, H4⟩ := dir2F_ok h
  obtain ⟨p2, q2, j2, fj2, fq2, h, H5⟩ := dirF_ok h
  obtain ⟨b0, h, B0⟩ := folK_ok h
  obtain ⟨b1, h, B1⟩ := folK_ok h
  obtain ⟨b2, h, B2⟩ := folK_ok h
  obtain ⟨b3, h, B3⟩ := folK_ok h
  rw [Option.some.injEq] at h
  obtain ⟨t0, t1, t2, t3⟩ := bits_ok b0 b1 b2 b3
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  obtain ⟨d0', d1'⟩ := H0 (sD0_ok hU V c) (sD1_ok hU V c)
  have Q := H1 hμ (t := tS c R) V (d0'.cg (D0_sC (ccOf c x y w2 w3 z2 z3 A2 A3) (tS c R)).symm) (d1'.cg (D1_sC (ccOf c x y w2 w3 z2 z3 A2 A3) (tS c R)).symm) O
  have g0 := R0 hμ Q.B Q.tp
  have g1 := R1 hμ Q.Bq Q.tq
  have g2 := R2 hμ Q.Bj Q.tj
  obtain ⟨k1, k2, k3, k4, k5⟩ := H3 hμ Q (H2 hμ G O Q)
  obtain ⟨l1, l2, l3, l4, l5⟩ := H5 hμ Q (H4 hμ G O Q)
  rw [← h]
  generalize hC : ccOf c x y w2 w3 z2 z3 A2 A3 = C at *
  -- the determinant and the relation of a class from their parts
  have key {t t' : ℂ} (e e' : ℂ) (s2 s3 : Bool) (h2 : e = sgn s2) (h3 : e' = sgn s3) (H : t ≠ 0 ∨ t' ≠ 0) (he : jC (sC C (tS c R)) δp δq δj lap laq laj u v hp (sgn s2 * hq) (sgn s3 * hj) = t) (hr : relV C u v hp (sgn s2 * hq) (sgn s3 * hj) = t') :
      jC C δp δq δj lap laq laj u v hp (e * hq) (e' * hj) ≠ 0 ∨ relV C u v hp (e * hq) (e' * hj) ≠ 0 := by
    rw [h2, h3]
    refine H.imp (fun H h0 => ?_) (fun H => by rw [hr]; exact H)
    rw [jC_sC, h0, mul_zero] at he; exact H he.symm
  have s0 : T2c.e2 0 = sgn true ∧ T2c.e3 0 = sgn true ∧ T2c.e2 1 = sgn false ∧ T2c.e3 1 = sgn true ∧ T2c.e2 2 = sgn true ∧ T2c.e3 2 = sgn false ∧ T2c.e2 3 = sgn false ∧ T2c.e3 3 = sgn false := by
    unfold T2c.e2 T2c.e3 K40W.sgn; norm_num
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := s0
  refine T2c.lt4 ?_ ?_ ?_ ?_
  · intro hi; rw [t0] at hi
    exact key _ _ true true u1 u2 (B0 hi hμ g0 g1 g2 k1 k2 k3 k4 k5 l1 l2 l3 l4 l5) (by unfold jC jG rdV fdV fjV fqV; ring) (by show C.Ap * (C.Aj * v ^ 2 - C.Aq * u ^ 2) * (u * v) * hp + _ + _ = (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) * _ + K40W.sgn _ * ((C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * _) + K40W.sgn _ * ((C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * _); ring)
  · intro hi; rw [t1] at hi
    exact key _ _ false true u3 u4 (B1 hi hμ g0 g1 g2 k1 k2 k3 k4 k5 l1 l2 l3 l4 l5) (by unfold jC jG rdV fdV fjV fqV; ring) (by show C.Ap * (C.Aj * v ^ 2 - C.Aq * u ^ 2) * (u * v) * hp + _ + _ = (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) * _ + K40W.sgn _ * ((C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * _) + K40W.sgn _ * ((C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * _); ring)
  · intro hi; rw [t2] at hi
    exact key _ _ true false u5 u6 (B2 hi hμ g0 g1 g2 k1 k2 k3 k4 k5 l1 l2 l3 l4 l5) (by unfold jC jG rdV fdV fjV fqV; ring) (by show C.Ap * (C.Aj * v ^ 2 - C.Aq * u ^ 2) * (u * v) * hp + _ + _ = (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) * _ + K40W.sgn _ * ((C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * _) + K40W.sgn _ * ((C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * _); ring)
  · intro hi; rw [t3] at hi
    exact key _ _ false false u7 u8 (B3 hi hμ g0 g1 g2 k1 k2 k3 k4 k5 l1 l2 l3 l4 l5) (by unfold jC jG rdV fdV fjV fqV; ring) (by show C.Ap * (C.Aj * v ^ 2 - C.Aq * u ^ 2) * (u * v) * hp + _ + _ = (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) * _ + K40W.sgn _ * ((C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) * _) + K40W.sgn _ * ((C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) * _); ring)

/-! ## the set of tests -/

/-- as `K40W.setG`, the number 32 with `folN` -/
def setS (z : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : FC) (d : ℕ) (N : NR) : Option ℕ :=
  stepF (ddB z 0) (fun d => rkF c R d N) d 0 fun m => stepF (ddB z 1) (fun d => mixA c R H d N) d m fun m => stepF (ddB z 2) (fun d => bigJ c R H d N) d m fun m => stepF (ddB z 3) (fun d => bigQ c R H d N) d m fun m =>
    stepF (ddB z 4) (fun d => bigF c R H d N) d m fun m => stepF (ddB z 5) (fun d => folN c R F d N) d m fun m => some m

section Set

variable {c : Fin 6} {x y g : ℝ} {A2 A3 w2 w3 z2 z3 α1 α2 α3 : ℂ}

/-- **the tests of the set are right**: statement of `K40W.setG_ok` -/
theorem setS_ok {z : ℕ} {R : MR2} {H : HNum} {F : FC} {μ : ℕ → ℂ} (hx : 0 < x) (hy : 0 < y) (hg : 0 ≤ g) (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3)
    (HO : H.Ok (x + y + x * y) (1 + x + y) g) (G : ∃ δ2 δ3 la1 la2 la3 : ℂ, FS (x : ℂ) (y : ℂ) A2 A3 δ2 δ3 la1 la2 la3 ∧ F.Ok μ (sC (ccOf c x y w2 w3 z2 z3 A2 A3) (tS c R)) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3)) :
    FlOk μ (setS z c R H F) (T6 c x y g A2 A3 w2 w3 z2 z3) := by
  intro k N m h u v hp hq hj O nu nv
  unfold setS at h
  obtain ⟨m1, h, H1⟩ := stepF_ok (P := fun i => T6 c x y g A2 A3 w2 w3 z2 z3 u v hp (T2c.e2 i * hq) (T2c.e3 i * hj)) h (fun h1 i hi h2 => Or.inr (rkF_ok h1 hμ V O i hi h2)) (fun i _ hb => absurd hb (by simp))
  obtain ⟨m2, h, H2⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (mixA_ok h1 hμ hpr V O nu nv HO i hi h2))) H1
  obtain ⟨m3, h, H3⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigJ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H2
  obtain ⟨m4, h, H4⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigQ_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H3
  obtain ⟨m5, h, H5⟩ := stepF_ok h (fun h1 i hi h2 => Or.inl (Or.inl (bigF_ok h1 hμ hpr V O nu nv HO (by positivity) (by positivity) hg i hi h2))) H4
  obtain ⟨m6, h, H6⟩ := stepF_ok h (fun h1 i hi h2 => by
    obtain ⟨δ2, δ3, la1, la2, la3, S, G⟩ := G
    exact (folN_ok h1 hμ V O G i hi h2).imp (fun k => Or.inr ⟨δ2, δ3, la1, la2, la3, S, k⟩) id) H5
  rw [Option.some.injEq] at h
  rw [← h]; exact H6

end Set

end SCLK.V3

#print axioms SCLK.V3.jC_sC
#print axioms SCLK.V3.fcN_ok
#print axioms SCLK.V3.folN_ok
#print axioms SCLK.V3.setS_ok

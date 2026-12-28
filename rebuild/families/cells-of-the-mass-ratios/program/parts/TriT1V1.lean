import GBT3.TriBallV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # GBT3.TriT1V1 (gbipbnd7h3Sb, 2026-12-24; input 33b, region A1): THE SECOND KILL `T1P` AT THE THREE ZEROS OF A BOX, BY BALLS OVER THE WHOLE BOX

The six entries `R` of a zero `x = c + s v + s^2 w`, `s^3 = P s + Q`, in three parts `R = e + s o + s^2 p` (`RO3`; unknowns `P`: `roP3`, `Z`: `roZ3`), one disc for all three zeros (`dsk3`: centre of `e`,
radius `3/2 r + w |o| + w^2 |p|`), then famsWrapB1's `FWSG.K.t1_of` (`FWSG.PairT`: mass intervals and ffarGap1's `T1Disc.chk`) as it stands.
* **`t1_three`**: `T1P` at all three zeros (`FWT3.Z3`), whatever is real or complex;  `ka_of_t1` (`FWSG.PairT`) gives `FWSG.X.KA`.  Standard axioms only. -/

namespace GBT3

open Set Filter Topology MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG FWSG.Z FWSG.K C143CORNR.NK.ZeroPart FWT3
open GBC127A1.TP hiding mU RN
open NKTube.DC hiding rowZ
open FFarGap1.T1Disc (Dat chk gN gZ)
open FFarGap1.ZFBoxPhi (RN)
open N3

/-- the numbers of a ball lie near its centre (`sqrt 2 ≤ 3/2`) -/
theorem cen_le {x : Bl} {z : ℂ} (h : x.M z) : ‖z * 2 ^ 64 - (⟨(x.a : ℝ), (x.b : ℝ)⟩ : ℂ)‖ ≤ 3 * (x.r : ℝ) / 2 := by
  obtain ⟨h1, h2⟩ := h
  have r0 : (0 : ℝ) ≤ x.r := Nat.cast_nonneg _
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [Complex.sq_norm, Complex.normSq_apply]
  have e1 : (z * 2 ^ 64 - (⟨(x.a : ℝ), (x.b : ℝ)⟩ : ℂ)).re = z.re * 2 ^ 64 - x.a := by rw [Complex.sub_re, (re64 z).1]
  have e2 : (z * 2 ^ 64 - (⟨(x.a : ℝ), (x.b : ℝ)⟩ : ℂ)).im = z.im * 2 ^ 64 - x.b := by rw [Complex.sub_im, (re64 z).2]
  rw [e1, e2]
  have s1 : (z.re * 2 ^ 64 - x.a) ^ 2 ≤ (x.r : ℝ) ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  have s2 : (z.im * 2 ^ 64 - x.b) ^ 2 ≤ (x.r : ℝ) ^ 2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  nlinarith [sq_nonneg (x.r : ℝ)]

noncomputable section

variable {K : KD} {J : ℕ}

/-- one entry in three parts -/
def Ent3 (R3 : List Bl) (s : ℂ) (q : ℕ) (R : ℂ) : Prop := ∃ z : N3, R = ev s z ∧ MB (g3 R3 (3 * q)) z

/-- the six entries in three parts: places `3 q`, `3 q + 1`, `3 q + 2` of `R3`; `V` holds intermediate balls -/
structure RO3 (K : KD) (J : ℕ) where
  js : List ℕ
  lt : ∀ j ∈ js, j < 10
  t : List Bl → List Bl → List Bl → Bool
  s : ∀ {Y V R3 : List Bl} {y : ℕ → ℂ} {s : ℂ} {u : Fin 10 → ℂ}, t Y V R3 = true → (gB Y 28).M (y 28) → (gB Y 29).M (y 29) → (∀ j ∈ js, MB (xB J Y j) (qx3 (cOf y) (vOf J y) (wOf J y) j)) →
    s ^ 3 = y 28 * s + y 29 → K.Rel (fun j => cOf y j + s * vOf J y j + s ^ 2 * wOf J y j) u → ∀ q < 6, Ent3 R3 s q (RN u q)

/-- the unknowns `P` -/
def roP3 (J : ℕ) : RO3 kP J where
  js := [4, 5, 6, 7, 8, 9]
  lt := by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  t := fun Y _ R3 => (List.range 6).all fun q => bin (xB J Y (4 + q)) (g3 R3 (3 * q))
  s := by
    intro Y V R3 y s u t hP hQ hX hs hr q hq
    have t' := List.all_eq_true.mp t q (List.mem_range.mpr hq)
    have hu : u = uX (fun j => cOf y j + s * vOf J y j + s ^ 2 * wOf J y j) := hr
    subst hu
    refine ⟨qx3 (cOf y) (vOf J y) (wOf J y) (4 + q), ?_, bin_M t' (hX (4 + q) (by interval_cases q <;> simp))⟩
    interval_cases q <;> rfl

/-- all six entries from the six pairs of places -/
theorem six3_of (σ : Equiv.Perm (Fin 4)) {R3 : List Bl} {s : ℂ} {u : Fin 10 → ℂ} (h : ∀ i j : Fin 4, i ≠ j → Ent3 R3 s (px (σ i) (σ j)) (RU u (σ i) (σ j))) : ∀ q < 6, Ent3 R3 s q (RN u q) := by
  have k : ∀ a b : Fin 4, a ≠ b → Ent3 R3 s (px a b) (RN u (px a b)) := fun a b hab => by
    have := h (σ.symm a) (σ.symm b) (fun e => hab (σ.symm.injective e))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    rw [(RN_px u hab).2]; exact this
  intro q hq
  interval_cases q
  · exact k 0 1 (by decide)
  · exact k 0 2 (by decide)
  · exact k 0 3 (by decide)
  · exact k 1 2 (by decide)
  · exact k 1 3 (by decide)
  · exact k 2 3 (by decide)

/-- the unknowns `Z`: places 0 to 2 of `V` hold `s_l^2`; `R = s_l^2 r` for the three pairs without the special body -/
def roZ3 (σ : Equiv.Perm (Fin 4)) (J : ℕ) : RO3 (kZ σ) J where
  js := [3, 4, 5, 6, 7, 8, 9]
  lt := by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  t := fun Y V R3 => bin (bml (gB Y 28) (gB Y 29) (xB J Y 3) (xB J Y 3)) (g3 V 0) &&
    ((bin (bml (gB Y 28) (gB Y 29) (g3 V 0) (xB J Y 4)) (g3 R3 (3 * px (σ 0) (σ 1))) && (bin (bml (gB Y 28) (gB Y 29) (g3 V 0) (xB J Y 5)) (g3 R3 (3 * px (σ 0) (σ 2))) &&
      bin (bml (gB Y 28) (gB Y 29) (g3 V 0) (xB J Y 6)) (g3 R3 (3 * px (σ 1) (σ 2))))) &&
    (bin (xB J Y 7) (g3 R3 (3 * px (σ 0) (σ 3))) && (bin (xB J Y 8) (g3 R3 (3 * px (σ 1) (σ 3))) && bin (xB J Y 9) (g3 R3 (3 * px (σ 2) (σ 3))))))
  s := by
    intro Y V R3 y s u t hP hQ hX hs hr
    simp only [Bool.and_eq_true] at t
    obtain ⟨t3, ⟨t4, t5, t6⟩, t7, t8, t9⟩ := t
    have hr' : Rl (fun j => cOf y j + s * vOf J y j + s ^ 2 * wOf J y j) ((cd0 σ).d u) ((cd0 σ).R u) := hr
    obtain ⟨-, -, -, -, e01, e02, e12, e03, e13, e23⟩ := hr'
    set X : ℕ → N3 := qx3 (cOf y) (vOf J y) (wOf J y) with hXd
    have vX : ∀ j, ev s (X j) = cOf y j + s * vOf J y j + s ^ 2 * wOf J y j := fun j => rfl
    have ms := bin_M t3 (bml_M hP hQ (hX 3 (by simp)) (hX 3 (by simp)))
    have P : ∀ (j : ℕ) (i k : Fin 4), MB (xB J Y j) (X j) → bin (bml (gB Y 28) (gB Y 29) (g3 V 0) (xB J Y j)) (g3 R3 (3 * px (σ i) (σ k))) = true →
        RU u (σ i) (σ k) = (cOf y 3 + s * vOf J y 3 + s ^ 2 * wOf J y 3) ^ 2 * (cOf y j + s * vOf J y j + s ^ 2 * wOf J y j) → Ent3 R3 s (px (σ i) (σ k)) (RU u (σ i) (σ k)) := by
      intro j i k hj ht hR
      refine ⟨ml (y 28) (y 29) (ml (y 28) (y 29) (X 3) (X 3)) (X j), ?_, bin_M ht (bml_M hP hQ ms hj)⟩
      rw [ev_ml hs, ev_ml hs, vX, vX, hR]; ring
    have Q : ∀ (j : ℕ) (i k : Fin 4), MB (xB J Y j) (X j) → bin (xB J Y j) (g3 R3 (3 * px (σ i) (σ k))) = true → RU u (σ i) (σ k) = cOf y j + s * vOf J y j + s ^ 2 * wOf J y j → Ent3 R3 s (px (σ i) (σ k)) (RU u (σ i) (σ k)) := by
      intro j i k hj ht hR
      exact ⟨X j, by rw [vX, hR], bin_M ht hj⟩
    have k01 := P 4 0 1 (hX 4 (by simp)) t4 e01
    have k02 := P 5 0 2 (hX 5 (by simp)) t5 e02
    have k12 := P 6 1 2 (hX 6 (by simp)) t6 e12
    have k03 := Q 7 0 3 (hX 7 (by simp)) t7 e03
    have k13 := Q 8 1 3 (hX 8 (by simp)) t8 e13
    have k23 := Q 9 2 3 (hX 9 (by simp)) t9 e23
    have sy : ∀ {a b : Fin 4}, Ent3 R3 s (px (σ a) (σ b)) (RU u (σ a) (σ b)) → Ent3 R3 s (px (σ b) (σ a)) (RU u (σ b) (σ a)) := fun {a b} h => by rw [px_symm, RU_symm]; exact h
    refine six3_of σ fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (apply sy; assumption)

/-- one disc for all three zeros: `m1`, `m2` bound the parts of `s` and `s^2` of the six entries -/
def dsk3 (w : ℕ) (R3 : List Bl) (m1 m2 : List ℕ) (D : Dat) : Bool :=
  (List.range 6).all fun q => (decide (gZ D.cr q = (gB R3 (3 * q)).a) && decide (gZ D.ci q = (gB R3 (3 * q)).b)) && ((nmB (gB R3 (3 * q + 1)) (m1.getD q 0) && nmB (gB R3 (3 * q + 2)) (m2.getD q 0)) &&
    decide (3 * (gB R3 (3 * q)).r + 2 * eT w (m1.getD q 0) (m2.getD q 0) ≤ 2 * gN D.r q))

theorem dsk3_sound {w : ℕ} {R3 : List Bl} {m1 m2 : List ℕ} {D : Dat} (t : dsk3 w R3 m1 m2 D = true) {s : ℂ} (hw : ‖s‖ * 2 ^ 64 ≤ (w : ℝ)) {u : Fin 10 → ℂ} (h : ∀ q < 6, Ent3 R3 s q (RN u q)) :
    ∀ q, q < 6 → ‖RN u q * 2 ^ 64 - (⟨(gZ D.cr q : ℝ), (gZ D.ci q : ℝ)⟩ : ℂ)‖ ≤ (gN D.r q : ℝ) := by
  intro q hq
  have t' := List.all_eq_true.mp t q (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t'
  obtain ⟨⟨a, b⟩, ⟨n1, n2⟩, l⟩ := t'
  obtain ⟨z, hR, hz⟩ := h q hq
  have hE := eT_sound hw (nmB_sound n1 hz.2.1) (nmB_sound n2 hz.2.2)
  have hc := cen_le hz.1
  have hc' : ‖z.a * 2 ^ 64 - (⟨((gB R3 (3 * q)).a : ℝ), ((gB R3 (3 * q)).b : ℝ)⟩ : ℂ)‖ ≤ 3 * ((gB R3 (3 * q)).r : ℝ) / 2 := hc
  rw [a, b, hR]
  have e1 : ev s z * 2 ^ 64 - (⟨((gB R3 (3 * q)).a : ℝ), ((gB R3 (3 * q)).b : ℝ)⟩ : ℂ) = (z.a * 2 ^ 64 - (⟨((gB R3 (3 * q)).a : ℝ), ((gB R3 (3 * q)).b : ℝ)⟩ : ℂ)) + (s * z.b + s ^ 2 * z.d) * 2 ^ 64 := by unfold ev; ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [two64]
  have l' : (3 : ℝ) * ((gB R3 (3 * q)).r : ℝ) + 2 * (eT w (m1.getD q 0) (m2.getD q 0) : ℕ) ≤ 2 * (gN D.r q : ℝ) := by exact_mod_cast l
  have g : ‖z.a * 2 ^ 64 - (⟨((gB R3 (3 * q)).a : ℝ), ((gB R3 (3 * q)).b : ℝ)⟩ : ℂ)‖ + ‖s * z.b + s ^ 2 * z.d‖ * 2 ^ 64 ≤ 3 * ((gB R3 (3 * q)).r : ℝ) / 2 + (eT w (m1.getD q 0) (m2.getD q 0) : ℕ) := add_le_add hc' hE
  exact g.trans (by linarith)

variable {C : CD} {T : PTube1} {c h : ℤ × ℤ × ℤ} {rin : List ℕ}

/-- **the second kill at the three zeros, one disc for all three over the whole box** -/
theorem t1_three (ro : RO3 K J) (hC : C.ok) (o : OKC T c h) (hloc : LocP T rin) (hS : T.K.S = 64) {Y V R3 : List Bl} {mp mq w : ℕ} {m1 m2 : List ℕ} {r : Fin 4} {S : ℕ} {D : Dat}
    (h1 : rngB T Y rin (jsT J ro.js) = true) (h2 : rtB (gB Y 28) (gB Y 29) mp mq w = true) (h3 : ro.t Y V R3 = true) (h4 : dsk3 w R3 m1 m2 D = true) (h5 : msOK C c h r S D = true) (hc : chk D = true) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z3 J (ZK C T) → K.Rel x u → T1P (ρ, u) := by
  rintro ρ u x ⟨y, s, ⟨hm, hT, h0⟩, hs, e⟩ hr
  simp only at e hs hm hT h0
  subst e
  have hb := (mem_MTZ o hS).mp hm
  have ry := rngB_sound o hloc hS h1 hT h0
  simp only at ry
  obtain ⟨i28, i29, ij⟩ := jsT_mem (J := J) (js := ro.js)
  have hP := ry 28 i28
  have hQ := ry 29 i29
  have hX : ∀ j ∈ ro.js, MB (xB J Y j) (qx3 (cOf y) (vOf J y) (wOf J y) j) := fun j hj => by
    have lt := ro.lt j hj
    refine ⟨?_, vB_M lt fun hne => ry _ ((ij j hj).2 hne).1, wB_M lt fun hne => ry _ ((ij j hj).2 hne).2⟩
    show (gB Y j).M (cOf y j)
    rw [cOf_lt y lt]; exact ry j (ij j hj).1
  exact t1_of hC hb.1 hb.2 h5 (dsk3_sound h4 (rtB_sound h2 hP hQ hs) (ro.s h3 hP hQ hX hs hr)) hc

end

end GBT3

#print axioms GBT3.t1_three
#print axioms GBT3.roP3
#print axioms GBT3.roZ3

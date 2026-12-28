import HC2

set_option autoImplicit false

/-!
# HD.lean: the last test `spot` and the sign of the full proof's cubic number

`sF .. sZ`: the stages of `spot` over the real numbers. `spot_st`: a passed test gives `la < 0` and the last signs of the relation.
`K0_kap`: for the forcing `kap (u0 + i u0', .., u2, u3)`: `36 K M^2 K0 = theta^3 s^5 Th` with `kap theta > 0`.
`A_anti`, `C_anti`: the full proof's `A`, `C` of the antiphase class. `spot_12`: relations 1, 2: `kap K0 > 0`; `spot_8`; `spot_7`.
-/

namespace KSL

open KS

/-! ### the stages of `spot` -/

section stages
variable (rel : ℕ) (sc : ℝ) (q : SKit ℝ) (l : SKitE ℝ) (ta tb : ℝ)
noncomputable def sF : SPrF ℝ := prF numR q
noncomputable def sJ : SPrK ℝ := prK numR q (sF q)
noncomputable def sA : SPrM ℝ := prM numR q (sF q) (sJ q)
noncomputable def sR : SPrR ℝ := prR numR (sJ q) (sA q)
noncomputable def sG : SForm ℝ := form numR q l (sF q) (sA q)
noncomputable def sC : SCol ℝ := col numR q l (sF q) (sJ q) (sA q) (sG q l)
noncomputable def sT : ℝ := relT numR rel (sA q) (sR q)
noncomputable def sW : SPw ℝ := pw numR (sA q) (sR q) (sT rel q)
noncomputable def sX : SPhi ℝ := forc numR rel q (sA q) (sW rel q)
noncomputable def sN : SFr ℝ := fr numR q (sF q) (sJ q) (sA q) ta tb
noncomputable def sE : SSo ℝ := so numR sc q (sF q) (sJ q) (sC q l) (sX rel q) (sN q ta tb)
noncomputable def sD : SDi ℝ :=
  di numR (sE rel sc q l ta tb).e01 (sE rel sc q l ta tb).r2 (sE rel sc q l ta tb).j2 (sE rel sc q l ta tb).r3 (sE rel sc q l ta tb).j3 q l (sF q) (sJ q) (sA q) (sN q ta tb)
noncomputable def sZ : SCu ℝ :=
  cu numR (f0r rel (sW rel q)) (f0i numR rel (sW rel q)) (f2 numR rel (sW rel q)) (f3 numR rel (sW rel q)) q l (sF q) (sA q) (sR q) (sN q ta tb) (sE rel sc q l ta tb) (sD rel sc q l ta tb)
end stages

variable {rel : ℕ} {sc : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {ta tb : ℝ}

theorem forc_eq (hr : rel = 1 ∨ rel = 2 ∨ rel = 7 ∨ rel = 8) (a : SPrM ℝ) (w : SPw ℝ) : forc numR rel q a w = phi numR q a (f0r rel w) (f2 numR rel w) (f3 numR rel w) := by
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

/-- a passed test `spot` -/
theorem spot_st (H : spot numR rel sc q l ta tb) :
    (sE rel sc q l ta tb).la < 0 ∧ cond (or (Nat.beq rel 1) (Nat.beq rel 2)) (0 < (sZ rel sc q l ta tb).Th)
      (cond (Nat.beq rel 8) ((sZ rel sc q l ta tb).Th < 0 ∧ (0 < (ac8 numR q (sJ q) (sA q) (sR q) (sN q ta tb) (sW rel q) (sT rel q)).At ∧
          (ac8 numR q (sJ q) (sA q) (sR q) (sN q ta tb) (sW rel q) (sT rel q)).Ct < 0))
        ((ac7 numR q (sJ q) (sA q) (sR q) (sN q ta tb) (sW rel q) (sT rel q)).At < 0 ∧ ((ac7 numR q (sJ q) (sA q) (sR q) (sN q ta tb) (sW rel q) (sT rel q)).Ct < 0 ∧
          (alt4 numR q (sF q) (sA q) (sN q ta tb) (sE rel sc q l ta tb) (sZ rel sc q l ta tb) (ac7 numR q (sJ q) (sA q) (sR q) (sN q ta tb) (sW rel q) (sT rel q)) ∨
            four numR (f0r rel (sW rel q)) (f0i numR rel (sW rel q)) (f2 numR rel (sW rel q)) (f3 numR rel (sW rel q)) q l (sF q) (sJ q) (sA q) (sG q l) (sN q ta tb) (sE rel sc q l ta tb)
              (sD rel sc q l ta tb) (sZ rel sc q l ta tb))))) := H

variable {K : KT}

theorem sSt (hT : Tyr K.toKD) (hp : 0 < K.pi) (hq : IsKit K.toKD q) (hl : IsKitE K.toKD l) :
    ∃ xi, St K xi q l (sF q) (sJ q) (sA q) (sR q) (sG q l) (sC q l) (sN q K.toKD.ta K.toKD.tb) :=
  st_of hT hp hq hl (prF_E q) (prK_E q _) (prM_E q _ _) (prR_E _ _) (form_E q l _ _) (col_E q l _ _ _ _) (fr_E q _ _ _ _ _)

/-! ### the numbers of the forcing -/

theorem w_vals {xi : ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} {g : SForm ℝ} {c : SCol ℝ} {n : SFr ℝ} (S : St K xi q l f j a r g c n) {t3 : ℝ} {w : SPw ℝ} (ht : t3 = K.n * K.y3)
    (ew : Epw a r t3 w) : w.cr = K.n ^ 3 * K.cr ∧ w.ci = K.n ^ 3 * K.ci ∧ w.c2 = K.n ^ 3 * K.y2 ^ 3 ∧ w.c3 = K.n ^ 3 * K.y3 ^ 3 := by
  have p : w.p = K.p := by rw [ew.p, S.pR.R]; ring
  have p' : w.q = K.q := by rw [ew.q, S.pR.J]; ring
  have n3 : w.n3 = K.n ^ 3 := by rw [ew.n3, S.pA.nn, S.pA.n]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ew.cr, ew.pp, ew.qq, p, p', n3]; unfold KT.cr; ring
  · rw [ew.ci, ew.pp, ew.qq, p, p', n3]; unfold KT.ci; ring
  · rw [ew.c2, ew.ny, S.pA.n, S.pR.y2]; ring
  · rw [ew.c3, ht]; ring

/-- `t3 = n y3` for the relations of the four trees -/
theorem sT_val {xi : ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} {g : SForm ℝ} {c : SCol ℝ} {n : SFr ℝ} (S : St K xi q l f j a r g c n)
    (h : (rel = 1 ∧ K.EE 1 (-1)) ∨ (rel = 2 ∧ K.EE (-1) (-1)) ∨ (rel = 7 ∧ K.Anti 1 (-1)) ∨ (rel = 8 ∧ K.Anti (-1) (-1))) : relT numR rel a r = K.n * K.y3 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have e : relT numR 1 a r = (g1 numR a r).t3 := rfl
    rw [e, (g1_E a r).t3, S.pR.R, S.pR.t2]; unfold KT.EE at h; linarith
  · have e : relT numR 2 a r = (g2 numR a r).t3 := rfl
    rw [e, (g2_E a r).t3, S.pR.R, S.pR.t2]; unfold KT.EE at h; linarith
  · have e : relT numR 7 a r = (g7 numR a r).t3 := rfl
    rw [e, (g7_E a r).t3, S.pR.J, S.pR.t2]; unfold KT.Anti at h; linarith
  · have e : relT numR 8 a r = (g8 numR a r).t3 := rfl
    rw [e, (g8_E a r).t3, S.pR.J, S.pR.t2]; unfold KT.Anti at h; linarith

end KSL

namespace KSB

open KS KSM KSL

/-! ### the cubic number for a forcing `kap u` -/

variable {K : KT} {xi : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} {g : SForm ℝ} {c : SCol ℝ} {n : SFr ℝ}
  {m0 cc cc' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

/-- the scale of the solution: `kap = c' theta M la N` -/
theorem theta_ex (h : Frame K.toKD m0 cc cc' s Z W P) {la N κ : ℝ} (hN : 0 < N) (hla : la < 0) (hκ : κ ≠ 0) :
    ∃ θ : ℝ, κ = cc' * (θ * K.toKD.M * la) * N ∧ 0 < κ * θ ∧ θ ≠ 0 := by
  have hM : 0 < K.toKD.M := M_pos K.toKD
  have hc := h.hc'
  have h1 : 0 < cc' * la := mul_pos_of_neg_of_neg hc hla
  have h2 : cc' * la * (K.toKD.M * N) ≠ 0 := (mul_pos h1 (mul_pos hM hN)).ne'
  have e : κ = cc' * (κ / (cc' * la * (K.toKD.M * N)) * K.toKD.M * la) * N := by
    have h3 : cc' * (κ / (cc' * la * (K.toKD.M * N)) * K.toKD.M * la) * N = κ / (cc' * la * (K.toKD.M * N)) * (cc' * la * (K.toKD.M * N)) := by ring
    rw [h3, div_mul_cancel₀ _ h2]
  refine ⟨κ / (cc' * la * (K.toKD.M * N)), e, ?_, div_ne_zero hκ h2⟩
  have h4 : κ * (κ / (cc' * la * (K.toKD.M * N))) = κ ^ 2 / (cc' * la * (K.toKD.M * N)) := by ring
  rw [h4]; exact div_pos (by positivity) (mul_pos h1 (mul_pos hM hN))

/-- **the cubic number for the forcing `kap u`** -/
theorem K0_kap (S : St K xi q l f j a r g c n) (h : Frame K.toKD m0 cc cc' s Z W P) (hD : K.toKD.D3 ≠ 0) {sc cr ci c2 c3 N u0 u0' u2 u3 κ : ℝ} {ph : SPhi ℝ} {e : SSo ℝ} {d : SDi ℝ} {z : SCu ℝ}
    (ep : Ephi q a cr c2 c3 ph) (ee : Eso sc q f j c ph n e) (ed : Edi e.e01 e.r2 e.j2 e.r3 e.j3 q l f j a n d) (ez : Ecu cr ci c2 c3 q l f a r n e d z)
    (hN : 0 < N) (e0 : cr = N * u0) (e0' : ci = N * u0') (e2 : c2 = N * u2) (e3 : c3 = N * u3) (hla : e.la < 0) (hκ : κ ≠ 0) {dz dw b : Fin 4 → ℂ}
    (hb : SV K.toKD m0 (κ * u0) (κ * u0') (κ * u2) (κ * u3) b)
    (h2 : dz 2 = 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = b i) :
    ∃ θ : ℝ, κ = cc' * (θ * K.toKD.M * e.la) * N ∧ 0 < κ * θ ∧
      36 * K.toKD.K * K.toKD.M ^ 2 * (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P).re = θ ^ 3 * s ^ 5 * z.Th := by
  obtain ⟨θ, h1, h3, h4⟩ := theta_ex h hN hla hκ
  refine ⟨θ, h1, h3, K0_prog S h hD ep ee ed ez (θ := θ) ?_ h2 hZ hW⟩
  have e : ∀ u t, t = N * u → κ * u = cc' * (θ * K.toKD.M * e.la * t) := fun u t ht => by rw [ht, h1]; ring
  rw [e u0 cr e0, e u0' ci e0', e u2 c2 e2, e u3 c3 e3] at hb
  exact hb

/-- the test `spot` at a kite, any scale -/
def SpotK (rel : ℕ) (K : KT) : Prop :=
  ∃ (sc : ℝ) (q : SKit ℝ) (l : SKitE ℝ), IsKit K.toKD q ∧ IsKitE K.toKD l ∧ spot numR rel sc q l K.toKD.ta K.toKD.tb

/-- the forcing of the program for the four relations: `kap (u0 + i u0', .., u2, u3)` -/
structure Fk (rel : ℕ) (K : KT) (u0 u0' u2 u3 : ℝ) : Prop where
  h : (rel = 1 ∧ K.EE 1 (-1) ∧ u0 = K.cr ∧ u0' = K.ci ∧ u2 = K.y2 ^ 3 ∧ u3 = -K.y3 ^ 3) ∨ (rel = 2 ∧ K.EE (-1) (-1) ∧ u0 = K.cr ∧ u0' = K.ci ∧ u2 = -K.y2 ^ 3 ∧ u3 = -K.y3 ^ 3) ∨
    (rel = 7 ∧ K.Anti 1 (-1) ∧ u0 = K.ci ∧ u0' = -K.cr ∧ u2 = -K.y2 ^ 3 ∧ u3 = K.y3 ^ 3) ∨ (rel = 8 ∧ K.Anti (-1) (-1) ∧ u0 = K.ci ∧ u0' = -K.cr ∧ u2 = K.y2 ^ 3 ∧ u3 = K.y3 ^ 3)

theorem Fk.rel4 {rel : ℕ} {u0 u0' u2 u3 : ℝ} (h : Fk rel K u0 u0' u2 u3) : rel = 1 ∨ rel = 2 ∨ rel = 7 ∨ rel = 8 := by
  rcases h.h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem Fk.t3 {rel : ℕ} {u0 u0' u2 u3 : ℝ} (h : Fk rel K u0 u0' u2 u3) (S : St K xi q l f j a r g c n) : relT numR rel a r = K.n * K.y3 := by
  apply sT_val S
  rcases h.h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

/-- the forcing of the program is `n^3 u` -/
theorem Fk.vals {rel : ℕ} {u0 u0' u2 u3 : ℝ} (h : Fk rel K u0 u0' u2 u3) (S : St K xi q l f j a r g c n) {w : SPw ℝ} (ew : Epw a r (relT numR rel a r) w) :
    f0r rel w = K.n ^ 3 * u0 ∧ f0i numR rel w = K.n ^ 3 * u0' ∧ f2 numR rel w = K.n ^ 3 * u2 ∧ f3 numR rel w = K.n ^ 3 * u3 := by
  obtain ⟨w1, w2, w3, w4⟩ := w_vals S (h.t3 S) ew
  rcases h.h with ⟨rfl, -, rfl, rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl, rfl, rfl⟩
  · refine ⟨w1, w2, w3, ?_⟩
    change -w.c3 = _; rw [w4]; ring
  · refine ⟨w1, w2, ?_, ?_⟩
    · change -w.c2 = _; rw [w3]; ring
    · change -w.c3 = _; rw [w4]; ring
  · refine ⟨w2, ?_, ?_, w4⟩
    · change -w.cr = _; rw [w1]; ring
    · change -w.c2 = _; rw [w3]; ring
  · refine ⟨w2, ?_, w3, w4⟩
    change -w.cr = _; rw [w1]; ring

/-- **the test `spot` for the full proof's cubic number**: the numbers `la < 0`, `Th` and `theta` with `kap theta > 0` -/
theorem spot_K0 {rel : ℕ} {u0 u0' u2 u3 κ sc : ℝ} (hF : Fk rel K u0 u0' u2 u3) (hT : Tyr K.toKD) (hp : 0 < K.pi) (hD : K.toKD.D3 ≠ 0) (hq : IsKit K.toKD q) (hl : IsKitE K.toKD l)
    (hla : (sE rel sc q l K.toKD.ta K.toKD.tb).la < 0) (h : Frame K.toKD m0 cc cc' s Z W P) (hκ : κ ≠ 0) {dz dw b : Fin 4 → ℂ} (hb : SV K.toKD m0 (κ * u0) (κ * u0') (κ * u2) (κ * u3) b)
    (h2 : dz 2 = 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = b i) :
    ∃ θ : ℝ, κ = cc' * (θ * K.toKD.M * (sE rel sc q l K.toKD.ta K.toKD.tb).la) * K.n ^ 3 ∧ 0 < κ * θ ∧
      36 * K.toKD.K * K.toKD.M ^ 2 * (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P).re = θ ^ 3 * s ^ 5 * (sZ rel sc q l K.toKD.ta K.toKD.tb).Th := by
  obtain ⟨xi, S⟩ := sSt (l := l) hT hp hq hl
  have ew : Epw (sA q) (sR q) (relT numR rel (sA q) (sR q)) (sW rel q) := pw_E _ _ _
  obtain ⟨v1, v2, v3, v4⟩ := hF.vals S ew
  have ep : Ephi q (sA q) (f0r rel (sW rel q)) (f2 numR rel (sW rel q)) (f3 numR rel (sW rel q)) (sX rel q) := by
    unfold sX; rw [forc_eq hF.rel4]; exact phi_E _ _ _ _ _
  exact K0_kap S h hD ep (so_E sc q (sF q) (sJ q) (sC q l) (sX rel q) (sN q K.toKD.ta K.toKD.tb)) (di_E _ _ _ _ _ q l (sF q) (sJ q) (sA q) (sN q K.toKD.ta K.toKD.tb))
    (cu_E _ _ _ _ q l (sF q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) _ _) (pow_pos K.hn 3) v1 v2 v3 v4 hla hκ hb h2 hZ hW

/-- the sign of the cubic number from the sign of `Th` -/
theorem sign_K0 {κ θ A s5 K0 Th : ℝ} (hA : 0 < A) (hs : 0 < s5) (h1 : 0 < κ * θ) (h : A * K0 = θ ^ 3 * s5 * Th) : (0 < Th → 0 < κ * K0) ∧ (Th < 0 → κ * K0 < 0) := by
  have hθ : θ ≠ 0 := by rintro rfl; rw [mul_zero] at h1; exact lt_irrefl 0 h1
  have h2 : 0 < θ ^ 2 * (κ * θ) * s5 := mul_pos (mul_pos (by positivity) h1) hs
  have h3 : A * (κ * K0) = θ ^ 2 * (κ * θ) * s5 * Th := by linear_combination κ * h
  constructor
  · intro hT; exact pos_l hA (by rw [h3]; exact mul_pos h2 hT)
  · intro hT; exact neg_l hA (by rw [h3]; exact mul_neg_of_pos_of_neg h2 hT)

/-- **relations 1 and 2**: `kap K0 > 0` -/
theorem spot_12 {rel : ℕ} {u0 u0' u2 u3 κ : ℝ} (hF : Fk rel K u0 u0' u2 u3) (h12 : rel = 1 ∨ rel = 2) (hT : Tyr K.toKD) (hp : 0 < K.pi) (hD : K.toKD.D3 ≠ 0) (hS : SpotK rel K)
    (h : Frame K.toKD m0 cc cc' s Z W P) (hκ : κ ≠ 0) {dz dw b : Fin 4 → ℂ} (hb : SV K.toKD m0 (κ * u0) (κ * u0') (κ * u2) (κ * u3) b)
    (h2 : dz 2 = 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = b i) :
    0 < κ * (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P).re := by
  obtain ⟨sc, q, l, hq, hl, H⟩ := hS
  obtain ⟨hla, H1⟩ := spot_st H
  obtain ⟨θ, -, h3, h4⟩ := spot_K0 hF hT hp hD hq hl hla h hκ hb h2 hZ hW
  have hTh : 0 < (sZ rel sc q l K.toKD.ta K.toKD.tb).Th := by rcases h12 with rfl | rfl <;> exact H1
  have hM : 0 < K.toKD.M := M_pos K.toKD
  exact (sign_K0 (mul_pos (mul_pos (by norm_num) K.toKD.K_pos) (pow_pos hM 2)) (pow_pos h.hq 5) h3 h4).1 hTh

/-! ### the full proof's `A` and `C` of the antiphase class -/

variable {ρ σ0 σ2 σ3 : ℝ} {y : Fin 4 → ℂ}

/-- `2 Im (w0 y0) + s2 m w2 y2 + s3 n w3 y3` -/
noncomputable def Aan (K : KT) (s2 s3 : ℝ) : ℝ := 2 * (K.toKD.w0 * K.q + K.toKD.M * K.p) + s2 * (K.m * K.toKD.w2 * K.y2) + s3 * (K.n * K.toKD.w3 * K.y3)
/-- `2 Im y0^3 + s2 m y2^3 + s3 n y3^3` -/
noncomputable def Can (K : KT) (s2 s3 : ℝ) : ℝ := 2 * K.ci + s2 * (K.m * K.y2 ^ 3) + s3 * (K.n * K.y3 ^ 3)

theorem A_anti (h : Frame K.toKD m0 cc cc' s Z W P) (hR : Roots K ρ σ0 σ2 σ3 y) {a b : Fin 4 → ℝ} :
    2 * m0 * a 0 * (W 0 * y 0).im + a 0 * b 0 * (m0 * K.m * a 2 * (W 2).re * (y 2).re + m0 * K.n * a 3 * (W 3).re * (y 3).re) =
      a 0 * σ0 * (m0 * cc' * ρ * Aan K (b 0 * σ0 * (a 2 * σ2)) (b 0 * σ0 * (a 3 * σ3))) := by
  have e0 : (W 0 * y 0).im = cc' * σ0 * ρ * (K.toKD.w0 * K.q + K.toKD.M * K.p) := by
    rw [h.hW0, hR.h0]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have e2 : (W 2).re = cc' * K.toKD.w2 := by rw [h.hW2]; simp
  have e3 : (W 3).re = cc' * K.toKD.w3 := by rw [h.hW3]; simp
  have f2 : (y 2).re = σ2 * ρ * K.y2 := by rw [hR.h2]; simp
  have f3 : (y 3).re = σ3 * ρ * K.y3 := by rw [hR.h3]; simp
  have s0 := sgn_sq hR.h0s
  rw [e0, e2, e3, f2, f3]
  unfold Aan
  linear_combination -(m0 * cc' * ρ * a 0 * b 0 * (a 2 * σ2 * (K.m * K.toKD.w2 * K.y2) + a 3 * σ3 * (K.n * K.toKD.w3 * K.y3))) * s0

theorem C_anti (h : Frame K.toKD m0 cc cc' s Z W P) (hrc : ρ ^ 2 * cc = 1) (hR : Roots K ρ σ0 σ2 σ3 y) {a b : Fin 4 → ℝ} :
    2 * m0 * a 0 * (y 0 / Z 0).im + a 0 * b 0 * (m0 * K.m * a 2 * ((y 2).re / (Z 2).re) + m0 * K.n * a 3 * ((y 3).re / (Z 3).re)) =
      a 0 * σ0 * (m0 * ρ ^ 3 * Can K (b 0 * σ0 * (a 2 * σ2)) (b 0 * σ0 * (a 3 * σ3))) := by
  obtain ⟨q0, -, -, -⟩ := yz_val h hrc hR
  have e0 : (y 0 / Z 0).im = σ0 * ρ ^ 3 * K.ci := by
    rw [q0]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have z2 : (Z 2).re = cc * K.toKD.z2 := by rw [h.hZ2]; simp
  have z3 : (Z 3).re = cc * K.toKD.z3 := by rw [h.hZ3]; simp
  have f2 : (y 2).re = σ2 * ρ * K.y2 := by rw [hR.h2]; simp
  have f3 : (y 3).re = σ3 * ρ * K.y3 := by rw [hR.h3]; simp
  have n2 : cc * K.toKD.z2 ≠ 0 := mul_ne_zero h.hc.ne' (ne_of_gt K.kz2)
  have n3 : cc * K.toKD.z3 ≠ 0 := mul_ne_zero h.hc.ne' (ne_of_gt K.kz3)
  have q2 : (y 2).re / (Z 2).re = σ2 * ρ ^ 3 * K.y2 ^ 3 := by
    rw [f2, z2, div_eq_iff n2]
    linear_combination -(σ2 * ρ * K.y2) * hrc - (σ2 * ρ * (ρ ^ 2 * cc) * K.y2) * K.hy2s
  have q3 : (y 3).re / (Z 3).re = σ3 * ρ ^ 3 * K.y3 ^ 3 := by
    rw [f3, z3, div_eq_iff n3]
    linear_combination -(σ3 * ρ * K.y3) * hrc - (σ3 * ρ * (ρ ^ 2 * cc) * K.y3) * K.hy3s
  have s0 := sgn_sq hR.h0s
  rw [e0, q2, q3]
  unfold Can
  linear_combination -(m0 * ρ ^ 3 * a 0 * b 0 * (a 2 * σ2 * (K.m * K.y2 ^ 3) + a 3 * σ3 * (K.n * K.y3 ^ 3))) * s0

/-- `At`, `Ct` of the program -/
theorem ac7_val (S : St K xi q l f j a r g c n) {w : SPw ℝ} {t3 : ℝ} (ht : t3 = K.n * K.y3) (ew : Epw a r t3 w) {o : SAc7 ℝ} (e : Eac7 q j a r n w t3 o) :
    o.At = Aan K 1 (-1) ∧ o.Ct = K.n ^ 3 * Can K 1 (-1) := by
  obtain ⟨w1, w2, w3, w4⟩ := w_vals S ht ew
  have hd : o.dW = K.W2 - K.W3 := by rw [e.dW, S.pN.eta, S.hq.d, S.hx.LW]
  have h0 : o.w0 = -K.toKD.w0 := by rw [e.w0, S.pA.m, S.pA.n, S.pN.W2, S.pN.W3]; unfold KD.w0; ring
  have h2 : o.w2 = K.toKD.w2 := by rw [e.w2, hd, S.pA.n, S.pN.W2]; unfold KD.w2; ring
  have h3 : o.w3 = K.toKD.w3 := by rw [e.w3, hd, S.pA.m, S.pN.W3]; unfold KD.w3; ring
  constructor
  · rw [e.At, h0, h2, h3, S.pA.M, S.pR.R, S.pR.J, S.pR.t2, ht]; unfold Aan; ring
  · rw [e.Ct, w2, w3, w4, S.pA.m, S.pA.n]; unfold Can; ring

theorem ac8_val (S : St K xi q l f j a r g c n) {w : SPw ℝ} {t3 : ℝ} (ht : t3 = K.n * K.y3) (ew : Epw a r t3 w) {o : SAc7 ℝ} (e : Eac8 q j a r n w t3 o) :
    o.At = Aan K (-1) (-1) ∧ o.Ct = K.n ^ 3 * Can K (-1) (-1) := by
  obtain ⟨w1, w2, w3, w4⟩ := w_vals S ht ew
  have hd : o.dW = K.W2 - K.W3 := by rw [e.dW, S.pN.eta, S.hq.d, S.hx.LW]
  have h0 : o.w0 = -K.toKD.w0 := by rw [e.w0, S.pA.m, S.pA.n, S.pN.W2, S.pN.W3]; unfold KD.w0; ring
  have h2 : o.w2 = K.toKD.w2 := by rw [e.w2, hd, S.pA.n, S.pN.W2]; unfold KD.w2; ring
  have h3 : o.w3 = K.toKD.w3 := by rw [e.w3, hd, S.pA.m, S.pN.W3]; unfold KD.w3; ring
  constructor
  · rw [e.At, h0, h2, h3, S.pA.M, S.pR.R, S.pR.J, S.pR.t2, ht]; unfold Aan; ring
  · rw [e.Ct, w2, w3, w4, S.pA.m, S.pA.n]; unfold Can; ring

/-- **relation 8**: `kap K0 < 0`, `Aan > 0`, `Can < 0` -/
theorem spot_8 {u0 u0' u2 u3 κ : ℝ} (hF : Fk 8 K u0 u0' u2 u3) (hT : Tyr K.toKD) (hp : 0 < K.pi) (hD : K.toKD.D3 ≠ 0) (hS : SpotK 8 K)
    (h : Frame K.toKD m0 cc cc' s Z W P) (hκ : κ ≠ 0) {dz dw b : Fin 4 → ℂ} (hb : SV K.toKD m0 (κ * u0) (κ * u0') (κ * u2) (κ * u3) b)
    (h2 : dz 2 = 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = b i) :
    κ * (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P).re < 0 ∧ 0 < Aan K (-1) (-1) ∧ Can K (-1) (-1) < 0 := by
  obtain ⟨sc, q, l, hq, hl, H⟩ := hS
  obtain ⟨hla, H1⟩ := spot_st H
  obtain ⟨xi, S⟩ := sSt (l := l) hT hp hq hl
  obtain ⟨θ, -, h3, h4⟩ := spot_K0 hF hT hp hD hq hl hla h hκ hb h2 hZ hW
  have H2 : (sZ 8 sc q l K.toKD.ta K.toKD.tb).Th < 0 ∧ (0 < (ac8 numR q (sJ q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) (sW 8 q) (sT 8 q)).At ∧
      (ac8 numR q (sJ q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) (sW 8 q) (sT 8 q)).Ct < 0) := H1
  obtain ⟨hTh, hA, hC⟩ := H2
  obtain ⟨a1, a2⟩ := ac8_val S (hF.t3 S) (pw_E _ _ _) (ac8_E q (sJ q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) (sW 8 q) (sT 8 q))
  rw [a1] at hA
  rw [a2] at hC
  have hM : 0 < K.toKD.M := M_pos K.toKD
  exact ⟨(sign_K0 (mul_pos (mul_pos (by norm_num) K.toKD.K_pos) (pow_pos hM 2)) (pow_pos h.hq 5) h3 h4).2 hTh, hA, neg_l (pow_pos K.hn 3) hC⟩

end KSB

#print axioms KSB.spot_12
#print axioms KSB.spot_8
#print axioms KSB.A_anti
#print axioms KSB.C_anti
#print axioms KSB.ac7_val

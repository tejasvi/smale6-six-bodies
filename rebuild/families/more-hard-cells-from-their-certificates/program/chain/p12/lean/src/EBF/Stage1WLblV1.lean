import EBF.Stage1WV1

/-!
# EBF.Stage1WLblV1 (maker, 2026-12-12): stage 1 with maker's LABEL inputs in slots 8..12

maker's E_B label tail runs inside the cert's TM evaluation and reads, besides the R5c0 inputs, five label slots (R5c0 does
not read slots 8..12): `8 = s` (the cert parameter), `9 = i`, `10 = w = (-1 + i √3)/2`, `11 = Ah_w`, `12 = Ah_wbar` with
`Ah_ζ ^ 2 = (1 + s^2)(s^2 + ζ)`.  `stage1L cls = stage1W cls ++ lblL n0` appends 25 label instructions (certified `sqrt`,
maker's KOps: every square-root argument has positive real part on the slab, checked by the kvalues flag per lift):
`r = √3`, `w = (i r - 1)/2`, `wbar = -(1 + i r)/2`, `Ah_w = √(1+s²) √(1 + s² wbar) (1 + i r)/2`,
`Ah_wbar = √(1+s²) √(1 + s² w) (1 - i r)/2`.
* `valBLL cls ρ2 ρ3 s w ks`: `valBLw .. tDummy nuDummy 0` with slots 8..12 = `s, i, lblW, lblAhw s, lblAhwb s`;
* **`stage1L_id`**: outputs `k < 24` = `valBLL .. k`, output 24 = `sgA cls (w 0)` (registers below the label block by the
  prefix lemma `rget_keval_append` and EBF.Stage1WCoreV1's identity);
* **`stage1L_mem`**, **`stage1L_sgA_mem`**: the composition with a front env (as EBF.Stage1WV1);
* label algebra: **`lblR_eq`** (`= √3`), **`lblW_eq`** (`= (-1 + i √3)/2`), `lblW_sq_add`, `lblWb_mul_lblW`,
  `lblWb_eq_conj`, **`lblAhw_sq`** (`= (1 + s²)(s² + w)`), **`lblAhwb_sq`** (`= (1 + s²)(s² + wbar)`).
Standard axioms only.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace EBF

open MixTM5 MixHoTM.V0 MixHoTM.Sem MixHoTM.KEval MixTMS
open HVRKM HVRKM.S2 HVRKM.FrontId

noncomputable section

/-! ### register prefixes of KIns programs -/

theorem kstep_cons (env : ℕ → ℂ) (regs : List ℂ) (a : KIns) : ∃ x, kstep env regs a = x :: regs := by
  cases a with
  | base i => cases i <;> exact ⟨_, rfl⟩
  | inv _ => exact ⟨_, rfl⟩
  | cnj _ => exact ⟨_, rfl⟩
  | sqrt _ => exact ⟨_, rfl⟩

theorem rget_cons_lt (x : ℂ) (regs : List ℂ) (r : ℕ) (hr : r < regs.length) : rget (x :: regs) r = rget regs r := by
  unfold rget
  rw [List.length_cons, show regs.length + 1 - 1 - r = (regs.length - 1 - r) + 1 by omega, List.getD_cons_succ]

theorem foldl_kstep_length (env : ℕ → ℂ) (P : List KIns) (regs : List ℂ) :
    (P.foldl (kstep env) regs).length = regs.length + P.length := by
  induction P generalizing regs with
  | nil => simp
  | cons a P ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨x, hx⟩ := kstep_cons env regs a
    rw [hx, List.length_cons, List.length_cons]
    omega

theorem rget_foldl_prefix (env : ℕ → ℂ) (E : List KIns) (regs : List ℂ) (r : ℕ) (hr : r < regs.length) :
    rget (E.foldl (kstep env) regs) r = rget regs r := by
  induction E generalizing regs with
  | nil => rfl
  | cons a E ih =>
    obtain ⟨x, hx⟩ := kstep_cons env regs a
    rw [List.foldl_cons, hx, ih _ (by rw [List.length_cons]; omega), rget_cons_lt x regs r hr]

/-- **appending instructions keeps the earlier registers** -/
theorem rget_keval_append (env : ℕ → ℂ) (P E : List KIns) (r : ℕ) (hr : r < P.length) :
    rget (keval env (P ++ E)) r = rget (keval env P) r := by
  unfold keval
  rw [List.foldl_append]
  apply rget_foldl_prefix
  rw [foldl_kstep_length]
  simpa using hr

/-! ### the label program -/

/-- the 25 label instructions after a stage-1 program of length `n0` (registers `n0 ..`; reads register 2 = `s`,
9 = `1`, 11 = `s * s`) -/
def lblL (n0 : ℕ) : List KIns :=
  [.base (.cst 0 1), .base (.cst 3 0), .sqrt (n0 + 1), .base (.kmul (n0 + 2) 0 1), .base (.sub (n0 + 3) 9),
    .base (.cstD 1 0 1), .base (.mul (n0 + 4) (n0 + 5)), .base (.add 9 11), .sqrt (n0 + 7), .base (.add 9 (n0 + 3)),
    .base (.neg (n0 + 9)), .base (.mul (n0 + 10) (n0 + 5)), .base (.mul 11 (n0 + 11)), .base (.add 9 (n0 + 12)),
    .sqrt (n0 + 13), .base (.mul (n0 + 9) (n0 + 5)), .base (.mul (n0 + 8) (n0 + 14)), .base (.mul (n0 + 16) (n0 + 15)),
    .base (.mul 11 (n0 + 6)), .base (.add 9 (n0 + 18)), .sqrt (n0 + 19), .base (.sub 9 (n0 + 3)),
    .base (.mul (n0 + 21) (n0 + 5)), .base (.mul (n0 + 8) (n0 + 20)), .base (.mul (n0 + 23) (n0 + 22))]

def stage1L_mix1 : List KIns := stage1W_mix1 ++ lblL 59
def stage1L_mix2 : List KIns := stage1W_mix2 ++ lblL 59
def stage1L_mix3 : List KIns := stage1W_mix3 ++ lblL 58

/-- the outputs: as `stage1W`, with slots 8..12 = `s` (register 2) and the labels `i, w, Ah_w, Ah_wbar` -/
def stage1L_mix1_outs : List ℕ :=
  [0, 1, 3, 4, 5, 16, 17, 19, 2, 59, 65, 76, 83, 52, 10, 10, 10, 14, 15, 23, 10, 53, 54, 55, 58]
def stage1L_mix2_outs : List ℕ :=
  [0, 1, 3, 4, 5, 16, 17, 19, 2, 59, 65, 76, 83, 52, 10, 10, 10, 15, 14, 23, 10, 53, 54, 55, 58]
def stage1L_mix3_outs : List ℕ :=
  [0, 1, 3, 4, 5, 16, 17, 19, 2, 58, 64, 75, 82, 52, 10, 10, 10, 15, 15, 23, 10, 53, 54, 55, 3]

def stage1L : C1PL.Cls → List KIns
  | .mix1 => stage1L_mix1
  | .mix2 => stage1L_mix2
  | .mix3 => stage1L_mix3

def stage1L_outs : C1PL.Cls → List ℕ
  | .mix1 => stage1L_mix1_outs
  | .mix2 => stage1L_mix2_outs
  | .mix3 => stage1L_mix3_outs

/-- the length of the label-free part -/
def lblBase : C1PL.Cls → ℕ
  | .mix1 => 59
  | .mix2 => 59
  | .mix3 => 58

theorem stage1L_eq (cls : C1PL.Cls) : stage1L cls = stage1W cls ++ lblL (lblBase cls) := by
  cases cls <;> rfl

theorem stage1W_length' (cls : C1PL.Cls) : (stage1W cls).length = lblBase cls := by
  cases cls <;> rfl

theorem stage1L_outs_length (cls : C1PL.Cls) : (stage1L_outs cls).length = 25 := by
  cases cls <;> rfl

theorem lblL_ok (n0 : ℕ) : ∀ ins ∈ lblL n0, KInsOK ins := by
  intro ins h
  simp only [lblL, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem stage1L_ok (cls : C1PL.Cls) : ∀ ins ∈ stage1L cls, KInsOK ins := by
  intro ins h
  rw [stage1L_eq, List.mem_append] at h
  rcases h with h | h
  · exact stage1W_ok cls ins h
  · exact lblL_ok _ ins h

/-- the registers below the label block are stage 1's -/
theorem stage1L_pre (cls : C1PL.Cls) (env : ℕ → ℂ) (r : ℕ) (hr : r < lblBase cls) :
    rget (keval env (stage1L cls)) r = rget (keval env (stage1W cls)) r := by
  rw [stage1L_eq]
  exact rget_keval_append env _ _ r (by rw [stage1W_length']; exact hr)

/-- the non-label slots point to the same stage-1 registers, all below the label block -/
theorem stage1L_outs_nonlbl (cls : C1PL.Cls) :
    ∀ k < 25, k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 11 → k ≠ 12 →
      (stage1L_outs cls).getD k 0 = (stage1W_outs cls).getD k 0 ∧ (stage1W_outs cls).getD k 0 < lblBase cls := by
  intro k hk h8 h9 h10 h11 h12
  cases cls <;> interval_cases k <;> first | omega | decide

/-! ### the label values -/

/-- `√3` as the program computes it -/
def lblR : ℂ := (3 : ℂ) ^ (1 / 2 : ℂ)
/-- `w = (i √3 - 1)/2` -/
def lblW : ℂ := (Complex.I * lblR - 1) * (1 / 2)
/-- `wbar = -(1 + i √3)/2` -/
def lblWb : ℂ := (-(1 + Complex.I * lblR)) * (1 / 2)
/-- `Ah_w = √(1 + s²) √(1 + s² wbar) (1 + i √3)/2` -/
def lblAhw (s : ℝ) : ℂ :=
  (1 + (s : ℂ) * s) ^ (1 / 2 : ℂ) * (1 + (s : ℂ) * s * lblWb) ^ (1 / 2 : ℂ) * ((1 + Complex.I * lblR) * (1 / 2))
/-- `Ah_wbar = √(1 + s²) √(1 + s² w) (1 - i √3)/2` -/
def lblAhwb (s : ℝ) : ℂ :=
  (1 + (s : ℂ) * s) ^ (1 / 2 : ℂ) * (1 + (s : ℂ) * s * lblW) ^ (1 / 2 : ℂ) * ((1 - Complex.I * lblR) * (1 / 2))

theorem lit1 : (⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) = (1 : ℂ) := Complex.ext (by simp) (by simp)
theorem lit3 : (⟨((3 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) = (3 : ℂ) := Complex.ext (by simp) (by simp)
theorem litI : (⟨((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)⟩ : ℂ) = Complex.I := Complex.ext (by simp) (by simp)
theorem half : dyC 1 0 1 = (1 / 2 : ℂ) := by
  unfold dyC
  rw [lit1]
  norm_num

/-- the label registers (every class), as the program computes them -/
theorem stage1L_lbl (cls : C1PL.Cls) (env : ℕ → ℂ) (s : ℝ) (e2 : env 2 = (s : ℂ)) :
    rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 8 0) = (s : ℂ) ∧
    rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 9 0) = Complex.I ∧
    rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 10 0) = lblW ∧
    rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 11 0) = lblAhw s ∧
    rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 12 0) = lblAhwb s := by
  have h8 : rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 8 0) = env 2 := by
    cases cls <;> rfl
  have h9 : rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 9 0) = (⟨((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)⟩ : ℂ) := by
    cases cls <;> rfl
  have h10 : rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 10 0) =
      ((⟨((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)⟩ : ℂ) * (⟨((3 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) ^ (1 / 2 : ℂ) -
        (⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ)) * dyC 1 0 1 := by
    cases cls <;> rfl
  have h11 : rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 11 0) =
      ((⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) + env 2 * env 2) ^ (1 / 2 : ℂ) *
        ((⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) + env 2 * env 2 *
          ((-((⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) + (⟨((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)⟩ : ℂ) *
            (⟨((3 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) ^ (1 / 2 : ℂ))) * dyC 1 0 1)) ^ (1 / 2 : ℂ) *
        (((⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) + (⟨((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)⟩ : ℂ) *
          (⟨((3 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) ^ (1 / 2 : ℂ)) * dyC 1 0 1) := by
    cases cls <;> rfl
  have h12 : rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 12 0) =
      ((⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) + env 2 * env 2) ^ (1 / 2 : ℂ) *
        ((⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) + env 2 * env 2 *
          (((⟨((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)⟩ : ℂ) * (⟨((3 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) ^ (1 / 2 : ℂ) -
            (⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ)) * dyC 1 0 1)) ^ (1 / 2 : ℂ) *
        (((⟨((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) - (⟨((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)⟩ : ℂ) *
          (⟨((3 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) ^ (1 / 2 : ℂ)) * dyC 1 0 1) := by
    cases cls <;> rfl
  refine ⟨by rw [h8, e2], by rw [h9, litI], ?_, ?_, ?_⟩
  · rw [h10, lit1, lit3, litI, half]
    rfl
  · rw [h11, e2, lit1, lit3, litI, half]
    rfl
  · rw [h12, e2, lit1, lit3, litI, half]
    rfl

/-! ### the R5c0 + label input slots -/

/-- **the R5c0 inputs with the label slots** -/
def valBLL (cls : C1PL.Cls) (rho2 rho3 s : ℝ) (w : ℕ → ℂ) (ks : List ℤ) : ℕ → ℂ := fun i =>
  if i = 8 then (s : ℂ) else if i = 9 then Complex.I else if i = 10 then lblW
  else if i = 11 then lblAhw s else if i = 12 then lblAhwb s
  else valBLw cls rho2 rho3 s w ks tDummy nuDummy 0 i

/-- **the stage-1 identity with labels** (all classes) -/
theorem stage1L_id (cls : C1PL.Cls) (env : ℕ → ℂ) (rho2 rho3 s : ℝ) (w : ℕ → ℂ) (ks : List ℤ)
    (e0 : env 0 = (rho2 : ℂ)) (e1 : env 1 = (rho3 : ℂ)) (e2 : env 2 = (s : ℂ))
    (e3 : env 3 = w 0) (e4 : env 4 = w 1) (e5 : env 5 = w 2) (e6 : env 6 = w 3) (e7 : env 7 = w 4) (e8 : env 8 = w 5)
    (e9 : env 9 = dyC (ks.getD 0 0) 0 80) (e10 : env 10 = dyC (ks.getD 1 0) 0 80)
    (e11 : env 11 = dyC (ks.getD 2 0) 0 80) :
    (∀ k, k < 24 → rget (keval env (stage1L cls)) ((stage1L_outs cls).getD k 0) = valBLL cls rho2 rho3 s w ks k) ∧
    rget (keval env (stage1L cls)) ((stage1L_outs cls).getD 24 0) = sgA cls (w 0) := by
  obtain ⟨hcore, hcore24⟩ := stage1W_id cls env rho2 rho3 s w ks e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  obtain ⟨l8, l9, l10, l11, l12⟩ := stage1L_lbl cls env s e2
  have hnon : ∀ k, k < 25 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 11 → k ≠ 12 →
      rget (keval env (stage1L cls)) ((stage1L_outs cls).getD k 0) =
        rget (keval env (stage1W cls)) ((stage1W_outs cls).getD k 0) := by
    intro k hk h8 h9 h10 h11 h12
    obtain ⟨hs, hlt⟩ := stage1L_outs_nonlbl cls k hk h8 h9 h10 h11 h12
    rw [hs]
    exact stage1L_pre cls env _ hlt
  refine ⟨fun k hk => ?_, ?_⟩
  · by_cases h8 : k = 8
    · subst h8; rw [l8]; rfl
    by_cases h9 : k = 9
    · subst h9; rw [l9]; rfl
    by_cases h10 : k = 10
    · subst h10; rw [l10]; rfl
    by_cases h11 : k = 11
    · subst h11; rw [l11]; rfl
    by_cases h12 : k = 12
    · subst h12; rw [l12]; rfl
    rw [hnon k (by omega) h8 h9 h10 h11 h12, hcore k hk]
    unfold valBLL
    rw [if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12]
  · rw [hnon 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hcore24]

/-- `valBLL` is `0` beyond slot 23 -/
theorem valBLL_ge24 (cls : C1PL.Cls) (rho2 rho3 s : ℝ) (w : ℕ → ℂ) (ks : List ℤ) (k : ℕ) (hk : 24 ≤ k) :
    valBLL cls rho2 rho3 s w ks k = 0 := by
  unfold valBLL
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact valBLw_ge24 cls rho2 rho3 s w ks _ _ _ k hk

/-! ### the composition with the per-chart fronts -/

theorem stage1L_id_front (cls : C1PL.Cls) (par : ℕ → ℝ) (w : ℕ → ℂ) (sg : Bool) (ks : List ℤ) :
    (∀ k, k < 24 → rget (keval (valFront par w sg ks) (stage1L cls)) ((stage1L_outs cls).getD k 0) =
      valBLL cls (par 0) (par 1) (par 2) (liftP sg w) ks k) ∧
    rget (keval (valFront par w sg ks) (stage1L cls)) ((stage1L_outs cls).getD 24 0) = sgA cls (liftP sg w 0) :=
  stage1L_id cls (valFront par w sg ks) (par 0) (par 1) (par 2) (liftP sg w) ks
    (by simp [valFront]) (by simp [valFront]) (by simp [valFront]) (by simp [valFront]) (by simp [valFront])
    (by simp [valFront]) (by simp [valFront]) (by simp [valFront]) (by simp [valFront]) (by simp [valFront])
    (by simp [valFront]) (by simp [valFront])

theorem valStage_front_L (cls : C1PL.Cls) (par : ℕ → ℝ) (w : ℕ → ℂ) (sg : Bool) (ks : List ℤ) :
    valStage (valFront par w sg ks) (stage1L cls) ((stage1L_outs cls).take 24) =
      valBLL cls (par 0) (par 1) (par 2) (liftP sg w) ks := by
  obtain ⟨hid, -⟩ := stage1L_id_front cls par w sg ks
  have hlen : ((stage1L_outs cls).take 24).length = 24 := by
    rw [List.length_take, stage1L_outs_length, Nat.min_eq_left (by norm_num : 24 ≤ 25)]
  funext k
  unfold valStage
  by_cases hk : k < 24
  · rw [if_pos (by rw [hlen]; exact hk)]
    have hg : ((stage1L_outs cls).take 24).getD k 0 = (stage1L_outs cls).getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk]
    rw [hg]
    exact hid k hk
  · rw [if_neg (by rw [hlen]; exact hk)]
    exact (valBLL_ge24 cls _ _ _ _ _ k (by omega)).symm

/-- **stage 1 with labels on a front env**: the stage-1 TMs enclose the R5c0 + label inputs of the lifted plain point -/
theorem stage1L_mem (KM : PK) (hM : LOK KM) (cls : C1PL.Cls) (E : List CT) (q : ℕ → ℝ) (par : ℕ → ℝ) (w : ℕ → ℂ)
    (sg : Bool) (ks : List ℤ) (hE : ∀ i, CMem KM (E.getD i MixTM5.czero) q (valFront par w sg ks i))
    (hflag : (kvalues (MixEBQ.KOpsM.kops KM hM) E (stage1L cls)).2 = true) :
    ∀ k, CMem KM ((envStage KM hM E (stage1L cls) ((stage1L_outs cls).take 24)).getD k MixTM5.czero) q
      (valBLL cls (par 0) (par 1) (par 2) (liftP sg w) ks k) := by
  intro k
  have h := envStage_mem KM hM E (stage1L cls) (stage1L_ok cls) ((stage1L_outs cls).take 24) hflag q
    (valFront par w sg ks) hE k
  rw [valStage_front_L] at h
  exact h

/-- the `sgA` hull slot with labels -/
theorem stage1L_sgA_mem (KM : PK) (hM : LOK KM) (cls : C1PL.Cls) (E : List CT) (q : ℕ → ℝ) (par : ℕ → ℝ) (w : ℕ → ℂ)
    (sg : Bool) (ks : List ℤ) (hE : ∀ i, CMem KM (E.getD i MixTM5.czero) q (valFront par w sg ks i))
    (hflag : (kvalues (MixEBQ.KOpsM.kops KM hM) E (stage1L cls)).2 = true) :
    CMem KM (MixHoTM.Eval.tget (MixEBQ.KOpsM.kops KM hM).toCOps (kvalues (MixEBQ.KOpsM.kops KM hM) E (stage1L cls)).1
      ((stage1L_outs cls).getD 24 0)) q (sgA cls (liftP sg w 0)) := by
  have h := kvalues_sound (MixEBQ.KOpsM.kops KM hM) q E (valFront par w sg ks) hE (stage1L cls) (stage1L_ok cls) hflag
    ((stage1L_outs cls).getD 24 0)
  obtain ⟨-, h24⟩ := stage1L_id_front cls par w sg ks
  rw [h24] at h
  exact h

/-! ### label algebra -/

/-- the principal square root squares back (every complex `x`) -/
theorem cpow_half_sq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  have h := Complex.cpow_nat_inv_pow x (n := 2) (by norm_num)
  simpa [one_div] using h

theorem lblR_eq : lblR = ((Real.sqrt 3 : ℝ) : ℂ) := by
  unfold lblR
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow]

theorem lblR_sq : lblR ^ 2 = 3 := by
  unfold lblR
  exact cpow_half_sq 3

theorem lblW_eq : lblW = (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 := by
  unfold lblW
  rw [lblR_eq]
  ring

theorem lblW_sq_add : lblW ^ 2 + lblW + 1 = 0 := by
  unfold lblW
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (lblR ^ 2 / 4) * hI + (-1 / 4) * lblR_sq

theorem lblWb_mul_lblW : lblWb * lblW = 1 := by
  unfold lblWb lblW
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-lblR ^ 2 / 4) * hI + (1 / 4) * lblR_sq

theorem lblWb_eq_conj : lblWb = starRingEnd ℂ lblW := by
  unfold lblWb lblW
  rw [lblR_eq]
  apply Complex.ext <;> simp <;> ring

/-- **`Ah_w ^ 2 = (1 + s²)(s² + w)`** -/
theorem lblAhw_sq (s : ℝ) : lblAhw s ^ 2 = (1 + (s : ℂ) ^ 2) * ((s : ℂ) ^ 2 + lblW) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hc2 : ((1 + Complex.I * lblR) * (1 / 2)) ^ 2 = lblW := by
    unfold lblW
    linear_combination (lblR ^ 2 / 4) * hI + (-1 / 4) * lblR_sq
  have e : lblAhw s ^ 2 = ((1 + (s : ℂ) * s) ^ (1 / 2 : ℂ)) ^ 2 * ((1 + (s : ℂ) * s * lblWb) ^ (1 / 2 : ℂ)) ^ 2 *
      ((1 + Complex.I * lblR) * (1 / 2)) ^ 2 := by
    unfold lblAhw
    ring
  rw [e, cpow_half_sq, cpow_half_sq, hc2]
  linear_combination (1 + (s : ℂ) * s) * ((s : ℂ) * s) * lblWb_mul_lblW

/-- **`Ah_wbar ^ 2 = (1 + s²)(s² + wbar)`** -/
theorem lblAhwb_sq (s : ℝ) : lblAhwb s ^ 2 = (1 + (s : ℂ) ^ 2) * ((s : ℂ) ^ 2 + lblWb) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hc2 : ((1 - Complex.I * lblR) * (1 / 2)) ^ 2 = lblWb := by
    unfold lblWb
    linear_combination (lblR ^ 2 / 4) * hI + (-1 / 4) * lblR_sq
  have e : lblAhwb s ^ 2 = ((1 + (s : ℂ) * s) ^ (1 / 2 : ℂ)) ^ 2 * ((1 + (s : ℂ) * s * lblW) ^ (1 / 2 : ℂ)) ^ 2 *
      ((1 - Complex.I * lblR) * (1 / 2)) ^ 2 := by
    unfold lblAhwb
    ring
  rw [e, cpow_half_sq, cpow_half_sq, hc2]
  linear_combination (1 + (s : ℂ) * s) * ((s : ℂ) * s) * lblWb_mul_lblW

theorem lblWb_eq : lblWb = -1 - lblW := by
  unfold lblWb lblW
  ring

/-- **maker's label facts** (a)..(e) for the slot values `v k = valBLL cls ρ2 ρ3 s w ks k`: `v 8 = s` (real),
`v 9 ^ 2 = -1`, `v 10 ^ 2 + v 10 + 1 = 0`, `v 11 ^ 2 = (1 + v 8 ^ 2)(v 8 ^ 2 + v 10)`,
`v 12 ^ 2 = (1 + v 8 ^ 2)(v 8 ^ 2 + (-1 - v 10))` -/
theorem valBLL_label_facts (cls : C1PL.Cls) (rho2 rho3 s : ℝ) (w : ℕ → ℂ) (ks : List ℤ) :
    valBLL cls rho2 rho3 s w ks 8 = (s : ℂ) ∧
    valBLL cls rho2 rho3 s w ks 9 ^ 2 = -1 ∧
    valBLL cls rho2 rho3 s w ks 10 ^ 2 + valBLL cls rho2 rho3 s w ks 10 + 1 = 0 ∧
    valBLL cls rho2 rho3 s w ks 11 ^ 2 =
      (1 + valBLL cls rho2 rho3 s w ks 8 ^ 2) * (valBLL cls rho2 rho3 s w ks 8 ^ 2 + valBLL cls rho2 rho3 s w ks 10) ∧
    valBLL cls rho2 rho3 s w ks 12 ^ 2 =
      (1 + valBLL cls rho2 rho3 s w ks 8 ^ 2) *
        (valBLL cls rho2 rho3 s w ks 8 ^ 2 + (-1 - valBLL cls rho2 rho3 s w ks 10)) := by
  have v8 : valBLL cls rho2 rho3 s w ks 8 = (s : ℂ) := rfl
  have v9 : valBLL cls rho2 rho3 s w ks 9 = Complex.I := rfl
  have v10 : valBLL cls rho2 rho3 s w ks 10 = lblW := rfl
  have v11 : valBLL cls rho2 rho3 s w ks 11 = lblAhw s := rfl
  have v12 : valBLL cls rho2 rho3 s w ks 12 = lblAhwb s := rfl
  rw [v8, v9, v10, v11, v12, ← lblWb_eq]
  exact ⟨rfl, Complex.I_sq, lblW_sq_add, lblAhw_sq s, lblAhwb_sq s⟩

end

end EBF

#print axioms EBF.valBLL_label_facts
#print axioms EBF.stage1L_id
#print axioms EBF.stage1L_mem
#print axioms EBF.stage1L_sgA_mem
#print axioms EBF.lblW_eq
#print axioms EBF.lblW_sq_add
#print axioms EBF.lblWb_eq_conj
#print axioms EBF.lblAhw_sq
#print axioms EBF.lblAhwb_sq

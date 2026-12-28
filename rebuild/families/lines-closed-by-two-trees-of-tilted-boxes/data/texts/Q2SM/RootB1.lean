import Q2SM.RelB1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-! # Q2SM.RootB1 (pmQ2cells1, 2026-12-24; input 3, hD): **END TESTS WITH THE COEFFICIENT `b3` WHOSE CANCELLATION IS TAKEN FIRST** (`Q2SM.RelB1`)

Text of `Q2AF.RootKV1` with the coefficients `coefB` in the place of relation K and the two numbers `bPr` in the place of the second record (runs with `ft = false`):
**`run_endB`**, `oneB`, `oneB_end`, `othBn` .. **`inpXnBn`**, **`endXnBn`**: the four rules, any `tau`;  `kwTB`, **`kw_okB`** (the mass as an exact weight), `kpTB`, **`kp_okB`** (the mass by its formula `k`).  Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF

noncomputable section

/-- the flag `ft` is off -/
def nft (n : PFl) : Bool := @Bool.rec (fun _ => Bool) true false n.ft
theorem nft_ok {n : PFl} (h : nft n = true) : n.ft = false := by
  unfold nft at h
  cases hf : n.ft with
  | false => rfl
  | true => rw [hf] at h; exact absurd h Bool.false_ne_true

/-! ## one run at one end -/

section
variable {p : RG.GPt} {rho : ℂ} {se2 se3 : Bool} {ρ3 rr w : ℝ}

/-- `Q2AF.run_endN` with the second record handed to the tests of the labels -/
theorem run_endB (hTK : EndTK) (x : PFl) (hft : x.ft = false) {α : Type} {O : Ops α} {R : α → ℂ → Prop} (H : OpsR O opsC R)
    (E : EndPt p rho se2 se3 ρ3 rr w) (hcls : (se2 || se3) = true) {a2 a3 : ℂ} (ha2 : p.1.x2 * a2 ^ 2 = 1) (ha3 : p.1.x3 * a3 ^ 2 = 1) {i : Inp α} (hi : InpR R i (inpC (bvOf p (ρ3 : ℂ)) a2 a3)) {m : α} (hm : R m (p.1.bm5 / p.1.bm1))
    {t : ℝ} (t0 : 0 < t) (hrt : rr ^ 3 = t ^ 2) {sa2 sa3 sr : Bool} (hA2 : RCF2.a2p p = pick sa2 a2 (-a2)) (hA3 : RCF2.a3p p = pick sa3 a3 (-a3)) (hK : rho ^ 3 = sB sr * (Complex.I * (t : ℂ))) {tv : α} (ht : R tv (t : ℂ))
    (fin : ∀ (L' : Lt2 ℂ) (N' : Pr2 ℂ), Lt2R R ((ptM x).run O i m tv sa2 sa3 se2 se3 sr) L' → Pr2R R (bPr x O i m tv sa2 sa3 se2 se3 sr) N' → ParB L' N' → LtF L' t rr → FinW L' rr w)
    (one : rr < 1 → ∀ (L' : Lt2 ℂ) (N' : Pr2 ℂ), Lt2R R ((ptM x).run O i m tv sa2 sa3 se2 se3 sr) L' → Pr2R R (bPr x O i m tv sa2 sa3 se2 se3 sr) N' → ParB L' N' → LtF L' t rr → Fin1 L' rr w) : OSS.TS.PairNe p rho (sB se2) (sB se3) := by
  obtain ⟨hTT, hKz⟩ := hTK p rho se2 se3 ρ3 rr w E
  have pk1 : ∀ f : Bool, sB f = pick f 1 (-1) := fun f => by cases f <;> rfl
  have hrho2 : rho ^ 2 = -p.2.2.2.2 := E.hR3.1.1.2.2.2.2.2.2.2.1
  have LL := law_of_label p E.hL hrho2 (E.hRel.2.2.2.2.2.2.2.2.2.2) E.h3
  obtain ⟨D, G, e, th, e1, l1, fU, fl, er, V⟩ := (ptM x).val E.ok hA2 hA3 (pk1 se2) (pk1 se3) hK ha2 ha3 LL hcls hTT hKz
  have hL := (ptM x).rel H hi hm ht sa2 sa3 se2 se3 sr
  have hN := bPr_rel x H hi hm ht sa2 sa3 se2 se3 sr
  have hp : ParB ((ptM x).run opsC (inpC (bvOf p (ρ3 : ℂ)) a2 a3) (p.1.bm5 / p.1.bm1) (t : ℂ) sa2 sa3 se2 se3 sr) (bPr x opsC (inpC (bvOf p (ρ3 : ℂ)) a2 a3) (p.1.bm5 / p.1.bm1) (t : ℂ) sa2 sa3 se2 se3 sr) :=
    parB_run x hft _ _ (t : ℂ) sa2 sa3 se2 se3 sr
  have er' : (ptM x).run opsC (inpC (bvOf p (ρ3 : ℂ)) a2 a3) (p.1.bm5 / p.1.bm1) (t : ℂ) sa2 sa3 se2 se3 sr = _ := er
  rw [er'] at hL hp
  have B := E.ok
  have hLt : LtF (lets2 opsC (edC (bvOf p (ρ3 : ℂ)) a2 a3) (msC (bvOf p (ρ3 : ℂ)) D) G fU fl (t : ℂ) sa2 sa3 se2 se3 sr) t rr :=
    ⟨lets2_t _ _ _ _ _ _ _ _ _ _ _ _, t0, E.rr0, E.rr1, hrt, VCHD.lets2_lw _ _ _ _ _ _ _ _ _ _ _, by rw [U0AN.G.lets2_la]; exact inv_ne_zero B.hm1⟩
  by_cases hz1 : RCF2.zetap p = 1
  · have rne : rr ≠ 1 := by
      intro h
      exact E.hR3.2 (bslot_one p rho (sB se2) (by rw [E.hrr, h]; norm_num) hz1)
    exact point2o E t0 hrt ha2 ha3 hA2 hA3 hK hTT hKz V D fU fl hz1 (one (lt_of_le_of_ne E.rr1 rne) _ _ hL hN hp hLt)
  · exact point2z E t0 hrt ha2 ha3 hA2 hA3 hK hTT hKz V D fU fl hz1 (fin _ _ hL hN hp hLt)

end

/-- one run with the mass given, segments over `A, B, R, K` -/
def oneB (n : PFl) (mv : WV) (B : Bx) (i : Inp WV) (T : PM) (sa2 sa3 se2 se3 sr : Bool) (R : BRec3) (g : Rng) : Bool :=
  let L := (ptM n).run (opsN B) (mapI (cvN B) i) (cvN B mv) (cvN B ⟨T, 0, 0⟩) sa2 sa3 se2 se3 sr
  let N := bPr n (opsN B) (mapI (cvN B) i) (cvN B mv) (cvN B ⟨T, 0, 0⟩) sa2 sa3 se2 se3 sr
  let rk := rkV B.w B.hq T R.c R.k
  andB (nft n) (andB (lbwBn B L N g.lg R rk) (lb1Bn B L N g.lg R rk))

section
variable {p : RG.GPt} {rho : ℂ} {cls : Fin 3} {ρ3 rr w σ r τ : ℝ}

/-- **one accepted run at an end with its own sign choice** -/
theorem oneB_end (hTK : EndTK) (n : PFl) (mv : WV) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (P : Pt B h q σ r) (hmw : WH σ r q mv (p.1.bm5 / p.1.bm1)) (E : EndPt p rho (se2F cls) (se3F cls) ρ3 rr w) {a2 a3 : ℂ}
    (ha2 : p.1.x2 * a2 ^ 2 = 1) (ha3 : p.1.x3 * a3 ^ 2 = 1)
    {i : Inp WV} (hi : InpR (WH σ r q) i (inpC (bvOf p (ρ3 : ℂ)) a2 a3)) {t : ℝ} (t0 : 0 < t) (hrt : rr ^ 3 = t ^ 2) {T : PM} (hT : Hold q T ((t : ℝ) : ℂ)) {sa2 sa3 sr : Bool} (hA2 : RCF2.a2p p = pick sa2 a2 (-a2)) (hA3 : RCF2.a3p p = pick sa3 a3 (-a3))
    (hK : rho ^ 3 = sB sr * (Complex.I * (t : ℂ))) {R : BRec3} {g : Rng} (hg : LgOK g.lg σ r) (ok : oneB n mv B i T sa2 sa3 (se2F cls) (se3F cls) sr R g = true) : OSS.TS.PairNe p rho (sB (se2F cls)) (sB (se3F cls)) := by
  obtain ⟨kf, ok⟩ := andB_spec ok
  obtain ⟨kw, k1⟩ := andB_spec ok
  have hrk := hold_rk P.fr hT E.rr0 hrt R.c R.k
  exact run_endB hTK n (nft_ok kf) (opsN_R P) E (cls_or cls) ha2 ha3 (mapI_rel (fun hx => nh_cv P hx) hi) (nh_cv P hmw) t0 hrt hA2 hA3 hK (nh_cv P (wh_of hT))
    (fun L' N' hL' hN' hp F => lbwBn_ok P hL' hN' hp F hg hrk E.w0 kw) (fun q2 L' N' hL' hN' hp F => lb1Bn_ok P hL' hN' hp F hg hrk q2 E.w0 k1)

end

/-! ## the rules on an input -/

section
variable (mv : WV)

/-- the test of one further choice of signs -/
def othBn (B : Bx) (i : Inp WV) (g : Rng) (cls : Fin 3) (sa2 sa3 : Bool) (c : OthS PFl BRec3) : Bool :=
  @OthS.rec PFl BRec3 (fun _ => Bool)
    (fun s => andB (okM (othT (opsW B) i (se2F cls) (se3F cls) sa2 sa3 s).2.a) (rpB B.w (B.sub (othT (opsW B) i (se2F cls) (se3F cls) sa2 sa3 s).1 ⟨oneP, 0, 0⟩)))
    (fun s n R => andB (andB (okM (othT (opsW B) i (se2F cls) (se3F cls) sa2 sa3 s).2.a) (andB (wzB (othT (opsW B) i (se2F cls) (se3F cls) sa2 sa3 s).1) (rpB B.w (othT (opsW B) i (se2F cls) (se3F cls) sa2 sa3 s).1)))
      (oneB n mv B i (othT (opsW B) i (se2F cls) (se3F cls) sa2 sa3 s).1.a sa2 sa3 (se2F cls) (se3F cls) s R g)) c

section
variable {p : RG.GPt} {rho : ℂ} {cls : Fin 3} {ρ3 rr w σ r τ : ℝ}

theorem othBn_end (hTK : EndTK) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (P : Pt B h q σ r) (hmw : WH σ r q mv (p.1.bm5 / p.1.bm1)) (E : EndPt p rho (se2F cls) (se3F cls) ρ3 rr w) {a2 a3 : ℂ} (ha2 : p.1.x2 * a2 ^ 2 = 1) (ha3 : p.1.x3 * a3 ^ 2 = 1)
    {i : Inp WV} (hi : InpR (WH σ r q) i (inpC (bvOf p (ρ3 : ℂ)) a2 a3)) {g : Rng} (hg : LgOK g.lg σ r) {sa2 sa3 : Bool} (A2 : RCF2.a2p p = sB sa2 * a2) (A3 : RCF2.a3p p = sB sa3 * a3)
    (lab : 1 + sB sa2 * ((p.1.rho2 : ℂ) * a2) + sB sa3 * ((ρ3 : ℂ) * a3) = rho ^ 3 * (1 + sB (se2F cls) * (sB sa2 * ((p.1.rho2 : ℂ) * a2)) + sB (se3F cls) * (sB sa3 * ((ρ3 : ℂ) * a3))))
    (c : OthS PFl BRec3) (ok : othBn mv B i g cls sa2 sa3 c = true) : OSS.TS.PairNe p rho (sB (se2F cls)) (sB (se3F cls)) := by
  have hrho2 : rho ^ 2 = -(rr : ℂ) := by rw [← E.hrr]; exact E.hR3.1.1.2.2.2.2.2.2.2.1
  obtain ⟨sr', t', hK, t0, t1, hrt⟩ := rho_t hrho2 E.rr0 E.rr1
  have H := opsR P
  have hI : ∀ {x : WV} {x' : ℂ}, WH σ r q x x' → okM ((opsW B).inv x).a = true → opsC.inv x' ≠ 0 := fun hx hk => inv_ne_zero (wh_ne P hx hk)
  have pk : ∀ (f : Bool) (x : ℂ), sB f * x = pick f x (-x) := fun f x => by cases f <;> simp [pick, sB_f, sB_t]
  have ss : ∀ f f' : Bool, sB f * sB f' = 1 ∧ f = f' ∨ sB f * sB f' = -1 := fun f f' => by cases f <;> cases f' <;> simp [sB_f, sB_t]
  cases c with
  | big s =>
    exfalso
    obtain ⟨k1, k2⟩ := andB_spec ok
    have hQ := othT_ne H (okI := fun v => okM v.a) hI hi (se2F cls) (se3F cls) sa2 sa3 s k1
    have hv := othT_val (s := sr') (t := t') hQ hK lab
    have hr' := othT_rel H hi (se2F cls) (se3F cls) sa2 sa3 s
    rw [hv] at hr'
    have hp := rp_ok P.fr P.hσ P.hr (wh_sub P hr' (wh_of (one_hold q))) k2
    rcases ss s sr' with ⟨e, -⟩ | e
    · rw [e, one_mul, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hp; linarith
    · rw [e, Complex.sub_re, neg_one_mul, Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hp; linarith
  | run s n R =>
    obtain ⟨k1, k2⟩ := andB_spec ok
    obtain ⟨kq, k1⟩ := andB_spec k1
    obtain ⟨kz, kp⟩ := andB_spec k1
    have hQ := othT_ne H (okI := fun v => okM v.a) hI hi (se2F cls) (se3F cls) sa2 sa3 s kq
    have hv := othT_val (s := sr') (t := t') hQ hK lab
    have hr' := othT_rel H hi (se2F cls) (se3F cls) sa2 sa3 s
    rw [hv] at hr'
    have hp := rp_ok P.fr P.hσ P.hr hr' kp
    rcases ss s sr' with ⟨e, rfl⟩ | e
    · rw [e, one_mul] at hr'
      exact oneB_end hTK n mv P hmw E ha2 ha3 hi t0 hrt (wz_ok hr' kz) (by rw [A2]; exact pk sa2 a2) (by rw [A3]; exact pk sa3 a3) hK hg k2
    · exfalso
      rw [e, neg_one_mul, Complex.neg_re, Complex.ofReal_re] at hp; linarith

theorem othBn_both (hTK : EndTK) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (P : Pt B h q σ r) (hmw : WH σ r q mv (p.1.bm5 / p.1.bm1)) (E : EndPt p rho (se2F cls) (se3F cls) ρ3 rr w) {a2 a3 : ℂ} (ha2 : p.1.x2 * a2 ^ 2 = 1) (ha3 : p.1.x3 * a3 ^ 2 = 1)
    {i : Inp WV} (hi : InpR (WH σ r q) i (inpC (bvOf p (ρ3 : ℂ)) a2 a3)) {g : Rng} (hg : LgOK g.lg σ r) {sa2 sa3 : Bool} (ho : othB (se2F cls) (se3F cls) sa2 sa3 = true) (A2 : RCF2.a2p p = sB sa2 * a2) (A3 : RCF2.a3p p = sB sa3 * a3)
    (lab : 1 + sB sa2 * ((p.1.rho2 : ℂ) * a2) + sB sa3 * ((ρ3 : ℂ) * a3) = rho ^ 3 * (1 + sB (se2F cls) * (sB sa2 * ((p.1.rho2 : ℂ) * a2)) + sB (se3F cls) * (sB sa3 * ((ρ3 : ℂ) * a3))))
    (c1 c2 : OthS PFl BRec3) (k1 : othBn mv B i g cls (o1F cls).1 (o1F cls).2 c1 = true) (k2 : othBn mv B i g cls (o2F cls).1 (o2F cls).2 c2 = true) : OSS.TS.PairNe p rho (sB (se2F cls)) (sB (se3F cls)) := by
  rcases oth_two cls ho with e | e
  · rw [← e] at k1; exact othBn_end mv hTK P hmw E ha2 ha3 hi hg A2 A3 lab c1 k1
  · rw [← e] at k2; exact othBn_end mv hTK P hmw E ha2 ha3 hi hg A2 A3 lab c2 k2

end

/-- `tau < 1`, the sign number away from 0 -/
def pairXBn (B : Bx) (i : Inp WV) (T : PM) (cls : Fin 3) (n : PFl) (R : BRec3) : Bool := andB (preC B i T R.g (se2F cls) (se3F cls)) (oneB n mv B i T false false (se2F cls) (se3F cls) (srF cls) R R.g)

/-- `tau < 1`, no condition on the sign number -/
def crossXBn (B : Bx) (i : Inp WV) (T : PM) (cls : Fin 3) (n : PFl) (R : BRec3) (c1 c2 : OthS PFl BRec3) : Bool :=
  andB (andB (rpB B.w ⟨T, 0, 0⟩) (andB (rngB B R.g) (ltB B.w T))) (andB (oneB n mv B i T false false (se2F cls) (se3F cls) (srF cls) R R.g)
    (andB (othBn mv B i R.g cls (o1F cls).1 (o1F cls).2 c1) (othBn mv B i R.g cls (o2F cls).1 (o2F cls).2 c2)))


/-- any `tau > 0`, the sign number away from 0: main run, and mirror run with `1 / tau` -/
def faceXBn (B : Bx) (i : Inp WV) (T : PM) (cls : Fin 3) (n m : PFl) (R M : BRec3) : Bool :=
  andB (andB (rpB B.w ⟨T, 0, 0⟩) (andB (rngB B R.g) (reB B.w (sgV B i (se2F cls) (se3F cls)))))
    (andB (oneB n mv B i T false false (se2F cls) (se3F cls) (srF cls) R R.g) (oneB m mv B i (WCDN.mirT B T) (se2F cls) (se3F cls) (se2F cls) (se3F cls) (!(srF cls)) M R.g))

/-- any `tau > 0`, no condition on the sign number -/
def crossFXBn (B : Bx) (i : Inp WV) (T : PM) (cls : Fin 3) (n m : PFl) (R M : BRec3) (c1 c2 : OthS PFl BRec3) : Bool :=
  andB (andB (rpB B.w ⟨T, 0, 0⟩) (rngB B R.g))
    (andB (andB (oneB n mv B i T false false (se2F cls) (se3F cls) (srF cls) R R.g) (oneB m mv B i (WCDN.mirT B T) (se2F cls) (se3F cls) (se2F cls) (se3F cls) (!(srF cls)) M R.g))
      (andB (othBn mv B i R.g cls (o1F cls).1 (o1F cls).2 c1) (othBn mv B i R.g cls (o2F cls).1 (o2F cls).2 c2)))

variable {p : RG.GPt} {rho : ℂ} {cls : Fin 3} {ρ3 rr w σ r τ : ℝ}

/-- **the four rules, sound at every end** -/
theorem fourXBn (hTK : EndTK) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (P : Pt B h q σ r) (hmw : WH σ r q mv (p.1.bm5 / p.1.bm1)) (E : EndPt p rho (se2F cls) (se3F cls) ρ3 rr w) {a2 a3 : ℂ} (ha2 : p.1.x2 * a2 ^ 2 = 1) (ha3 : p.1.x3 * a3 ^ 2 = 1)
    (law : 1 + (p.1.rho2 : ℂ) * a2 + (ρ3 : ℂ) * a3 = sB (srF cls) * (Complex.I * (τ : ℂ)) * (1 + sB (se2F cls) * ((p.1.rho2 : ℂ) * a2) + sB (se3F cls) * ((ρ3 : ℂ) * a3)))
    {i : Inp WV} (hi : InpR (WH σ r q) i (inpC (bvOf p (ρ3 : ℂ)) a2 a3)) {T : PM} (hT : Hold q T ((τ : ℝ) : ℂ)) :
    (∀ (n : PFl) (R : BRec3), pairXBn mv B i T cls n R = true → OSS.TS.PairNe p rho (sB (se2F cls)) (sB (se3F cls))) ∧
    (∀ (n m : PFl) (R M : BRec3), faceXBn mv B i T cls n m R M = true → OSS.TS.PairNe p rho (sB (se2F cls)) (sB (se3F cls))) ∧
    (∀ (n : PFl) (R : BRec3) (c1 c2 : OthS PFl BRec3), crossXBn mv B i T cls n R c1 c2 = true → OSS.TS.PairNe p rho (sB (se2F cls)) (sB (se3F cls))) ∧
    (∀ (n m : PFl) (R M : BRec3) (c1 c2 : OthS PFl BRec3), crossFXBn mv B i T cls n m R M c1 c2 = true → OSS.TS.PairNe p rho (sB (se2F cls)) (sB (se3F cls))) := by
  obtain ⟨a20, a30, e2, e3, hrho2⟩ := E.sgn ha2 ha3
  have pk : ∀ (f : Bool) (x : ℂ), sB f * x = pick f x (-x) := fun f x => by cases f <;> simp [pick, sB_f, sB_t]
  have pos : rpB B.w ⟨T, 0, 0⟩ = true → 0 < τ := fun kt => by
    have := rp_ok P.fr P.hσ P.hr (wh_of (σ := σ) (r := r) hT) kt
    rwa [Complex.ofReal_re] at this
  have mir : ∀ (m : PFl) (M : BRec3) (g : Rng), LgOK g.lg σ r → 0 < τ → RCF2.a2p p = sB (se2F cls) * a2 → RCF2.a3p p = sB (se3F cls) * a3 → rho ^ 3 = sB (!(srF cls)) * (Complex.I * ((τ⁻¹ : ℝ) : ℂ)) → rr ^ 3 = (τ⁻¹) ^ 2 →
      oneB m mv B i (WCDN.mirT B T) (se2F cls) (se3F cls) (se2F cls) (se3F cls) (!(srF cls)) M g = true → OSS.TS.PairNe p rho (sB (se2F cls)) (sB (se3F cls)) := by
    intro m M g hg t0 A2 A3 hK hrt kr
    have hT' : Hold q (WCDN.mirT B T) (((τ⁻¹ : ℝ)) : ℂ) := by rw [Complex.ofReal_inv]; exact hold_rcp P.fr hT
    exact oneB_end hTK m mv P hmw E ha2 ha3 hi (inv_pos.mpr t0) hrt hT' (by rw [A2]; exact pk _ a2) (by rw [A3]; exact pk _ a3) hK hg kr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R ok
    obtain ⟨k1, k2⟩ := andB_spec ok
    obtain ⟨t0, tl, hg, hH⟩ := pre_ok P hi hT (cls_or cls) (r2 := p.1.rho2) (r3 := ρ3) rfl E.h2p rfl E.h3p a30 rfl k1
    obtain ⟨A2, A3, hK, hrt⟩ := sgn_main (cls_or cls) E.h2p.ne' E.h3p.ne' a20 a30 rfl t0 tl law e2 e3 hrho2 E.rr0 E.rr1 E.lab hH
    exact oneB_end hTK n mv P hmw E ha2 ha3 hi t0 hrt hT (sa2 := false) (sa3 := false) A2 A3 hK hg k2
  · intro n m R M ok
    obtain ⟨k1, k2⟩ := andB_spec ok
    obtain ⟨kt, k1⟩ := andB_spec k1
    obtain ⟨kg, ks⟩ := andB_spec k1
    obtain ⟨km, kr⟩ := andB_spec k2
    have t0 := pos kt
    have hg := rng_ok P kg
    have hH := sgV_ok P hi (cls_or cls) (r2 := p.1.rho2) (r3 := ρ3) rfl E.h2p rfl E.h3p a30 rfl ks
    rcases sgn_any (cls_or cls) E.h2p.ne' E.h3p.ne' a20 a30 rfl t0 law e2 e3 hrho2 E.rr0 E.lab with ⟨A2, A3, hK, hrt⟩ | ⟨A2, A3, hK, hrt⟩ | ⟨k, -⟩
    · exact oneB_end hTK n mv P hmw E ha2 ha3 hi t0 hrt hT (sa2 := false) (sa3 := false) A2 A3 hK hg km
    · exact mir m M _ hg t0 A2 A3 hK hrt kr
    · exact absurd k hH
  · intro n R c1 c2 ok
    obtain ⟨k1, k2⟩ := andB_spec ok
    obtain ⟨kt, k1⟩ := andB_spec k1
    obtain ⟨kg, kl⟩ := andB_spec k1
    obtain ⟨km, ko⟩ := andB_spec k2
    obtain ⟨ko1, ko2⟩ := andB_spec ko
    have t0 := pos kt
    have hg := rng_ok P kg
    rcases sgn_all (cls_or cls) E.h2p.ne' E.h3p.ne' a20 a30 rfl t0 (lt_ok P.fr hT kl) law e2 e3 hrho2 E.rr0 E.rr1 E.lab with ⟨A2, A3, hK, hrt⟩ | ⟨-, sa2, sa3, ho, A2, A3, lab⟩
    · exact oneB_end hTK n mv P hmw E ha2 ha3 hi t0 hrt hT (sa2 := false) (sa3 := false) A2 A3 hK hg km
    · exact othBn_both mv hTK P hmw E ha2 ha3 hi hg ho A2 A3 lab c1 c2 ko1 ko2
  · intro n m R M c1 c2 ok
    obtain ⟨k1, k2⟩ := andB_spec ok
    obtain ⟨kt, kg⟩ := andB_spec k1
    obtain ⟨km, ko⟩ := andB_spec k2
    obtain ⟨km, kr⟩ := andB_spec km
    obtain ⟨ko1, ko2⟩ := andB_spec ko
    have t0 := pos kt
    have hg := rng_ok P kg
    rcases sgn_any (cls_or cls) E.h2p.ne' E.h3p.ne' a20 a30 rfl t0 law e2 e3 hrho2 E.rr0 E.lab with ⟨A2, A3, hK, hrt⟩ | ⟨A2, A3, hK, hrt⟩ | ⟨-, sa2, sa3, ho, A2, A3, lab⟩
    · exact oneB_end hTK n mv P hmw E ha2 ha3 hi t0 hrt hT (sa2 := false) (sa3 := false) A2 A3 hK hg km
    · exact mir m M _ hg t0 A2 A3 hK hrt kr
    · exact othBn_both mv hTK P hmw E ha2 ha3 hi hg ho A2 A3 lab c1 c2 ko1 ko2

end

section
variable {κ : Type} (mv : WV)

/-- the rules `pair` .. `crossF` on an input, any `tau` -/
def inpXnBn (B : Bx) (i : Inp WV) (T : PM) (cls : Fin 3) (x : RulS κ PFl BRec3) : Bool :=
  @RulS.rec κ PFl BRec3 (fun _ => Bool) (fun _ _ => false) (fun a n R => pairXBn mv B i T cls n R) (fun a n m R M => faceXBn mv B i T cls n m R M) (fun a n R c1 c2 => crossXBn mv B i T cls n R c1 c2)
    (fun a n m R M c1 c2 => crossFXBn mv B i T cls n m R M c1 c2) x

theorem endXnBn {p : RG.GPt} {rho : ℂ} {cls : Fin 3} {ρ3 rr w σ r τ : ℝ} {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (P : Pt B h q σ r) (hmw : WH σ r q mv (p.1.bm5 / p.1.bm1)) (E : EndPt p rho (se2F cls) (se3F cls) ρ3 rr w) {a2 a3 : ℂ} (ha2 : p.1.x2 * a2 ^ 2 = 1) (ha3 : p.1.x3 * a3 ^ 2 = 1)
    (law : 1 + (p.1.rho2 : ℂ) * a2 + (ρ3 : ℂ) * a3 = sB (srF cls) * (Complex.I * (τ : ℂ)) * (1 + sB (se2F cls) * ((p.1.rho2 : ℂ) * a2) + sB (se3F cls) * ((ρ3 : ℂ) * a3)))
    {i : Inp WV} (hi : InpR (WH σ r q) i (inpC (bvOf p (ρ3 : ℂ)) a2 a3)) {T : PM} (hT : Hold q T ((τ : ℝ) : ℂ)) (x : RulS κ PFl BRec3) (ok : inpXnBn mv B i T cls x = true) : OSS.TS.PairNe p rho (sB (se2F cls)) (sB (se3F cls)) := by
  cases x with
  | mass F d => exact absurd ok Bool.false_ne_true
  | pair a n R => exact (fourXBn mv endTK P hmw E ha2 ha3 law hi hT).1 n R ok
  | face a n m R M => exact (fourXBn mv endTK P hmw E ha2 ha3 law hi hT).2.1 n m R M ok
  | cross a n R c1 c2 => exact (fourXBn mv endTK P hmw E ha2 ha3 law hi hT).2.2.1 n R c1 c2 ok
  | crossF a n m R M c1 c2 => exact (fourXBn mv endTK P hmw E ha2 ha3 law hi hT).2.2.2 n m R M c1 c2 ok

end

/-! ## the end test of a chart -/

section
variable {κ : Type} (ar : κ → AriS BRec3) (pt : PFl → Prg)

def kwTB (c : ChG) (sg : Bool) (cls : Fin 3) (B : Bx) (e : Nat → PM) (x : KwR κ) : Bool :=
  let i := inpGW B e c sg
  andB (mwK B i x.F x.k x.m) (inpXnBn (F2NG.rW x.m) (mwBx B (mwV B i x.F x.k x.m).a) i (evG B.w B.hq e c.Tn) cls x.R)

variable {P : ParamFam} {C : MixChartGP P} {c : ChG} {x : Nat → ℝ} {env : Nat → ℂ}

/-- **an accepted box with relation K: no pair at a block with a real mass** -/
theorem kw_okB (L : ChLG C c) (hs : SolGP C x env) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (Q : Pt B h q (P.sigx x) 1) {envP : Nat → PM} (henv : ∀ i, Hold q (envP i) (env i)) (sg : Bool) (y : KwR κ)
    (ok : kwTB c sg C.cls B envP y = true) (hR : RealB (sgB sg (blkGP C x env))) : PairPt C.cls (RCLOC.relabel12 (sgB sg (blkGP C x env))) := by
  obtain ⟨k0, kp⟩ := andB_spec (show andB (mwK B (inpGW B envP c sg) y.F y.k y.m) (inpXnBn (F2NG.rW y.m) (mwBx B (mwV B (inpGW B envP c sg) y.F y.k y.m).a) (inpGW B envP c sg) (evG B.w B.hq envP c.Tn) C.cls y.R) = true from ok)
  obtain ⟨-, him, hr5⟩ := hR
  intro p rho rr hp hRel hY hx2 hx3 hrr rr1 hL hR3 w hw hM
  obtain ⟨K, hin⟩ := blk_facts L hs sg
  rw [← hp] at him hr5 K
  have hmu : p.1.bm5 / p.1.bm1 = ((p.1.r5 : ℝ) : ℂ) := Complex.ext (by simp [RG.BK.r5]) (by simp [him])
  have hOk : (bvOf p ((P.rho3p x : ℝ) : ℂ)).Ok := by
    have hb5 : p.1.bm5 ≠ 0 := by
      intro h0
      have h6 : p.1.r5 = 0 := by unfold RG.BK.r5; rw [h0, zero_div]; rfl
      rw [h6] at hr5
      exact lt_irrefl _ hr5
    have k := blkH_of_rel hRel ((p.1.rho2 : ℝ) : ℂ) ((P.rho3p x : ℝ) : ℂ) (bm2_rel hRel) (bm3_rel hRel K.com) hb5 (Complex.ofReal_ne_zero.mpr K.h2p.ne') (Complex.ofReal_ne_zero.mpr K.h3p.ne')
    show BlkH ((p.1.rho2 : ℝ) : ℂ) ((P.rho3p x : ℝ) : ℂ) p.1.x2 p.1.x3 p.1.y2 p.1.y3 p.1.d25 p.1.d35 p.1.d12 p.1.d13 p.1.d23 p.1.bm1 p.1.bm5 p.2.1
    rw [hY]
    exact k
  have hi := inpGW_rel Q henv c sg
  rw [hin p hp] at hi
  have hv := mwV_ok Q hr5 hi hOk hmu K.g2 K.g3 y.F y.k y.m k0
  have hs0 : 0 < pick y.m p.1.r5 (p.1.r5)⁻¹ := by
    cases y.m with
    | false => exact hr5
    | true => exact inv_pos.mpr hr5
  have Q' := mwBx_pt Q hs0 hv
  have hi2 : InpR (WH (P.sigx x) (pick y.m p.1.r5 (p.1.r5)⁻¹) q) (inpGW B envP c sg) (inpGP (P.sigx x) (pick y.m p.1.r5 (p.1.r5)⁻¹) env c sg) := inpGW_rel Q' henv c sg
  rw [inpGP_r, hin p hp] at hi2
  have hT : Hold q (evG B.w B.hq envP c.Tn) ((P.tauOf x : ℝ) : ℂ) := by rw [← L.t x env hs.1 hs.2.1]; exact hold_ev Q.fr envP env henv c.Tn
  have hmw : WH (P.sigx x) (pick y.m p.1.r5 (p.1.r5)⁻¹) q (F2NG.rW y.m) (p.1.bm5 / p.1.bm1) := by
    have h1 := rW_ok y.m (σ := P.sigx x) (r := pick y.m p.1.r5 (p.1.r5)⁻¹) q
    have e : (pick y.m (pick y.m p.1.r5 (p.1.r5)⁻¹) (pick y.m p.1.r5 (p.1.r5)⁻¹)⁻¹ : ℝ) = p.1.r5 := by
      cases y.m with
      | false => rfl
      | true => exact inv_inv _
    rw [e] at h1
    rw [hmu]
    exact h1
  exact endXnBn (F2NG.rW y.m) Q' hmw ⟨bm3_rel hRel K.com, K.h3p, K.h2p, bm2_rel hRel, hx2, hx3, hRel, hY, hL, hR3, hrr, rr1, hw, hM⟩ K.g2 K.g3 K.law hi2 hT y.R kp

def kpTB (c : ChG) (sg : Bool) (cls : Fin 3) (B : Bx) (e : Nat → PM) (x : KpR κ) : Bool :=
  let i := inpGW B e c sg
  andB (okM ((opsW B).inv (nmD (opsW B) (edges (opsW B) i x.F) x.k)).a) (inpXnBn (mvP B i x.F x.k) B i (evG B.w B.hq e c.Tn) cls x.R)

/-- **an accepted box: no pair at a block with a real mass** -/
theorem kp_okB (L : ChLG C c) (hs : SolGP C x env) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (Q : Pt B h q (P.sigx x) 1) {envP : Nat → PM} (henv : ∀ i, Hold q (envP i) (env i)) (sg : Bool) (y : KpR κ)
    (ok : kpTB c sg C.cls B envP y = true) (hR : RealB (sgB sg (blkGP C x env))) : PairPt C.cls (RCLOC.relabel12 (sgB sg (blkGP C x env))) := by
  obtain ⟨k0, kp⟩ := andB_spec (show andB (okM ((opsW B).inv (nmD (opsW B) (edges (opsW B) (inpGW B envP c sg) y.F) y.k)).a) (inpXnBn (mvP B (inpGW B envP c sg) y.F y.k) B (inpGW B envP c sg) (evG B.w B.hq envP c.Tn) C.cls y.R) = true from ok)
  obtain ⟨-, him, hr5⟩ := hR
  intro p rho rr hp hRel hY hx2 hx3 hrr rr1 hL hR3 w hw hM
  obtain ⟨K, hin⟩ := blk_facts L hs sg
  rw [← hp] at him hr5 K
  have hmu : p.1.bm5 / p.1.bm1 = ((p.1.r5 : ℝ) : ℂ) := Complex.ext (by simp [RG.BK.r5]) (by simp [him])
  have hOk : (bvOf p ((P.rho3p x : ℝ) : ℂ)).Ok := by
    have hb5 : p.1.bm5 ≠ 0 := by
      intro h0
      have h6 : p.1.r5 = 0 := by unfold RG.BK.r5; rw [h0, zero_div]; rfl
      rw [h6] at hr5
      exact lt_irrefl _ hr5
    have k := blkH_of_rel hRel ((p.1.rho2 : ℝ) : ℂ) ((P.rho3p x : ℝ) : ℂ) (bm2_rel hRel) (bm3_rel hRel K.com) hb5 (Complex.ofReal_ne_zero.mpr K.h2p.ne') (Complex.ofReal_ne_zero.mpr K.h3p.ne')
    show BlkH ((p.1.rho2 : ℝ) : ℂ) ((P.rho3p x : ℝ) : ℂ) p.1.x2 p.1.x3 p.1.y2 p.1.y3 p.1.d25 p.1.d35 p.1.d12 p.1.d13 p.1.d23 p.1.bm1 p.1.bm5 p.2.1
    rw [hY]
    exact k
  have hi := inpGW_rel Q henv c sg
  rw [hin p hp] at hi
  have hT : Hold q (evG B.w B.hq envP c.Tn) ((P.tauOf x : ℝ) : ℂ) := by rw [← L.t x env hs.1 hs.2.1]; exact hold_ev Q.fr envP env henv c.Tn
  have hmw : WH (P.sigx x) 1 q (mvP B (inpGW B envP c sg) y.F y.k) (p.1.bm5 / p.1.bm1) := by
    have HO := opsR Q
    have hE := edges_rel HO hi y.F
    rw [edges_val hOk K.g2 K.g3 y.F] at hE
    have U := unit_of hOk
    have hN := nmN_rel HO hE y.k
    have hD := nmD_rel HO hE y.k
    rw [nm_val U K.g2 K.g3 y.k] at hN
    have hD0 := wh_ne Q hD k0
    have h1 := HO.mul hN (HO.inv hD)
    have e : opsC.mul ((bvOf p ((P.rho3p x : ℝ) : ℂ)).m5 / (bvOf p ((P.rho3p x : ℝ) : ℂ)).m1 * nmD opsC (edC (bvOf p ((P.rho3p x : ℝ) : ℂ)) (C.a2p x env) (-(C.Pp x env / ((P.rho3p x : ℝ) : ℂ)))) y.k)
        (opsC.inv (nmD opsC (edC (bvOf p ((P.rho3p x : ℝ) : ℂ)) (C.a2p x env) (-(C.Pp x env / ((P.rho3p x : ℝ) : ℂ)))) y.k)) = p.1.bm5 / p.1.bm1 := by
      show p.1.bm5 / p.1.bm1 * _ * _⁻¹ = _
      rw [mul_assoc, mul_inv_cancel₀ hD0, mul_one]
    rw [e] at h1
    exact h1
  exact endXnBn _ Q hmw ⟨bm3_rel hRel K.com, K.h3p, K.h2p, bm2_rel hRel, hx2, hx3, hRel, hY, hL, hR3, hrr, rr1, hw, hM⟩ K.g2 K.g3 K.law hi hT y.R kp

end

end

end Q2SM

#print axioms Q2SM.endXnBn
#print axioms Q2SM.kw_okB
#print axioms Q2SM.kp_okB

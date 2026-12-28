import Q2SM.CloseT2

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-! # Q2SM.RelB1 (pmQ2cells1, 2026-12-24; input 3, hD): **THE COEFFICIENT `b3` WITH ITS CANCELLATION TAKEN FIRST**

In `coef2` the coefficient `b3 = mu lw2 (om g - 3 t o S TE)`, `g = V mu X3 - 3 ((at3 - t) mF + tF)`, holds `tF = t T E2 (l l1 - s W1 E2)` (`s = 1 + r2 + r3`).  With `v = t T E2 l l1` and `u = t s W1`:  `tF = v - u TE`, hence

  `b3 = mu lw2 (om (V mu X3 - 3 ((at3 - t) mF + v)) - 3 (t o S - om u) TE)`.

Near `tau = 1` with a light body 2 the numbers `o S` and `om s W1` agree at the labels `w`, `w^2` up to the third power of `sigma`: here their difference is taken before the large factor `TE`.
* `lw1`, `bPr`: the numbers `u`, `v` of a run;  `ParB`, **`parB_run`** (runs with `ft = false`);  `coefB`, `coefB_rel`, **`coefB_eq`**;
* `lcFBn`, **`lbwBn`**, **`lb1Bn`**: the tests of the six labels in the floating arithmetic of `DHFL.AriNV1`, records unchanged.
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG Q2AF

noncomputable section

/-! ## two further numbers of a run -/

structure Pr2 (α : Type) where
  u : α
  v : α

structure Pr2R {α β : Type} (R : α → β → Prop) (x : Pr2 α) (y : Pr2 β) : Prop where
  u : R x.u y.u
  v : R x.v y.v

theorem pickR2 {α β : Type} {R : α → β → Prop} (b : Bool) {x y : α} {x' y' : β} (h : R x x') (h' : R y y') : R (pick b x y) (pick b x' y') := by
  cases b with
  | false => exact h
  | true => exact h'

section
variable {α β : Type}

/-- the numbers `W1 = 1 - c` and `l` of `U0AN.G.let4` -/
def lw1 (O : Ops α) (E : Ed α) (fl : Bool) (t : α) (sa2 sa3 se2 se3 sr : Bool) : Pr2 α :=
  let c := pick sr (O.mul (O.cst 0 1208925819614629174706176) t) (O.neg (O.mul (O.cst 0 1208925819614629174706176) t))
  let W1 := O.sub (O.cst 1208925819614629174706176 0) c
  let W2 := O.mul (O.mul E.a22 (pick sa2 E.a2 (O.neg E.a2))) (O.sub (O.cst 1208925819614629174706176 0) (pick se2 c (O.neg c)))
  let W3 := O.mul (O.mul E.a32 (pick sa3 E.a3 (O.neg E.a3))) (O.sub (O.cst 1208925819614629174706176 0) (pick se3 c (O.neg c)))
  ⟨W1, pick fl (O.sub W3 W2) (O.mul (O.sub W2 W1) (O.mul E.a32 (O.inv E.r3)))⟩

theorem lw1_rel {O : Ops α} {P : Ops β} {R : α → β → Prop} (H : OpsR O P R) {E : Ed α} {E' : Ed β} (hE : EdR R E E') (fl : Bool) {t : α} {t' : β} (ht : R t t') (sa2 sa3 se2 se3 sr : Bool) :
    Pr2R R (lw1 O E fl t sa2 sa3 se2 se3 sr) (lw1 P E' fl t' sa2 sa3 se2 se3 sr) := by
  have k1 := H.cst 1208925819614629174706176 0
  have hc := pickR2 sr (H.mul (H.cst 0 1208925819614629174706176) ht) (H.neg (H.mul (H.cst 0 1208925819614629174706176) ht))
  have h1 := H.sub k1 hc
  have h2 := H.mul (H.mul hE.a22 (pickR2 sa2 hE.a2 (H.neg hE.a2))) (H.sub k1 (pickR2 se2 hc (H.neg hc)))
  have h3 := H.mul (H.mul hE.a32 (pickR2 sa3 hE.a3 (H.neg hE.a3))) (H.sub k1 (pickR2 se3 hc (H.neg hc)))
  exact ⟨h1, pickR2 fl (H.sub h3 h2) (H.mul (H.sub h2 h1) (H.mul hE.a32 (H.inv hE.r3)))⟩

/-- **the numbers `u = t s W1` and `v = t T E2 l l1` of the run `ptM x`** -/
def bPr (x : PFl) (O : Ops α) (i : Inp α) (m t : α) (sa2 sa3 se2 se3 sr : Bool) : Pr2 α :=
  let E := edges O i x.F
  let M := masM O E m x.F.y1
  let G := (netX x).f O E M
  let q := lw1 O E x.fl t sa2 sa3 se2 se3 sr
  ⟨O.mul t (O.mul (O.add (O.cst 1208925819614629174706176 0) (O.add E.r2 E.r3)) q.u), O.mul (O.mul t (O.mul G.T G.E2)) (O.mul q.v G.l1)⟩

theorem bPr_rel (x : PFl) {O : Ops α} {P : Ops β} {R : α → β → Prop} (H : OpsR O P R) {i : Inp α} {i' : Inp β} (hi : InpR R i i') {m : α} {m' : β} (hm : R m m') {t : α} {t' : β} (ht : R t t') (sa2 sa3 se2 se3 sr : Bool) :
    Pr2R R (bPr x O i m t sa2 sa3 se2 se3 sr) (bPr x P i' m' t' sa2 sa3 se2 se3 sr) := by
  have hE := edges_rel H hi x.F
  have hM := masM_rel H hE hm x.F.y1
  have hG := (netX x).rel H hE hM
  have hq := lw1_rel H hE x.fl ht sa2 sa3 se2 se3 sr
  exact ⟨H.mul ht (H.mul (H.add (H.cst _ _) (H.add hE.r2 hE.r3)) hq.u), H.mul (H.mul ht (H.mul hG.T hG.E2)) (H.mul hq.v hG.l1)⟩

end

/-- `tF = v - u TE` -/
def ParB (L : Lt2 ℂ) (N : Pr2 ℂ) : Prop := L.tF = N.v - N.u * L.TE

theorem let4_b (E : Ed ℂ) (M : Ms ℂ) (G : Rg4 ℂ) (fU : Nat) (fl : Bool) (fe : Nat) (t : ℂ) (sa2 sa3 se2 se3 sr : Bool) :
    (let4 opsC E M G fU fl fe false t sa2 sa3 se2 se3 sr).tF = t * (G.T * G.E2) * ((lw1 opsC E fl t sa2 sa3 se2 se3 sr).v * G.l1 - (opsC.cst 1208925819614629174706176 0 + (E.r2 + E.r3)) * ((lw1 opsC E fl t sa2 sa3 se2 se3 sr).u * G.E2)) ∧
      (let4 opsC E M G fU fl fe false t sa2 sa3 se2 se3 sr).TE = G.T * (G.E2 * G.E2) := by
  cases E; cases M; cases G
  exact ⟨rfl, rfl⟩

/-- **the two records of a run belong together**, whatever the input -/
theorem parB_run (x : PFl) (hx : x.ft = false) (i : Inp ℂ) (m t : ℂ) (sa2 sa3 se2 se3 sr : Bool) : ParB ((ptM x).run opsC i m t sa2 sa3 se2 se3 sr) (bPr x opsC i m t sa2 sa3 se2 se3 sr) := by
  have e1 : (ptM x).run opsC i m t sa2 sa3 se2 se3 sr = runM (netX x) x.n x.F x.F.y1 x.fU x.fl x.fe x.ft opsC i m t sa2 sa3 se2 se3 sr := rfl
  rw [e1, runM_eq, hx]
  unfold ParB
  dsimp only [bPr]
  generalize edges opsC i x.F = E
  generalize masM opsC E m x.F.y1 = M
  generalize hG : (netX x).f opsC E M = G
  generalize U0AN.G.row4 opsC E M _ = W
  obtain ⟨p1, p2⟩ := let4_b E M (U0AN.G.g4 G W) x.fU x.fl x.fe t sa2 sa3 se2 se3 sr
  rw [p1, p2]
  generalize lw1 opsC E x.fl t sa2 sa3 se2 se3 sr = q
  show t * (G.T * G.E2) * (q.v * G.l1 - (opsC.cst 1208925819614629174706176 0 + (E.r2 + E.r3)) * (q.u * G.E2)) =
    t * (G.T * G.E2) * (q.v * G.l1) - t * ((opsC.cst 1208925819614629174706176 0 + (E.r2 + E.r3)) * q.u) * (G.T * (G.E2 * G.E2))
  ring

/-! ## the coefficients -/

/-- `coef2` with the other formula for `b3` -/
def coefB {α : Type} (O : Ops α) (L : Lt2 α) (N : Pr2 α) (r z al : α) : Cf α :=
  let C := coef2 O L r z al
  let one := O.cst 1208925819614629174706176 0
  let th := O.cst 3626777458843887524118528 0
  let o := O.add one r
  let rz := O.mul r z
  let om := O.sub one (O.mul r rz)
  let at3 := O.mul (O.mul o (O.add one rz)) al
  let V := O.sub (O.mul L.t L.yc) (O.mul at3 L.y1)
  let S := O.add L.s0 (O.mul rz L.s1)
  ⟨C.a0, C.a3, C.a4, C.b0, C.b1, C.b2,
    O.mul (O.mul L.mu L.lw2) (O.sub (O.mul om (O.sub (O.mul (O.mul V L.mu) L.X3) (O.mul th (O.add (O.mul (O.sub at3 L.t) L.mF) N.v)))) (O.mul (O.mul th (O.sub (O.mul (O.mul L.t o) S) (O.mul om N.u))) L.TE)),
    C.r0, C.r1, C.r2, C.r4⟩

theorem coefB_rel {α β : Type} {O : Ops α} {P : Ops β} {R : α → β → Prop} (H : OpsR O P R) {L : Lt2 α} {L' : Lt2 β} (hL : Lt2R R L L') {N : Pr2 α} {N' : Pr2 β} (hN : Pr2R R N N') {r z al : α} {r' z' al' : β} (hr : R r r') (hz : R z z') (ha : R al al') :
    CfR R (coefB O L N r z al) (coefB P L' N' r' z' al') := by
  have C := coef2_rel H hL hr hz ha
  have k1 := H.cst 1208925819614629174706176 0
  have k3 := H.cst 3626777458843887524118528 0
  have ho := H.add k1 hr
  have hrz := H.mul hr hz
  have hom := H.sub k1 (H.mul hr hrz)
  have hat := H.mul (H.mul ho (H.add k1 hrz)) ha
  have hV := H.sub (H.mul hL.t hL.yc) (H.mul hat hL.y1)
  have hS := H.add hL.s0 (H.mul hrz hL.s1)
  exact ⟨C.a0, C.a3, C.a4, C.b0, C.b1, C.b2,
    H.mul (H.mul hL.mu hL.lw2) (H.sub (H.mul hom (H.sub (H.mul (H.mul hV hL.mu) hL.X3) (H.mul k3 (H.add (H.mul (H.sub hat hL.t) hL.mF) hN.v)))) (H.mul (H.mul k3 (H.sub (H.mul (H.mul hL.t ho) hS) (H.mul hom hN.u))) hL.TE)),
    C.r0, C.r1, C.r2, C.r4⟩

/-- **the same coefficients** -/
theorem coefB_eq {L : Lt2 ℂ} {N : Pr2 ℂ} (hp : ParB L N) (r z al : ℂ) : coefB opsC L N r z al = coef2 opsC L r z al := by
  have e : (coefB opsC L N r z al).b3 = (coef2 opsC L r z al).b3 := by
    have h : L.tF = N.v - N.u * L.TE := hp
    obtain ⟨t, mu, y1, yc, ycU, s0, s1, t0, t1, X3, mF, tF, ie2, lw2, w2, la, T2, T3, E22, TE⟩ := L
    obtain ⟨u, v⟩ := N
    dsimp only at h
    generalize h1 : opsC.cst 1208925819614629174706176 0 = c1
    generalize h3 : opsC.cst 3626777458843887524118528 0 = c3
    have l : (coefB opsC ⟨t, mu, y1, yc, ycU, s0, s1, t0, t1, X3, mF, tF, ie2, lw2, w2, la, T2, T3, E22, TE⟩ ⟨u, v⟩ r z al).b3 =
        mu * lw2 * ((opsC.cst 1208925819614629174706176 0 - r * (r * z)) * ((t * yc - (opsC.cst 1208925819614629174706176 0 + r) * (opsC.cst 1208925819614629174706176 0 + r * z) * al * y1) * mu * X3 - opsC.cst 3626777458843887524118528 0 * (((opsC.cst 1208925819614629174706176 0 + r) * (opsC.cst 1208925819614629174706176 0 + r * z) * al - t) * mF + v)) -
          opsC.cst 3626777458843887524118528 0 * (t * (opsC.cst 1208925819614629174706176 0 + r) * (s0 + r * z * s1) - (opsC.cst 1208925819614629174706176 0 - r * (r * z)) * u) * TE) := rfl
    have m : (coef2 opsC ⟨t, mu, y1, yc, ycU, s0, s1, t0, t1, X3, mF, tF, ie2, lw2, w2, la, T2, T3, E22, TE⟩ r z al).b3 =
        mu * lw2 * ((opsC.cst 1208925819614629174706176 0 - r * (r * z)) * ((t * yc - (opsC.cst 1208925819614629174706176 0 + r) * (opsC.cst 1208925819614629174706176 0 + r * z) * al * y1) * mu * X3 - opsC.cst 3626777458843887524118528 0 * (((opsC.cst 1208925819614629174706176 0 + r) * (opsC.cst 1208925819614629174706176 0 + r * z) * al - t) * mF + tF)) -
          opsC.cst 3626777458843887524118528 0 * (t * (opsC.cst 1208925819614629174706176 0 + r) * (s0 + r * z * s1)) * TE) := rfl
    rw [l, m, h, h1, h3]
    ring
  have f : coefB opsC L N r z al = ⟨(coef2 opsC L r z al).a0, (coef2 opsC L r z al).a3, (coef2 opsC L r z al).a4, (coef2 opsC L r z al).b0, (coef2 opsC L r z al).b1, (coef2 opsC L r z al).b2, (coefB opsC L N r z al).b3,
      (coef2 opsC L r z al).r0, (coef2 opsC L r z al).r1, (coef2 opsC L r z al).r2, (coef2 opsC L r z al).r4⟩ := rfl
  rw [f, e]

/-! ## the tests of the labels -/

/-- one label: as `DHFL.lcFN`, with the coefficients `coefB` -/
def lcFBn (B : Bx) (L : Lt2 NF) (N : Pr2 NF) (lg : Lg) (rk z al : PM) (one s : Bool) (c : VCHD.LC) : Bool :=
  lcGN B lg (coefB (opsN B) L N (pN rk) (pN z) (pN al)) (relC (opsN B) L (pN rk) (pN z) (pN al) (coefB (opsN B) L N (pN rk) (pN z) (pN al))) (phW (opsN B) L (pN rk) (pN z) (pN al)) one s c

section
variable {B : Bx} {h : Nat → Int} {q : Nat → ℝ} {σ r : ℝ} {L : Lt2 NF} {N : Pr2 NF} {L' : Lt2 ℂ} {N' : Pr2 ℂ} {lg : Lg}

theorem lcFBn_ok (P : Pt B h q σ r) (hL : Lt2R (NH σ r q) L L') (hN : Pr2R (NH σ r q) N N') (hp : ParB L' N') (hl : L'.lw2 = L'.la * L'.w2) (hg : LgOK lg σ r) {rk z al : PM} {rk' z' al' : ℂ} (h1 : Hold q rk rk') (h2 : Hold q z z') (h3 : Hold q al al') {one s : Bool} {c : VCHD.LC}
    (hk : lcFBn B L N lg rk z al one s c = true) {w : ℝ} (hw : 0 < w) :
    ne3 (coef2 opsC L' rk' z' al') (w : ℂ) ∨ (one = true ∧ (c.d.a = 0 ∨ (s = false ∧ c.d.sr = false)) ∧ 0 < drR c.d (phW opsC L' rk' z' al')) := by
  have k1 := nh_p (σ := σ) (r := r) h1
  have k2 := nh_p (σ := σ) (r := r) h2
  have k3 := nh_p (σ := σ) (r := r) h3
  have H1 := coefB_rel (opsN_R P) hL hN k1 k2 k3
  have H2 := phW_rel (opsN_R P) hL k1 k2 k3
  have H3 := relC_rel (opsN_R P) hL k1 k2 k3 H1
  rw [coefB_eq hp] at H1 H3
  have hk' : lcGN B lg (coefB (opsN B) L N (pN rk) (pN z) (pN al)) (relC (opsN B) L (pN rk) (pN z) (pN al) (coefB (opsN B) L N (pN rk) (pN z) (pN al))) (phW (opsN B) L (pN rk) (pN z) (pN al)) one s c = true := by unfold lcFBn at hk; exact hk
  generalize relC (opsN B) L (pN rk) (pN z) (pN al) (coefB (opsN B) L N (pN rk) (pN z) (pN al)) = K at H3 hk'
  generalize coefB (opsN B) L N (pN rk) (pN z) (pN al) = C at H1 hk'
  generalize phW (opsN B) L (pN rk) (pN z) (pN al) = Φ at H2 hk'
  rcases lcGN_ok P hg H1 H3 H2 hk' hw with (h' | h') | h'
  · exact Or.inl h'
  · exact Or.inl (ne3_of_c hl h')
  · exact Or.inr h'

theorem lcFBn_any (P : Pt B h q σ r) (hL : Lt2R (NH σ r q) L L') (hN : Pr2R (NH σ r q) N N') (hp : ParB L' N') (hl : L'.lw2 = L'.la * L'.w2) (hg : LgOK lg σ r) {rk z al : PM} {rk' z' al' : ℂ} (h1 : Hold q rk rk') (h2 : Hold q z z') (h3 : Hold q al al') {s : Bool} {c : VCHD.LC}
    (hk : lcFBn B L N lg rk z al false s c = true) {w : ℝ} (hw : 0 < w) : ne3 (coef2 opsC L' rk' z' al') (w : ℂ) := by
  rcases lcFBn_ok P hL hN hp hl hg h1 h2 h3 hk hw with h' | h'
  · exact h'
  · exact absurd h'.1 Bool.false_ne_true

theorem lcFBn_one (P : Pt B h q σ r) (hL : Lt2R (NH σ r q) L L') (hN : Pr2R (NH σ r q) N N') (hp : ParB L' N') (hl : L'.lw2 = L'.la * L'.w2) (hg : LgOK lg σ r) {rk z al : PM} {rr τ : ℝ} (r0 : 0 < rr) (r1 : rr < 1) (t0 : 0 < τ) (ht : L'.t = (τ : ℂ)) (h1 : Hold q rk (rr : ℂ)) (h2 : Hold q z 1) (s : Bool)
    (h3 : Hold q al (pick s (1 + (rr : ℂ)) (-(1 + (rr : ℂ))))) {c : VCHD.LC} (hk : lcFBn B L N lg rk z al true s c = true) {w : ℝ} (hw : 0 < w) :
    ne3 (coef2 opsC L' (rr : ℂ) 1 (pick s (1 + (rr : ℂ)) (-(1 + (rr : ℂ))))) (w : ℂ) := by
  rcases lcFBn_ok P hL hN hp hl hg h1 h2 h3 hk hw with h' | h'
  · exact h'
  · exact phW_ne r0 r1 t0 ht hw s h'.2.1 h'.2.2

end

def lab4Bn (B : Bx) (L : Lt2 NF) (N : Pr2 NF) (lg : Lg) (rk z al : PM) (one : Bool) (cp cm : VCHD.LC) : Bool := andB (lcFBn B L N lg rk z al one false cp) (lcFBn B L N lg rk z (negM al) one true cm)
/-- labels `w`, `w^2` -/
def lbwBn (B : Bx) (L : Lt2 NF) (N : Pr2 NF) (lg : Lg) (R : BRec3) (rk : PM) : Bool :=
  let al2 := al2V B rk R.cr R.ci R.cn
  andB (lab4Bn B L N lg rk omP al2 false R.s2p R.s2m) (lab4Bn B L N lg rk (conM omP) (conM al2) false R.s3p R.s3m)
/-- label 1 -/
def lb1Bn (B : Bx) (L : Lt2 NF) (N : Pr2 NF) (lg : Lg) (R : BRec3) (rk : PM) : Bool := lab4Bn B L N lg rk (cstM 1208925819614629174706176 0) (al1V rk) true R.s1p R.s1m

section
variable {B : Bx} {h : Nat → Int} {q : Nat → ℝ} {σ r : ℝ} {L : Lt2 NF} {N : Pr2 NF} {L' : Lt2 ℂ} {N' : Pr2 ℂ} {lg : Lg}

theorem lab4Bn_any (P : Pt B h q σ r) (hL : Lt2R (NH σ r q) L L') (hN : Pr2R (NH σ r q) N N') (hp : ParB L' N') (hl : L'.lw2 = L'.la * L'.w2) (hg : LgOK lg σ r) {rk z al : PM} {rk' z' al' : ℂ} (h1 : Hold q rk rk') (h2 : Hold q z z') (h3 : Hold q al al') {cp cm : VCHD.LC}
    (hk : lab4Bn B L N lg rk z al false cp cm = true) {w : ℝ} (hw : 0 < w) (s : Bool) : ne3 (coef2 opsC L' rk' z' (pick s al' (-al'))) (w : ℂ) := by
  obtain ⟨k1, k2⟩ := andB_spec hk
  cases s with
  | false => exact lcFBn_any P hL hN hp hl hg h1 h2 h3 k1 hw
  | true => exact lcFBn_any P hL hN hp hl hg h1 h2 (hold_neg P.fr h3) k2 hw

theorem lbwBn_ok (P : Pt B h q σ r) (hL : Lt2R (NH σ r q) L L') (hN : Pr2R (NH σ r q) N N') (hp : ParB L' N') {t rr : ℝ} (F : LtF L' t rr) (hg : LgOK lg σ r) {R : BRec3} {rk : PM} {w : ℝ} (hrk : Hold q rk (rr : ℂ)) (hw : 0 < w)
    (hk : lbwBn B L N lg R rk = true) : FinW L' rr w := by
  obtain ⟨l2, l3⟩ := andB_spec hk
  obtain ⟨al2, e2, h2⟩ := al2_ok P hrk R.cr R.ci R.cn
  exact lab3w e2 (fun s => lab4Bn_any P hL hN hp F.lw hg hrk (om_hold q) h2 l2 hw s) (fun s => lab4Bn_any P hL hN hp F.lw hg hrk (U0AN.hold_con P.fr (om_hold q)) (U0AN.hold_con P.fr h2) l3 hw s)

theorem lb1Bn_ok (P : Pt B h q σ r) (hL : Lt2R (NH σ r q) L L') (hN : Pr2R (NH σ r q) N N') (hp : ParB L' N') {t rr : ℝ} (F : LtF L' t rr) (hg : LgOK lg σ r) {R : BRec3} {rk : PM} {w : ℝ} (hrk : Hold q rk (rr : ℂ)) (r1 : rr < 1) (hw : 0 < w)
    (hk : lb1Bn B L N lg R rk = true) : Fin1 L' rr w := by
  obtain ⟨m1, m2⟩ := andB_spec hk
  intro al hal
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hal with h' | h'
  · rw [h']; exact lcFBn_one P hL hN hp F.lw hg F.r0 r1 F.t0 F.ht hrk (one_hold q) false (al1_ok P hrk) m1 hw
  · rw [h']; exact lcFBn_one P hL hN hp F.lw hg F.r0 r1 F.t0 F.ht hrk (one_hold q) true (hold_neg P.fr (al1_ok P hrk)) m2 hw

end

end

end Q2SM

#print axioms Q2SM.parB_run
#print axioms Q2SM.coefB_eq
#print axioms Q2SM.lbwBn_ok
#print axioms Q2SM.lb1Bn_ok

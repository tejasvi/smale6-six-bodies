import Q2SM.CloseZ1
import Q2AF.SplitAV1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.FreeV1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **TREES WITH CUTS OF THE START TUBE WHOSE PIECES NEED NOT HOLD THE CERTIFIED CENTRE**

The certificate of a tube `C14HD.tbF` asks (`C14HD.tuF`) that the value of the cubics lies in the leaf's own tube.  The Newton argument of `F2NG.SlopeV1` compares a zero in the tube with that value and does not use it (f2CenRun1's remark at `F2NG.tbW_pt`).
Without this condition a start tube can be cut into halves that do not overlap, as often as wanted.  In the namespace `Q2SM.FR`, texts of `F2NG.SlopeV1`, `C14HD.TreeV4`, `Q2AF.AffV1`, `Q2AF.SplitAV1`, `Q2AF.RootAV1`, `Q2AF.RootTV1` with this one change:
* `tbG`, **`tbG_pt`**, `node4`, `node4W_sound`, `ptB`, **`ptB_sound`**, `atB`, **`at_sound`**, `atCut`, `atRe`, `cnB`, `atCon`, `side_af`, `ztB`, `ztTr`, `ztZc`, **`zt_side`**;
* `naZ`, **`side_Z`**, **`inKW_Z`** (as `Q2SM.CloseZ1`).
Standard axioms only. -/

namespace Q2SM

namespace FR

open HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 U0AN U0AN.G C14HD F2NG

noncomputable section

/-- `C14HD.tbF` without the condition `C14HD.tuF` -/
def tbG (D : KDataT) (lo hi : Nat → Int) (M : Nat → Nat → Nat) (xr xi : Nat → Nat → Nat) (X : Nat → Nat) : Bool :=
  andB (bxO D lo hi) (all6 (fun a => rwF D (rwU D lo hi (cuU D lo hi xr xi)) a (fx3 M X a)))

/-- **the certificate of a tube; the cubics need not lie in it** (proof of `F2NG.tbW_pt`) -/
theorem tbG_pt {D : KDataT} (hk : D.k = 3) (hn : D.n = 6) {lo hi : Nat → Int} {M : Nat → Nat → Nat} {xr xi : Nat → Nat → Nat} {Z : C6} (HX : ∀ j < 6, FOK (xr j) (Z.get j).1 ∧ FOK (xi j) (Z.get j).2) {X : Nat → Nat} {q0 : Nat → ℝ} (hM : SlpW D q0 M (cuZ Z q0))
    (h : tbG D lo hi M xr xi X = true) (hb : InBx D lo hi q0) {z : Nat → ℂ} (hz : ∀ j < 6, D.toKDataA.inX q0 j (z j)) (h0 : ∀ i < 6, (D.F i).eval (D.toKDataA.envR q0 z) = 0) :
    ∀ a < 6, ‖z a - cuZ Z q0 a‖ ≤ (X a : ℝ) / ((SC : Int) : ℝ) := by
  have hS := SC_pos
  obtain ⟨t, ht, hq⟩ := unit_pt hb
  have g0 := ht 0 (by norm_num)
  have g1 := ht 1 (by norm_num)
  have g2 := ht 2 (by norm_num)
  obtain ⟨hc, hr⟩ := andB_spec h
  have HC : HU t (cuU D lo hi xr xi) (cuZ Z q0) := hu_mk (fun j hj => ⟨vl_mvK ht hq hc (HX j hj).1, vl_mvK ht hq hc (HX j hj).2⟩)
  have HR : HU t (rwU D lo hi (cuU D lo hi xr xi)) (fun i => (D.F i).eval (D.toKDataA.envR q0 (cuZ Z q0))) := hu_mk (fun i _ => fev_sound g0 g1 g2 (vc_env ht hq hk hn HC) (D.F i))
  have hf : ∀ a < 6, ‖corv D q0 (cuZ Z q0) a‖ ≤ (fx3 M X a : ℝ) / ((SC : Int) : ℝ) := by
    intro a ha
    obtain ⟨o, o3⟩ := andB_spec (all6_spec hr a ha)
    obtain ⟨o1, o2⟩ := andB_spec o
    have a1 := fzF_spec g0 g1 g2 (vl_yR D a HR) o1
    have a2 := fzF_spec g0 g1 g2 (vl_yI D a HR) o2
    rw [mul_div_cancel_right₀ _ hS.ne'] at a1 a2
    exact nr2_spec o3 hS a1 a2
  have hf0 : ∀ a < 6, 0 < fx3 M X a := by
    intro a ha
    obtain ⟨-, o2⟩ := andB_spec (all6_spec hr a ha)
    have h1 := Nat.le_of_ble_eq_true o2
    have h2 := fzF_pos (yR D a (rwU D lo hi (cuU D lo hi xr xi)))
    by_contra hc
    have h3 : fx3 M X a = 0 := by omega
    rw [h3] at h1
    simp only [Nat.mul_eq, Nat.add_eq, Nat.zero_mul] at h1
    have h4 := Nat.mul_pos h2 h2
    omega
  have hzT : ∀ j < 6, InT2 D q0 j (z j) := fun j hj => inT2_of_inX hk hn (hz j hj)
  have hc0 : ∀ a, corv D q0 z a = 0 := by
    intro a
    unfold corv
    rw [← s6_eq]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [h0 i (Finset.mem_range.mp hi), mul_zero]
  have hx : ∀ a < 6, 1048576 * fx3 M X a + ∑ b ∈ Finset.range 6, M a b * X b ≤ 1048576 * X a := by
    intro a ha
    have h1 := hf0 a ha
    unfold fx3 at h1 ⊢
    rw [add6_eq] at h1 ⊢
    simp only [Nat.sub_eq, ndv, Nat.mul_eq, Nat.succ_eq_add_one] at h1 ⊢
    have h2 := Nat.div_add_mod (∑ b ∈ Finset.range 6, M a b * X b) 1048576
    have h3 := Nat.mod_lt (∑ b ∈ Finset.range 6, M a b * X b) (show 0 < 1048576 by norm_num)
    omega
  exact newtW hM hzT hc0 hf0 hf hx

def node4 {ρ : Type} (D : KDataT) (T : KDataT → (Nat → PM) → ρ → Bool) (M : Nat → Nat → Nat) (d : TD) (t : NT2 ρ) : (Nat → Int) → (Nat → Int) → Nat → Nat → Bool :=
  @NT2.rec ρ (fun _ => (Nat → Int) → (Nat → Int) → Nat → Nat → Bool)
    (fun r lo hi s X => andB (datG (subP D (cen lo hi) (hwd lo hi))) (andB (bxO D lo hi) (T (subP D (cen lo hi) (hwd lo hi)) (envS4 D lo hi d s X) r)))
    (fun ax c _ _ L R lo hi s X => andB (L lo (stI hi ax c) s X) (R (stI lo ax c) hi s X))
    (fun X _ S lo hi _ _ => andB (tbG D lo hi M (xrT d) (xiT d) (xU X)) (S lo hi 1 X)) t

theorem node4W_sound {ρ : Type} {D : KDataT} (hk : D.k = 3) (hn : D.n = 6) {T : KDataT → (Nat → PM) → ρ → Bool} {Q : (Nat → ℝ) → (Nat → ℂ) → Prop} (HT : TSound D T Q) {M : Nat → Nat → Nat} {d : TD} (hd0 : shO d = true) {q0 : Nat → ℝ}
    (hM : SlpW D q0 M (cuZ (unZ d) q0)) {z : Nat → ℂ} (hz : ∀ j < 6, D.toKDataA.inX q0 j (z j)) (h0 : ∀ i < 6, (D.F i).eval (D.toKDataA.envR q0 z) = 0) :
    ∀ (t : NT2 ρ) (lo hi : Nat → Int) (s X : Nat), node4 D T M d t lo hi s X = true → InBx D lo hi q0 → (s ≠ 0 → ∀ a < 6, ‖z a - cuZ (unZ d) q0 a‖ ≤ (xU X a : ℝ) / ((SC : Int) : ℝ)) → Q q0 z
  | .fin r, lo, hi, s, X => by
    intro h hb hs
    obtain ⟨hd, h⟩ := andB_spec (show andB (datG (subP D (cen lo hi) (hwd lo hi))) (andB (bxO D lo hi) (T (subP D (cen lo hi) (hwd lo hi)) (envS4 D lo hi d s X) r)) = true from h)
    obtain ⟨hbx, h⟩ := andB_spec h
    have hqk := qok_box hb
    have hq := dv0_eq D lo hi q0
    have F := fr_sub hd hqk
    refine HT _ _ _ r q0 _ z h F hq (hold_envZ hk hn hq ?_) hz h0
    cases s with
    | zero => exact hold_tb2 hk F hq (fun j hj => inT2_of_inX hk hn (hz j hj))
    | succ i => exact hold_envM hb hbx (fok_T hd0) (hs (Nat.succ_ne_zero i))
  | .cut ax c l r, lo, hi, s, X => by
    intro h hb hs
    obtain ⟨h1, h2⟩ := andB_spec (show andB (node4 D T M d l lo (stI hi ax c) s X) (node4 D T M d r (stI lo ax c) hi s X) = true from h)
    rcases inBx_cut hb ax c with hb' | hb'
    · exact node4W_sound hk hn HT hd0 hM hz h0 l _ _ s X h1 hb' hs
    · exact node4W_sound hk hn HT hd0 hM hz h0 r _ _ s X h2 hb' hs
  | .tub X' t, lo, hi, s, X => by
    intro h hb _
    obtain ⟨h1, h2⟩ := andB_spec (show andB (tbG D lo hi M (xrT d) (xiT d) (xU X')) (node4 D T M d t lo hi 1 X') = true from h)
    exact node4W_sound hk hn HT hd0 hM hz h0 t _ _ 1 X' h2 hb (fun _ => tbG_pt hk hn (fok_T hd0) hM h1 hb hz h0)

def ptB {ρ : Type} (D : KDataT) (T : KDataT → (Nat → PM) → ρ → Bool) (t : PT ρ) : (Nat → Int) → (Nat → Int) → Bool :=
  @PT.rec ρ (fun _ => (Nat → Int) → (Nat → Int) → Bool) (fun t lo hi => nodeB D T 0 tz tz Z0 X0 t lo hi 0)
    (fun Y d t lo hi => andB (slWB (rY D Y) lo hi d) (node4 (rY D Y) T (tabM d.M) d t lo hi 0 0))
    (fun ax c _ _ L R lo hi => andB (L lo (stI hi ax c)) (R (stI lo ax c) hi)) t

theorem ptB_sound {ρ : Type} {D : KDataT} (hk : D.k = 3) (hn : D.n = 6) {T : KDataT → (Nat → PM) → ρ → Bool} {Q : (Nat → ℝ) → (Nat → ℂ) → Prop} (HT : TSound D T Q) (HY : ∀ Y, TSound (rY D Y) T Q) {q0 : Nat → ℝ}
    {z : Nat → ℂ} (hz : ∀ j < 6, D.toKDataA.inX q0 j (z j)) (h0 : ∀ i < 6, (D.F i).eval (D.toKDataA.envR q0 z) = 0) :
    ∀ (t : PT ρ) (lo hi : Nat → Int), ptB D T t lo hi = true → InBx D lo hi q0 → Q q0 z
  | .own t, lo, hi => fun h hb => node_sound hk hn HT (noTube D) hz h0 t lo hi 0 h hb (fun i hi => by omega)
  | .prt Y d t, lo, hi => fun h hb => by
    obtain ⟨h1, h2⟩ := andB_spec (show andB (slWB (rY D Y) lo hi d) (node4 (rY D Y) T (tabM d.M) d t lo hi 0 0) = true from h)
    have hsh : shO d = true := (andB_spec (andB_spec h1).1).2
    have hb' : InBx (rY D Y) lo hi q0 := hb
    exact node4W_sound (D := rY D Y) hk hn (HY Y) hsh (slWB_sound (D := rY D Y) hk hn h1 hb') hz h0 t lo hi 0 0 h2 hb' (fun hh => absurd rfl hh)
  | .cut ax c l r, lo, hi => fun h hb => by
    obtain ⟨h1, h2⟩ := andB_spec (show andB (ptB D T l lo (stI hi ax c)) (ptB D T r (stI lo ax c) hi) = true from h)
    rcases inBx_cut hb ax c with hb' | hb'
    · exact ptB_sound hk hn HT HY hz h0 l _ _ h1 hb'
    · exact ptB_sound hk hn HT HY hz h0 r _ _ h2 hb'

end

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF

noncomputable section

local notation "𝕊" => ((SC : Int) : ℝ)

def atB {ρ τ : Type} (D : KDataT) (eU : Nat) (T : Bx → (Nat → PM) → ρ → Bool) (Zv : Bx → (Nat → PM) → τ → PM) (Zk : Bx → (Nat → PM) → τ → Bool) (Lo Hi : Nat → Int) (t : AT ρ τ) : AfD → (Nat → Int) → (Nat → Int) → Bool :=
  @AT.rec ρ τ (fun _ => AfD → (Nat → Int) → (Nat → Int) → Bool)
    (fun t a lo hi => andB (u1B D lo hi) (ptB (afD D a) (tstP eU (afT (D.pc 0) a T)) t lo hi))
    (fun ax c _ _ L R a lo hi => andB (L a lo (stI hi ax c)) (R a (stI lo ax c) hi))
    (fun a' l0 h0 l1 h1 l2 h2 _ S a lo hi => andB (incB (D.pc 0) a a' lo hi (i3 l0 l1 l2) (i3 h0 h1 h2) 0 0 0 (lo 2) (hi 2)) (S a' (i3 l0 l1 l2) (i3 h0 h1 h2)))
    (fun t g g0 g1 w a' l0 h0 l1 h1 l2 h2 _ S a lo hi => andB (andB (u1B D lo hi) (ptB (afD D a) (tstP eU (cnT (D.pc 0) a Zv Zk g g0 g1 w)) t lo hi))
      (andB (incB (D.pc 0) a a' lo hi (i3 l0 l1 l2) (i3 h0 h1 h2) g g0 g1 (Int.neg w) w) (S a' (i3 l0 l1 l2) (i3 h0 h1 h2))))
    (fun ms md a lo hi => ouB (D.pc 0) a lo hi Lo Hi ms md) t

section
variable {P : ParamFam} {ρ τ : Type}

theorem at_sound {C : MixChartGP P} {BL : (Nat → ℝ) → (Nat → ℂ) → RG.BK} {eU : Nat} (he : eU ≠ 0) (hu : ∀ x : Nat → ℝ, P.dom x → P.sigx x ^ eU = x 0) {D : KDataT} {L : LBoxK} (hk3 : D.k = 3) (hn6 : D.n = 6) {sg : Bool}
    {Cond : (Nat → ℝ) → Prop} {T : Bx → (Nat → PM) → ρ → Bool} {Zv : Bx → (Nat → PM) → τ → PM} {Zk : Bx → (Nat → PM) → τ → Bool} {Good : RG.BK → Prop} (HT : BoxTestN C eU sg Cond T Good) (HZ : ZSound C eU sg Cond Zv Zk)
    (hG : ∀ b, ¬ RealB b → Good b) (sol : SolH C BL D L sg Good) {Lo Hi : Nat → Int} {x : Nat → ℝ} {z : Nat → ℂ} (hd : P.dom x) (hm : L.mem 3 x) (hc : Cond x) (hx : BoxY Lo Hi x)
    (hz : ∀ j < 6, D.toKDataA.inX (devqK D x) j (z j)) (h0 : ∀ i < 6, (D.F i).eval (D.toKDataA.envR (devqK D x) z) = 0) :
    ∀ (t : AT ρ τ) (a : AfD) (lo hi : Nat → Int), atB D eU T Zv Zk Lo Hi t a lo hi = true → ∀ y : Nat → ℝ, PtA (D.pc 0) a x y → BoxY lo hi y → Good (sgB sg (BL x (D.toKDataA.envR (devqK D x) z)))
  | .fin t, a, lo, hi => by
    intro h y hp hb
    obtain ⟨h1, h2⟩ := andB_spec (show andB (u1B D lo hi) (ptB (afD D a) (tstP eU (afT (D.pc 0) a T)) t lo hi) = true from h)
    have hb' := boxY_inBx (D := D) (a := a) hb
    have hq := u1B_ok h1 hb'
    have H := tstA_sound (BL := BL) (L := L) he hu hk3 HT sol a
    exact ptB_sound (D := afD D a) hk3 hn6 H (fun Y => tstY_sound H Y) (fun j hj => inX_af hk3 hn6 hp hq (hz j hj)) (fun i hi => F_af hk3 hp (h0 i hi)) t lo hi h2 hb' x y hd hm hc hp rfl hz h0
  | .cut ax c l r, a, lo, hi => by
    intro h y hp hb
    obtain ⟨h1, h2⟩ := andB_spec (show andB (atB D eU T Zv Zk Lo Hi l a lo (stI hi ax c)) (atB D eU T Zv Zk Lo Hi r a (stI lo ax c) hi) = true from h)
    rcases boxY_cut hb ax c with hb' | hb'
    · exact at_sound he hu hk3 hn6 HT HZ hG sol hd hm hc hx hz h0 l a _ _ h1 y hp hb'
    · exact at_sound he hu hk3 hn6 HT HZ hG sol hd hm hc hx hz h0 r a _ _ h2 y hp hb'
  | .re a' l0 h0' l1 h1' l2 h2' s, a, lo, hi => by
    intro h y hp hb
    obtain ⟨h1, h2⟩ := andB_spec (show andB (incB (D.pc 0) a a' lo hi (i3 l0 l1 l2) (i3 h0' h1' h2') 0 0 0 (lo 2) (hi 2)) (atB D eU T Zv Zk Lo Hi s a' (i3 l0 l1 l2) (i3 h0' h1' h2')) = true from h)
    have k2 := hb 2 (by norm_num)
    obtain ⟨y', hp', hb'⟩ := incB_sound h1 hp hb (by push_cast; linarith [k2.1]) (by push_cast; linarith [k2.2])
    exact at_sound he hu hk3 hn6 HT HZ hG sol hd hm hc hx hz h0 s a' _ _ h2 y' hp' hb'
  | .con t g g0 g1 w a' l0 h0' l1 h1' l2 h2' s, a, lo, hi => by
    intro h y hp hb
    obtain ⟨h1, h2⟩ := andB_spec (show andB (andB (u1B D lo hi) (ptB (afD D a) (tstP eU (cnT (D.pc 0) a Zv Zk g g0 g1 w)) t lo hi))
      (andB (incB (D.pc 0) a a' lo hi (i3 l0 l1 l2) (i3 h0' h1' h2') g g0 g1 (Int.neg w) w) (atB D eU T Zv Zk Lo Hi s a' (i3 l0 l1 l2) (i3 h0' h1' h2'))) = true from h)
    obtain ⟨h3, h4⟩ := andB_spec h1
    obtain ⟨h5, h6⟩ := andB_spec h2
    have hb' := boxY_inBx (D := D) (a := a) hb
    have hq := u1B_ok h3 hb'
    have H := cnA_sound (BL := BL) (L := L) he hu hk3 HZ sol a g g0 g1 w
    by_cases hR : RealB (sgB sg (BL x (D.toKDataA.envR (devqK D x) z)))
    · rcases ptB_sound (D := afD D a) hk3 hn6 H (fun Y => tstY_sound H Y) (fun j hj => inX_af hk3 hn6 hp hq (hz j hj)) (fun i hi => F_af hk3 hp (h0 i hi)) t lo hi h4 hb' x y hd hm hc hp rfl hz h0 with hg | hg
      · exact hg
      · have hS := SC_pos
        have l := abs_lt.mp (hg hR)
        have e1 : 𝕊 * (y 2 - ((g : ℝ) / 𝕊 + ((g0 : ℝ) / 𝕊 * (y 0 - ((D.pc 0 : Int) : ℝ) / 𝕊) + (g1 : ℝ) / 𝕊 * y 1))) = 𝕊 * y 2 - ((g : ℝ) + (g0 : ℝ) * (y 0 - ((D.pc 0 : Int) : ℝ) / 𝕊) + (g1 : ℝ) * y 1) := by
          field_simp
          ring
        have e2 : 𝕊 * ((w : ℝ) / 𝕊) = (w : ℝ) := by field_simp
        have l1 := mul_le_mul_of_nonneg_left l.1.le hS.le
        have l2 := mul_le_mul_of_nonneg_left l.2.le hS.le
        rw [e1] at l1 l2
        rw [mul_neg, e2] at l1
        rw [e2] at l2
        obtain ⟨y', hp', hb''⟩ := incB_sound h5 hp hb (by show ((-w : Int) : ℝ) ≤ _; push_cast; exact l1) l2
        exact at_sound he hu hk3 hn6 HT HZ hG sol hd hm hc hx hz h0 s a' _ _ h6 y' hp' hb''
    · exact hG _ hR
  | .out ms md, a, lo, hi => by
    intro h y hp hb
    exact absurd (ouB_sound (show ouB (D.pc 0) a lo hi Lo Hi ms md = true from h) hp hb hx) id

theorem side_af {C : MixChartGP P} {BL : (Nat → ℝ) → (Nat → ℂ) → RG.BK} {eU : Nat} (he : eU ≠ 0) (hu : ∀ x : Nat → ℝ, P.dom x → P.sigx x ^ eU = x 0) {D : KDataT} {L : LBoxK} (hk3 : D.k = 3) (hn6 : D.n = 6) {sg : Bool}
    {Cond : (Nat → ℝ) → Prop} {T : Bx → (Nat → PM) → ρ → Bool} {Zv : Bx → (Nat → PM) → τ → PM} {Zk : Bx → (Nat → PM) → τ → Bool} {Good : RG.BK → Prop} (HT : BoxTestN C eU sg Cond T Good) (HZ : ZSound C eU sg Cond Zv Zk)
    (hG : ∀ b, ¬ RealB b → Good b) (sol : SolH C BL D L sg Good) {Lo Hi : Nat → Int} (hin : ∀ x : Nat → ℝ, L.mem 3 x → InBx D Lo Hi (devqK D x)) (hc : ∀ x : Nat → ℝ, L.mem 3 x → Cond x)
    {sw : Bool} {t : AT ρ τ} (h : atB D eU T Zv Zk Lo Hi t (idA sw) (prL sw Lo) (prL sw Hi) = true)
    (x : Nat → ℝ) (z : Nat → ℂ) (hd : P.dom x) (hm : L.mem 3 x) (hz : ∀ j < 6, D.toKDataA.inX (devqK D x) j (z j)) (h0 : ∀ i < 6, (D.F i).eval (D.toKDataA.envR (devqK D x) z) = 0) :
    Good (sgB sg (BL x (D.toKDataA.envR (devqK D x) z))) := by
  have hS := SC_pos
  have hx : BoxY Lo Hi x := by
    intro t ht
    obtain ⟨h1, h2⟩ := hin x hm t ht
    have e : devqK D x t = x t - ((D.pc t : Int) : ℝ) / 𝕊 := rfl
    rw [e] at h1 h2
    push_cast at h1 h2
    rw [sub_div] at h1 h2
    have h3 : ((Lo t : Int) : ℝ) / 𝕊 ≤ x t := by linarith
    have h4 : x t ≤ ((Hi t : Int) : ℝ) / 𝕊 := by linarith
    rw [div_le_iff₀ hS] at h3
    rw [le_div_iff₀ hS] at h4
    constructor <;> linarith
  have s3 : sI (idA sw) < 3 := by unfold sI idA; cases sw <;> decide
  have d3 : dI (idA sw) < 3 := by unfold dI idA; cases sw <;> decide
  refine at_sound he hu hk3 hn6 HT HZ hG sol hd hm (hc x hm) hx hz h0 t (idA sw) _ _ h (r3v (x 0) (x (sI (idA sw))) (x (dI (idA sw)))) ⟨rfl, ?_, ?_⟩ ?_
  · show x (sI (idA sw)) = (((0 : Int) : ℝ) + ((0 : Int) : ℝ) * (x 0 - _) + 𝕊 * x (sI (idA sw))) / 𝕊
    field_simp
    push_cast
    ring
  · show x (dI (idA sw)) = (((0 : Int) : ℝ) + ((0 : Int) : ℝ) * (x 0 - _) + ((0 : Int) : ℝ) * x (sI (idA sw)) + 𝕊 * x (dI (idA sw))) / 𝕊
    field_simp
    push_cast
    ring
  · intro t ht
    match t with
    | 0 => exact hx 0 (by norm_num)
    | 1 => exact hx _ s3
    | 2 => exact hx _ d3
    | n + 3 => omega

end

section
variable {ρ τ : Type} {D : KDataT} {eU : Nat} {T : Bx → (Nat → PM) → ρ → Bool} {Zv : Bx → (Nat → PM) → τ → PM} {Zk : Bx → (Nat → PM) → τ → Bool} {Lo Hi lo hi : Nat → Int} {a : AfD}

theorem atCut {ax : Nat} {c : Int} {l r : AT ρ τ} (h : atB D eU T Zv Zk Lo Hi l a lo (stI hi ax c) = true) (h' : atB D eU T Zv Zk Lo Hi r a (stI lo ax c) hi = true) :
    atB D eU T Zv Zk Lo Hi (.cut ax c l r) a lo hi = true := andB_i h h'

theorem atRe {a' : AfD} {l0 h0 l1 h1 l2 h2 : Int} {s : AT ρ τ} (h : incB (D.pc 0) a a' lo hi (i3 l0 l1 l2) (i3 h0 h1 h2) 0 0 0 (lo 2) (hi 2) = true) (h' : atB D eU T Zv Zk Lo Hi s a' (i3 l0 l1 l2) (i3 h0 h1 h2) = true) :
    atB D eU T Zv Zk Lo Hi (.re a' l0 h0 l1 h1 l2 h2 s) a lo hi = true := andB_i h h'

/-- the own checks of a contraction -/
def cnB (D : KDataT) (eU : Nat) (Zv : Bx → (Nat → PM) → τ → PM) (Zk : Bx → (Nat → PM) → τ → Bool) (t : PT (τ × Int)) (g g0 g1 w : Int) (a a' : AfD) (l0 h0 l1 h1 l2 h2 : Int) (lo hi : Nat → Int) : Bool :=
  andB (andB (u1B D lo hi) (ptB (afD D a) (tstP eU (cnT (D.pc 0) a Zv Zk g g0 g1 w)) t lo hi)) (incB (D.pc 0) a a' lo hi (i3 l0 l1 l2) (i3 h0 h1 h2) g g0 g1 (Int.neg w) w)

theorem atCon {t : PT (τ × Int)} {g g0 g1 w : Int} {a' : AfD} {l0 h0 l1 h1 l2 h2 : Int} {s : AT ρ τ} (h : cnB D eU Zv Zk t g g0 g1 w a a' l0 h0 l1 h1 l2 h2 lo hi = true)
    (h' : atB D eU T Zv Zk Lo Hi s a' (i3 l0 l1 l2) (i3 h0 h1 h2) = true) : atB D eU T Zv Zk Lo Hi (.con t g g0 g1 w a' l0 h0 l1 h1 l2 h2 s) a lo hi = true := by
  obtain ⟨h1', h2'⟩ := andB_spec h
  exact andB_i h1' (andB_i h2' h')

end

section
variable {P : ParamFam} {ρ τ : Type}

def ztB (eU : Nat) (T : Bx → (Nat → PM) → ρ → Bool) (Zv : Bx → (Nat → PM) → τ → PM) (Zk : Bx → (Nat → PM) → τ → Bool) (Lo Hi : Nat → Int) (t : ZT ρ τ) : KDataT → Bool :=
  @ZT.rec ρ τ (fun _ => KDataT → Bool) (fun sw t D => atB D eU T Zv Zk Lo Hi t (idA sw) (prL sw Lo) (prL sw Hi))
    (fun j im c1 r1 c2 r2 _ _ hl hr D => andB (ccB D j im c1 r1 c2 r2) (andB (hl (zcut D j im c1 r1)) (hr (zcut D j im c2 r2)))) t

theorem ztTr {eU : Nat} {T : Bx → (Nat → PM) → ρ → Bool} {Zv : Bx → (Nat → PM) → τ → PM} {Zk : Bx → (Nat → PM) → τ → Bool} {Lo Hi : Nat → Int} {D : KDataT} {sw : Bool} {t : AT ρ τ}
    (h : atB D eU T Zv Zk Lo Hi t (idA sw) (prL sw Lo) (prL sw Hi) = true) : ztB eU T Zv Zk Lo Hi (.tr sw t) D = true := h
theorem ztZc {eU : Nat} {T : Bx → (Nat → PM) → ρ → Bool} {Zv : Bx → (Nat → PM) → τ → PM} {Zk : Bx → (Nat → PM) → τ → Bool} {Lo Hi : Nat → Int} {D : KDataT} {j : Nat} {im : Bool} {c1 r1 c2 r2 : Int} {l r : ZT ρ τ}
    (h : ccB D j im c1 r1 c2 r2 = true) (hl : ztB eU T Zv Zk Lo Hi l (zcut D j im c1 r1) = true) (hr : ztB eU T Zv Zk Lo Hi r (zcut D j im c2 r2) = true) : ztB eU T Zv Zk Lo Hi (.zc j im c1 r1 c2 r2 l r) D = true :=
  andB_mk h (andB_mk hl hr)

/-- **one side of one leaf from a tree of cuts of its tube** -/
theorem zt_side {C : MixChartGP P} {BL : (Nat → ℝ) → (Nat → ℂ) → RG.BK} {eU : Nat} (he : eU ≠ 0) (hu : ∀ x : Nat → ℝ, P.dom x → P.sigx x ^ eU = x 0) {L : LBoxK} {sg : Bool}
    {Cond : (Nat → ℝ) → Prop} {T : Bx → (Nat → PM) → ρ → Bool} {Zv : Bx → (Nat → PM) → τ → PM} {Zk : Bx → (Nat → PM) → τ → Bool} {Good : RG.BK → Prop} (HT : BoxTestN C eU sg Cond T Good) (HZ : ZSound C eU sg Cond Zv Zk)
    (hG : ∀ b, ¬ RealB b → Good b) {Lo Hi : Nat → Int} (hc : ∀ x : Nat → ℝ, L.mem 3 x → Cond x) : ∀ (t : ZT ρ τ) (D : KDataT), D.k = 3 → D.n = 6 → SolH C BL D L sg Good → (∀ x : Nat → ℝ, L.mem 3 x → InBx D Lo Hi (devqK D x)) →
      ztB eU T Zv Zk Lo Hi t D = true → ∀ (x : Nat → ℝ) (z : Nat → ℂ), P.dom x → L.mem 3 x → (∀ j < 6, D.toKDataA.inX (devqK D x) j (z j)) → (∀ i < 6, (D.F i).eval (D.toKDataA.envR (devqK D x) z) = 0) →
        Good (sgB sg (BL x (D.toKDataA.envR (devqK D x) z)))
  | .tr sw t, D, hk, hn, sol, hin, h, x, z, hd, hm, hz, h0 => side_af he hu hk hn HT HZ hG sol hin hc h x z hd hm hz h0
  | .zc j im c1 r1 c2 r2 l r, D, hk, hn, sol, hin, h, x, z, hd, hm, hz, h0 => by
    obtain ⟨k0, k1⟩ := andB_spec h
    obtain ⟨kl, kr⟩ := andB_spec k1
    have sub : ∀ (c' r' : Int), (∀ {q : Nat → ℝ} {w : ℂ}, (zcut D j im c' r').toKDataA.inX q j w → D.toKDataA.inX q j w) → ∀ (q : Nat → ℝ) (i : Nat) (w : ℂ), (zcut D j im c' r').toKDataA.inX q i w → D.toKDataA.inX q i w := by
      intro c' r' hs q i w hw
      by_cases hij : i = j
      · subst hij; exact hs hw
      · exact (zcut_ne hij).mp hw
    have up : ∀ (c' r' : Int), (zcut D j im c' r').toKDataA.inX (devqK D x) j (z j) → ∀ i < 6, (zcut D j im c' r').toKDataA.inX (devqK D x) i (z i) := by
      intro c' r' hj i hi
      by_cases hij : i = j
      · subst hij; exact hj
      · exact (zcut_ne hij).mpr (hz i hi)
    have sl : ∀ (c' r' : Int), (∀ {q : Nat → ℝ} {w : ℂ}, (zcut D j im c' r').toKDataA.inX q j w → D.toKDataA.inX q j w) → SolH C BL (zcut D j im c' r') L sg Good :=
      fun c' r' hs y w hd' hm' hw h0' => sol y w hd' hm' (fun i hi => sub c' r' hs _ i _ (hw i hi)) h0'
    by_cases hj : j < 6
    · rcases zcut_cov hk hn k0 (hz j hj) with g | g
      · exact zt_side he hu HT HZ hG hc l (zcut D j im c1 r1) hk hn (sl c1 r1 (fun {q w} hw => (zcut_sub hk hn k0).1 hw)) hin kl x z hd hm (up c1 r1 g) h0
      · exact zt_side he hu HT HZ hG hc r (zcut D j im c2 r2) hk hn (sl c2 r2 (fun {q w} hw => (zcut_sub hk hn k0).2 hw)) hin kr x z hd hm (up c2 r2 g) h0
    · exact zt_side he hu HT HZ hG hc l (zcut D j im c1 r1) hk hn (sl c1 r1 (fun {q w} hw => (zcut_sub hk hn k0).1 hw)) hin kl x z hd hm (fun i hi => (zcut_ne (by omega)).mpr (hz i hi)) h0

end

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

end FR

end Q2SM

#print axioms Q2SM.FR.tbG_pt
#print axioms Q2SM.FR.ptB_sound
#print axioms Q2SM.FR.at_sound
#print axioms Q2SM.FR.zt_side
#print axioms Q2SM.FR.inKW_Z

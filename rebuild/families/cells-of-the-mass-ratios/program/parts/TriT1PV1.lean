import GBT3.TriT1V1
import FWSG.PairP

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # GBT3.TriT1PV1 (gbipbnd7h3Sb, 2026-12-24; input 33b, region A1): THE KILL `T1P` AT THE THREE ZEROS OF A BOX, PART BY PART

The certificate stays that of the whole box; `GBT3.t1_three` is made on parts of the mass box (cuts at sixteenths of the half widths), with famsWrapB1's ranges over a part (`FWSG.PairP`: `rngP`, `prt`, `InPr`).
* `KP3`: `T1P` at the three zeros over the masses of a part;  **`t1_part3`**: one disc for all three zeros on a part;  `kp3_cut0`, `kp3_cut1`, `kp3_cut2`, **`kp3_all`**: the parts together.  Standard axioms only. -/

namespace GBT3

open Set Filter Topology MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG NKTube NKTube.DC10 UTRS0M FWSG FWSG.Z FWSG.K C143CORNR.NK.ZeroPart FWT3
open GBC127A1.TP hiding mU RN
open NKTube.DC hiding rowZ
open FFarGap1.T1Disc (Dat chk gN gZ)
open N3

noncomputable section

variable {K : KD} {J : ℕ} {C : CD} {T : PTube1} {c h c' h' : ℤ × ℤ × ℤ} {rin : List ℕ} {A : Prt}

/-- `T1P` at the three zeros over the masses of the part -/
def KP3 (K : KD) (J : ℕ) (C : CD) (T : PTube1) (c h : ℤ × ℤ × ℤ) (A : Prt) : Prop :=
  ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z3 J (ZK C T) → InPr c h A (C.rr ρ) → K.Rel x u → T1P (ρ, u)

/-- **`T1` over a part, one disc for all three zeros** -/
theorem t1_part3 (ro : RO3 K J) (hC : C.ok) (o : OKC T c h) (hloc : LocP T rin) (hw : T.wd = 96) (hS : T.K.S = 64) (hlen : T.tsP.length ≤ 170) (h8 : ∀ t ∈ T.tsP, t.1 + t.2.1 + t.2.2 ≤ 8) {LA LB : List ℤ} (hA : LA = wMid A T.tsP) (hB : LB = wRad A T.tsP)
    {Y V R3 : List Bl} {mp mq w : ℕ} {m1 m2 : List ℕ} {r : Fin 4} {S : ℕ} {D : Dat} (h0 : prt c h c' h' A = true) (h1 : rngP T LA LB Y rin (jsT J ro.js) = true) (h2 : rtB (gB Y 28) (gB Y 29) mp mq w = true)
    (h3 : ro.t Y V R3 = true) (h4 : dsk3 w R3 m1 m2 D = true) (h5 : msOK C c' h' r S D = true) (hc : chk D = true) : KP3 K J C T c h A := by
  rintro ρ u x ⟨y, s, ⟨hm, hT, hz⟩, hs, e⟩ hr' hr
  simp only at e hs hm hT hz
  subst e
  have hb := (mem_MTZ o hS).mp hm
  have ry := rngP_sound o hloc hw hS hlen h8 hA hB h1 hT hz (r := C.rr ρ) rfl hr'
  simp only at ry
  obtain ⟨i28, i29, ij⟩ := jsT_mem (J := J) (js := ro.js)
  have hP := ry 28 i28
  have hQ := ry 29 i29
  have hX : ∀ j ∈ ro.js, MB (xB J Y j) (qx3 (cOf y) (vOf J y) (wOf J y) j) := fun j hj => by
    have lt := ro.lt j hj
    refine ⟨?_, vB_M lt fun hne => ry _ ((ij j hj).2 hne).1, wB_M lt fun hne => ry _ ((ij j hj).2 hne).2⟩
    show (gB Y j).M (cOf y j)
    rw [cOf_lt y lt]; exact ry j (ij j hj).1
  exact t1_of hC hb.1 (prt_sound h0 hr') h5 (dsk3_sound h4 (rtB_sound h2 hP hQ hs) (ro.s h3 hP hQ hX hs hr)) hc

/-! ### the parts together (as `FWSG.K.kp_cut0` .. `kp_all`) -/

theorem kp3_cut0 {a m b : ℤ} {A' : (ℤ × ℤ) × (ℤ × ℤ)} (h1 : KP3 K J C T c h ((a, m), A')) (h2 : KP3 K J C T c h ((m, b), A')) : KP3 K J C T c h ((a, b), A') := by
  intro ρ u x hx hr hu
  rcases le_total (16 * (C.rr ρ 0 * 2 ^ 64)) ((16 * c.1 + h.1 * m : ℤ) : ℝ) with q | q
  · exact h1 ρ u x hx ⟨⟨hr.1.1, q⟩, hr.2⟩ hu
  · exact h2 ρ u x hx ⟨⟨q, hr.1.2⟩, hr.2⟩ hu
theorem kp3_cut1 {a m b : ℤ} {A0 A2 : ℤ × ℤ} (h1 : KP3 K J C T c h (A0, (a, m), A2)) (h2 : KP3 K J C T c h (A0, (m, b), A2)) : KP3 K J C T c h (A0, (a, b), A2) := by
  intro ρ u x hx hr hu
  rcases le_total (16 * (C.rr ρ 1 * 2 ^ 64)) ((16 * c.2.1 + h.2.1 * m : ℤ) : ℝ) with q | q
  · exact h1 ρ u x hx ⟨hr.1, ⟨hr.2.1.1, q⟩, hr.2.2⟩ hu
  · exact h2 ρ u x hx ⟨hr.1, ⟨q, hr.2.1.2⟩, hr.2.2⟩ hu
theorem kp3_cut2 {a m b : ℤ} {A0 A1 : ℤ × ℤ} (h1 : KP3 K J C T c h (A0, A1, (a, m))) (h2 : KP3 K J C T c h (A0, A1, (m, b))) : KP3 K J C T c h (A0, A1, (a, b)) := by
  intro ρ u x hx hr hu
  rcases le_total (16 * (C.rr ρ 2 * 2 ^ 64)) ((16 * c.2.2 + h.2.2 * m : ℤ) : ℝ) with q | q
  · exact h1 ρ u x hx ⟨hr.1, hr.2.1, ⟨hr.2.2.1, q⟩⟩ hu
  · exact h2 ρ u x hx ⟨hr.1, hr.2.1, ⟨q, hr.2.2.2⟩⟩ hu

/-- **the whole box** -/
theorem kp3_all (o : OKC T c h) (hS : T.K.S = 64) (h1 : KP3 K J C T c h ((-16, 16), (-16, 16), (-16, 16))) : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ Z3 J (ZK C T) → K.Rel x u → T1P (ρ, u) := by
  intro ρ u x hx hu
  refine h1 ρ u x hx ?_ hu
  obtain ⟨y, s, ⟨hm, -, -⟩, -, -⟩ := hx
  have hb : C.rr ρ ∈ Bx c h := ((mem_MTZ o hS).mp hm).2
  have p64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have g : ∀ b : Fin 3, ((16 * cb c b.val + cb h b.val * (-16) : ℤ) : ℝ) ≤ 16 * (C.rr ρ b * 2 ^ 64) ∧ 16 * (C.rr ρ b * 2 ^ 64) ≤ ((16 * cb c b.val + cb h b.val * 16 : ℤ) : ℝ) := by
    intro b
    have l1 : ((cb c b.val : ℤ) : ℝ) - ((cb h b.val : ℤ) : ℝ) ≤ C.rr ρ b * 2 ^ 64 := (div_le_iff₀ p64).mp (hb.1 b)
    have l2 : C.rr ρ b * 2 ^ 64 ≤ ((cb c b.val : ℤ) : ℝ) + ((cb h b.val : ℤ) : ℝ) := (le_div_iff₀ p64).mp (hb.2 b)
    push_cast
    constructor <;> linarith
  exact ⟨g 0, g 1, g 2⟩

end

end GBT3

#print axioms GBT3.t1_part3
#print axioms GBT3.kp3_all

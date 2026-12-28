import P1B4H1.S0Root
import P1B4H1.EPX.P3NB3M08626_R
import P1B4H1.EPX.P3NB3M08626_M
import P1B4H1.EPX.P3NB3M08626_X
import P1B4H1.S0L.P3NB3M08626_L
import P1B4H1.EPX.P3NB3M08626_F0
import P1B4H1.EPX.P3NB3M08626_F1
import P1B4H1.EPX.P3NB3M08626_F2
import P1B4H1.EPX.P3NB3M08626_F3

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! P1B4H1.EPX.P3NB3M08626_EI (p1clsB4h1 py/sheet/epx_end_emit_v3.py): the inner part of S_0 END piece P3NB3M08626: the thin escaper layer P3NB3M08626_M with the tubes of its 4 leaves (link data P3NB3M08626_F*), other classes from the 16 census roots of P3NB3M08626_R (hypothesis hT); sigma = [3, 2, 0, 1], delta = 1/1. -/

namespace P1B4H1.EPX.P3NB3M08626_EI

open HA1.GK P1CN.B4 P1CN.B4.Cert U1H2.TGen C143CORNR.NK.U0PParam P1B4H1.SK P1B4H1.SK13 P1B4H1.FL P1B4H1.CP P1B4H1.S0E P1B4H1.S0P P1B4H1.S0O P1B4H1.S0R2 P1B4H1.S0RT

def σE : Equiv.Perm (Fin 4) := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩

theorem qb0 : qBoxOK P1B4H1.EPX.P3NB3M08626_F0.DT P1B4H1.EPX.P3NB3M08626_F0.LD.t1c P1B4H1.EPX.P3NB3M08626_F0.LD.t1h P1B4H1.EPX.P3NB3M08626_F0.LD.t2c P1B4H1.EPX.P3NB3M08626_F0.LD.t2h = true := by decide +kernel

noncomputable def lk0 : LinkOK P1B4H1.EPX.P3NB3M08626_X.D5 P1B4H1.EPX.P3NB3M08626_F0.LD where
  bnum := 15
  bden := 16
  nmax := 19873
  kpow := 1
  hb0 := by decide
  hbd := by decide
  hbb := by decide
  thin := P1B4H1.S0L.P3NB3M08626_L.leaf0_ok
  hSD := by decide
  hci := by decide
  ht1 := by decide
  ht2 := by decide
  hpr := by decide
  hpcr := rfl
  hpci := rfl
  rF := P1B4H1.EPX.P3NB3M08626_F0.rF
  eF := P1B4H1.EPX.P3NB3M08626_F0.eF
  fat := P1B4H1.EPX.P3NB3M08626_F0.fat
  hle := P1B4H1.EPX.P3NB3M08626_F0.hle
  DT := P1B4H1.EPX.P3NB3M08626_F0.DT
  hkT := rfl
  hnT := rfl
  hFT := rfl
  hokT := P1B4H1.EPX.P3NB3M08626_F0.kT
  ZT := P1B4H1.EPX.P3NB3M08626_F0.ZT
  hziT := P1B4H1.EPX.P3NB3M08626_F0.zT
  box := P1B4H1.EPX.P3NB3M08626_F0.box
  nz := P1B4H1.EPX.P3NB3M08626_F0.nz
  fx := P1B4H1.EPX.P3NB3M08626_F0.fx
  qb := qb0

theorem qb1 : qBoxOK P1B4H1.EPX.P3NB3M08626_F1.DT P1B4H1.EPX.P3NB3M08626_F1.LD.t1c P1B4H1.EPX.P3NB3M08626_F1.LD.t1h P1B4H1.EPX.P3NB3M08626_F1.LD.t2c P1B4H1.EPX.P3NB3M08626_F1.LD.t2h = true := by decide +kernel

noncomputable def lk1 : LinkOK P1B4H1.EPX.P3NB3M08626_X.D5 P1B4H1.EPX.P3NB3M08626_F1.LD where
  bnum := 15
  bden := 16
  nmax := 19879
  kpow := 1
  hb0 := by decide
  hbd := by decide
  hbb := by decide
  thin := P1B4H1.S0L.P3NB3M08626_L.leaf1_ok
  hSD := by decide
  hci := by decide
  ht1 := by decide
  ht2 := by decide
  hpr := by decide
  hpcr := rfl
  hpci := rfl
  rF := P1B4H1.EPX.P3NB3M08626_F1.rF
  eF := P1B4H1.EPX.P3NB3M08626_F1.eF
  fat := P1B4H1.EPX.P3NB3M08626_F1.fat
  hle := P1B4H1.EPX.P3NB3M08626_F1.hle
  DT := P1B4H1.EPX.P3NB3M08626_F1.DT
  hkT := rfl
  hnT := rfl
  hFT := rfl
  hokT := P1B4H1.EPX.P3NB3M08626_F1.kT
  ZT := P1B4H1.EPX.P3NB3M08626_F1.ZT
  hziT := P1B4H1.EPX.P3NB3M08626_F1.zT
  box := P1B4H1.EPX.P3NB3M08626_F1.box
  nz := P1B4H1.EPX.P3NB3M08626_F1.nz
  fx := P1B4H1.EPX.P3NB3M08626_F1.fx
  qb := qb1

theorem qb2 : qBoxOK P1B4H1.EPX.P3NB3M08626_F2.DT P1B4H1.EPX.P3NB3M08626_F2.LD.t1c P1B4H1.EPX.P3NB3M08626_F2.LD.t1h P1B4H1.EPX.P3NB3M08626_F2.LD.t2c P1B4H1.EPX.P3NB3M08626_F2.LD.t2h = true := by decide +kernel

noncomputable def lk2 : LinkOK P1B4H1.EPX.P3NB3M08626_X.D5 P1B4H1.EPX.P3NB3M08626_F2.LD where
  bnum := 15
  bden := 16
  nmax := 19923
  kpow := 1
  hb0 := by decide
  hbd := by decide
  hbb := by decide
  thin := P1B4H1.S0L.P3NB3M08626_L.leaf2_ok
  hSD := by decide
  hci := by decide
  ht1 := by decide
  ht2 := by decide
  hpr := by decide
  hpcr := rfl
  hpci := rfl
  rF := P1B4H1.EPX.P3NB3M08626_F2.rF
  eF := P1B4H1.EPX.P3NB3M08626_F2.eF
  fat := P1B4H1.EPX.P3NB3M08626_F2.fat
  hle := P1B4H1.EPX.P3NB3M08626_F2.hle
  DT := P1B4H1.EPX.P3NB3M08626_F2.DT
  hkT := rfl
  hnT := rfl
  hFT := rfl
  hokT := P1B4H1.EPX.P3NB3M08626_F2.kT
  ZT := P1B4H1.EPX.P3NB3M08626_F2.ZT
  hziT := P1B4H1.EPX.P3NB3M08626_F2.zT
  box := P1B4H1.EPX.P3NB3M08626_F2.box
  nz := P1B4H1.EPX.P3NB3M08626_F2.nz
  fx := P1B4H1.EPX.P3NB3M08626_F2.fx
  qb := qb2

theorem qb3 : qBoxOK P1B4H1.EPX.P3NB3M08626_F3.DT P1B4H1.EPX.P3NB3M08626_F3.LD.t1c P1B4H1.EPX.P3NB3M08626_F3.LD.t1h P1B4H1.EPX.P3NB3M08626_F3.LD.t2c P1B4H1.EPX.P3NB3M08626_F3.LD.t2h = true := by decide +kernel

noncomputable def lk3 : LinkOK P1B4H1.EPX.P3NB3M08626_X.D5 P1B4H1.EPX.P3NB3M08626_F3.LD where
  bnum := 15
  bden := 16
  nmax := 19930
  kpow := 1
  hb0 := by decide
  hbd := by decide
  hbb := by decide
  thin := P1B4H1.S0L.P3NB3M08626_L.leaf3_ok
  hSD := by decide
  hci := by decide
  ht1 := by decide
  ht2 := by decide
  hpr := by decide
  hpcr := rfl
  hpci := rfl
  rF := P1B4H1.EPX.P3NB3M08626_F3.rF
  eF := P1B4H1.EPX.P3NB3M08626_F3.eF
  fat := P1B4H1.EPX.P3NB3M08626_F3.fat
  hle := P1B4H1.EPX.P3NB3M08626_F3.hle
  DT := P1B4H1.EPX.P3NB3M08626_F3.DT
  hkT := rfl
  hnT := rfl
  hFT := rfl
  hokT := P1B4H1.EPX.P3NB3M08626_F3.kT
  ZT := P1B4H1.EPX.P3NB3M08626_F3.ZT
  hziT := P1B4H1.EPX.P3NB3M08626_F3.zT
  box := P1B4H1.EPX.P3NB3M08626_F3.box
  nz := P1B4H1.EPX.P3NB3M08626_F3.nz
  fx := P1B4H1.EPX.P3NB3M08626_F3.fx
  qb := qb3

/-- the leaves with their link facts -/
noncomputable def LK : Fin 4 → Σ D : LeafD, LinkOK P1B4H1.EPX.P3NB3M08626_X.D5 D :=
  ![⟨P1B4H1.EPX.P3NB3M08626_F0.LD, lk0⟩, ⟨P1B4H1.EPX.P3NB3M08626_F1.LD, lk1⟩, ⟨P1B4H1.EPX.P3NB3M08626_F2.LD, lk2⟩, ⟨P1B4H1.EPX.P3NB3M08626_F3.LD, lk3⟩]

noncomputable def Dk : Fin 4 → LeafD := fun k => (LK k).1

noncomputable def lk : ∀ k, LinkOK P1B4H1.EPX.P3NB3M08626_X.D5 (Dk k) := fun k => (LK k).2

/-- **the inner part of END piece P3NB3M08626 (thin escaper layer, leaf tubes), given the root censuses** -/
theorem endOK_in (hT : ∀ r, RootOK (P1B4H1.EPX.P3NB3M08626_R.rlo r) (P1B4H1.EPX.P3NB3M08626_R.rhi r)) :
    EndOK (MPcR2 σE ((1 : ℝ) / 1) (81557686772396313280512) (255094640924096265715712) (-896726250983136142819328) P1B4H1.EPX.P3NB3M08626_M.pc P1B4H1.EPX.P3NB3M08626_M.h (![] : Fin 0 → List Int) ![] Dk P1B4H1.EPX.P3NB3M08626_R.rlo P1B4H1.EPX.P3NB3M08626_R.rhi)
      (⋃ k, TTP σE ((1 : ℝ) / 1) scP (recOf (Dk k) (lk k).bnum (lk k).bden)) :=
  endOK_inRT σE ((1 : ℝ) / 1) (by norm_num) (by norm_num) (1) (1) (by norm_num) (by norm_num) P1B4H1.EPX.P3NB3M08626_X.D5 rfl rfl rfl P1B4H1.EPX.P3NB3M08626_X.k5 P1B4H1.EPX.P3NB3M08626_X.Z5 P1B4H1.EPX.P3NB3M08626_X.z5 (by decide) (by decide)
    (81557686772396313280512) (255094640924096265715712) (-896726250983136142819328) P1B4H1.EPX.P3NB3M08626_M.pc P1B4H1.EPX.P3NB3M08626_M.h P1B4H1.EPX.P3NB3M08626_M.recs 3 P1B4H1.EPX.P3NB3M08626_M.okE (by decide) (by decide) (by decide) (by decide) P1B4H1.EPX.P3NB3M08626_X.incl (by decide)
    Dk lk P1B4H1.EPX.P3NB3M08626_R.rlo P1B4H1.EPX.P3NB3M08626_R.rhi P1B4H1.EPX.P3NB3M08626_R.hrl hT

end P1B4H1.EPX.P3NB3M08626_EI

#print axioms P1B4H1.EPX.P3NB3M08626_EI.endOK_in

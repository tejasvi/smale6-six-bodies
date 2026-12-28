import P1B4H1.S0Root
import B4PINL1.HFaceRoot
import P1B4H1.HFBridge
import P1B4H1.EPU.P5S0A08704XU1_L0
import P1B4H1.EPU.P5S0A08704XU1_L1
import RWKB4T.QF2.R17_34_35
import RWKB4T.QF2.R17_34_36
import RWKB4T.QF2.R18_34_35
import RWKB4T.QF2.R18_34_36

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! P1B4H1.EPU.P5S0A08704XU1_Z (p1clsB4h1 py/sheet/uext_emit_v1.py): u-EXTENSION piece P5S0A08704XU1 of S_0 END piece P5S0A08704 (above side, u in [0.00639824, 0.0129331], 2 certified class-11 layers, 0 failed sub-layers), roots: 17_34_35 17_34_36 18_34_35 18_34_36; endOK_out (EMPTY tube) from RootOK root modules, hface_out (no kappa = 0 face zero, any window) from FULL-census root modules. -/

namespace P1B4H1.EPU.P5S0A08704XU1_Z

open HA1.GK P1CN.B4 P1CN.B4.Cert U1H2.TGen C143CORNR.NK.U0PParam P1B4H1.SK P1B4H1.SK13 P1B4H1.FL P1B4H1.CP P1B4H1.S0E P1B4H1.S0P P1B4H1.S0O P1B4H1.S0R2 P1B4H1.S0RT

def σE : Equiv.Perm (Fin 4) := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩

def rlo : Fin 4 → (Fin 3 → ℤ) := ![![4796103729152, 20920752812032, 22814242713600], ![4796103729152, 20920752812032, 24879108096000], ![5230188204032, 20920752812032, 22814242713600], ![5230188204032, 20920752812032, 24879108096000]]
def rhi : Fin 4 → (Fin 3 → ℤ) := ![![5230188204032, 22814242713600, 24879108096000], ![5230188204032, 22814242713600, 27130859761664], ![5703560679424, 22814242713600, 24879108096000], ![5703560679424, 22814242713600, 27130859761664]]

theorem hrl : ∀ r, rLowOK2 (rlo r) (1) (1) = true := by decide +kernel

noncomputable def pcO : Fin 2 → List Int := ![P1B4H1.EPU.P5S0A08704XU1_L0.pc, P1B4H1.EPU.P5S0A08704XU1_L1.pc]
noncomputable def hO : Fin 2 → List Int := ![P1B4H1.EPU.P5S0A08704XU1_L0.h, P1B4H1.EPU.P5S0A08704XU1_L1.h]
noncomputable def rsO : Fin 2 → List Rec := ![P1B4H1.EPU.P5S0A08704XU1_L0.recs, P1B4H1.EPU.P5S0A08704XU1_L1.recs]

theorem hkO : ∀ i, certOKP cOne cOne (aff (139023758239912249262080) (166771989863322437550080) (-895658380233602213347328)) (pcO i) (hO i) (rsO i) = true := by
  intro i; fin_cases i
  · exact P1B4H1.EPU.P5S0A08704XU1_L0.ok
  · exact P1B4H1.EPU.P5S0A08704XU1_L1.ok
theorem hlenO : ∀ i, 15 ≤ (rsO i).length := by intro i; fin_cases i <;> decide
theorem hpc3O : ∀ i, (pcO i).getD 3 0 = S3C := by intro i; fin_cases i <;> decide
theorem hh3O : ∀ i, (hO i).getD 3 0 = S3H := by intro i; fin_cases i <;> decide
theorem hgO : ∀ i, (rsO i).all B4PINL1.gKill = true := by intro i; fin_cases i <;> decide +kernel

theorem hTF : ∀ r, B4PINL1.RootFOK (rlo r) (rhi r) := by
  intro r
  fin_cases r
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF2.R17_34_35.root_FC1w RWKB4T.QF2.R17_34_35.root_FCw1 RWKB4T.QF2.R17_34_35.root_FCww RWKB4T.QF2.R17_34_35.root_FCww2
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF2.R17_34_36.root_FC1w RWKB4T.QF2.R17_34_36.root_FCw1 RWKB4T.QF2.R17_34_36.root_FCww RWKB4T.QF2.R17_34_36.root_FCww2
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF2.R18_34_35.root_FC1w RWKB4T.QF2.R18_34_35.root_FCw1 RWKB4T.QF2.R18_34_35.root_FCww RWKB4T.QF2.R18_34_35.root_FCww2
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF2.R18_34_36.root_FC1w RWKB4T.QF2.R18_34_36.root_FCw1 RWKB4T.QF2.R18_34_36.root_FCww RWKB4T.QF2.R18_34_36.root_FCww2

theorem hT : ∀ r, RootOK (rlo r) (rhi r) := fun r => B4PINL1.rootOK_of_full _ _ (hTF r)

theorem endOK_out : EndOK (MOutR2 σE ((1 : ℝ) / 1) (139023758239912249262080) (166771989863322437550080) (-895658380233602213347328) pcO hO rlo rhi) ∅ :=
  endOK_outRT σE ((1 : ℝ) / 1) (by norm_num) (by norm_num) (1) (1) (by norm_num) (by norm_num) (139023758239912249262080) (166771989863322437550080) (-895658380233602213347328)
    pcO hO rsO hkO hlenO hpc3O hh3O rlo rhi hrl hT

/-- **`hface` on the u-extension piece**: no `κ = 0` U0P face zero (any window) -/
theorem hface_out (W : Set ((ℝ × ℝ) × ℂ × (Fin 9 → ℂ))) : ∀ ρ ∈ MOutR2 σE ((1 : ℝ) / 1) (139023758239912249262080) (166771989863322437550080) (-895658380233602213347328) pcO hO rlo rhi, ∀ w : Fin 9 → ℂ, w 8 = nOf σE ((1 : ℝ) / 1) ρ →
    FrowsK scP (tOf σE ((1 : ℝ) / 1) ρ, 0) w = 0 → P1CN2B3R3.WinU0.NUw scP (tOf σE ((1 : ℝ) / 1) ρ) w → (tOf σE ((1 : ℝ) / 1) ρ, (0 : ℂ), w) ∈ W :=
  B4PINL1.hface_outRT σE ((1 : ℝ) / 1) (by norm_num) (by norm_num) (1) (1) (by norm_num) (by norm_num) (139023758239912249262080) (166771989863322437550080) (-895658380233602213347328)
    pcO hO rsO hkO hgO hlenO hpc3O hh3O rlo rhi hrl hTF W

end P1B4H1.EPU.P5S0A08704XU1_Z

#print axioms P1B4H1.EPU.P5S0A08704XU1_Z.endOK_out
#print axioms P1B4H1.EPU.P5S0A08704XU1_Z.hface_out

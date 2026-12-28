import KZP.c0.Whole
import KZCU.CellKillV1
import ULHN1.ZM.BFT0098H8J6c0

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace KZP.c0

open MixHoTM.V0 MixHoTM.Sem MixTM5 MixTMS PK2 PK2.RG NKTube NKTube.DC10 GBC127A1.TP JR4K.BIG C147TB C147T3 E3KP RT2PAIR RT2PAIR.ChartP ULHN1.ZM

theorem chOK : KZCU.ChOK sdG0098H8 CD where
  hn := rfl
  b := ⟨1, by decide +kernel, by decide +kernel⟩
  h0 := by decide +kernel
  h1 := by decide +kernel
  h2 := by decide +kernel
theorem hcen : ∀ j < 20, BFT0098H8J6c0.T.cenSt.getD j [] = [st.getD j (0, 0)] := by decide +kernel
theorem hsg : ∀ j < 20, sgdSt BFT0098H8J6c0.T.K BFT0098H8J6c0.T.wd BFT0098H8J6c0.T.tsP [st.getD j (0, 0)] = true := by decide +kernel
theorem hpar : ∀ j < 20, BFT0098H8J6c0.T.parSt.getD j [] = [] := by decide +kernel
theorem hS : BFT0098H8J6c0.T.K.S = 64 := by decide +kernel
theorem hs : KZCU.strOK BFT0098H8J6c0.T.wd BFT0098H8J6c0.T.tsP st CD.dg 20 BFT0098H8J6c0.T.radN CD.rd = true := by decide +kernel
theorem hpcs : BFT0098H8J6c0.T.pcs = KZCU.pcsOf CD.c CD.h := by decide +kernel

/-- **the pair box, killed**: every zero of the piece `R` is killed (`KZC.K3`), `R` = the zeros whose chart point is `c + η v`, `η ^ 2 = D` -/
theorem piece (hw : KZC.KC CD KZC.K3 none KZC.cubeA KZC.cubeB) :
    ∃ R : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)), TubeFacts R (MCh (SD.ch sdG0098H8) BFT0098H8J6c0.T) ∧ BOXKIT1.Kill6 R ∧ (∀ y ∈ R, Z10 y.1 y.2 → KZC.K3 y) ∧
      (∀ ρ ∈ MCh (SD.ch sdG0098H8) BFT0098H8J6c0.T, ∀ (c v : Vec 10) (D : ℂ), (bx BFT0098H8J6c0.T 10 6).In (qCh (SD.ch sdG0098H8) ρ) c v D → v ⟨6, BFT0098H8J6c0.pt.hJ⟩ = 1 →
        evD 10 (SD.ch sdG0098H8).body (SD.ch sdG0098H8).outB (qCh (SD.ch sdG0098H8) ρ) c v D = 0 →
        odD 10 (SD.ch sdG0098H8).body (SD.ch sdG0098H8).outB (qCh (SD.ch sdG0098H8) ρ) c v D = 0 →
        ∀ u, (Z10 ρ u ∧ (ρ, u) ∈ R) ↔ (Z10 ρ u ∧ ∃ η : ℂ, η ^ 2 = D ∧ encCh (SD.ch sdG0098H8) (ρ, u) = c + η • v)) ∧
      ∀ C : Set (Fin 3 → ℝ), IsCompact C → IsCompact (R ∩ {y | y.1 ∈ C}) := by
  obtain ⟨R, h1, h2, h3, h4⟩ := bd_pair_piece (SD.ch sdG0098H8) (SD.bd sdG0098H8) isClosed_okM' BFT0098H8J6c0.pt
    (KZCU.pair_kill sdG0098H8 chOK BFT0098H8J6c0.pt rfl rfl hcen hsg hpar hS hs hpcs hw)
  exact ⟨R, h1, KZC.kill6_of_k3 h2, h2, h3, h4⟩

end KZP.c0

#print axioms KZP.c0.piece

namespace KZP.c0
/-- the pair box, killed, without a hypothesis -/
theorem killed : type_of% (piece whole) := piece whole
end KZP.c0

#print axioms KZP.c0.killed

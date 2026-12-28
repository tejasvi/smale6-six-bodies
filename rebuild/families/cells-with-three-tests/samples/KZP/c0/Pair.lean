import KZP.c0.Fin

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! # KZP.c0.Pair (degKill1, 2026-12-24, input 33b, region HB, cluster 0098): the pair cell FT0098H8J6c0 over ulHN1's pair box, in the form that the union programs read (`FCLU.PairSet C147T3.sdG0098H8.ch ULHN1.ZM.BFT0098H8J6c0.T 6 _ KZC.K3 R`).
The kill predicate is `KZC.K3` (binBox1's pieces: `GBC127A1.TP.TriHoldQ`), its six kills: `KZC.kill6_of_k3` (binBox1: `S1BRP.kill6_tri`).  Standard axioms only. -/

namespace KZP.c0

open MixHoTM.V0 MixHoTM.Sem MixTM5 MixTMS PK2 PK2.RG NKTube NKTube.DC10 GBC127A1.TP JR4K.BIG C147TB C147T3 E3KP RT2PAIR RT2PAIR.ChartP ULHN1.ZM

theorem pairPiece : ∃ R : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)), TubeFacts R (MCh (SD.ch sdG0098H8) BFT0098H8J6c0.T) ∧ (∀ y ∈ R, Z10 y.1 y.2 → KZC.K3 y) ∧
      (∀ ρ ∈ MCh (SD.ch sdG0098H8) BFT0098H8J6c0.T, ∀ (c v : Vec 10) (D : ℂ), (bx BFT0098H8J6c0.T 10 6).In (qCh (SD.ch sdG0098H8) ρ) c v D → v ⟨6, BFT0098H8J6c0.pt.hJ⟩ = 1 →
        evD 10 (SD.ch sdG0098H8).body (SD.ch sdG0098H8).outB (qCh (SD.ch sdG0098H8) ρ) c v D = 0 →
        odD 10 (SD.ch sdG0098H8).body (SD.ch sdG0098H8).outB (qCh (SD.ch sdG0098H8) ρ) c v D = 0 →
        ∀ u, (Z10 ρ u ∧ (ρ, u) ∈ R) ↔ (Z10 ρ u ∧ ∃ η : ℂ, η ^ 2 = D ∧ encCh (SD.ch sdG0098H8) (ρ, u) = c + η • v)) ∧
      ∀ C : Set (Fin 3 → ℝ), IsCompact C → IsCompact (R ∩ {y | y.1 ∈ C}) := by
  obtain ⟨R, h1, _, h2, h3, h4⟩ := killed
  exact ⟨R, h1, h2, h3, h4⟩

end KZP.c0

#print axioms KZP.c0.pairPiece

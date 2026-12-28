import C31R.RealBoxV1
import C31K.K71ChartZV1

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # C31R.RealKillV1 (c31Lead2, 2026-12-24; input 33b): the kill parameter `KR` = `C31K.KAX` (three forms, `T1`, HOLD / number 71 on every rotation) or `RealQ` (all six distances on one line `ζ ℝ`)

For the boxes of famsWrapB1's writers with a real zero (`C31R.kl_real`); boxes with the older kills go over by `kr_ka`, `kr_kax`.  Standard axioms only. -/

namespace C31R

open PK2 PK2.RG NKTube.DC10 FWSG FWSG.Z FWSG.K

/-- one of the older kills, or a real zero -/
def KR (y : (Fin 3 → ℝ) × (Fin 10 → ℂ)) : Prop := C31K.KAX y ∨ RealQ y

variable {K : KD} {S : Set ((Fin 3 → ℝ) × (ℕ → ℂ))}

theorem kr_ka (h : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ S → K.Rel x u → Z10 ρ u → FWSG.X.KA (ρ, u)) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ S → K.Rel x u → Z10 ρ u → KR (ρ, u) := fun ρ u x a b c => Or.inl (Or.inl (h ρ u x a b c))

theorem kr_kax (h : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ S → K.Rel x u → Z10 ρ u → C31K.KAX (ρ, u)) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ S → K.Rel x u → Z10 ρ u → KR (ρ, u) := fun ρ u x a b c => Or.inl (h ρ u x a b c)

/-- **the kill of a box with a real zero** -/
theorem kr_real {C : CD} {T : PTube1} {c h : ℤ × ℤ × ℤ} (hoc : OKC T c h) (hc : BoxK kP C T) (im : Bool) (hs : symB T im = true) :
    ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ ZK C T → kP.Rel x u → Z10 ρ u → KR (ρ, u) := fun ρ u x a b c => Or.inr (kl_real hoc hc im hs ρ u x a b c)

end C31R

#print axioms C31R.kr_real

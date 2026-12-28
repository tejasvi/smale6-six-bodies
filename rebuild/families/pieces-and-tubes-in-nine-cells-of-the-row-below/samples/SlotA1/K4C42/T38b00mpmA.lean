import SlotA1.K4C42.T38b00mpmD
import SlotA1.K4C42.T38b00mpmC0
import SlotA1.FahT4Tree
import HA1.GK.AC.FahAll

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace SlotA1.K4C42.T38b00mpm

open HA1.GK HA1.GK.ACR L8B.F1.Iv

theorem tree_ok : ftree4B 5 Tb L T (rootPc4 38 (-3022314549036572936765440) (-3022314549036572936765440)) rootH4 = true := by decide +kernel

theorem leaves_ok : tbLeafsOK L = true := l0_ok

theorem hlo : 0 ≤ (rootPc4 38 (-3022314549036572936765440) (-3022314549036572936765440)) 1 - rootH4 1 := rootPc4_lo 38 (-3022314549036572936765440) (-3022314549036572936765440)

/-- the kind-4 cover of the tree's root box (`tbTree_cover`) -/
theorem cover (p : Nat → ℝ) (hp : inBox 4 (rootPc4 38 (-3022314549036572936765440) (-3022314549036572936765440)) rootH4 p) :
    (∃ r ∈ L, tbLeafOKP3 r = true ∧ skS0 r = betaS0 5 ∧ skS3 r = betaS3 5 ∧ skS4 r = betaS4 5 ∧
        inBox 4 (slPc r) (slH r) p ∧ fld r 276 = Tb.1 ∧ fld r 277 = Tb.2.1 ∧ fld r 278 = Tb.2.2) ∨
      81 < 4 * (p 2 ^ 2 + p 3 ^ 2) * p 1 ^ 2 ∨
      (5 = 0 ∧ ∃ pc' h' : Nat → Int, inBox 4 pc' h' p ∧ h' 0 ≤ SC / 64 ∧ h' 2 ≤ SC / 256 ∧ h' 3 ≤ SC / 256 ∧
        ((List.range 4).map pc', (List.range 4).map h') ∈ holesOf 2 T (rootPc4 38 (-3022314549036572936765440) (-3022314549036572936765440)) rootH4) :=
  tbTree_cover 5 Tb L T (rootPc4 38 (-3022314549036572936765440) (-3022314549036572936765440)) rootH4 tree_ok leaves_ok hlo p hp

end SlotA1.K4C42.T38b00mpm

#print axioms SlotA1.K4C42.T38b00mpm.cover

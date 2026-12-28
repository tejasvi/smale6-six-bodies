import SH05.m1x0_m1x0_m1x0.T0.End
import SH05.m1x0_m1x0_m1x0.T1.End
import SH05.m1x0_m1x0_m1x0.T2.End
import SH05.m1x0_m1x0_m1x0.T3.End
import SH05.m1x0_m1x0_m1x0.T4.End
import SH05.m1x0_m1x0_m1x0.T5.End

set_option autoImplicit false

namespace SH05.m1x0_m1x0_m1x0.Box

open ScWalk.V2 ZetaCL1 ZetaCL1.Leaf GBC127A1.TH3

/-- **no rank-2 core of class 5 with sorted masses in the box -1:0 -1:0 -1:0** (half open, unit 2^-64) = the body of `DirectMass 5 (Tile ..)` -/
theorem direct : ∀ d : NkData, NkCore d → Monotone d.m4 → Tile 9223372036854775808 18446744073709551616 9223372036854775808 18446744073709551616 9223372036854775808 18446744073709551616 (muOf d.m4) → ∀ (c a b : ℂ) (σ : Fin 4 → Fin 4 → ℂ) (ζ : Fin 4 → ℂ), Rank2Chart2 d.m4 d.Z d.W d.P c a b σ ζ → SigOK 5 σ → False :=
  tile2 (fun ch h => by
    interval_cases ch
    · exact ⟨T0.End.root, T1.End.root⟩
    · exact ⟨T2.End.root, T3.End.root⟩
    · exact ⟨T4.End.root, T5.End.root⟩)

end SH05.m1x0_m1x0_m1x0.Box

#print axioms SH05.m1x0_m1x0_m1x0.Box.direct

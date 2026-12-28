import R462H.Z4F.BandFinal4V1
import R462H.Z4FC.C4_20.Cell
import R462H.Z4FC.C4_21.Cell
import R462H.Z4FC.C4_22.Cell
import R462H.Z4FC.C4_23.Cell
import R462H.Z4FC.C4_24.Cell

set_option maxRecDepth 100000

namespace R462H.Z4FG.Col4

open HE4B R462H.Z4F

theorem col : ColG4 4 20 5 := ⟨fun _ => Or.inr (Or.inl ⟨by decide, by decide, R462H.Z4FC.C4_20.Cell.cell⟩), ⟨fun _ => Or.inr (Or.inl ⟨by decide, by decide, R462H.Z4FC.C4_21.Cell.cell⟩), ⟨fun _ => Or.inr (Or.inl ⟨by decide, by decide, R462H.Z4FC.C4_22.Cell.cell⟩), ⟨fun _ => Or.inr (Or.inl ⟨by decide, by decide, R462H.Z4FC.C4_23.Cell.cell⟩), ⟨fun _ => Or.inr (Or.inl ⟨by decide, by decide, R462H.Z4FC.C4_24.Cell.cell⟩), trivial⟩⟩⟩⟩⟩

end R462H.Z4FG.Col4

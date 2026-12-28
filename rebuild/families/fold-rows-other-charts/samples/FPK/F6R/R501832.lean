import FPK.F6SetV2
import FPK.X.R501832

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! # FPK.F6R.R501832 (c143rc3L2 fkill/f6gen_v2.py, 2026-12-24; INPUT 3, hD): the named sets of the lifts 116 to 119 (real outer mass) of the kill row `FPK.X.R501832` are closed: they and their sign partners lie in `C14HD.GSet U0AN.G.EnPtH` (68 of 68 sets; the others stand in `rest`). Standard axioms only. -/

namespace FPK.F6R.R501832

open FPK.F6G

/-- the named sets of these lifts that the check does not close -/
def rest : List (Set RG.BK) := []

theorem p116 : ∀ s ∈ FPK.X.R501832.L_k116, Closed s ∨ s ∈ rest := by
  unfold FPK.X.R501832.L_k116
  exact List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (279 / 256) (699 / 4) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (139 / 128) (11147 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (9469 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (8193 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (7189 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (5677 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (1415 / 16) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (5659 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (5643 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (4609 / 64) (by decide +kernel)),
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem p117 : ∀ s ∈ FPK.X.R501832.L_k117, Closed s ∨ s ∈ rest := by
  unfold FPK.X.R501832.L_k117
  exact List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (279 / 256) (699 / 4) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (139 / 128) (11147 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (9469 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (8193 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (7189 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (5677 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (1415 / 16) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (5659 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (5643 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (4609 / 64) (by decide +kernel)),
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem p118 : ∀ s ∈ FPK.X.R501832.L_k118, Closed s ∨ s ∈ rest := by
  unfold FPK.X.R501832.L_k118
  exact List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (277 / 256) (14487 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (277 / 256) (14427 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (139 / 128) (14305 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (139 / 128) (14251 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (11917 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (10187 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (8831 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (6865 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (6853 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (3421 / 32) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (3415 / 32) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (6823 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (1703 / 16) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (6801 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (6789 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (3391 / 32) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (6771 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (845 / 8) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (6749 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (6741 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (3365 / 32) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (6719 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (1677 / 16) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (2697 / 32) (by decide +kernel)),
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem p119 : ∀ s ∈ FPK.X.R501832.L_k119, Closed s ∨ s ∈ rest := by
  unfold FPK.X.R501832.L_k119
  exact List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (277 / 256) (14487 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (277 / 256) (14427 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (139 / 128) (14305 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (203 / 256) (139 / 128) (14251 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (11917 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (10187 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (8831 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (6865 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (6853 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (3421 / 32) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (3415 / 32) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (51 / 64) (279 / 256) (6823 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (1703 / 16) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (6801 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (6789 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (3391 / 32) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (6771 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (845 / 8) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (279 / 256) (6749 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (6741 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (3365 / 32) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (6719 / 64) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (1677 / 16) (by decide +kernel)),
    List.forall_mem_cons.2 ⟨Or.inl (tml_closed (205 / 256) (35 / 32) (2697 / 32) (by decide +kernel)),
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **the four lifts together** -/
theorem p4 (i : Fin 120) (hi : 116 ≤ i.val) : ∀ s ∈ FPK.X.R501832.L i, Closed s ∨ s ∈ rest := by
  obtain ⟨v, hv⟩ := i
  have h : v = 116 ∨ v = 117 ∨ v = 118 ∨ v = 119 := by
    have : 116 ≤ v := hi
    omega
  rcases h with rfl | rfl | rfl | rfl
  · exact p116
  · exact p117
  · exact p118
  · exact p119

end FPK.F6R.R501832

#print axioms FPK.F6R.R501832.p4

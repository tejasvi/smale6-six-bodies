import ExampleBase
/-- uses a theorem of the other file: in the slice of this module it stands only by its statement -/
theorem both : sq 3 < 10 ∧ sq 3 < 10 := ⟨three, three⟩
theorem five : sq 5 < 26 := by decide

import PTMSemMul_v1
noncomputable section

set_option autoImplicit false

/-!
# Enclosure of a monomial with an integer coefficient (`PTMSemMono_v2.lean`)

* `monoCM ly i c`: the exact model of `c b_i / 2 ^ SC`, with coefficient `c` at the slot of `b_i`.
* `holds_monoCM`: `monoCM ly i c` encloses `fun b => c / 2 ^ SC * b i`.
* `holds_congr`: an enclosure of `f` encloses every `g` equal to `f` on `P`.

The pin literal `PM1` decomposes as `add (cst a 0) (monoCM LAY 0 c)` by `decide +kernel`, so `holds_add`
applied to `holds_cst` and `holds_monoCM` encloses the exact mass function of the pin.
-/

namespace PTM

/-- the exact model of the monomial `c b_i / 2 ^ SC` -/
def monoCM (ly : Lay) (i : Nat) (c : Int) : CM :=
  ⟨c * Int.ofNat (Nat.shiftLeft 1 (ly.VSH.getD i 0)), 0, natAbsI c, 0⟩

theorem holds_monoCM {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    (P : Set (ℕ → ℂ)) (i : Fin n) (c : ℤ) :
    Holds L P (monoCM ly i c) (fun b => (c : ℂ) / 2 ^ L.SC * b i) := by
  obtain ⟨k1, k2, k3, k4⟩ := single_ghost (L := L) (D.hE i) c 0
  refine ⟨fun g => if g = Pi.single i 1 then c else 0, fun g => if g = Pi.single i 1 then 0 else 0,
    ?_, ?_, ?_, ?_⟩
  · show c * Int.ofNat (Nat.shiftLeft 1 (ly.VSH.getD i 0)) = _
    have e : Nat.shiftLeft 1 (L.s * idx L.Dv (Pi.single i 1)) =
        1 * 2 ^ (L.s * idx L.Dv (Pi.single i 1)) := Nat.shiftLeft_eq _ _
    rw [k1, D.hVSH i, e, one_mul, Int.ofNat_eq_natCast]
    norm_cast
  · show (0 : ℤ) = _
    rw [k2, zero_mul]
  · show _ ≤ natAbsI c
    rw [k3, natAbsI_eq, Int.natAbs_zero, add_zero]
  · intro b _
    rw [k4, monoV_single]
    have e : cz c 0 * b i / 2 ^ L.SC = (c : ℂ) / 2 ^ L.SC * b i := by
      unfold cz
      push_cast
      ring
    rw [e, sub_self, norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem holds_congr {n : ℕ} {L : SL n} {P : Set (ℕ → ℂ)} {M : CM} {f g : (ℕ → ℂ) → ℂ}
    (hM : Holds L P M f) (hfg : ∀ b ∈ P, f b = g b) : Holds L P M g := by
  obtain ⟨cr, ci, hre, him, hl1, hb⟩ := hM
  exact ⟨cr, ci, hre, him, hl1, fun b hbP => by rw [← hfg b hbP]; exact hb b hbP⟩

end PTM

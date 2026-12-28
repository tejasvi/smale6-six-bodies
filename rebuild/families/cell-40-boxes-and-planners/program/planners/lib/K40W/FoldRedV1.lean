import K40F.LinV1
import K40W.RelV1

set_option autoImplicit false

/-!
# `K40W.FoldRedV1` (k40Leaf1, 2026-12-23): the first order of a datum as a solution over the dual numbers

First piece of the fold test T3 of a leaf (cell 40). `K40F.EdgeDat.fold` gives logarithmic derivatives `t` with the linear relations `Lin r t`; here they become a solution of the reduced system
over the dual numbers, with constant masses and constant `f = m5`. Then every identity that is proved over all commutative rings (`rel_of_red`, `Cub`, ..) holds to first order without new work.
* `cube_dual`: `A ^ 2 P ^ 3 = 1` over the dual numbers from its two parts;
* **`red_dual`**: `Red r` and `Lin r t` give `Red` for `r + ε r t`; the row of body 3 follows from the others because `phi` is a unit.
-/

namespace K40W

open K40F RGC.K40B.Chart TrivSqZeroExt

section Ring

variable {R : Type} [CommRing R]

local macro "ds" : tactic => `(tactic| simp only [fst_sub, fst_add, fst_mul, fst_one, fst_zero, fst_mkD])
local macro "dt" : tactic => `(tactic| simp only [fst_sub, fst_add, fst_mul, snd_sub, snd_add, DualNumber.snd_mul, fst_one, snd_one, fst_zero, snd_zero, fst_mkD, snd_mkD])

/-- `A ^ 2 P ^ 3 = 1` over the dual numbers from the base part and the first order -/
theorem cube_dual {A P : DualNumber R} (h0 : A.fst ^ 2 * P.fst ^ 3 = 1) (h1 : 2 * A.snd * P.fst + 3 * A.fst * P.snd = 0) : A ^ 2 * P ^ 3 = 1 := by
  have e : A ^ 2 * P ^ 3 = A * A * (P * P * P) := by ring
  rw [e]
  refine TrivSqZeroExt.ext ?_ ?_
  · ds; linear_combination h0
  · dt; linear_combination (A.fst * P.fst ^ 2) * h1

/-- **the first order of the reduced system** as a solution over the dual numbers, constant masses and constant `f` -/
theorem red_dual {r : RedN R} {t : LogN R} (h : r.Ok) (L : Lin r t) {i : R} (hi : r.phi * i = 1) :
    ∃ l' : R, Red (mkD r.nu 0) (mkD r.phi 0) (mkD r.f 0) (mkD r.l l') (mkD r.N (r.N * t.N)) (mkD r.F (r.F * t.F)) (mkD r.x (r.x * t.x)) (mkD r.y (r.y * t.y)) (mkD r.a (r.a * t.a))
      (mkD r.b (r.b * t.b)) (mkD r.g (r.g * t.g)) (mkD r.h (r.h * t.h)) (mkD r.k (r.k * t.k)) := by
  obtain ⟨hF, ha, hb, hg, hh, hk, z1, z2, z3, C, T⟩ := h
  obtain ⟨lF, la, lb, lg, lh, lk, lC, lT, lN1, -⟩ := L
  refine ⟨r.nu * (r.a * t.a * (1 - r.N) - r.a * (r.N * t.N)) + r.phi * (r.g * t.g * (1 - r.F) - r.g * (r.F * t.F)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine TrivSqZeroExt.ext ?_ ?_
    · ds; linear_combination hF
    · dt; linear_combination lF
  · refine cube_dual ?_ ?_
    · ds; linear_combination ha
    · dt; linear_combination r.a * la
  · refine cube_dual ?_ ?_
    · ds; linear_combination hb
    · dt; linear_combination r.b * lb
  · refine cube_dual ?_ ?_
    · ds; linear_combination hg
    · dt; linear_combination r.g * lg
  · refine cube_dual ?_ ?_
    · ds; linear_combination hh
    · dt; linear_combination (r.h * (r.N * r.x)) * lh
  · refine cube_dual ?_ ?_
    · ds; linear_combination hk
    · dt; linear_combination (r.k * (r.F * r.y)) * lk
  · refine TrivSqZeroExt.ext ?_ ?_
    · ds; linear_combination z1
    · dt; ring
  · refine TrivSqZeroExt.ext ?_ ?_
    · ds; linear_combination z2
    · dt
      linear_combination lN1 + r.N * t.N * z1 + (-(r.b * t.b) + r.N * t.N * r.g + r.N * (r.g * t.g)) * hF + (-r.b + r.N * r.g) * lF
  · refine TrivSqZeroExt.ext ?_ ?_
    · ds; linear_combination z3
    · dt
      have e2 : r.a * (r.N * t.N) + r.a * t.a * (r.N - 1) + (r.phi * r.b * (r.N * t.N - r.F * t.F) + r.phi * (r.b * t.b) * (r.N - r.F)) + (r.f * r.h * (r.N * t.N) + r.f * (r.h * t.h) * r.N) -
          (r.l * (r.N * t.N) + (r.nu * (r.a * t.a * (1 - r.N) - r.a * (r.N * t.N)) + r.phi * (r.g * t.g * (1 - r.F) - r.g * (r.F * t.F))) * r.N) = 0 := by
        linear_combination lN1 + r.N * t.N * z1 + (-(r.b * t.b) + r.N * t.N * r.g + r.N * (r.g * t.g)) * hF + (-r.b + r.N * r.g) * lF
      linear_combination (i * r.f) * lC - (i * r.nu) * e2 - (i * r.l) * lF -
        i * (r.nu * (r.a * t.a * (1 - r.N) - r.a * (r.N * t.N)) + r.phi * (r.g * t.g * (1 - r.F) - r.g * (r.F * t.F))) * hF +
        (-(r.g * (r.F * t.F)) - r.g * t.g * (r.F - 1) - r.nu * r.b * (r.F * t.F - r.N * t.N) - r.nu * (r.b * t.b) * (r.F - r.N) - r.f * r.k * (r.F * t.F) - r.f * (r.k * t.k) * r.F +
          r.l * (r.F * t.F) + (r.nu * (r.a * t.a * (1 - r.N) - r.a * (r.N * t.N)) + r.phi * (r.g * t.g * (1 - r.F) - r.g * (r.F * t.F))) * r.F) * hi
  · refine TrivSqZeroExt.ext ?_ ?_
    · ds; linear_combination C
    · dt; linear_combination lC
  · refine TrivSqZeroExt.ext ?_ ?_
    · ds; linear_combination T
    · dt; linear_combination lT

end Ring

end K40W

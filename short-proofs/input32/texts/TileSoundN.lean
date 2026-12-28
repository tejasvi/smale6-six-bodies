import TileSound
import TileDefsN
noncomputable section

set_option autoImplicit false

/-! # TileSoundN: soundness of the window test `winOk` -/

namespace P32T
open GK F7W PTM PT PTM.Kill Complex WT

section sound

variable {ly : Lay} {R : Finset (Fin 2 → ℕ)}
variable {m : ℕ} {pins : Lay → List ℤ → List ℤ → List CM × Bool} {pv : (Fin 2 → ℝ) → List ℂ}

theorem winOk_sound (D : DigitFacts ly (layLn ly 2) R) (hpv : Pins 2 pins pv) {T : GT} (hbox : boxOk 2 T = true)
    (hg : (pins ly T.xc T.hw).2 = true) (hcen : (mkAll ly T.g.cen).2 = true) (hlen : T.g.cen.length = m)
    (hrad : T.g.rad.length = m) {K : List Node} (hK : ProgWF 2 K) {KO : List ℕ} {lo : Bool} {na nb ne : ℕ}
    (h : winOk ly K KO T.g (pins ly T.xc T.hw).1 lo na nb ne = true) {x : Fin 2 → ℝ} (hx : x ∈ (tG ly 2 m T).box) {z : Fin m → ℂ}
    (hz : (tG ly 2 m T).InTube x z) {v : ℕ → ℂ}
    (hv : ∀ j, semAt ly.SC (toBn ly T.xc T.hw x) (List.ofFn z) (pv x) K (KO.getD j 0) = v j) :
    v 3 ≠ 0 ∧ (I * ((nb : ℂ) * v 1 + (ne : ℂ) * v 0)).re < 0 ∧ (I * v 1).re < 0 ∧
      (lo = true → (-I * v 0).re < 0 ∧ (-I * ((na : ℂ) * v 1 + (ne : ℂ) * v 0)).re < 0) := by
  simp only [winOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  have hb := toBn_mem hbox hx
  obtain ⟨g, hg1, hgv⟩ := prog_tubeG D PRn_sub hcen hlen hrad (hpv.hold D T.xc T.hw hg) hK h1 hb hz
  have hv' : ∀ j, g (KO.getD j 0) (toBn ly T.xc T.hw x) = v j := by
    intro j
    rw [hgv, parOf_toBn hbox]
    exact hv j
  have cmb := fun n : ℕ => holds_add (holds_smul (Int.ofNat n) (hg1 (KO.getD 1 0))) (holds_smul (Int.ofNat ne) (hg1 (KO.getD 0 0)))
  have nc : ∀ n : ℕ, ((Int.ofNat n : ℤ) : ℂ) = (n : ℂ) := fun n => by rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  have ip : ∀ X : ℂ, (((0 : ℕ) : ℂ) + ((1 : ℤ) : ℂ) * I) * X = I * X := fun X => by push_cast; ring
  have im : ∀ X : ℂ, (((0 : ℕ) : ℂ) + ((Int.negSucc 0 : ℤ) : ℂ) * I) * X = -I * X := fun X => by
    rw [show (Int.negSucc 0 : ℤ) = -1 from rfl]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have l1 := loOk_sound D PRn_sub (hg1 (KO.getD 3 0)) h2 _ hb
    rw [hv'] at l1
    intro h0
    rw [h0, norm_zero] at l1
    have hQ : (0 : ℝ) < ((1 : ℕ) : ℝ) / 2 ^ (layLn ly 2).SC := by positivity
    linarith
  · have k := reNegR_sound D PRn_sub PRn_real (holds_rot 0 1 (cmb nb)) h3 _ hb
    rw [hv', hv', ip, nc, nc] at k
    exact k
  · have k := reNegR_sound D PRn_sub PRn_real (holds_rot 0 1 (hg1 (KO.getD 1 0))) h4 _ hb
    rw [hv', ip] at k
    exact k
  · intro hlo
    rw [hlo] at h5
    simp only [Bool.cond_true, Bool.and_eq_true] at h5
    constructor
    · have k := reNegR_sound D PRn_sub PRn_real (holds_rot 0 (Int.negSucc 0) (hg1 (KO.getD 0 0))) h5.1 _ hb
      rw [hv', im] at k
      exact k
    · have k := reNegR_sound D PRn_sub PRn_real (holds_rot 0 (Int.negSucc 0) (cmb na)) h5.2 _ hb
      rw [hv', hv', im, nc, nc] at k
      exact k

end sound

end P32T

#print axioms P32T.winOk_sound

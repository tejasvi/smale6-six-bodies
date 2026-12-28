import HD
import T4F

set_option autoImplicit false

/-!
# T4K.lean: the kite of relation 7 and the full proof's order four condition

`t4_core`: at a kite with relation 7 and the passed test `four` (`la < 0`) the condition `T4S` fails for the forcing `kap (u0 + i u0', .., u2, u3)`.
-/

namespace KST.Ty

open KSM KS KSB KSL

theorem t4_core {K : KT} {sc : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {m0 cc cc' s κ u0 u0' u2 u3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {b : Fin 4 → ℂ} (hF : Fk 7 K u0 u0' u2 u3)
    (hT : Tyr K.toKD) (hp : 0 < K.pi) (hD : K.toKD.D3 ≠ 0) (hq : IsKit K.toKD q) (hl : IsKitE K.toKD l) (hla : (sE 7 sc q l K.toKD.ta K.toKD.tb).la < 0)
    (H : four numR (f0r 7 (sW 7 q)) (f0i numR 7 (sW 7 q)) (f2 numR 7 (sW 7 q)) (f3 numR 7 (sW 7 q)) q l (sF q) (sJ q) (sA q) (sG q l) (sN q K.toKD.ta K.toKD.tb)
      (sE 7 sc q l K.toKD.ta K.toKD.tb) (sD 7 sc q l K.toKD.ta K.toKD.tb) (sZ 7 sc q l K.toKD.ta K.toKD.tb))
    (h : Frame K.toKD m0 cc cc' s Z W P) (hκ : κ ≠ 0) (hb : SV K.toKD m0 (κ * u0) (κ * u0') (κ * u2) (κ * u3) b) : ¬ T4S ![m0, m0, m0 * K.m, m0 * K.n] Z W P b := by
  obtain ⟨xi, S⟩ := sSt (l := l) hT hp hq hl
  have ew : Epw (sA q) (sR q) (relT numR 7 (sA q) (sR q)) (sW 7 q) := pw_E _ _ _
  obtain ⟨v1, v2, v3, v4⟩ := hF.vals S ew
  have ep : Ephi q (sA q) (f0r 7 (sW 7 q)) (f2 numR 7 (sW 7 q)) (f3 numR 7 (sW 7 q)) (sX 7 q) := by
    unfold sX; rw [forc_eq hF.rel4]; exact phi_E _ _ _ _ _
  obtain ⟨θ, h1, -, hθ⟩ := theta_ex h (pow_pos K.hn 3) hla hκ
  have e : ∀ u t, t = K.n ^ 3 * u → κ * u = cc' * (θ * K.toKD.M * (sE 7 sc q l K.toKD.ta K.toKD.tb).la * t) := fun u t ht => by rw [ht, h1]; ring
  rw [e u0 _ v1, e u0' _ v2, e u2 _ v3, e u3 _ v4] at hb
  obtain ⟨t, b', y, hh, yr, o, er, es, el, eh, er', eo, o1, o2, o3, o4⟩ := four_st H
  exact t4_false S h hD ep (so_E sc q (sF q) (sJ q) (sC q l) (sX 7 q) (sN q K.toKD.ta K.toKD.tb)) (di_E _ _ _ _ _ q l (sF q) (sJ q) (sA q) (sN q K.toKD.ta K.toKD.tb))
    (cu_E _ _ _ _ q l (sF q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) _ _) er es el eh er' eo hb hθ hla o1 o2 o3 o4

end KST.Ty

#print axioms KST.Ty.t4_core

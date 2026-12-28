import K40W.ANodeV1
import K40W.PairV1

set_option autoImplicit false

/-!
# `K40W.AutoCubV1` (k40Leaf1, 2026-12-23): the automatic driver in the cubic chart

* `draK ev cp`: the functions of the automatic driver (`K40W.AutoV1`) with the dyadic nodes of `K40W.ANodeV1`; the evaluator supplies only the evaluation `ev` and the comparison `cp` of approximations;
* `EvOkA`: what the evaluator has to prove for one mass box, one chart `c`, one cube root `L`, at one point of the parameters (as `EvOk`, without cut and move);
* `InL L u`: `u` lies in a node of the list `L`; `rootL`: the list with the square `[-1, 1] ^ 2`;
* `NoUQ`: `NoU` with one more hypothesis `Q u v` on the point (for the join with the shape chart: "the shape lies in one of the discs"); `NoU` is the case `Q = True` (`noU_of_noUQ`);
* **`noU_of_auto`**: a run with the output list `L` excludes all data whose unknown lies in the start nodes outside `L`; **`noU_step`**: so `NoU` on the output list gives `NoU` on the start list
  (the output list may be treated over smaller boxes of the masses, each parameter point for itself); `noU_done`: empty output list; `noU_disc`: the start list `rootL` holds the unit disc.
-/

namespace K40W

open K40F K40COV

/-- the functions of the automatic driver with the dyadic nodes -/
def draK {S : Type} (ev : Nk → Option S → Option (S × ℕ)) (cp : S → S → Bool) : Dra Nk S := ⟨cutK, eqK, ev, cp⟩

/-- `u` lies in a node of the list -/
def InL (L : List Nk) (u : ℂ) : Prop := ∃ n ∈ L, regK n u

/-- the square that holds the unit disc -/
def rootL : List Nk := [⟨0, 0, 0⟩]

/-- **no datum with the unknown in `D` and the property `Q`** of the point `(u, v)` of the chart -/
def NoUQ (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 L : ℂ) (Q : ℂ → ℂ → Prop) (D : Set ℂ) : Prop :=
  ∀ u ∈ D, ∀ κ r : ℂ, Reg c w2 w3 L u κ r → Q u (L * r) → ∀ φ V t : ℝ, RealNum x y s b2 b3 φ V t → CubAt c x y A2 A3 w2 w3 u (L * r) φ V → False

theorem noU_of_noUQ {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L : ℂ} {D : Set ℂ} (h : NoUQ c x y s b2 b3 A2 A3 w2 w3 L (fun _ _ => True) D) : NoU c x y s b2 b3 A2 A3 w2 w3 L D :=
  fun u hu κ r h1 h2 h3 h4 h5 h6 φ V t hN P => h u hu κ r ⟨h1, h2, h3, h4, h5, h6⟩ trivial φ V t hN P

section Run

variable {S : Type}

/-- **what the evaluator has to prove** for the cubic chart: at every point of the node, for all letters of a datum: the approximations are valid and the pair of the letters is not in the dead set
(so a node that no datum can meet may return any approximations) -/
structure EvOkA (ev : Nk → Option S → Option (S × ℕ)) (cp : S → S → Bool) (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 L α1 α2 α3 : ℂ) (Q : ℂ → ℂ → Prop)
    (lam : S → Lam) : Prop where
  cp1 : ∀ l l', cp l l' = true → 0 < ((lam l').l1 * (starRingEnd ℂ) (lam l).l1).re
  cp2 : ∀ l l', cp l l' = true → 0 < ((lam l').l2 * (starRingEnd ℂ) (lam l).l2).re
  cp3 : ∀ l l', cp l l' = true → 0 < ((lam l').l3 * (starRingEnd ℂ) (lam l).l3).re
  ev : ∀ n o l k, ev n o = some (l, k) → ∀ u κ r : ℂ, regK n u → Reg c w2 w3 L u κ r → Q u (L * r) →
    ∀ σ : Sig, RealNum x y s b2 b3 σ.φ σ.V σ.t → (σ.f = σ.φ ∨ σ.f = -σ.φ) → Good c x y A2 A3 w2 w3 u (L * r) α1 α2 α3 σ.σ1 σ.σ2 σ.σ3 σ.f σ.V →
      (near (lam l).l1 (cX3 c u (L * r) ^ 2 - cX2 c u (L * r) ^ 2) ∧ near (lam l).l2 (cX1 c u (L * r) ^ 2 - cX3 c u (L * r) ^ 2) ∧ near (lam l).l3 (cX2 c u (L * r) ^ 2 - cX1 c u (L * r) ^ 2)) ∧
        k.testBit (pairOf (lam l) σ) = false

variable {ev : Nk → Option S → Option (S × ℕ)} {cp : S → S → Bool} {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L α1 α2 α3 : ℂ} {Q : ℂ → ℂ → Prop}
  {lam : S → Lam}

/-- points of a node in the region of the chart with the property `Q` -/
def PtQ (c : Fin 6) (w2 w3 L : ℂ) (Q : ℂ → ℂ → Prop) : Type := {q : Pt c w2 w3 L // Q q.1.1 (L * q.1.2.2)}

/-- **the specification of the evaluator gives the conditions of the automatic driver** -/
theorem EvOkA.dra (H : EvOkA ev cp c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 Q lam) :
    DraOk (draK ev cp) (fun n (q : PtQ c w2 w3 L Q) => regK n q.1.1.1) (fun q => goodAt c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 q.1) (fun l q => valAt c w2 w3 L lam l q.1)
      (fun l _ σ => pairOf (lam l) σ) := by
  refine ⟨fun n q hq => regK_cut n q.1.1.1 hq, eqK_ok, fun n o l k he q hq => ?_, fun l l' q hc hv hv' σ hg => ?_⟩
  · exact fun σ hg => H.ev n o l k he q.1.1.1 q.1.1.2.1 q.1.1.2.2 hq q.1.2 q.2 σ hg.1 hg.2.1 hg.2.2
  · obtain ⟨-, -, g'⟩ := hg
    have e1 := sb_compat g'.d1 hv.1 hv'.1 (H.cp1 l l' hc)
    have e2 := sb_compat g'.d2 hv.2.1 hv'.2.1 (H.cp2 l l' hc)
    have e3 := sb_compat g'.d3 hv.2.2 hv'.2.2 (H.cp3 l l' hc)
    show pairOf (lam l) σ = pairOf (lam l') σ
    unfold pairOf
    rw [e1, e2, e3]

/-- **a run excludes all data in the start nodes outside the output list** -/
theorem noU_of_auto (hx : 0 < x) (hy : 0 < y) (H : EvOkA ev cp c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 Q lam) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1)
    (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1) {m d : ℕ} {S0 S1 R : List Nk} (hr : autL (draK ev cp) m d S0 S1 = some R) :
    NoUQ c x y s b2 b3 A2 A3 w2 w3 L Q {u | InL S0 u ∧ ¬InL S1 u} := by
  intro u hu κ r hR hQ φ V t hN P
  obtain ⟨σ1, σ2, σ3, f, hf, g⟩ := P.good hN.φ_pos hx hy a1 a2 a3
  obtain ⟨⟨n, hn, hun⟩, hno⟩ := hu
  obtain ⟨c', h1, h2⟩ := (autL_sound H.dra S0 S1 R hr).2 n hn ⟨⟨(u, κ, r), hR⟩, hQ⟩ hun ⟨σ1, σ2, σ3, f, φ, V, t⟩ ⟨hN, hf, g⟩
  exact hno ⟨c', h1, h2⟩

/-- **one step**: `NoUQ` on the output list gives `NoUQ` on the start list -/
theorem noU_step (hx : 0 < x) (hy : 0 < y) (H : EvOkA ev cp c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 Q lam) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1)
    (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1) {m d : ℕ} {S0 S1 R : List Nk} (hr : autL (draK ev cp) m d S0 S1 = some R) (h1 : NoUQ c x y s b2 b3 A2 A3 w2 w3 L Q {u | InL S1 u}) :
    NoUQ c x y s b2 b3 A2 A3 w2 w3 L Q {u | InL S0 u} := by
  have h0 := noU_of_auto hx hy H a1 a2 a3 hr
  intro u hu
  by_cases hi : InL S1 u
  · exact h1 u hi
  · exact h0 u ⟨hu, hi⟩

/-- an empty list -/
theorem noU_nil : NoUQ c x y s b2 b3 A2 A3 w2 w3 L Q {u | InL [] u} := fun u hu => by
  obtain ⟨n, hn, -⟩ := hu
  exact absurd hn (by simp)

/-- **the start list `rootL` holds the unit disc** -/
theorem noU_disc (h : NoUQ c x y s b2 b3 A2 A3 w2 w3 L Q {u | InL rootL u}) : NoUQ c x y s b2 b3 A2 A3 w2 w3 L Q {u | ‖u‖ ≤ 1} :=
  fun u hu => h u ⟨⟨0, 0, 0⟩, by simp [rootL], regK_root hu⟩

end Run

end K40W

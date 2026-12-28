import K40W.GlueV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.ChainV1` (k40Leaf1, 2026-12-23): one mass box, one solution, one case of the cubic chart

* `strp`: a list of nodes with states without the states; `stt`: the start states;
* `runC B b2 b3 c lc1 lc2 ys w dec stp m X`: the constants of the box `B` from the register `w` of `w2`, the record of the chart `c` with the rough value `lc` of the cube root, then the run of the driver on
  the list `X`; result: the output list; `none` if the constants can not be made;
* `HoldsW`: the register `w` holds `w2` at the point `(t1, t2, t3)` for every `ζ`;
* **`runC_ok`**: at every point of the box, for every solution held by `w` and every cube root near `lc`: no datum in the output list gives no datum in the start list (`NoUQ`, the statement of `K40W.AutoCubV1`,
  so the output list may be treated over the halves of the box).
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt RGC.K40B.Curve

/-- the nodes without their states -/
def strp {S : Type} : List (NS Nk S) → List Nk
  | [] => []
  | c :: l => c.1 :: strp l
/-- start states -/
def stt {S : Type} : List Nk → List (NS Nk S)
  | [] => []
  | n :: l => (n, none) :: stt l

theorem mem_strp {S : Type} {c : NS Nk S} : ∀ {X : List (NS Nk S)}, c ∈ X → c.1 ∈ strp X := by
  intro X
  induction X with
  | nil => intro h; exact absurd h (by simp)
  | cons a l ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem mem_stt {S : Type} {n : Nk} : ∀ {X : List Nk}, n ∈ X → (n, none) ∈ stt (S := S) X := by
  intro X
  induction X with
  | nil => intro h; exact absurd h (by simp)
  | cons a l ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

section Cx

variable {S : Type} {ev : Nk → Option S → Option (S × ℕ)} {cp : S → S → Bool} {dec : Nk → S → Bool} {stp : Nk → Bool} {lam : S → Lam}
  {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L α1 α2 α3 : ℂ}

/-- **one run, lists without states** -/
theorem noUQ_run (hx : 0 < x) (hy : 0 < y) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1) (H : EvC ev cp c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 lam) {m : ℕ}
    {X : List Nk} (h : NoUQ c x y s b2 b3 A2 A3 w2 w3 L (fun _ _ => True) {u | InL (strp (rundL (drK ev cp dec stp) m (stt X))) u}) : NoUQ c x y s b2 b3 A2 A3 w2 w3 L (fun _ _ => True) {u | InL X u} := by
  intro u hu κ r hR _ φ V t hN P
  obtain ⟨σ1, σ2, σ3, f, hf, g⟩ := P.good hN.φ_pos hx hy a1 a2 a3
  obtain ⟨n, hn, hun⟩ := hu
  have hσ : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u (L * r) ⟨oI c * oP c σ1 σ2 σ3, oI c * oQ c σ1 σ2 σ3, oI c * oJ c σ1 σ2 σ3, f, φ, V, t⟩ := ⟨g.ord, hN, hf, P.u_ne, σ1, σ2, σ3, rfl, rfl, rfl, g⟩
  obtain ⟨c', h1, h2, -⟩ := rundL_sound (H.dr (dec := dec) (stp := stp)) (m := m) (stt X) ⟨(u, κ, r), hR⟩ _ hσ ⟨(n, none), mem_stt hn, hun, trivial⟩
  exact h u ⟨c'.1, mem_strp h1, h2⟩ κ r hR trivial φ V t hN P

end Cx

/-! ## one mass box -/

/-- constants of the box and the run -/
def runC (B : MBox) (b2 b3 : Bool) (c : Fin 6) (lc1 lc2 ys : ℕ) (w : FR) (dec : T1b.MB1 → Nk → ℕ → Bool) (stp : Nk → Bool) (m : ℕ) (X : List Nk) : Option (List Nk) :=
  massF B b2 b3 w fun R => cubF c lc1 lc2 ys w R fun M => some (strp (rundL (drK (evw M) cpW (dec M) stp) m (stt X)))

/-- the register holds `w2` at `(t1, t2, t3)`, for every `ζ` -/
def HoldsW (w : FR) (t1 t2 t3 : ℝ) (w2 : ℂ) : Prop := ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → Rg L35.y (L35.mu t1 t2 t3 ζ) 1 w.q w.a w.b w.m w2 ∧ Nat.land w.m WM = 0

/-- the rough value of a cube root -/
noncomputable def lcV (lc1 lc2 : ℕ) : ℂ := ((((lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10

/-- **the run over a mass box** -/
theorem runC_ok {B : MBox} {b2 b3 : Bool} {c : Fin 6} {lc1 lc2 ys : ℕ} {w : FR} {dec : T1b.MB1 → Nk → ℕ → Bool} {stp : Nk → Bool} {m : ℕ} {X X' : List Nk} (h : runC B b2 b3 c lc1 lc2 ys w dec stp m X = some X')
    {ξ η s : ℝ} (hB : B.Mem ξ η s) (hξ : 0 < ξ) (hη : 0 < η) {w2 w3 L : ℂ} (hw : ∀ t1 t2 t3 : ℝ, |t1| ≤ 1 → |t2| ≤ 1 → |t3| ≤ 1 → ξ = co B.k1 B.i1 t1 → η = co B.k2 B.i2 t2 → s = co B.k3 B.i3 t3 → HoldsW w t1 t2 t3 w2)
    (hr : RowL (kapP s ^ 2) (Kc b2 s) (Kc b3 s) w2 w3) (hL : L ^ 3 * wJ c w2 w3 = -wP c w2 w3) (hLc : ‖L - lcV lc1 lc2‖ ≤ ‖L‖ / 16)
    (h' : NoUQ c (ξ ^ 2) (η ^ 2) s b2 b3 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2) w2 w3 L (fun _ _ => True) {u | InL X' u}) :
    NoUQ c (ξ ^ 2) (η ^ 2) s b2 b3 (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2) w2 w3 L (fun _ _ => True) {u | InL X u} := by
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  have hw' := hw p0.t1 p0.t2 p0.t3 p0.h1 p0.h2 p0.h3 e1 e2 e3
  unfold runC at h
  obtain ⟨R, γ1, γ2, γ3, h, HR⟩ := massF_ok h
  obtain ⟨M, q, h, l1, l2, hq, HM⟩ := cubF_ok h
  rw [Option.some.injEq] at h
  subst h
  -- the points `(t1, t2, t3, ζ)` with `ζ` free
  obtain ⟨π, hπ⟩ : ∃ π : {z : ℂ // ‖z‖ ≤ 1} → Pnt, π = fun z => ⟨p0.t1, p0.t2, p0.t3, z.1, p0.h1, p0.h2, p0.h3, z.2⟩ := ⟨_, rfl⟩
  have eX (z) : B.X (π z) = ξ := by rw [hπ, e1]; rfl
  have eY (z) : B.Y (π z) = η := by rw [hπ, e2]; rfl
  have eS (z) : B.S (π z) = s := by rw [hπ, e3]; rfl
  have hold : HolF (fun z => (π z).mu) w (fun _ => w2) := fun z => by rw [hπ]; exact hw' z.1 z.2
  have O := HR π (fun _ => w2) (fun _ => w3) hold (fun z => by rw [eS]; exact hr)
  have C := HM π _ _ _ _ _ _ _ hold O
  have z0 : {z : ℂ // ‖z‖ ≤ 1} := ⟨0, by simp⟩
  -- the letters do not depend on `ζ`
  have k1 := O.he1 z0; have k2 := O.he2 z0; have k3 := O.he3 z0
  simp only [eX, eY] at k1 k2 k3
  have cube {r a : ℂ} (h : r ^ 2 * a = 1) : (r ^ 3) ^ 2 * a ^ 3 = 1 := by
    calc (r ^ 3) ^ 2 * a ^ 3 = (r ^ 2 * a) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  refine noUQ_run (by positivity) (by positivity) (cube k1) (cube k2) (cube k3) (evC_ev1 (M := M) hq p0.h1 p0.h2 p0.h3 (fun ζ hζ => ?_) hL (by rw [l1, l2]; exact hLc)) h'
  have C1 := C ⟨ζ, hζ⟩
  simp only [eX, eY] at C1
  rw [hπ] at C1
  exact C1

end K40W

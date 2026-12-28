import K40G.RegTV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40G.MachV1` (hDiagLead1, 2026-12-23): the general machine: a chart is a LIST OF OPERATIONS

* `Op`: one line of a chart: it makes a new number from earlier ones; places are counted backwards from the newest number (0 = the last one made);
* `Op.rel`, `Rel P v v'`: the meaning, over the first-order numbers `K40W.D2` (value and two derivatives): `v'` is `v` with the numbers of all lines in front (roots: any number with the defining equation; `isp`, `cbp`: the
  root with positive real part, in the sector of 60 degrees for the cube root);
* `runM P L K`: the machine on registers (`K40G.TR`), `none` if a number can not be enclosed (then the box is cut);
* **`runM_ok`**: at every point of the box: if the registers at the start hold the numbers `v`, then the registers at the end hold numbers `v'` with `Rel P v v'`;
* `Rel.fst`: the values alone satisfy the same equations over the complex numbers (`RelC`).
-/

namespace K40G

open K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

/-- **one line of a chart** -/
inductive Op where
  /-- the constant `((a1 - a2) + (b1 - b2) i) / 2 ^ q` -/
  | cst (a1 a2 b1 b2 q : ℕ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  /-- divided by `2 ^ e` -/
  | hlf (i e : ℕ)
  /-- `1 / v` -/
  | inv (i : ℕ)
  /-- some `z` with `z ^ 2 v = 1` -/
  | isq (i : ℕ)
  /-- the same with positive real part -/
  | isp (i : ℕ)
  /-- some `z` with `z ^ 3 = v` -/
  | cbr (i : ℕ)
  /-- the same with positive real part, `(Im z)^2 < 3 (Re z)^2` -/
  | cbp (i : ℕ)
deriving DecidableEq, Repr

/-! ## 1. the meaning -/

/-- the meaning of a line over a commutative ring `R` with a map to the complex numbers -/
def Op.rel {R : Type} [CommRing R] (c : ℂ → R) (β : R → ℂ) : Op → List R → R → Prop
  | .cst a1 a2 b1 b2 q, _, z => z = c (cstV a1 a2 b1 b2 q)
  | .add i j, v, z => z = v.getD i 0 + v.getD j 0
  | .sub i j, v, z => z = v.getD i 0 - v.getD j 0
  | .mul i j, v, z => z = v.getD i 0 * v.getD j 0
  | .hlf i e, v, z => z * (2 : R) ^ e = v.getD i 0
  | .inv i, v, z => z * v.getD i 0 = 1
  | .isq i, v, z => z ^ 2 * v.getD i 0 = 1
  | .isp i, v, z => z ^ 2 * v.getD i 0 = 1 ∧ 0 < (β z).re
  | .cbr i, v, z => z ^ 3 = v.getD i 0
  | .cbp i, v, z => z ^ 3 = v.getD i 0 ∧ 0 < (β z).re ∧ (β z).im ^ 2 < 3 * (β z).re ^ 2

/-- the meaning of a list of lines: every line puts its number in front -/
def RelR {R : Type} [CommRing R] (c : ℂ → R) (β : R → ℂ) : List Op → List R → List R → Prop
  | [], v, v' => v' = v
  | o :: P, v, v' => ∃ z, o.rel c β v z ∧ RelR c β P (z :: v) v'

/-- over the first-order numbers -/
abbrev Rel (P : List Op) (v v' : List D2) : Prop := RelR (fun z => mk2 z 0 0) (fun z : D2 => z.fst) P v v'
/-- over the complex numbers -/
abbrev RelC (P : List Op) (v v' : List ℂ) : Prop := RelR (fun z => z) (fun z : ℂ => z) P v v'

theorem getD_map_fst (v : List D2) (i : ℕ) : (v.map fun z : D2 => z.fst).getD i 0 = (v.getD i 0).fst := by
  induction v generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

/-- **the values alone** satisfy the equations -/
theorem Rel.fst {P : List Op} : ∀ {v v' : List D2}, Rel P v v' → RelC P (v.map fun z : D2 => z.fst) (v'.map fun z : D2 => z.fst) := by
  induction P with
  | nil => intro v v' h; exact congrArg _ (h : v' = v)
  | cons o P ih =>
    intro v v' h
    obtain ⟨z, h1, h2⟩ := h
    refine ⟨z.fst, ?_, ih h2⟩
    have g (i : ℕ) := getD_map_fst v i
    have k {a b : D2} (e : a = b) : a.fst = b.fst := congrArg TrivSqZeroExt.fst e
    cases o with
    | cst => exact k h1
    | add i j => show z.fst = _ + _; rw [g, g]; exact k h1
    | sub i j => show z.fst = _ - _; rw [g, g]; exact k h1
    | mul i j => show z.fst = _ * _; rw [g, g, ← fst_mul]; exact k h1
    | hlf i e => show z.fst * (2 : ℂ) ^ e = _; rw [g]; have := k h1; rw [fst_mul, fst_pow] at this; exact this
    | inv i => show z.fst * _ = 1; rw [g, ← fst_mul]; exact k h1
    | isq i => show z.fst ^ 2 * _ = 1; rw [g, ← fst_pow, ← fst_mul]; exact k h1
    | isp i => refine ⟨?_, h1.2⟩; rw [g, ← fst_pow, ← fst_mul]; exact k h1.1
    | cbr i => show z.fst ^ 3 = _; rw [g, ← fst_pow]; exact k h1
    | cbp i => refine ⟨?_, h1.2⟩; rw [g, ← fst_pow]; exact k h1.1

/-! ## 2. the machine -/

section Run

variable {A : Type}

/-- the register at a place -/
def getT : List TR → ℕ → (TR → Option A) → Option A
  | [], _, _ => none
  | t :: _, 0, K => K t
  | _ :: L, n + 1, K => getT L n K

/-- the value lies in the sector of 60 degrees round the positive axis -/
def sec60 (x : FR) : Bool :=
  frc (ot x.m) fun o => frc (cz x.a) fun a => frc (adf (cz x.b) OF) fun b => bsel (Nat.blt (Nat.add OF o) a) (frc (Nat.sub a (Nat.add OF o)) fun X => frc (Nat.add b o) fun Y => Nat.blt (Nat.mul Y Y) (Nat.mul 3 (Nat.mul X X))) false

/-- one line -/
def opT : Op → List TR → (TR → Option A) → Option A
  | .cst a1 a2 b1 b2 q, _, K => cstF a1 a2 b1 b2 q fun v => K ⟨v, none, none⟩
  | .add i j, L, K => getT L i fun x => getT L j fun x' => addT x x' K
  | .sub i j, L, K => getT L i fun x => getT L j fun x' => subT x x' K
  | .mul i j, L, K => getT L i fun x => getT L j fun x' => mulT x x' K
  | .hlf i e, L, K => getT L i fun x => K (shT x e)
  | .inv i, L, K => getT L i fun x => invT x K
  | .isq i, L, K => getT L i fun x => isqT x K
  | .isp i, L, K => getT L i fun x => isqT x fun t => onlyIf (posRe t.v) (K t)
  | .cbr i, L, K => getT L i fun x => cbT x K
  | .cbp i, L, K => getT L i fun x => cbT x fun t => onlyIf (posRe t.v) (onlyIf (sec60 t.v) (K t))

/-- **the machine** -/
def runM : List Op → List TR → (List TR → Option A) → Option A
  | [], L, K => K L
  | o :: P, L, K => opT o L fun t => runM P (t :: L) K

/-- the registers hold the numbers -/
def HoL (μ : ℕ → ℂ) (L : List TR) (v : List D2) : Prop := List.Forall₂ (HoT μ) L v

theorem getT_ok : ∀ {L : List TR} {n : ℕ} {K : TR → Option A} {r : A}, getT L n K = some r → ∃ t, K t = some r ∧ ∀ (μ : ℕ → ℂ) (v : List D2), HoL μ L v → HoT μ t (v.getD n 0) := by
  intro L
  induction L with
  | nil => intro n K r h; exact absurd h (by simp [getT])
  | cons a l ih =>
    intro n K r h
    cases n with
    | zero => exact ⟨a, h, fun μ v hv => by cases hv with | cons h1 _ => exact h1⟩
    | succ n =>
      obtain ⟨t, ht, H⟩ := ih (h : getT l n K = some r)
      exact ⟨t, ht, fun μ v hv => by cases hv with | cons _ h2 => exact H μ _ h2⟩

theorem sec60_ok {μ : ℕ → ℂ} {x : FR} {z : ℂ} (hμ : Mo y μ) (h : Ho μ x z) (ht : sec60 x = true) : z.im ^ 2 < 3 * z.re ^ 2 := by
  obtain ⟨X, Y, h1, h2, h3⟩ := con hμ h
  unfold sec60 at ht
  rw [frc_eq, frc_eq, frc_eq] at ht
  have e2 : adf (cz x.b) OF = Y.natAbs := adf_eq (by rw [h2, OFe])
  rw [e2] at ht
  cases c : Nat.blt (Nat.add OF (ot x.m)) (cz x.a) with
  | false => rw [c, bsel_f] at ht; exact absurd ht Bool.false_ne_true
  | true =>
    rw [c, bsel_t, frc_eq, frc_eq] at ht
    have k : OF + ot x.m < cz x.a := Nat.ble_eq.mp c
    obtain ⟨U, hU⟩ : ∃ U, U = cz x.a - (OF + ot x.m) := ⟨_, rfl⟩
    have ht' : (Y.natAbs + ot x.m) * (Y.natAbs + ot x.m) < 3 * (U * U) := by rw [hU]; exact Nat.ble_eq.mp ht
    have hU' : (U : ℤ) = X - (ot x.m : ℤ) := by
      rw [hU, Nat.cast_sub k.le, h1, Nat.cast_add, OFe]; ring
    have hUr : (U : ℝ) = (X : ℝ) - (ot x.m : ℝ) := by exact_mod_cast hU'
    have r1 := abs_le.mp (re_dist h3)
    have r2 : |z.im * 2 ^ x.q - Y| ≤ (ot x.m : ℝ) := by
      have e : (z * 2 ^ x.q - ((X : ℂ) + (Y : ℂ) * Complex.I)).im = z.im * 2 ^ x.q - Y := by
        have : (2 : ℂ) ^ x.q = ((2 ^ x.q : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.sub_im, Complex.im_mul_ofReal, Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
        ring
      rw [← e]
      exact (Complex.abs_im_le_norm _).trans h3
    have r3 : |z.im * 2 ^ x.q| ≤ (Y.natAbs : ℝ) + ot x.m := by
      have hY : ((Y.natAbs : ℕ) : ℝ) = |(Y : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hY]
      calc |z.im * 2 ^ x.q| = |(z.im * 2 ^ x.q - Y) + Y| := by congr 1; ring
        _ ≤ |z.im * 2 ^ x.q - Y| + |(Y : ℝ)| := abs_add_le _ _
        _ ≤ _ := by linarith
    have ht2 : ((Y.natAbs : ℝ) + ot x.m) ^ 2 < 3 * (U : ℝ) ^ 2 := by
      have : (((Y.natAbs + ot x.m) * (Y.natAbs + ot x.m) : ℕ) : ℝ) < ((3 * (U * U) : ℕ) : ℝ) := by exact_mod_cast ht'
      push_cast at this
      calc _ = ((Y.natAbs : ℝ) + ot x.m) * ((Y.natAbs : ℝ) + ot x.m) := by ring
        _ < _ := this
        _ = _ := by ring
    have p : (0 : ℝ) < 2 ^ x.q := by positivity
    have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
    have a1 : (U : ℝ) ≤ z.re * 2 ^ x.q := by rw [hUr]; linarith [r1.1]
    have a2 : (z.im * 2 ^ x.q) ^ 2 ≤ ((Y.natAbs : ℝ) + ot x.m) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) r3 2
    have a3 : (U : ℝ) ^ 2 ≤ (z.re * 2 ^ x.q) ^ 2 := pow_le_pow_left₀ u0 a1 2
    have q2 : (0 : ℝ) < (2 ^ x.q) ^ 2 := by positivity
    refine lt_of_mul_lt_mul_right ?_ q2.le
    calc z.im ^ 2 * (2 ^ x.q) ^ 2 = (z.im * 2 ^ x.q) ^ 2 := by ring
      _ < 3 * (z.re * 2 ^ x.q) ^ 2 := by linarith
      _ = 3 * z.re ^ 2 * (2 ^ x.q) ^ 2 := by ring

/-- one line is sound -/
theorem opT_ok {o : Op} {L : List TR} {K : TR → Option A} {r : A} (h : opT o L K = some r) : ∃ t, K t = some r ∧
    ∀ μ : ℕ → ℂ, Mo y μ → ∀ v : List D2, HoL μ L v → ∃ z : D2, o.rel (fun z => mk2 z 0 0) (fun z : D2 => z.fst) v z ∧ HoT μ t z := by
  cases o with
  | cst a1 a2 b1 b2 q =>
    obtain ⟨v, h, H⟩ := cstF_ok (show cstF a1 a2 b1 b2 q (fun v => K ⟨v, none, none⟩) = some r from h)
    exact ⟨_, h, fun μ hμ _ _ => ⟨_, rfl, ⟨H (fun _ : Unit => μ) fun _ => hμ, rfl, rfl⟩⟩⟩
  | add i j =>
    obtain ⟨x, h, H1⟩ := getT_ok (show getT L i (fun x => getT L j fun x' => addT x x' K) = some r from h)
    obtain ⟨x', h, H2⟩ := getT_ok h
    obtain ⟨t, h, H⟩ := addT_ok h
    exact ⟨t, h, fun μ hμ v hv => ⟨_, rfl, H μ hμ _ _ (H1 μ v hv) (H2 μ v hv)⟩⟩
  | sub i j =>
    obtain ⟨x, h, H1⟩ := getT_ok (show getT L i (fun x => getT L j fun x' => subT x x' K) = some r from h)
    obtain ⟨x', h, H2⟩ := getT_ok h
    obtain ⟨t, h, H⟩ := subT_ok h
    exact ⟨t, h, fun μ hμ v hv => ⟨_, rfl, H μ hμ _ _ (H1 μ v hv) (H2 μ v hv)⟩⟩
  | mul i j =>
    obtain ⟨x, h, H1⟩ := getT_ok (show getT L i (fun x => getT L j fun x' => mulT x x' K) = some r from h)
    obtain ⟨x', h, H2⟩ := getT_ok h
    obtain ⟨t, h, H⟩ := mulT_ok h
    exact ⟨t, h, fun μ hμ v hv => ⟨_, rfl, H μ hμ _ _ (H1 μ v hv) (H2 μ v hv)⟩⟩
  | hlf i e =>
    obtain ⟨x, h, H1⟩ := getT_ok (show getT L i (fun x => K (shT x e)) = some r from h)
    exact ⟨_, h, fun μ hμ v hv => shT_ok (H1 μ v hv)⟩
  | inv i =>
    obtain ⟨x, h, H1⟩ := getT_ok (show getT L i (fun x => invT x K) = some r from h)
    obtain ⟨t, h, H⟩ := invT_ok h
    exact ⟨t, h, fun μ hμ v hv => H μ hμ _ (H1 μ v hv)⟩
  | isq i =>
    obtain ⟨x, h, H1⟩ := getT_ok (show getT L i (fun x => isqT x K) = some r from h)
    obtain ⟨t, h, H⟩ := isqT_ok h
    exact ⟨t, h, fun μ hμ v hv => H μ hμ _ (H1 μ v hv)⟩
  | isp i =>
    obtain ⟨x, h, H1⟩ := getT_ok (show getT L i (fun x => isqT x fun t => onlyIf (posRe t.v) (K t)) = some r from h)
    obtain ⟨t, h, H⟩ := isqT_ok h
    obtain ⟨c, h⟩ := onlyIf_ok h
    refine ⟨t, h, fun μ hμ v hv => ?_⟩
    obtain ⟨z, e, g⟩ := H μ hμ _ (H1 μ v hv)
    exact ⟨z, ⟨e, posRe_ok hμ g.v c⟩, g⟩
  | cbr i =>
    obtain ⟨x, h, H1⟩ := getT_ok (show getT L i (fun x => cbT x K) = some r from h)
    obtain ⟨t, h, H⟩ := cbT_ok h
    exact ⟨t, h, fun μ hμ v hv => H μ hμ _ (H1 μ v hv)⟩
  | cbp i =>
    obtain ⟨x, h, H1⟩ := getT_ok (show getT L i (fun x => cbT x fun t => onlyIf (posRe t.v) (onlyIf (sec60 t.v) (K t))) = some r from h)
    obtain ⟨t, h, H⟩ := cbT_ok h
    obtain ⟨c, h⟩ := onlyIf_ok h
    obtain ⟨c', h⟩ := onlyIf_ok h
    refine ⟨t, h, fun μ hμ v hv => ?_⟩
    obtain ⟨z, e, g⟩ := H μ hμ _ (H1 μ v hv)
    exact ⟨z, ⟨e, posRe_ok hμ g.v c, sec60_ok hμ g.v c'⟩, g⟩

/-- **THE MACHINE IS SOUND**: the registers at the end enclose the numbers of all lines, at every point of the box -/
theorem runM_ok : ∀ {P : List Op} {L : List TR} {K : List TR → Option A} {r : A}, runM P L K = some r → ∃ L', K L' = some r ∧
    ∀ μ : ℕ → ℂ, Mo y μ → ∀ v : List D2, HoL μ L v → ∃ v' : List D2, Rel P v v' ∧ HoL μ L' v' := by
  intro P
  induction P with
  | nil => intro L K r h; exact ⟨L, h, fun μ _ v hv => ⟨v, rfl, hv⟩⟩
  | cons o P ih =>
    intro L K r h
    obtain ⟨t, h, H⟩ := opT_ok (show opT o L (fun t => runM P (t :: L) K) = some r from h)
    obtain ⟨L', h, H'⟩ := ih h
    refine ⟨L', h, fun μ hμ v hv => ?_⟩
    obtain ⟨z, e, g⟩ := H μ hμ v hv
    obtain ⟨v', e', g'⟩ := H' μ hμ (z :: v) (List.Forall₂.cons g hv)
    exact ⟨v', ⟨z, e, e'⟩, g'⟩

end Run

end K40G

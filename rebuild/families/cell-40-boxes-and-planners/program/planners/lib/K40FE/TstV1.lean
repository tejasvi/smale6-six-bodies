import K40SF.JacV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40FE.TstV1` (stripLow1, 2026-12-23): two numbers are not both 0

* `elF K T`: `K + c T` with a constant `c` read from the digits of the two registers (place 43 = the unknown) so that the unknown drops out to first order; the choice of `c` needs no proof;
* `tkR T K`: `T` is not 0, or `K + c T` is not 0; **`tkR_ok`**.
-/

namespace K40FE

open K40SF K40G K40W K40W.Flt K40J.Sh PT PT.L35

/-- digit of the unknown: positive part, negative part -/
def dgP (a : ℕ) : ℕ := frc (Nat.mod (Nat.shiftRight a (nat_lit 3440)) (nat_lit 1208925819614629174706176)) fun d => bsel (Nat.blt d (nat_lit 604462909807314587353088)) d 0
def dgN (a : ℕ) : ℕ := frc (Nat.mod (Nat.shiftRight a (nat_lit 3440)) (nat_lit 1208925819614629174706176)) fun d => bsel (Nat.blt d (nat_lit 604462909807314587353088)) 0 (Nat.sub (nat_lit 1208925819614629174706176) d)

/-- `K + c T` -/
def elF {A : Type} (K T : FR) (k : FR → Option A) : Option A :=
  frc (dgP K.a) fun kp => frc (dgN K.a) fun kn => frc (dgP K.b) fun lp => frc (dgN K.b) fun ln => frc (dgP T.a) fun tp => frc (dgN T.a) fun tn => frc (dgP T.b) fun up => frc (dgN T.b) fun un =>
    frc (Nat.add (Nat.pow (Nat.add tp tn) 2) (Nat.pow (Nat.add up un) 2)) fun D =>
      frc (Nat.add (Nat.add (Nat.mul kp tp) (Nat.mul kn tn)) (Nat.add (Nat.mul lp up) (Nat.mul ln un))) fun P1 => frc (Nat.add (Nat.add (Nat.mul kp tn) (Nat.mul kn tp)) (Nat.add (Nat.mul lp un) (Nat.mul ln up))) fun N1 =>
        frc (Nat.add (Nat.add (Nat.mul lp tp) (Nat.mul ln tn)) (Nat.add (Nat.mul kp un) (Nat.mul kn up))) fun P2 => frc (Nat.add (Nat.add (Nat.mul lp tn) (Nat.mul ln tp)) (Nat.add (Nat.mul kp up) (Nat.mul kn un))) fun N2 =>
          frc (Nat.add 30 (Nat.sub T.q K.q)) fun s => frc (Nat.sub (Nat.add s K.q) T.q) fun q =>
            cstF (Nat.div (Nat.shiftLeft (Nat.sub N1 P1) s) D) (Nat.div (Nat.shiftLeft (Nat.sub P1 N1) s) D) (Nat.div (Nat.shiftLeft (Nat.sub N2 P2) s) D) (Nat.div (Nat.shiftLeft (Nat.sub P2 N2) s) D) q fun c => mulF c T fun t => addG K t k

/-- a forced number is some number -/
theorem frc_ex {B : Type} {n : ℕ} {F : ℕ → Option B} {r : B} (h : frc n F = some r) : ∃ m, F m = some r := ⟨n, by rwa [frc_eq] at h⟩

theorem elF_ok {A : Type} {K T : FR} {k : FR → Option A} {r : A} (h : elF K T k = some r) : ∃ z : FR, k z = some r ∧ ∃ c : ℂ, ∀ μ : ℕ → ℂ, Mo y μ → ∀ a t : ℂ, Ho μ K a → Ho μ T t → Ho μ z (a + c * t) := by
  unfold elF at h
  obtain ⟨n0, h⟩ := frc_ex h
  obtain ⟨n1, h⟩ := frc_ex h
  obtain ⟨n2, h⟩ := frc_ex h
  obtain ⟨n3, h⟩ := frc_ex h
  obtain ⟨n4, h⟩ := frc_ex h
  obtain ⟨n5, h⟩ := frc_ex h
  obtain ⟨n6, h⟩ := frc_ex h
  obtain ⟨n7, h⟩ := frc_ex h
  obtain ⟨n8, h⟩ := frc_ex h
  obtain ⟨n9, h⟩ := frc_ex h
  obtain ⟨n10, h⟩ := frc_ex h
  obtain ⟨n11, h⟩ := frc_ex h
  obtain ⟨n12, h⟩ := frc_ex h
  obtain ⟨n13, h⟩ := frc_ex h
  obtain ⟨n14, h⟩ := frc_ex h
  obtain ⟨c, h, H1⟩ := cstF_ok h
  obtain ⟨t, h, H2⟩ := mulF_ok h
  obtain ⟨z, h, H3⟩ := addG_ok h
  exact ⟨z, h, _, fun μ hμ a t ha ht => H3 (fun _ : Unit => μ) (fun _ => hμ) _ _ ha (H2 (fun _ : Unit => μ) (fun _ => hμ) _ _ (H1 (fun _ : Unit => μ) fun _ => hμ) ht)⟩

/-- **`T` and `K` are not both 0** -/
def tkR (T K : FR) : Option Bool := bsel (nz T) (some true) (elF K T fun x => onlyIf (nz x) (some true))

theorem tkR_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {T K : FR} {t k : ℂ} (h : tkR T K = some true) (hT : Ho μ T t) (hK : Ho μ K k) : ¬ (t = 0 ∧ k = 0) := by
  rintro ⟨t0, k0⟩
  unfold tkR at h
  cases e : nz T with
  | true => exact nz_ok hμ hT e t0
  | false =>
    rw [e, bsel_f] at h
    obtain ⟨z, h, c, H⟩ := elF_ok h
    obtain ⟨c1, -⟩ := onlyIf_ok h
    exact nz_ok hμ (H μ hμ _ _ hK hT) c1 (by rw [t0, k0, mul_zero, add_zero])

end K40FE

import PT.T2c

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-! # PT.T2e (k40Tm4, 2026-12-23): the evaluation of a node with the tests T1 and T2 (cubic chart)

`ev2 x = some (l, k)`: state word `l` (constants of the letters), dead pairs `k` (bits 0 .. 3: signs of the `q` and `j` letters `+ +`, `- +`, `+ -`, `- -`); `none`: not evaluable.
Region test; T1 for the living pairs; T2 without the letter of `p`, `q`, `j`, the worst letter first; a node in which one letter can not be made is dead if both classes of the other two letters are excluded. -/

namespace PT.T2c

open PT.L35

/-- the variants with their checks -/
def vkp (x : T2I) : Bool := an (cvp x) (T2v.ckD (inpp x))
def vkq (x : T2I) : Bool := an (cvq x) (T2v.ckD (inpq x))
def vkj (x : T2I) : Bool := an (cvj x) (T2v.ckD (inpj x))
/-- the class with the bits `m`: nothing to do if it is dead already -/
def dc (b m : ℕ) (v k : Bool) : ℕ := iteN (Nat.beq (Nat.land b m) m) (nat_lit 0) (iteN (an v k) m (nat_lit 0))
def sp (x : T2I) (b : ℕ) : ℕ := Nat.lor b (Nat.lor (dc b (nat_lit 9) (vkp x) (T2v.kP (inpp x))) (dc b (nat_lit 6) (vkp x) (T2v.kM (inpp x))))
def sq (x : T2I) (b : ℕ) : ℕ := Nat.lor b (Nat.lor (dc b (nat_lit 3) (vkq x) (T2v.kP (inpq x))) (dc b (nat_lit 12) (vkq x) (T2v.kM (inpq x))))
def sj (x : T2I) (b : ℕ) : ℕ := Nat.lor b (Nat.lor (dc b (nat_lit 5) (vkj x) (T2v.kP (inpj x))) (dc b (nat_lit 10) (vkj x) (T2v.kM (inpj x))))
/-- three steps one after the other -/
def s3 {A : Type} (a b c : ℕ → ℕ) (d : ℕ) (k : ℕ → A) : A := fr d fun d0 => fr (a d0) fun d1 => fr (b d1) fun d2 => fr (c d2) k
/-- the three variants, the worst letter first -/
def d2 {A : Type} (x : T2I) (d : ℕ) (k : ℕ → A) : A :=
  iteO (an (Nat.ble (T1b.Eq (T2I.t x)) (T1b.Ep (T2I.t x))) (Nat.ble (T1b.Ej (T2I.t x)) (T1b.Ep (T2I.t x)))) (s3 (sp x) (sq x) (sj x) d k)
    (iteO (Nat.ble (T1b.Ej (T2I.t x)) (T1b.Eq (T2I.t x))) (s3 (sq x) (sp x) (sj x) d k) (s3 (sj x) (sp x) (sq x) d k))
/-- all three letters -/
def full (x : T2I) : Option (ℕ × ℕ) := fr (T1b.st (T2I.t x)) fun s => d2 x (iteN (T1b.ck (T2I.t x)) (T1b.dd (T2I.t x)) (nat_lit 0)) fun d => some (s, d)
/-- one letter missing -/
def miss (x : T2I) (v kP kM : Bool) : Option (ℕ × ℕ) := iteO (an v (an kP kM)) (some (T1b.T1I.old (T2I.t x), (nat_lit 15))) none
/-- **the evaluation** -/
def ev2 (x : T2I) : Option (ℕ × ℕ) :=
  iteO (T1b.rg (T2I.t x)) (some (T1b.T1I.old (T2I.t x), (nat_lit 15)))
    (iteO (T1b.ck0 (T2I.t x))
      (iteO (T1b.ckp (T2I.t x))
        (iteO (T1b.ckq (T2I.t x)) (iteO (T1b.ckj (T2I.t x)) (full x) (miss x (vkj x) (T2v.kP (inpj x)) (T2v.kM (inpj x))))
          (iteO (T1b.ckj (T2I.t x)) (miss x (vkq x) (T2v.kP (inpq x)) (T2v.kM (inpq x))) none))
        (iteO (an (T1b.ckq (T2I.t x)) (T1b.ckj (T2I.t x))) (miss x (vkp x) (T2v.kP (inpp x)) (T2v.kM (inpp x))) none))
      none)

end PT.T2c

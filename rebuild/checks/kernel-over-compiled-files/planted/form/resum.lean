import Lean
open Lean
/- resum.lean FILE.olean ..: the sum over the equations of a list written with CUTS, made again by a program of its own: the 64 bit number of every statement, sorted, one a line, on standard output. The first 16 digits of the sha256 of this text (without a line end behind the last number) are the sum in the line of the module. KEY = 0 -/
@[inline] def mx (a b : UInt64) : UInt64 :=
  let x : UInt64 := (a ^^^ (b + 0x9E3779B97F4A7C15 + a.shiftLeft 6 + a.shiftRight 2)) * 0xBF58476D1CE4E5B9
  let y : UInt64 := (x ^^^ x.shiftRight 32) * 0x94D049BB133111EB
  y ^^^ y.shiftRight 29
partial def words (n : Nat) (h : UInt64) : UInt64 := let h := mx h (n % 18446744073709551616).toUInt64; if n / 18446744073709551616 == 0 then h else words (n / 18446744073709551616) h
def num (n : Nat) : UInt64 := words n 7
def nm : Name → UInt64 | .anonymous => 3 | .str p s => mx (mx 4 (nm p)) (hash s) | .num p i => mx (mx 5 (nm p)) (num i)
def lv : Level → UInt64 | .zero => 11 | .succ u => mx 12 (lv u) | .max a b => mx (mx 13 (lv a)) (lv b) | .imax a b => mx (mx 14 (lv a)) (lv b) | .param n => mx 15 (nm n) | .mvar n => mx 16 (nm n.name)
partial def ex : Expr → UInt64
  | .bvar i => mx 21 (num i) | .fvar i => mx 22 (nm i.name) | .mvar i => mx 23 (nm i.name) | .sort u => mx 24 (lv u)
  | .const n us => us.foldl (fun h u => mx h (lv u)) (mx 25 (nm n))
  | .lit (.natVal n) => mx 26 (num n) | .lit (.strVal s) => mx (mx 27 (hash s)) (num s.utf8ByteSize) | .mdata _ e => ex e
  | .app f a => mx (mx 31 (ex f)) (ex a) | .lam _ t b _ => mx (mx 32 (ex t)) (ex b) | .forallE _ t b _ => mx (mx 33 (ex t)) (ex b)
  | .letE _ t v b _ => mx (mx (mx 34 (ex t)) (ex v)) (ex b) | .proj s i e => mx (mx (mx 35 (nm s)) (num i)) (ex e)
unsafe def main (a : List String) : IO Unit := do
  let mut r : Array UInt64 := #[]
  for f in a do let (d, _) ← readModuleData f; for c in d.constants do r := r.push (ex c.type)
  IO.print ("\n".intercalate ((r.qsort (· < ·)).toList.map toString))

import NatLit
noncomputable section

/-!
# Packed Taylor models: Int operations (`PTCore_v1.lean`)

Recursor bodies for the kernel (no compiled twins in this copy), as in `D3Core_v1.lean`, plus the
few extra operations the packed models use (`toN`, `ieqb`, `imodN`, `ishl`). Big-integer work goes through the
kernel's GMP-backed Nat primitives (`Nat.mul`, `Nat.land`, `Nat.xor`, `Nat.shiftRight`, `Nat.mod`, ...).
Core Lean only.
-/

namespace PT

def inegOfNat (k : Nat) : Int := Nat.rec (motive := fun _ => Int) (.ofNat 0) (fun j _ => .negSucc j) k

def iadd (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => .ofNat (Nat.add m n))
      (fun n => Bool.rec (motive := fun _ => Int) (.negSucc (Nat.sub n m)) (.ofNat (Nat.sub m (Nat.succ n)))
        (Nat.ble (Nat.succ n) m)) b)
    (fun m => Int.rec (motive := fun _ => Int)
      (fun n => Bool.rec (motive := fun _ => Int) (.negSucc (Nat.sub m n)) (.ofNat (Nat.sub n (Nat.succ m)))
        (Nat.ble (Nat.succ m) n))
      (fun n => .negSucc (Nat.succ (Nat.add m n))) b) a
def ineg (a : Int) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => inegOfNat m) (fun m => .ofNat (Nat.succ m)) a
def isub (a b : Int) : Int := iadd a (ineg b)
def imul (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => .ofNat (Nat.mul m n)) (fun n => inegOfNat (Nat.mul m (Nat.succ n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => inegOfNat (Nat.mul (Nat.succ m) n))
      (fun n => .ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a
/-- `a >> s` (floor). -/
def ishr (a : Int) (s : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => .ofNat (Nat.shiftRight m s)) (fun m => .negSucc (Nat.shiftRight m s)) a
def iabs (a : Int) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => .ofNat m) (fun m => .ofNat (Nat.succ m)) a
def idiv (a : Int) (b : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => .ofNat (Nat.div m b)) (fun m => .negSucc (Nat.div m b)) a
def ilt (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) (isub a b)
def ile (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) (isub b a)
/-- `max a 0` as a Nat. -/
def toN (a : Int) : Nat :=
  Int.rec (motive := fun _ => Nat) (fun m => m) (fun _ => 0) a
def ieqb (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun n => Nat.beq m n) b) a
/-- `a mod p` in `[0, p)` for `p > 0`. -/
def imodN (a : Int) (p : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => .ofNat (Nat.mod m p)) (fun m => .ofNat (Nat.sub (Nat.sub p 1) (Nat.mod m p))) a
/-- `a * 2^k`. -/
def ishl (a : Int) (k : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => .ofNat (Nat.shiftLeft m k))
    (fun m => .negSucc (Nat.sub (Nat.shiftLeft (Nat.succ m) k) 1)) a

def imax (a b : Int) : Int := cond (ilt a b) b a
def imin (a b : Int) : Int := cond (ilt a b) a b
/-- `z >> k` (floor). -/
def flk (z : Int) (k : Nat) : Int := ishr z k
/-- `-((-z) >> k)` (ceiling). -/
def clk (z : Int) (k : Nat) : Int := ineg (ishr (ineg z) k)

/-- slot-wise absolute values of a biased packed integer: `q = P + bias` with slot digits `c + 2^(s-1)`,
`ones` one bit per slot, `bias = ones * 2^(s-1)`. Returns the packed `|c|` (nonnegative digits). -/
def absDig (q : Nat) (s1 : Nat) (ones bias : Nat) : Nat :=
  let f := Nat.land (Nat.shiftRight q s1) ones
  let n := Nat.sub ones f
  Nat.add (Nat.xor q (Nat.sub bias n)) n

end PT

import GKit
noncomputable section

set_option autoImplicit false

/-!
# DiffMap: the check `Jacobian = diffP of the equations` for one closed program, core Lean

The programs are functions of `one`. With a free `one` the kernel counts positions one by one, which is too slow for 8,810 nodes.
`diffP_map`: `diffP` only copies the constants. So the check for `one = 1` (closed numbers) gives the check for every `one`:
a constant `k` at `one = 1` stands for `k * one` (`cod`).
-/

namespace P32T
open PTM PT GK F7W

/-- the constant that is `c` at `one = 1`, in the words of the programs -/
def cod (one : Int) : Int → Int
  | .ofNat 0 => 0
  | .ofNat 1 => one
  | .ofNat (k + 2) => PT.imul (Int.ofNat (k + 2)) one
  | .negSucc 0 => PT.ineg one
  | .negSucc (k + 1) => PT.imul (Int.negSucc (k + 1)) one

def nmap (one : Int) : Node → Node
  | .bv i => .bv i
  | .fv j => .fv j
  | .pv k => .pv k
  | .cst a b => .cst (cod one a) (cod one b)
  | .add x y => .add x y
  | .sub x y => .sub x y
  | .neg x => .neg x
  | .mul x y => .mul x y
  | .smul k x => .smul k x
  | .rcp x r => .rcp x r
  | .norm x => .norm x

def smap (one : Int) (st : DSt) : DSt := ⟨st.out.map (nmap one), st.len, st.ents⟩

def pmap {α : Type} (one : Int) (r : DSt × α) : DSt × α := (smap one r.1, r.2)

theorem dAdd_map (one : Int) (st : DSt) (a b : Option Nat) : dAdd (smap one st) a b = pmap one (dAdd st a b) := by
  cases a <;> cases b <;> rfl
theorem dSub_map (one : Int) (st : DSt) (a b : Option Nat) : dSub (smap one st) a b = pmap one (dSub st a b) := by
  cases a <;> cases b <;> rfl
theorem dNeg_map (one : Int) (st : DSt) (a : Option Nat) : dNeg (smap one st) a = pmap one (dNeg st a) := by
  cases a <;> rfl
theorem dSmul_map (one : Int) (st : DSt) (k : Int) (a : Option Nat) : dSmul (smap one st) k a = pmap one (dSmul st k a) := by
  cases a <;> rfl
theorem dMul_map (one : Int) (st : DSt) (vx vy : Nat) (a b : Option Nat) : dMul (smap one st) vx vy a b = pmap one (dMul st vx vy a b) := by
  cases a <;> cases b <;> rfl
theorem dRcp_map (one : Int) (st : DSt) (qp : Nat) (a : Option Nat) : dRcp (smap one st) qp a = pmap one (dRcp st qp a) := by
  cases a <;> rfl

theorem dMap_map (one : Int) (f : DSt → Nat → DSt × Option Nat) (hf : ∀ s j, f (smap one s) j = pmap one (f s j)) (k : Nat) :
    ∀ (st : DSt) (j : Nat), dMap (smap one st) f k j = pmap one (dMap st f k j) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro st j
    show ((dMap (f (smap one st) j).1 f k (j + 1)).1, (f (smap one st) j).2 :: (dMap (f (smap one st) j).1 f k (j + 1)).2) = _
    rw [hf st j]
    show ((dMap (smap one (f st j).1) f k (j + 1)).1, (f st j).2 :: (dMap (smap one (f st j).1) f k (j + 1)).2) = _
    rw [ih (f st j).1 (j + 1)]
    rfl

theorem dStep_map (one : Int) (nf : Nat) (st : DSt) (n : Node) : dStep nf (smap one st) (nmap one n) = smap one (dStep nf st n) := by
  cases n with
  | bv i => rfl
  | fv j => rfl
  | pv k => rfl
  | cst a b => rfl
  | add x y =>
    exact congrArg (fun ds : DSt × List (Option Nat) => (⟨ds.1.out, ds.1.len, ⟨st.len, ds.2⟩ :: st.ents⟩ : DSt))
      (dMap_map one (fun s j => dAdd s (dGet (entB st x) j) (dGet (entB st y) j)) (fun s j => dAdd_map one s _ _) nf
        (st.emit (.add (st.br (entB st x).v) (st.br (entB st y).v))) 0)
  | sub x y =>
    exact congrArg (fun ds : DSt × List (Option Nat) => (⟨ds.1.out, ds.1.len, ⟨st.len, ds.2⟩ :: st.ents⟩ : DSt))
      (dMap_map one (fun s j => dSub s (dGet (entB st x) j) (dGet (entB st y) j)) (fun s j => dSub_map one s _ _) nf
        (st.emit (.sub (st.br (entB st x).v) (st.br (entB st y).v))) 0)
  | neg x =>
    exact congrArg (fun ds : DSt × List (Option Nat) => (⟨ds.1.out, ds.1.len, ⟨st.len, ds.2⟩ :: st.ents⟩ : DSt))
      (dMap_map one (fun s j => dNeg s (dGet (entB st x) j)) (fun s j => dNeg_map one s _) nf
        (st.emit (.neg (st.br (entB st x).v))) 0)
  | mul x y =>
    exact congrArg (fun ds : DSt × List (Option Nat) => (⟨ds.1.out, ds.1.len, ⟨st.len, ds.2⟩ :: st.ents⟩ : DSt))
      (dMap_map one (fun s j => dMul s (entB st x).v (entB st y).v (dGet (entB st x) j) (dGet (entB st y) j)) (fun s j => dMul_map one s _ _ _ _) nf
        (st.emit (.mul (st.br (entB st x).v) (st.br (entB st y).v))) 0)
  | smul k x =>
    exact congrArg (fun ds : DSt × List (Option Nat) => (⟨ds.1.out, ds.1.len, ⟨st.len, ds.2⟩ :: st.ents⟩ : DSt))
      (dMap_map one (fun s j => dSmul s k (dGet (entB st x) j)) (fun s j => dSmul_map one s _ _) nf
        (st.emit (.smul k (st.br (entB st x).v))) 0)
  | rcp x r =>
    exact congrArg (fun ds : DSt × List (Option Nat) => (⟨ds.1.out, ds.1.len, ⟨st.len, ds.2⟩ :: st.ents⟩ : DSt))
      (dMap_map one (fun s j => dRcp s (st.len + 1) (dGet (entB st x) j)) (fun s j => dRcp_map one s _ _) nf
        ((st.emit (.rcp (st.br (entB st x).v) r)).emit (.mul 1 1)) 0)
  | norm x => rfl

theorem foldl_map (one : Int) (nf : Nat) (P : List Node) :
    ∀ st : DSt, (P.map (nmap one)).foldl (dStep nf) (smap one st) = smap one (P.foldl (dStep nf) st) := by
  induction P with
  | nil => exact fun _ => rfl
  | cons n L ih =>
    intro st
    show (L.map (nmap one)).foldl (dStep nf) (dStep nf (smap one st) (nmap one n)) = smap one (L.foldl (dStep nf) (dStep nf st n))
    rw [dStep_map]
    exact ih _

/-- `diffP` only copies the constants -/
theorem diffP_map (one : Int) (nf : Nat) (P : List Node) :
    (diffP one nf (P.map (nmap one))).1 = (diffP 1 nf P).1.map (nmap one) ∧ (diffP one nf (P.map (nmap one))).2 = (diffP 1 nf P).2 := by
  have h : (P.map (nmap one)).foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩ = smap one (P.foldl (dStep nf) ⟨[.cst 0 0, .cst 1 0], 2, []⟩) :=
    foldl_map one nf P ⟨[.cst 0 0, .cst 1 0], 2, []⟩
  constructor
  · show ((P.map (nmap one)).foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩).out.reverse =
      ((P.foldl (dStep nf) ⟨[.cst 0 0, .cst 1 0], 2, []⟩).out.reverse).map (nmap one)
    rw [h, List.map_reverse]
    rfl
  · show ((P.map (nmap one)).foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩).ents.reverse = _
    rw [h]
    rfl

/-- the check for every `one` from the check at `one = 1` -/
theorem jp_of_one {nf : Nat} {P JP : Int → List Node} (hP : ∀ one, P one = (P 1).map (nmap one)) (hJ : ∀ one, JP one = (JP 1).map (nmap one))
    (h : (diffP 1 nf (P 1)).1 = JP 1) (one : Int) : (diffP one nf (P one)).1 = JP one := by
  rw [hP one, (diffP_map one nf (P 1)).1, h, ← hJ one]

theorem jo_of_one {nf : Nat} {P : Int → List Node} {O : List Nat} {JO : List (List Nat)} (hP : ∀ one, P one = (P 1).map (nmap one))
    (h : jacOut (diffP 1 nf (P 1)).2 O nf = JO) (one : Int) : jacOut (diffP one nf (P one)).2 O nf = JO := by
  rw [hP one, (diffP_map one nf (P 1)).2, h]

end P32T

#print axioms P32T.jp_of_one
#print axioms P32T.jo_of_one

import GKit
import WTree
noncomputable section

set_option autoImplicit false

/-!
# GTree.lean: tiles and sheets for ANY system and ANY number of parameters, definitions and checks (core Lean)

* `GT`: a tile over the box `xc ± hw` (one centre and one half width for each parameter, units `2^-SC`), the data of the tube
  (`GTile` of `GKit.lean`) and the data of the exclusion (kind, direction `p + i q`).
* `cvalG`: the value of a packed polynomial at a corner of the box, one balanced remainder for each parameter.
* `linkG`: two tiles with a common corner hold the same zero there.
* `GTree`: a tree of tiles, cut along `x_k = a / 2^SC`. `covers`, `links` as in `WTree.lean`.
* `GPart`: a checked part of a sheet, for any test `ok` of one tile. `GPart.leaf`, `GPart.cut` put parts together.
-/

namespace GK

open PTM PT F7W

/-- a tile over any number of parameters -/
structure GT where
  xc : List Int
  hw : List Int
  g : GTile
  kind : Nat
  p : Nat
  q : Int

/-- the box has `n` parameters and an interior -/
def boxOk (n : Nat) (T : GT) : Bool :=
  and (Nat.beq T.xc.length n) (and (Nat.beq T.hw.length n) (T.hw.all (fun h => ile 1 h)))

/-- the parameters as models: `xc_i + hw_i u_i` -/
def parM (ly : Lay) (xc hw : List Int) : List CM :=
  (List.range xc.length).map (fun i => add (cst (xc.getD i 0) 0) (monoL ly i (hw.getD i 0)))

/-- the value, in units `2^-SC`, of a packed polynomial in the first `n` variables at the corner `σ` (`true` is `+1`):
one remainder for each variable, from the last to the first -/
def cvalG (ly : Lay) (σ : Nat → Bool) : Nat → Int → Int
  | 0, x => x
  | i + 1, x => cvalG ly σ i (balr x (cmod (Nat.mul ly.s (Nat.pow (Nat.succ (Nat.mul 2 ly.d)) i)) (σ i)))

/-- the coefficients of all centres are so small that the remainders are exact -/
def smallG (ly : Lay) (T : GT) : Bool := T.g.cen.all (fun p => Nat.blt (mk ly p.1 p.2).1.L ly.HALF)

/-- `|c_S - c_T| + q ≤ r` for the unknown `i` at the common corner, corner `σ` of `S` and `τ` of `T` -/
def nearG (ly : Lay) (S T : GT) (σ τ : Nat → Bool) (q r : List Nat) (i : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add
      (natAbsI (isub (cvalG ly σ ly.n (S.g.cen.getD i (0, 0)).1) (cvalG ly τ ly.n (T.g.cen.getD i (0, 0)).1)))
      (natAbsI (isub (cvalG ly σ ly.n (S.g.cen.getD i (0, 0)).2) (cvalG ly τ ly.n (T.g.cen.getD i (0, 0)).2))))
    (q.getD i 0)) (r.getD i 0)

/-- the corner `σ` of `S` is the corner `τ` of `T`: the zero of one tile lies in the tube of the other -/
def linkAt (ly : Lay) (S T : GT) (σ τ : Nat → Bool) : Bool :=
  and (and (smallG ly S) (smallG ly T))
    (or ((List.range S.g.cen.length).all (nearG ly S T σ τ S.g.inr T.g.rad))
      ((List.range S.g.cen.length).all (nearG ly S T σ τ T.g.inr S.g.rad)))

/-- a cut `x_k = a`: `S` below, `T` above, at the corner with the smallest other coordinates -/
def linkG (ly : Lay) (k : Nat) (S T : GT) : Bool := linkAt ly S T (fun j => Nat.beq j k) (fun _ => false)

/-- a tree of tiles -/
inductive GTree where
  | leaf (T : GT)
  | cut (k : Nat) (a : Int) (A B : GTree)

namespace GTree

def leaves : GTree → List GT
  | leaf T => [T]
  | cut _ _ A B => A.leaves ++ B.leaves

/-- the tile at the lowest corner -/
def low : GTree → GT
  | leaf T => T
  | cut _ _ A _ => A.low

/-- the tile at the corner that is highest in direction `k` and lowest in all others -/
def face (k : Nat) : GTree → GT
  | leaf T => T
  | cut j _ A B => cond (Nat.beq j k) (B.face k) (A.face k)

/-- the box of one tile is `[lo, hi]`, parameter by parameter -/
def boxIs (T : GT) (lo hi : List Int) : Bool :=
  and (and (Nat.beq lo.length T.xc.length) (Nat.beq hi.length T.xc.length))
    ((List.range T.xc.length).all (fun i =>
      and (WTree.eqI (isub (T.xc.getD i 0) (T.hw.getD i 0)) (lo.getD i 0))
        (WTree.eqI (iadd (T.xc.getD i 0) (T.hw.getD i 0)) (hi.getD i 0))))

/-- the tiles fill the box `[lo, hi]` -/
def covers : GTree → List Int → List Int → Bool
  | leaf T, lo, hi => boxIs T lo hi
  | cut k a A B, lo, hi => and (Nat.blt k lo.length) (and (A.covers lo (hi.set k a)) (B.covers (lo.set k a) hi))

/-- one test for every cut -/
def links (ly : Lay) : GTree → Bool
  | leaf _ => true
  | cut k _ A B => and (linkG ly k (A.face k) B.low) (and (A.links ly) (B.links ly))

end GTree

/-- a checked part of a sheet over the box `[lo, hi]` in units `2^-SC`, `ok` is the test of one tile -/
structure GPart (ly : Lay) (ok : GT → Bool) (tr : GTree) (lo hi : List Int) : Prop where
  covers : tr.covers lo hi = true
  links : tr.links ly = true
  tiles : ∀ T ∈ tr.leaves, ok T = true

/-- one tile -/
theorem GPart.leaf {ly : Lay} {ok : GT → Bool} {T : GT} {lo hi : List Int} (h : ok T = true)
    (hb : GTree.boxIs T lo hi = true) : GPart ly ok (.leaf T) lo hi :=
  ⟨hb, rfl, fun S hS => by
    have e : S = T := by simpa [GTree.leaves] using hS
    rw [e]
    exact h⟩

/-- two parts with a common face `x_k = a` -/
theorem GPart.cut {ly : Lay} {ok : GT → Bool} {A B : GTree} {lo hi : List Int} {k : Nat} {a : Int}
    (hA : GPart ly ok A lo (hi.set k a)) (hB : GPart ly ok B (lo.set k a) hi) (hk : Nat.blt k lo.length = true)
    (hl : linkG ly k (A.face k) B.low = true) : GPart ly ok (.cut k a A B) lo hi :=
  ⟨and_intro hk (and_intro hA.covers hB.covers), and_intro hl (and_intro hA.links hB.links),
    fun T hT => (List.mem_append.mp hT).elim (hA.tiles T) (hB.tiles T)⟩

end GK

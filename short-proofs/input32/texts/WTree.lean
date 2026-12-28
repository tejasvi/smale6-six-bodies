import F7Prog
noncomputable section

set_option autoImplicit false

/-!
# WTree.lean: sheets of tiles, definitions and checks (core Lean, no real numbers)

A sheet is a tree of tiles over a box, cut along `x2 = m / 2^SC` (`cutX`) or `x3 = m / 2^SC` (`cutY`).

* `cval`: the value of a packed polynomial at a corner `(±1, ±1)` of its tile, by two balanced remainders. With `X = 2^s`,
  `Y = X^D`, `D = 2 d + 1` the packed number is `∑ c_ab X^a Y^b`, modulo `Y - v` and then modulo `X - u` it is `∑ c_ab u^a v^b`.
* `linkOk`: two tiles with a common corner hold the same zero there: `|c_S - c_T| + q ≤ r` for all seven unknowns, in one of
  the two directions.
* `WTree.covers`: the tiles fill the box without a gap. `WTree.links`: one `linkOk` for every cut, at the corner of the cut
  with the smallest coordinates.
* `WPart`: a checked part of a sheet. `WPart.leaf`, `WPart.cutX`, `WPart.cutY` put parts together, so that the tests of the
  tiles and of the cuts can stand in different files.
-/

namespace F7W

open PTM PT

/-- `x mod m` for `m > 0`, by recursion on the sign of `x` -/
def emodN (x : Int) (m : Nat) : Nat :=
  Int.rec (motive := fun _ => Nat) (fun n => Nat.mod n m) (fun n => Nat.sub (Nat.sub m 1) (Nat.mod n m)) x

/-- the remainder of `x` modulo `m` in `[-h, m - h)` with `h = m / 2` -/
def balr (x : Int) (m : Nat) : Int :=
  isub (Int.ofNat (emodN (iadd x (Int.ofNat (Nat.div m 2))) m)) (Int.ofNat (Nat.div m 2))

/-- `2 ^ k - 1` for the corner `+1`, `2 ^ k + 1` for the corner `-1` -/
def cmod (k : Nat) (plus : Bool) : Nat :=
  cond plus (Nat.sub (Nat.shiftLeft 1 k) 1) (Nat.succ (Nat.shiftLeft 1 k))

/-- the value, in units `2 ^ -SC`, of a packed polynomial at the corner `(±1, ±1)` -/
def cval (ly : Lay) (x : Int) (pu pv : Bool) : Int :=
  balr (balr x (cmod (Nat.mul ly.s (Nat.succ (Nat.mul 2 ly.d))) pv)) (cmod ly.s pu)

/-- the coefficients of all centres are so small that the remainders are exact -/
def smallC (ly : Lay) (T : WTile) : Bool := T.cen.all (fun p => Nat.blt (mk ly p.1 p.2).1.L ly.HALF)

/-- `|c_S - c_T| + q ≤ r` for the unknown `i` at the common corner, `|·|` bounded by the sum of the two parts -/
def nearC (ly : Lay) (S T : WTile) (a b a' b' : Bool) (q r : List Nat) (i : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add
      (natAbsI (isub (cval ly (S.cen.getD i (0, 0)).1 a b) (cval ly (T.cen.getD i (0, 0)).1 a' b')))
      (natAbsI (isub (cval ly (S.cen.getD i (0, 0)).2 a b) (cval ly (T.cen.getD i (0, 0)).2 a' b'))))
    (q.getD i 0)) (r.getD i 0)

/-- the corner `(a, b)` of `S` is the corner `(a', b')` of `T`: the zero of one tile lies in the tube of the other -/
def linkOk (ly : Lay) (S T : WTile) (a b a' b' : Bool) : Bool :=
  and (and (smallC ly S) (smallC ly T))
    (or ((List.range 7).all (nearC ly S T a b a' b' S.inr T.rad)) ((List.range 7).all (nearC ly S T a b a' b' T.inr S.rad)))

/-- the cut `x2 = m`: lower right corner of `S`, lower left corner of `T` -/
def linkX (ly : Lay) (S T : WTile) : Bool := linkOk ly S T true false false false
/-- the cut `x3 = m`: upper left corner of `S`, lower left corner of `T` -/
def linkY (ly : Lay) (S T : WTile) : Bool := linkOk ly S T false true false false

/-- a tree of tiles -/
inductive WTree where
  | leaf (T : WTile)
  | cutX (m : Int) (A B : WTree)
  | cutY (m : Int) (A B : WTree)

namespace WTree

def leaves : WTree → List WTile
  | leaf T => [T]
  | cutX _ A B => A.leaves ++ B.leaves
  | cutY _ A B => A.leaves ++ B.leaves

/-- the tile at the lower left corner -/
def low : WTree → WTile
  | leaf T => T
  | cutX _ A _ => A.low
  | cutY _ A _ => A.low

/-- the tile at the lower right corner -/
def faceX : WTree → WTile
  | leaf T => T
  | cutX _ _ B => B.faceX
  | cutY _ A _ => A.faceX

/-- the tile at the upper left corner -/
def faceY : WTree → WTile
  | leaf T => T
  | cutX _ A _ => A.faceY
  | cutY _ _ B => B.faceY

/-- `a = b` -/
def eqI (a b : Int) : Bool := and (ile a b) (ile b a)

/-- the box of one tile is `[x0, x1] × [y0, y1]` -/
def boxIs (T : WTile) (x0 x1 y0 y1 : Int) : Bool :=
  and (and (eqI (isub T.x2c T.hw2) x0) (eqI (iadd T.x2c T.hw2) x1)) (and (eqI (isub T.x3c T.hw3) y0) (eqI (iadd T.x3c T.hw3) y1))

/-- the tiles fill the box `[x0, x1] × [y0, y1]` -/
def covers : WTree → Int → Int → Int → Int → Bool
  | leaf T, x0, x1, y0, y1 => boxIs T x0 x1 y0 y1
  | cutX m A B, x0, x1, y0, y1 => and (A.covers x0 m y0 y1) (B.covers m x1 y0 y1)
  | cutY m A B, x0, x1, y0, y1 => and (A.covers x0 x1 y0 m) (B.covers x0 x1 m y1)

/-- one test for every cut -/
def links (ly : Lay) : WTree → Bool
  | leaf _ => true
  | cutX _ A B => and (linkX ly A.faceX B.low) (and (A.links ly) (B.links ly))
  | cutY _ A B => and (linkY ly A.faceY B.low) (and (A.links ly) (B.links ly))

end WTree

/-- a checked part of a sheet over the box `[x0, x1] × [y0, y1]` in units `2^-SC`, `ok` is the test of one tile -/
structure WPartG (ly : Lay) (ok : WTile → Bool) (tr : WTree) (x0 x1 y0 y1 : Int) : Prop where
  covers : tr.covers x0 x1 y0 y1 = true
  links : tr.links ly = true
  tiles : ∀ T ∈ tr.leaves, ok T = true

/-- the same with the tile test of `F7Prog.lean` -/
abbrev WPart (ly : Lay) (ns : Bool) (tr : WTree) (x0 x1 y0 y1 : Int) : Prop := WPartG ly (tileOk ly ns) tr x0 x1 y0 y1

theorem and_intro {a b : Bool} (h : a = true) (h' : b = true) : and a b = true := by rw [h, h']; rfl

/-- one tile -/
theorem WPart.leaf {ly : Lay} {ok : WTile → Bool} {T : WTile} {x0 x1 y0 y1 : Int} (h : ok T = true)
    (hb : WTree.boxIs T x0 x1 y0 y1 = true) : WPartG ly ok (.leaf T) x0 x1 y0 y1 :=
  ⟨hb, rfl, fun S hS => by
    have e : S = T := by simpa [WTree.leaves] using hS
    rw [e]
    exact h⟩

/-- two parts side by side -/
theorem WPart.cutX {ly : Lay} {ok : WTile → Bool} {A B : WTree} {x0 x1 y0 y1 m : Int} (hA : WPartG ly ok A x0 m y0 y1)
    (hB : WPartG ly ok B m x1 y0 y1) (hl : linkX ly A.faceX B.low = true) : WPartG ly ok (.cutX m A B) x0 x1 y0 y1 :=
  ⟨and_intro hA.covers hB.covers, and_intro hl (and_intro hA.links hB.links),
    fun T hT => (List.mem_append.mp hT).elim (hA.tiles T) (hB.tiles T)⟩

/-- two parts one above the other -/
theorem WPart.cutY {ly : Lay} {ok : WTile → Bool} {A B : WTree} {x0 x1 y0 y1 m : Int} (hA : WPartG ly ok A x0 x1 y0 m)
    (hB : WPartG ly ok B x0 x1 m y1) (hl : linkY ly A.faceY B.low = true) : WPartG ly ok (.cutY m A B) x0 x1 y0 y1 :=
  ⟨and_intro hA.covers hB.covers, and_intro hl (and_intro hA.links hB.links),
    fun T hT => (List.mem_append.mp hT).elim (hA.tiles T) (hB.tiles T)⟩

end F7W

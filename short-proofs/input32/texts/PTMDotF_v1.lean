import PTMCore_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM fused dot products for the Krawczyk rows (`PTMDotF_v1.lean`)

`rowCheck` rounds every product of a dot product to the kept grid and then recomputes `L` with `norm`. The fused row
`rowCheckF` sums the exact Karatsuba products of a whole dot product at scale `2 ^ (2 SC)` and decodes the digits once
per part.
* `XM`: an exact accumulator.
  * `re` and `im` are packed on the product grid.
  * `L` bounds the l1 norm of each part.
  * `e` bounds the remainder in units `2 ^ (-2 SC)`.
* `xhi`: the bound `sup |f| ≤ hi / 2 ^ SC` from the digit sums of both parts, with the guard `L < 2 ^ (s - 1)`.
* `rowCheckF`: `rho_i` from the dot product of `Y_i` with `Fc`, `B_ij` from the dot product of `Y_i` with column `j`
  of `Jt`, started at `-delta_ij`.
* `tubeCheckF`: `tubeCheck` with `rowCheckF` in place of `rowCheck`.

Core Lean only.
-/

namespace PTM

open PT

/-- exact accumulator on the product grid at scale `2 ^ (2 SC)` -/
structure XM where
  re : Int
  im : Int
  L : Nat
  e : Nat

def xzero : XM := ⟨0, 0, 0, 0⟩

/-- the exact product of two models from three packed products without rounding -/
def xmul (a b : CM) : XM :=
  let k1 := imul b.re (iadd a.re a.im)
  let k2 := imul a.re (isub b.im b.re)
  let k3 := imul a.im (iadd b.re b.im)
  ⟨isub k1 k3, iadd k1 k2, Nat.mul a.L b.L, Nat.add (Nat.mul a.e (Nat.add b.L b.e)) (Nat.mul b.e a.L)⟩

def xadd (x y : XM) : XM := ⟨iadd x.re y.re, iadd x.im y.im, Nat.add x.L y.L, Nat.add x.e y.e⟩

/-- `x0 + ∑_j row_j v_j` without rounding -/
def dotX (x0 : XM) (row v : List CM) : XM := (List.zip row v).foldl (fun acc p => xadd acc (xmul p.1 p.2)) x0

/-- `-delta_ij` at scale `2 ^ (2 SC)` -/
def xdel (ly : Lay) (i j : Nat) : XM :=
  cond (Nat.beq i j) ⟨ineg (Int.ofNat (Nat.mul ly.ONE ly.ONE)), 0, Nat.mul ly.ONE ly.ONE, 0⟩ xzero

/-- `sup |f| ≤ hi / 2 ^ SC` from the digit sums of both parts. The guard `L < 2 ^ (s - 1)` keeps every digit
balanced. -/
def xhi (ly : Lay) (x : XM) : Nat × Bool :=
  let pr := part ly x.re
  let pi := part ly x.im
  (cdivN (Nat.add (Nat.add (Nat.add pr.ks pr.drop) (Nat.add pi.ks pi.drop)) x.e) ly.SC, Nat.blt x.L ly.HALF)

/-- row `i` of the Krawczyk test with fused dot products: `rho_i 2^SC + ∑_j B_ij r_j < r_i 2^SC` with
`rho_i = xhi (Y_i Fc)` and `B_ij = xhi (Y_i Jt_.j - delta_ij)` -/
def rowCheckF (ly : Lay) (Fc : List CM) (Jt : List (List CM)) (rad : List Nat) (Yi : List CM) (i : Nat) : Bool :=
  let rh := xhi ly (dotX xzero Yi Fc)
  let bs := (List.range rad.length).foldl (fun acc j =>
      let bj := xhi ly (dotX (xdel ly i j) Yi (colOf Jt j))
      (Nat.add acc.1 (Nat.mul bj.1 (rad.getD j 0)), and acc.2 bj.2)) (0, true)
  and rh.2 (and bs.2 (Nat.blt (Nat.add (Nat.mul rh.1 ly.ONE) bs.1) (Nat.mul (rad.getD i 0) ly.ONE)))

/-- `tubeCheck` with the fused rows -/
def tubeCheckF (ly : Lay) (Fp : List Node) (Fo : List Nat) (Jp : List Node) (Jo : List (List Nat))
    (cenD : List (Int × Int)) (rad : List Nat) (YD : List (List (Int × Int))) (pins : List CM)
    (seedD : List (Int × Int)) : Bool :=
  let n := cenD.length
  let cen := mkAll ly cenD
  let seeds := mkAll ly seedD
  let Y := YD.map (mkAll ly)
  let rF := evalP ly Fp cen.1 pins seeds.1
  let Fc := Fo.map (nodeAt rF.1)
  let rJ := evalP ly Jp (List.zipWith adde cen.1 rad) pins seeds.1
  let Jt := Jo.map (fun row => row.map (nodeAt rJ.1))
  and (shapeOK n Fo Jo rad YD) (and cen.2 (and seeds.2 (and (Y.all (fun r => r.2)) (and rF.2 (and rJ.2
    ((List.range n).all (fun i => rowCheckF ly Fc Jt rad ((Y.getD i ([], false)).1) i)))))))

end PTM

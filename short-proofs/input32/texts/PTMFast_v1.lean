import PTMCore_v1
noncomputable section

set_option autoImplicit false

/-!
# Fast program evaluation for PTM leaves (`PTMFast_v1.lean`)

`evalPF` and `nodeAtF` read back-references with `getR`, a direct `List.rec` / `Nat.rec` term, in place of
`List.getD`. `PTMFastEq_v1` proves `evalPF = evalP`, `nodeAtF = nodeAt` and `tubeCheckF = tubeCheck` at function
level, so a leaf keeps the statement `PTM.tubeCheck .. = true` and proves it by
`rw [← PTMF.tubeCheckF_eq]; decide +kernel`. Core Lean only.
-/

namespace PTMF

open PTM PT

noncomputable section

/-- `l.getD n zero` on the recursors -/
def getR (l : List CM) (n : Nat) : CM :=
  List.rec (motive := fun _ => Nat → CM) (fun _ => zero)
    (fun h _ ih k => Nat.rec (motive := fun _ => CM) h (fun j _ => ih j) k) l n

/-- `PTM.getB` on `getR` -/
def getBF (l : List CM) (x : Nat) : CM := getR l (Nat.sub x 1)

/-- `PTM.step` on `getBF` -/
def stepF (ly : Lay) (fins pins seeds : List CM) (acc : List CM × Bool) : Node → List CM × Bool
  | .bv i => (bvar ly i :: acc.1, acc.2)
  | .fv j => (fins.getD j zero :: acc.1, acc.2)
  | .pv k => (pins.getD k zero :: acc.1, acc.2)
  | .cst a b => (PTM.cst a b :: acc.1, acc.2)
  | .add x y => (PTM.add (getBF acc.1 x) (getBF acc.1 y) :: acc.1, acc.2)
  | .sub x y => (PTM.sub (getBF acc.1 x) (getBF acc.1 y) :: acc.1, acc.2)
  | .neg x => (PTM.neg (getBF acc.1 x) :: acc.1, acc.2)
  | .mul x y =>
      let r := PTM.mul ly (getBF acc.1 x) (getBF acc.1 y)
      (r.1 :: acc.1, and acc.2 r.2)
  | .smul k x => (PTM.smul k (getBF acc.1 x) :: acc.1, acc.2)
  | .rcp x r =>
      let q := PTM.rcp ly (getBF acc.1 x) (seeds.getD r zero)
      (q.1 :: acc.1, and acc.2 q.2)
  | .norm x =>
      let q := PTM.norm ly (getBF acc.1 x)
      (q.1 :: acc.1, and acc.2 q.2)

/-- `PTM.evalP` on `stepF` -/
def evalPF (ly : Lay) (prog : List Node) (fins pins seeds : List CM) : List CM × Bool :=
  prog.foldl (stepF ly fins pins seeds) ([], true)

/-- `l.length` on the recursor, so the kernel keeps a Nat literal at every step -/
def lenR (l : List CM) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) l

/-- `PTM.nodeAt` on `getR` and `lenR` -/
def nodeAtF (res : List CM) (k : Nat) : CM := getR res (Nat.sub (Nat.sub (lenR res) 1) k)

/-- `PTM.tubeCheck` on `evalPF` and `nodeAtF` -/
def tubeCheckF (ly : Lay) (Fp : List Node) (Fo : List Nat) (Jp : List Node) (Jo : List (List Nat))
    (cenD : List (Int × Int)) (rad : List Nat) (YD : List (List (Int × Int))) (pins : List CM)
    (seedD : List (Int × Int)) : Bool :=
  let n := cenD.length
  let cen := mkAll ly cenD
  let seeds := mkAll ly seedD
  let Y := YD.map (mkAll ly)
  let rF := evalPF ly Fp cen.1 pins seeds.1
  let Fc := Fo.map (nodeAtF rF.1)
  let rJ := evalPF ly Jp (List.zipWith adde cen.1 rad) pins seeds.1
  let Jt := Jo.map (fun row => row.map (nodeAtF rJ.1))
  and (shapeOK n Fo Jo rad YD) (and cen.2 (and seeds.2 (and (Y.all (fun r => r.2)) (and rF.2 (and rJ.2
    ((List.range n).all (fun i => rowCheck ly Fc Jt rad ((Y.getD i ([], false)).1) i)))))))

end

end PTMF

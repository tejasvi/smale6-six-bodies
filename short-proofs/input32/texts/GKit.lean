import F7Fast
noncomputable section

set_option autoImplicit false

/-!
# Tiles of free degree for ANY system (`GKit.lean`)

Definitions only (and one equality, `tubeOkGF_eq`), core Lean, on the engine `PTM`. A system is data: its equations as a term
program over `m` unknowns (`fv`) and some pins (`pv`), any number `n` of parameters (the layout has it).
* `Sys`: programs of the equations and of their Jacobian, `Sys.ok` says that the Jacobian is `diffP` of the equations.
* `GTile`: centre polynomials, outer and inner radii, matrix.
* `tubeOkG`: the Krawczyk test, `tubeOk` of `F7Prog.lean` for any system (`tubeOk ly T pn = tubeOkG F7S ly ⟨T.cen, T.rad, T.inr, T.Y⟩ pn` by `rfl`).
* `dirOk`: a program with outputs `[n, e]` and a direction `(p, q)`: `Re ((p + i q) n conj e) < 0` on the tube at real parameters.
* `nzAll`: a program none of whose outputs has a zero on the tube.
-/

namespace GK

open PTM PT F7W

/-- a system: programs as functions of `one` = 2^SC -/
structure Sys where
  m : Nat
  FP : Int → List Node
  FO : List Nat
  JP : Int → List Node
  JO : List (List Nat)

/-- the Jacobian program is `diffP` of the equations, and the programs are well formed over `n` parameters -/
structure Sys.Ok (S : Sys) (n : Nat) : Prop where
  jp : ∀ one, (diffP one S.m (S.FP one)).1 = S.JP one
  jo : ∀ one, jacOut (diffP one S.m (S.FP one)).2 S.FO S.m = S.JO
  wf : ∀ one, ((S.FP one).all (fun nd => match nd with | .bv i => Nat.blt i n | _ => true)) = true
  out : ∀ one, S.FO.all (fun k => Nat.blt k (S.FP one).length) = true

/-- the data of a tile without its box -/
structure GTile where
  cen : List (Int × Int)
  rad : List Nat
  inr : List Nat
  Y : List (List (Int × Int))

/-- the Krawczyk part -/
def tubeOkG (S : Sys) (ly : Lay) (T : GTile) (pn : List CM) : Bool :=
  let one := Int.ofNat ly.ONE
  let cen := mkAll ly T.cen
  let Y := T.Y.map (mkAll ly)
  let rF := evalP ly (S.FP one) cen.1 pn []
  let Fc := S.FO.map (nodeAt rF.1)
  let rJ := evalP ly (S.JP one) (List.zipWith adde cen.1 T.rad) pn []
  let Jt := S.JO.map (fun row => row.map (nodeAt rJ.1))
  and (shapeOK S.m S.FO S.JO T.rad T.Y) (and (Nat.beq T.cen.length S.m) (and cen.2 (and (Y.all (fun r => r.2)) (and rF.2 (and rJ.2
    ((List.range S.m).all (fun i => rowCheckQ ly Fc Jt T.rad (T.inr.getD i 0) ((Y.getD i ([], false)).1) i)))))))

/-- `Re ((p + i q) n conj e) < 0` on the tube at real parameters, `[n, e]` = outputs `KO` of the program `K` -/
def dirOk (ly : Lay) (K : List Node) (KO : List Nat) (T : GTile) (pn : List CM) (p : Nat) (q : Int) : Bool :=
  let r := evalP ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  let m := mul ly (nodeAt r.1 (KO.getD 0 0)) (conjR (nodeAt r.1 (KO.getD 1 0)))
  and r.2 (and m.2 (reNegR ly (rot p q m.1)))

/-- no output `KO` of the program `K` has a zero on the tube -/
def nzAll (ly : Lay) (K : List Node) (KO : List Nat) (T : GTile) (pn : List CM) : Bool :=
  let r := evalP ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  and r.2 (KO.all (fun k => loOk ly (nodeAt r.1 k) 1))

/-! ## The same with quicker walks -/

noncomputable section

def tubeOkGF (S : Sys) (ly : Lay) (T : GTile) (pn : List CM) : Bool :=
  let one := Int.ofNat ly.ONE
  let cen := mkAll ly T.cen
  let Y := T.Y.map (mkAll ly)
  let rF := PTMF.evalPF ly (S.FP one) cen.1 pn []
  let Fc := S.FO.map (PTMF.nodeAtF rF.1)
  let rJ := PTMF.evalPF ly (S.JP one) (List.zipWith adde cen.1 T.rad) pn []
  let Jt := S.JO.map (fun row => row.map (PTMF.nodeAtF rJ.1))
  and (shapeOK S.m S.FO S.JO T.rad T.Y) (and (Nat.beq T.cen.length S.m) (and cen.2 (and (Y.all (fun r => r.2)) (and rF.2 (and rJ.2
    ((List.range S.m).all (fun i => rowCheckQF ly Fc Jt T.rad (T.inr.getD i 0) ((Y.getD i ([], false)).1) i)))))))

def dirOkF (ly : Lay) (K : List Node) (KO : List Nat) (T : GTile) (pn : List CM) (p : Nat) (q : Int) : Bool :=
  let r := PTMF.evalPF ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  let m := mul ly (PTMF.nodeAtF r.1 (KO.getD 0 0)) (conjR (PTMF.nodeAtF r.1 (KO.getD 1 0)))
  and r.2 (and m.2 (reNegR ly (rot p q m.1)))

def nzAllF (ly : Lay) (K : List Node) (KO : List Nat) (T : GTile) (pn : List CM) : Bool :=
  let r := PTMF.evalPF ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  and r.2 (KO.all (fun k => loOk ly (PTMF.nodeAtF r.1 k) 1))

theorem tubeOkGF_eq : tubeOkGF = tubeOkG := by
  funext S ly T pn
  simp only [tubeOkGF, tubeOkG, rowCheckQF_eq, PTMF.evalPF_eq, PTMF.nodeAtF_eq]

theorem dirOkF_eq : dirOkF = dirOk := by
  funext ly K KO T pn p q
  simp only [dirOkF, dirOk, PTMF.evalPF_eq, PTMF.nodeAtF_eq]

theorem nzAllF_eq : nzAllF = nzAll := by
  funext ly K KO T pn
  simp only [nzAllF, nzAll, PTMF.evalPF_eq, PTMF.nodeAtF_eq]

end

/-- the system of `F7Prog.lean` -/
def F7S : Sys := ⟨7, F7P, F7O, F7JP, F7JO⟩

theorem F7S_ok : F7S.Ok 2 := ⟨F7JP_eq, F7JO_eq, fun _ => rfl, fun _ => rfl⟩

theorem tubeOk_eq (ly : Lay) (T : WTile) (pn : List CM) : tubeOk ly T pn = tubeOkG F7S ly ⟨T.cen, T.rad, T.inr, T.Y⟩ pn := rfl

end GK

#print axioms GK.tubeOkGF_eq
#print axioms GK.F7S_ok

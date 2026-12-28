import Lean
open Lean
/- forge_own_names.lean OUTDIR: module files that NAME the axiom which the program makes for itself with LOGIC=1 (t.cut.0). Written straight with saveModuleData, no kernel has seen them -/
def lit (n : Nat) : Expr := mkRawNatLit n
def B := mkConst ``Bool
def tt := mkConst ``Bool.true
def rflB (b : Expr) := mkApp2 (mkConst ``Eq.refl [1]) B b
def eqB (a b : Expr) := mkApp3 (mkConst ``Eq [1]) B a b
def thm (n : Name) (t v : Expr) : ConstantInfo := .thmInfo { name := n, levelParams := [], type := t, value := v, all := [n] }
def save (dir : String) (m : Name) (cs : Array ConstantInfo) (imps : Array Import) : IO Unit :=
  saveModuleData s!"{dir}/{m}.olean" m { isModule := false, imports := imps, constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := #[] }
def cutN (t : Name) (i : Nat) : Name := .num (.str t "cut") i
def le (a b : Nat) := mkApp2 (mkConst ``Nat.le) (lit a) (lit b)
def dle (a b : Nat) := mkApp2 (mkConst ``Nat.decLe) (lit a) (lit b)
def dec (a b : Nat) := mkApp2 (mkConst ``Decidable.decide) (le a b) (dle a b)
def main (a : List String) : IO Unit := do
  let d := a.head!
  let i := #[{ module := `Init : Import }, { module := `LB : Import }]
  -- K1: t1 leaves the false equation "decide (5 <= 3) = true"; u1 uses the name t1.cut.0 as if it were a theorem
  save d `K1 #[thm `t1 (eqB (dec 5 3) tt) (rflB tt), thm `u1 (le 5 3) (mkApp3 (mkConst ``of_decide_eq_true) (le 5 3) (dle 5 3) (mkConst (cutN `t1 0)))] i
  -- K2: the same with a TRUE equation (3 <= 5): the name is still foreign to the file
  save d `K2 #[thm `t2 (eqB (dec 3 5) tt) (rflB tt), thm `u2 (le 3 5) (mkApp3 (mkConst ``of_decide_eq_true) (le 3 5) (dle 3 5) (mkConst (cutN `t2 0)))] i
  -- K3: a file over K0 names K0's axiom t0.cut.0
  save d `K0 #[thm `t0 (eqB (dec 5 3) tt) (rflB tt)] i
  save d `K3 #[thm `u3 (le 5 3) (mkApp3 (mkConst ``of_decide_eq_true) (le 5 3) (dle 5 3) (mkConst (cutN `t0 0)))] (i.push { module := `K0 })
  -- K4: a file DECLARES a theorem with the name of the axiom that the program will want for t4: a false one, by a calculation
  save d `K4 #[thm (cutN `t4 0) (eqB (dec 5 3) tt) (rflB tt), thm `t4 (le 5 3) (mkApp3 (mkConst ``of_decide_eq_true) (le 5 3) (dle 5 3) (rflB tt))] i
  -- K5: the right one beside them
  save d `K5 #[thm `t5 (le 3 5) (mkApp3 (mkConst ``of_decide_eq_true) (le 3 5) (dle 3 5) (rflB tt))] i
  -- K6: a right statement (3 <= 5), but the term at the place of the calculation is written with a wrong universe level: @Eq.refl.{2} Bool true
  save d `K6 #[thm `t6 (le 3 5) (mkApp3 (mkConst ``of_decide_eq_true) (le 3 5) (dle 3 5) (mkApp2 (mkConst ``Eq.refl [2]) B tt))] i
  -- K7: as K1, but with the name that the second pass of this program gives to the axiom: it works under the name G1Again.t7, so the axiom is G1Again.t7.cut.0
  save d `K7 #[thm `t7 (eqB (dec 5 3) tt) (rflB tt), thm `u7 (le 5 3) (mkApp3 (mkConst ``of_decide_eq_true) (le 5 3) (dle 5 3) (mkConst (cutN (`G1Again ++ `t7) 0)))] i
  IO.println "written"

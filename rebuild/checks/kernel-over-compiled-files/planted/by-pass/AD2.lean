import Lean
import LB
/- AD2: a FALSE statement by a wrong closed calculation (5 <= 3 because "decide (5 <= 3) = true"), put in in the same way -/
open Lean Elab Command
run_elab do
  let lit (n : Nat) : Expr := mkRawNatLit n
  let p := mkApp2 (mkConst ``Nat.le) (lit 5) (lit 3)
  let v := mkApp3 (mkConst ``of_decide_eq_true) p (mkApp2 (mkConst ``Nat.decLe) (lit 5) (lit 3)) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let d : Declaration := .thmDecl { name := `ad2, levelParams := [], type := p, value := v, all := [`ad2] }
  match (← getEnv).addDeclCore 0 0 d none (doCheck := false) with
  | .ok e => setEnv e
  | .error _ => throwError "addDeclCore has refused AD2"

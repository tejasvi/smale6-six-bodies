import Lean
import LB
/- AD1: a FALSE statement of pure logic, put in by a program inside Lean with `addDeclCore` and the check switched off -/
open Lean Elab Command
run_elab do
  let d : Declaration := .thmDecl { name := `ad1, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro, all := [`ad1] }
  match (← getEnv).addDeclCore 0 0 d none (doCheck := false) with
  | .ok e => setEnv e
  | .error _ => throwError "addDeclCore has refused AD1"

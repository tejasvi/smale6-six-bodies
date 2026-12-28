import Lean
import LB
/- AD3: a TRUE statement, put in in the same way: must pass -/
open Lean Elab Command
run_elab do
  let d : Declaration := .thmDecl { name := `ad3, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro, all := [`ad3] }
  match (← getEnv).addDeclCore 0 0 d none (doCheck := false) with
  | .ok e => setEnv e
  | .error _ => throwError "addDeclCore has refused AD3"

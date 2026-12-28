import Lean

/-!
# `K40S.Nat1` (k40Search1, 2026-12-23): from "one definition per register" to one shared chain

The kernel shares the work of definitions `r7 x := f (r5 x) (r6 x)` by its cache; compiled code would compute `r5 x` again at every call. `nativize new := r1, r2, ..` collects all definitions with the
same argument type below the roots, in order of dependence, and defines `new x := let r5 := ..; let r6 := ..; ..; (r1, r2, ..)`: the bodies are taken from the environment, nothing is written by hand. The new
definition is only for the search program; it unfolds to the old ones.
-/

open Lean Meta Elab Command

namespace K40S.Nat1

/-- the registers below `n`, in order of dependence -/
partial def topo (env : Environment) (isReg : Name → Bool) (n : Name) (st : NameSet × Array Name) : NameSet × Array Name :=
  if st.1.contains n || !isReg n then st else
  match (env.find? n).bind (·.value?) with
  | none => st
  | some v =>
    let st := v.getUsedConstants.foldl (fun st m => topo env isReg m st) (st.1.insert n, st.2)
    (st.1, st.2.push n)

syntax (name := nativize) "nativize " ident " := " ident,+ : command

elab_rules : command
  | `(command| nativize $nm:ident := $rs:ident,*) => liftTermElabM do
    let env ← getEnv
    let roots ← rs.getElems.mapM fun r => realizeGlobalConstNoOverload r
    let ns ← getCurrNamespace
    let some c0 := env.find? roots[0]! | throwError "no root"
    let dom := c0.type.bindingDomain!
    let isReg (n : Name) : Bool := match env.find? n with
      | some (.defnInfo d) => d.type.isForall && d.type.bindingDomain! == dom && !d.type.bindingBody!.isForall && !env.isProjectionFn n
      | _ => false
    let order := (roots.foldl (fun st r => topo env isReg r st) (({} : NameSet), (#[] : Array Name))).2
    let val ← withLocalDeclD `x dom fun x => do
      let rec go (i : Nat) (sub : NameMap Expr) (lets : Array Expr) (fuel : Nat) : MetaM Expr := do
        match fuel with
        | 0 => throwError "fuel"
        | fuel + 1 =>
        if h : i < order.size then
          let n := order[i]
          let some d := env.find? n | throwError "missing {n}"
          let body := (d.value!.beta #[x]).replace fun e => match e with
            | .const `PT.an [] => some (.const ``and [])
            | .app (.const m _) a => if a == x then sub.find? m else none
            | _ => none
          withLetDecl (.mkSimple (n.getString!)) (d.type.bindingBody!) body fun v => go (i + 1) (sub.insert n v) (lets.push v) fuel
        else
          let vs := roots.map fun r => (sub.find? r).get!
          let res ← vs.pop.foldrM (fun a b => mkAppM ``Prod.mk #[a, b]) vs.back!
          mkLetFVars lets res
      mkLambdaFVars #[x] (← go 0 {} #[] (order.size + 1))
    let ty ← inferType val
    let new := ns ++ nm.getId
    addAndCompile (.defnDecl { name := new, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe })
    logInfo m!"{new}: {order.size} registers in one chain"

end K40S.Nat1

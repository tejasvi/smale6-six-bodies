import Lean

/-!
# `K40S.Nat2` (c127hU1lo2, 2026-12-23): `nativize` (k40Search1's `K40S.Nat1`) over TWO argument types

`nativize2 new via P := r1, r2, ..`: the roots have the argument type `D2` (that of `r1`) or `D1` = the type of `P x` (`P` a projection `D2 -> D1`); a register of type `D1 -> _` is taken at `P x`.
All registers below the roots (of either kind) are computed ONCE, in order of dependence, in one chain `new x := let ..; (r1, r2, ..)`; the bodies are taken from the environment, nothing is
written by hand. For the search program only; it unfolds to the old definitions.
-/

open Lean Meta Elab Command

namespace K40S.Nat2

partial def topo (env : Environment) (isReg : Name → Bool) (n : Name) (st : NameSet × Array Name) : NameSet × Array Name :=
  if st.1.contains n || !isReg n then st else
  match (env.find? n).bind (·.value?) with
  | none => st
  | some v =>
    let st := v.getUsedConstants.foldl (fun st m => topo env isReg m st) (st.1.insert n, st.2)
    (st.1, st.2.push n)

syntax (name := nativize2) "nativize2 " ident " via " ident " := " ident,+ : command

elab_rules : command
  | `(command| nativize2 $nm:ident via $pj:ident := $rs:ident,*) => liftTermElabM do
    let env ← getEnv
    let roots ← rs.getElems.mapM fun r => realizeGlobalConstNoOverload r
    let pn ← realizeGlobalConstNoOverload pj
    let ns ← getCurrNamespace
    let some c0 := env.find? roots[0]! | throwError "no root"
    let some cp := env.find? pn | throwError "no projection"
    let dom2 := c0.type.bindingDomain!
    let dom1 := cp.type.bindingBody!
    let isD (dom : Expr) (n : Name) : Bool := match env.find? n with
      | some (.defnInfo d) => d.type.isForall && d.type.bindingDomain! == dom && !d.type.bindingBody!.isForall && !env.isProjectionFn n
      | _ => false
    let isReg (n : Name) : Bool := isD dom2 n || isD dom1 n
    let order := (roots.foldl (fun st r => topo env isReg r st) (({} : NameSet), (#[] : Array Name))).2
    let val ← withLocalDeclD `x dom2 fun x => do
      let tx := mkApp (.const pn []) x
      let rec go (i : Nat) (sub : NameMap Expr) (lets : Array Expr) (fuel : Nat) : MetaM Expr := do
        match fuel with
        | 0 => throwError "fuel"
        | fuel + 1 =>
        if h : i < order.size then
          let n := order[i]
          let some d := env.find? n | throwError "missing {n}"
          let arg := if isD dom2 n then x else tx
          let body := (d.value!.beta #[arg]).replace fun e => match e with
            | .const `PT.an [] => some (.const ``and [])
            | .app (.const m _) a => if (a == x && isD dom2 m) || (a == tx && isD dom1 m) then sub.find? m else none
            | _ => none
          withLetDecl (.mkSimple (n.toString.replace "." "_")) (d.type.bindingBody!) body fun v => go (i + 1) (sub.insert n v) (lets.push v) fuel
        else
          let vs := roots.map fun r => (sub.find? r).get!
          let res ← vs.pop.foldrM (fun a b => mkAppM ``Prod.mk #[a, b]) vs.back!
          mkLetFVars lets res
      mkLambdaFVars #[x] (← go 0 {} #[] (order.size + 1))
    let ty ← inferType val
    let new := ns ++ nm.getId
    addAndCompile (.defnDecl { name := new, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe })
    logInfo m!"{new}: {order.size} registers in one chain"

end K40S.Nat2

import Lean
open Lean
/-! planted.lean: writes the planted modules of `slices_through_nanoda.py` and of `test.sh`, straight as compiled files, so that no kernel has seen them. `lean --run planted.lean DIR`

  accepted      PBase PGood AA SHX TW1 TV1 PNoCut   (PGood and TV1 with one computation)
  refused       PFalse  a theorem that says `False`, proved by `True.intro`
                Self, Cir  theorems that prove themselves, alone and in a circle of two
                NPos    a type with a constructor `(Nps → False) → Nps`
                LvB     `@Eq.refl.{5} Bool true` where level 1 belongs: a writer that did not look at the level would put an axiom there
  an axiom      PAx     an axiom of its own; Sry: the library's `sorryAx`
  not written   StrC    a constructor whose type is not declared in its module
                BB, CC  another type of the name of AA's; a theorem with the name of AA's constructor
                SHY     declares again, with another value, a constant of SHX that it imports
                TW2, TV2  a definition with the name of TW1's and another value, and its user
                K1, K2  use the constant `t.cut.0` that nobody declares; a writer that gave this name to its own axiom for a computation would let them pass (K1 over a false equation, K2 over a true one)
  one equation  PCutF   `pck < 3` where PCut0 says `pck := 4`: with the computations taken as stated it is accepted, and the false equation stands in the list; the whole form refuses it
-/
def N : Expr := .const ``Nat []
def B : Expr := .const ``Bool []
def tt : Expr := .const ``Bool.true []
def F : Expr := .const ``False []
def eq (t a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) t a b
def rfl' (t a : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) t a
def ble (a b : Nat) : Expr := mkApp2 (.const ``Nat.ble []) (mkRawNatLit a) (mkRawNatLit b)
def thm (n : Name) (t v : Expr) : ConstantInfo := .thmInfo { name := n, levelParams := [], type := t, value := v }
def dfn (n : Name) (k : Nat) : ConstantInfo := .defnInfo { name := n, levelParams := [], type := N, value := mkRawNatLit k, hints := .abbrev, safety := .safe }
/-- an enumeration type with the given constructors: type, constructors, recursor -/
def enum (T : Name) (cs : List Name) : Array ConstantInfo :=
  let t : Expr := .const T []
  let mo : Expr := .forallE `t t (.sort (.param `u)) .default
  let k := cs.length
  let minors (b : Expr) : Expr := (cs.zipIdx.reverse).foldl (fun b (c, i) => .forallE c (.app (.bvar i) (.const c [])) b .default) b
  let recT : Expr := .forallE `motive mo (minors (.forallE `t t (.app (.bvar (k + 1)) (.bvar 0)) .default)) .implicit
  let rhs (i : Nat) : Expr := .lam `motive mo ((cs.zipIdx.reverse).foldl (fun b (c, j) => .lam c (.app (.bvar j) (.const c [])) b .default) (.bvar (k - 1 - i))) .default
  #[.inductInfo { name := T, levelParams := [], type := .sort 1, numParams := 0, numIndices := 0, all := [T], ctors := cs, numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }]
    ++ (cs.zipIdx.map fun (c, i) => ConstantInfo.ctorInfo { name := c, levelParams := [], type := t, induct := T, cidx := i, numParams := 0, numFields := 0, isUnsafe := false }).toArray
    ++ #[.recInfo { name := T.str "rec", levelParams := [`u], type := recT, all := [T], numParams := 0, numIndices := 0, numMotives := 1, numMinors := k, rules := cs.zipIdx.map fun (c, i) => { ctor := c, nfields := 0, rhs := rhs i }, k := false, isUnsafe := false }]
unsafe def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  let save (m : Name) (im : Array Name) (cs : Array ConstantInfo) : IO Unit :=
    saveModuleData s!"{dir}/{m}.olean" m { isModule := false, imports := im.map fun x => { module := x }, constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := #[] }
  let i := #[`Init]
  save `PBase i #[dfn `base 0]
  save `PGood i #[thm `good (eq B (ble 2 3) tt) (rfl' B tt), thm `goodToo (.const ``True []) (.const ``True.intro [])]
  save `PFalse i #[thm `bad F (.const ``True.intro [])]
  save `PAx i #[.axiomInfo { name := `PAx.extra, levelParams := [], type := F, isUnsafe := false }, thm `PAx.use F (.const `PAx.extra [])]
  save `Sry i #[thm `sry F (mkApp2 (.const ``sorryAx [0]) F (.const ``Bool.false []))]
  save `LvB i #[thm `lvl (eq B (ble 2 3) tt) (mkApp2 (.const ``Eq.refl [5]) B tt)]
  save `StrC i #[.ctorInfo { name := `Nat.third, levelParams := [], type := N, induct := ``Nat, cidx := 2, numParams := 0, numFields := 0, isUnsafe := false }]
  save `AA i (enum `Dup [`Dup.mk])
  save `BB i (enum `Dup [`Dup.one, `Dup.two])
  save `CC i #[thm `Dup.mk (.const ``True []) (.const ``True.intro [])]
  save `Self i #[thm `slf F (.const `slf [])]
  save `Cir i #[thm `cir1 F (.const `cir2 []), thm `cir2 F (.const `cir1 [])]
  save `SHX i #[dfn `shk 1]
  save `SHY #[`Init, `SHX] #[dfn `shk 2, thm `shT (eq N (.const `shk []) (mkRawNatLit 2)) (rfl' N (mkRawNatLit 2))]
  let one (n : Name) := thm n (eq B (mkApp2 (.const ``Nat.beq []) (.const `twm []) (mkRawNatLit 1)) tt) (rfl' B tt)
  save `TW1 i #[dfn `twm 1]
  save `TV1 #[`Init, `TW1] #[one `tvOne]
  save `TW2 i #[dfn `twm 2]
  save `TV2 #[`Init, `TW2] #[one `tvTwo]
  let T : Expr := .const `Nps []
  let arr : Expr := .forallE `x T F .default
  let ih : Expr := .forallE `f arr (.app (.bvar 1) (.app (.const `Nps.mk []) (.bvar 0))) .default
  let mo : Expr := .forallE `t T (.sort (.param `u)) .default
  save `NPos i #[
    .inductInfo { name := `Nps, levelParams := [], type := .sort 1, numParams := 0, numIndices := 0, all := [`Nps], ctors := [`Nps.mk], numNested := 0, isRec := true, isUnsafe := false, isReflexive := true },
    .ctorInfo { name := `Nps.mk, levelParams := [], type := .forallE `f arr T .default, induct := `Nps, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false },
    .recInfo { name := `Nps.rec, levelParams := [`u], type := .forallE `motive mo (.forallE `mk ih (.forallE `t T (.app (.bvar 2) (.bvar 0)) .default) .default) .implicit, all := [`Nps], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1, rules := [{ ctor := `Nps.mk, nfields := 1, rhs := .lam `motive mo (.lam `mk ih (.lam `f arr (.app (.bvar 1) (.bvar 0)) .default) .default) .default }], k := false, isUnsafe := false }]
  save `PCut0 i #[dfn `pck 4]
  let lt := mkApp4 (.const ``LT.lt [0]) N (.const ``instLTNat []) (.const `pck []) (mkRawNatLit 3)
  let dec := mkApp2 (.const ``Nat.decLt []) (.const `pck []) (mkRawNatLit 3)
  save `PCutF #[`Init, `PCut0] #[thm `pcutF lt (mkApp3 (.const ``of_decide_eq_true []) lt dec (rfl' B tt))]
  let bq (a b : Expr) := mkApp2 (.const ``Nat.beq []) a b
  save `PNoCut i #[thm `pnoA (.forallE `n N (eq B (bq (.bvar 0) (.bvar 0)) (bq (.bvar 0) (.bvar 0))) .default) (.lam `n N (rfl' B (bq (.bvar 0) (.bvar 0))) .default),
    thm `pnoB (.forallE `n N (eq B (mkApp2 (.const ``Nat.ble []) (mkRawNatLit 0) (.bvar 0)) tt) .default) (.lam `n N (rfl' B tt) .default)]
  for (m, a, b) in [(`K1, 5, 3), (`K2, 3, 5)] do
    save m i #[thm `t (eq B (ble a b) tt) (rfl' B tt), thm `u (eq B (ble a b) tt) (.const (.num (.str `t "cut") 0) [])]

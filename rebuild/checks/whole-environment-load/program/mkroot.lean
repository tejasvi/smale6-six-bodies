import Lean
open Lean
/-! mkroot.lean SOURCE.lean OUT.olean NAME: a compiled module NAME with exactly the import lines of SOURCE.lean and one small theorem of its own (NAME.one : 1 + 1 = 2 := rfl). For trials of a load: the kernel then has only this theorem to check. Counts for nothing else. -/
unsafe def main (a : List String) : IO UInt32 := do
  let im := (← IO.FS.lines a[0]!).filterMap fun l => if l.startsWith "import " then some ({ module := (((l.drop 7).toString.splitOn " ").head!.trimAscii.toString).toName } : Import) else none
  let n := a[2]!.toName
  let nat := mkConst ``Nat; let one := mkRawNatLit 1; let two := mkRawNatLit 2
  let ty := mkApp3 (mkConst ``Eq [levelOne]) nat (mkApp2 (mkConst ``Nat.add) one one) two
  let pf := mkApp2 (mkConst ``Eq.refl [levelOne]) nat two
  let c := ConstantInfo.thmInfo { name := n ++ `one, levelParams := [], type := ty, value := pf, all := [n ++ `one] }
  let d : ModuleData := { isModule := false, imports := im, constNames := #[c.name], constants := #[c], extraConstNames := #[], entries := #[] }
  saveModuleData a[1]! n d
  IO.println s!"{n}: {im.size} imports"; return 0

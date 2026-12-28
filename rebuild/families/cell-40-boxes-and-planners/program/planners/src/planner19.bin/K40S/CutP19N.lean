import K40S.CutP19L

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `K40S.CutP19N`: THE PLANNER of a cell: text for the command `K40T.x40t`, statistics behind `#` -/

namespace K40S.CutP19N
/-- a number with sign -/
def intR (s : String) : ℤ := if s.startsWith "-" then -((s.drop 1).toNat! : ℤ) else (s.toNat! : ℤ)
/-- the tube box from the words behind the family: b2 b3 X0 HX QX Y0 HY QY S0 HS QS DT QA, four times (number of terms, then a b c re im for each), s12 s13 s14 s23 s24 s34 QE e1 e2 e3 e4 -/
def tubR (w : Array String) (p0 : ℕ) : Option SCLeaf1.K40Q.BoxD := Id.run do
  if w.size < p0 + 20 then return none
  let z (i : ℕ) : ℤ := intR (w.getD (p0 + i) "0")
  let n (i : ℕ) : ℕ := (w.getD (p0 + i) "0").toNat!
  let mut p := p0 + 13
  let mut A : Array (List SCLeaf1.K40Q.Term) := #[]
  for _ in [0:4] do
    let k := (w.getD p "0").toNat!; p := p + 1
    let mut L : Array SCLeaf1.K40Q.Term := #[]
    for _ in [0:k] do
      L := L.push (((w.getD p "0").toNat!, (w.getD (p + 1) "0").toNat!, (w.getD (p + 2) "0").toNat!), intR (w.getD (p + 3) "0"), intR (w.getD (p + 4) "0")); p := p + 5
    A := A.push L.toList
  let r (i : ℕ) : ℕ := (w.getD (p + i) "0").toNat!
  return some ⟨w.getD p0 "" == "1", w.getD (p0 + 1) "" == "1", z 2, z 3, n 4, z 5, z 6, n 7, z 8, z 9, n 10, n 11, n 12, A.getD 0 [], A.getD 1 [], A.getD 2 [], A.getD 3 [], r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10⟩
end K40S.CutP19N

open K40S.CutP13L K40W in
def main (args : List String) : IO UInt32 := do
  -- 14 arguments: no hulls; 15: hulls 0 / 1; 17: limits of the planner in seconds for a solution and for the cell
  -- the last two arguments: cubic, small; before them the arguments of the planner (17: limits; then filters from the level 7 on, boxes with more than 1500 living squares are halved)
  let cs := args.drop (args.length - 2); let args := args.take (args.length - 2)
  match (if args.length == 14 then args ++ ["0", "0", "0", "0", "0"] else if args.length == 15 then args ++ ["0", "0", "0", "0"] else if args.length == 17 then (args.set 6 "7") ++ ["1500", "100"] else if args.length == 18 then args ++ ["0"] else args) with
  | [f, qs, grow, look, km, kf, lx, smp, em, dirs, e, sw, bud, md, hul, lim, clim, mxl, bxl] =>
    let G : Rule := { stops := #[1], dirs := nats dirs, lf := 0, dks := 0, mixAll := true, e := e.toNat!, sw := sw.toNat!, bud := bud.toNat! * 10000, md := md.toNat!, lms := nats lx, dt := 99, pr := 0, pl := true, ap := ⟨grow.toNat!, look.toNat!, (if km == "18" then 22 else km.toNat!), kf.toNat!⟩, smp := smp.toNat!, em := (if em == "150" then 600 else em.toNat!), hul := 0, cub := (cs.getD 0 "0").toNat!, sme := (cs.getD 1 "0").toNat!, mxl := mxl.toNat!, bxl := bxl.toNat! * 1000 }
    let t ← IO.FS.readFile f
    let mut bad : UInt32 := 0
    for ln in t.splitOn "\n" do
      let mut w : Array String := #[]
      for x in ln.splitOn " " do
        if x.length > 0 then w := w.push x
      if w.size < 9 then continue
      let d := (w.extract 1 9).map (·.toNat!)
      let b2 := d[0]! == 0; let b3 := d[0]! == 1
      let B : BX := ⟨#[d[1]!, d[3]!, d[5]!], #[d[2]!, d[4]!, d[6]!]⟩
      let T := K40S.CutP19N.tubR w 9
      let mut used := 0
      for q in nats qs do
        let t0 ← IO.monoMsNow
        say s!"SOLQ {q}"
        -- without the spot first (a third of the budget), then with it
        let left (l u : ℕ) : ℕ := if l == 0 && clim.toNat! == 0 then 0 else if clim.toNat! == 0 then l * 1000 else if clim.toNat! * 1000 ≤ u then 1 else if l == 0 then clim.toNat! * 1000 - u else min (l * 1000) (clim.toNat! * 1000 - u)
        let G := { G with q := q, lim := left lim.toNat! used }
        let tr (em : ℕ) : Acc := partsK b2 b3 ⟨d[7]!, q, T⟩ { G with em := em } B (List.finRange 6) 15 {}
        let good (a : Acc) : Bool := a.opn == 0 && !a.cut
        let mut a0 := tr 151
        used := used + tmE a0.evs a0.mc
        let mut tries := s!"151:{tot a0 / 10}"
        if !good a0 then
          -- not finished: once more with the longer search in the box, as the planner before
          let a1 := tr 600
          used := used + tmE a1.evs a1.mc
          tries := tries ++ s!",600:{if good a1 then tot a1 / 10 else 0}"
          if good a1 then a0 := a1
        else if tot a0 > 100000 then
          for em in [40, 600] do
            -- the third plan only if something lived on after the first boxes
            if em == 600 && (a0.nb.extract 1 48).all (· == 0) then continue
            let a1 := tr em
            used := used + tmE a1.evs a1.mc
            tries := tries ++ s!",{em}:{if good a1 then tot a1 / 10 else 0}"
            if good a1 && tot a1 < tot a0 then a0 := a1
        let fail0 := a0.opn > 0 || a0.cut
        let a := a0
        for x in a.plan do say x
        for x in a.dump do if x != "part" then say x
        let t1 ← IO.monoMsNow
        let n := (a.nb.toList.filter (· > 0)).length
        say s!"# SOL {w[0]!} q {q} family {d[7]!} grow {grow} look {look} deepest {km} forced {kf} filters {lx} sample {smp} full {em} dirs {dirs} e {e} first try open {fail0} sw {sw} tries {tries} no hulls (asked {hul}) | quiet_ms {tot a / 10} (tests {a.cost / 10} const {a.ccost / 10}) parts {(a.dump.filter (· == "part")).size} boxes {a.boxes} evals {a.evs} filters {a.mc} c2 {a.c2} noreg {a.noreg} open {a.opn} cut {a.cut} native_ms {t1 - t0} est_ms {tmE a.evs a.mc} | boxes{arrS (a.nb.extract 0 n)} | ms{arrS ((a.cb.extract 0 n).map (· / 10))} | living{arrS (a.lv.extract 0 n)}"
        let mut sts := "#  tests (squares, ends by ev3, relation, mixA, bigJ, bigQ, bigF, fold)"
        for k in [0:24] do
          let row := (List.range 24).foldl (fun (r : Array ℕ) t => (Array.range 8).map fun i => r[i]! + a.ts[8 * (32 * t + k) + i]!) (Array.replicate 8 0)
          if row[0]! > 0 then sts := sts ++ s!" | k {k}:{arrS row}"
        say sts
        if a.opn > 0 || a.cut then
          bad := 1
          break
    return bad
  | _ => say "cute FILE QS GROW LOOK KM KF LX SAMPLE FULL DIRS E SW BUDGET_S MD"; return 2

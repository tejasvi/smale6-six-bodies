import K40S.CutE30L

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `K40S.CutE30`: THE PLANNER of a cell: text for the command `K40T.x40t`, statistics behind `#` -/

namespace K40S.CutE30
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
end K40S.CutE30

open K40S.CutP13L K40W in
def main (args : List String) : IO UInt32 := do
  -- 14 arguments: no hulls; 15: hulls 0 / 1; 17: limits of the planner in seconds for a solution and for the cell
  -- the last two arguments: cubic, small; before them the arguments of the planner (17: limits; then filters from the level 7 on, boxes with more than 1500 living squares are halved)
  let cs := args.drop (args.length - 2); let args := args.take (args.length - 2)
  match (if args.length == 14 then args ++ ["0", "0", "0", "0", "0"] else if args.length == 15 then args ++ ["0", "0", "0", "0"] else if args.length == 17 then (args.set 6 "7") ++ ["1500", "100"] else if args.length == 18 then args ++ ["0"] else args) with
  | [f, qs, grow, look, km, kf, lx, smp, em, dirs, e, sw, bud, md, hul, lim, clim, mxl, bxl] =>
    let G : Rule := { stops := #[1], dirs := nats dirs, lf := 0, dks := 0, mixAll := true, e := e.toNat!, sw := sw.toNat!, bud := bud.toNat! * 10000, md := md.toNat!, lms := nats lx, dt := 99, pr := 0, pl := true, ap := ⟨grow.toNat!, look.toNat!, (if km == "18" then 22 else km.toNat!), kf.toNat!⟩, smp := smp.toNat!, em := (if em == "150" then 600 else em.toNat!), hul := 0, cub := (cs.getD 0 "0").toNat!, sme := (cs.getD 1 "0").toNat!, mxl := mxl.toNat!, bxl := bxl.toNat! * 1000 }
    let th := ((← IO.getEnv "K40TH").getD "0").toNat!
    let rg := (← IO.getEnv "K40RING").getD "1" != "0"
    let sx := (← IO.getEnv "K40SUM").getD "0" != "0"
    let sy := (← IO.getEnv "K40SUM").getD "0" == "2" || (← IO.getEnv "K40SUM").getD "0" == "3"
    let sz := (← IO.getEnv "K40SUM").getD "0" == "3"
    let dt := ((← IO.getEnv "K40DT").getD "99").toNat!
    let wg := ((← IO.getEnv "K40WG").getD "2").toNat!
    let why := (← IO.getEnv "K40WHY").getD "0" != "0"
    let db := (← IO.getEnv "K40DB").getD "0" != "0"
    let cs := ((← IO.getEnv "K40CS").getD "0").toNat!
    let ce := ((← IO.getEnv "K40CE").getD "0").toNat!
    let ckp := ((← IO.getEnv "K40CK").getD "0").toNat!
    let hd := (← IO.getEnv "K40HD").getD "0" != "0"
    let ou := ((← IO.getEnv "K40OU").getD "0").toNat!
    let ol := ((← IO.getEnv "K40OL").getD "2").toNat!
    let la := ((← IO.getEnv "K40LA").getD "0").toNat!
    let rr := ((← IO.getEnv "K40RR").getD "0").toNat!
    let G : Rule := { G with th := th, rg := rg, sx := sx, sy := sy, sz := sz, dt := dt, wg := wg, why := why, db := db, cs := cs * 1000, ce := ce, ckp := ckp, hd := hd, ou := ou, ol := ol, la := la, rr := rr }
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
      let T := K40S.CutE30.tubR w 9
      let mut used := 0
      for q in nats qs do
        let t0 ← IO.monoMsNow
        say s!"SOLQ {q}"
        -- without the spot first (a third of the budget), then with it
        let left (l u : ℕ) : ℕ := if l == 0 && clim.toNat! == 0 then 0 else if clim.toNat! == 0 then l * 1000 else if clim.toNat! * 1000 ≤ u then 1 else if l == 0 then clim.toNat! * 1000 - u else min (l * 1000) (clim.toNat! * 1000 - u)
        let G := { G with q := q, lim := left lim.toNat! used }
        let tr (old : Bool) (hu em bd lm kf : ℕ) : Acc :=
          let G := { G with ap := { G.ap with kf := if G.ap.kf ≥ 10 then G.ap.kf + (if kf > 6 then kf - 6 else 0) else max G.ap.kf kf }, em := em, hul := hu, bud := min G.bud bd, lim := if G.lim == 0 then lm else if lm == 0 then G.lim else min G.lim lm }
          if old then parts b2 b3 ⟨d[7]!, q, T⟩ G B 15 {} else partsK b2 b3 ⟨d[7]!, q, T⟩ G B (List.finRange 6) 15 {}
        let good (a : Acc) : Bool := a.opn == 0 && !a.cut
        let mut a0 := tr false 0 151 G.bud 0 0
        used := used + tmE a0.evs a0.mc
        let t1 := tmE a0.evs a0.mc
        let mut tries := s!"apart/151:{tot a0 / 10}"
        -- no hulls (the kernel repeats a hull in every group); only an unfinished solution gets them, if asked for
        -- further plans, the cheapest is taken: the division of the planner before (all charts in every part, cover 1 / 9), other lengths of the search in a box; an unfinished solution once more as the planner before; a finished one only if it is dear, never longer than half as much again as the first plan and never dearer than the best one
        for (old, em, kf) in ([(false, 151, 7), (false, 151, 8), (true, 600, 0), (false, 40, 0), (false, 600, 0)] : List (Bool × ℕ × ℕ)) do
          let c := tot a0
          -- the simple search (grow 1): one plan only, no other lengths
          let go : Bool := if grow == "1" then false else if !good a0 then old || (kf > G.ap.kf % 10 && !a0.cut) else if kf > 0 then false else if old then c > 600000 else c > 100000 && (em == 40 || (a0.nb.extract 1 48).any (· > 0))
          if go then
            let a1 := if good a0 then tr old 0 em c (3 * t1 / 2 + 2000) kf else tr old (if old then G.hul else 0) em G.bud 0 kf
            used := used + tmE a1.evs a1.mc
            tries := tries ++ s!",{if old then "all" else "apart"}/{em}{if kf > 0 then "/f" ++ toString kf else ""}:{if good a1 then tot a1 / 10 else 0}"
            if good a1 && (!good a0 || tot a1 < tot a0) then a0 := a1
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

import K40S.CutHL2

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `K40S.CutH2`: THE PLANNER of a cell: text for the command `K40T.x40t`, statistics behind `#` -/

namespace K40S.CutH2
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
end K40S.CutH2

open K40S.CutHL2 K40W in
def main (args : List String) : IO UInt32 := do
  match args with
  | [f, qs, grow, look, km, kf, lx, smp, em, dirs, e, sw, bud, md] =>
    let G : Rule := { stops := #[1], dirs := nats dirs, lf := 0, dks := 0, mixAll := true, e := e.toNat!, sw := sw.toNat!, bud := bud.toNat! * 10000, md := md.toNat!, lms := nats lx, dt := 99, pr := 0, pl := true, ap := ⟨grow.toNat!, look.toNat!, km.toNat!, kf.toNat!⟩, smp := smp.toNat!, em := em.toNat! }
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
      let T := K40S.CutH2.tubR w 9
      for q in nats qs do
        let t0 ← IO.monoMsNow
        say s!"SOLQ {q}"
        let a := parts b2 b3 ⟨d[7]!, q, T⟩ G B 12 {}
        for x in a.plan do say x
        let t1 ← IO.monoMsNow
        let n := (a.nb.toList.filter (· > 0)).length
        say s!"# SOL {w[0]!} q {q} family {d[7]!} grow {grow} look {look} deepest {km} forced {kf} filters {lx} sample {smp} full {em} dirs {dirs} e {e} sw {sw} | quiet_ms {tot a / 10} (tests {a.cost / 10} const {a.ccost / 10}) parts {a.dump.size} boxes {a.boxes} evals {a.evs} filters {a.mc} c2 {a.c2} noreg {a.noreg} open {a.opn} cut {a.cut} native_ms {t1 - t0} | boxes{arrS (a.nb.extract 0 n)} | ms{arrS ((a.cb.extract 0 n).map (· / 10))} | living{arrS (a.lv.extract 0 n)}"
        let mut sts := "#  tests (squares, ends by ev3, relation, mixA, bigJ, bigQ, bigF, fold)"
        for k in [0:24] do
          let row := (List.range 24).foldl (fun (r : Array ℕ) t => (Array.range 8).map fun i => r[i]! + a.ts[8 * (32 * t + k) + i]!) (Array.replicate 8 0)
          if row[0]! > 0 then sts := sts ++ s!" | k {k}:{arrS row}"
        say sts
        if a.opn > 0 || a.cut then bad := 1
    return bad
  | _ => say "cute FILE QS GROW LOOK KM KF LX SAMPLE FULL DIRS E SW BUDGET_S MD"; return 2

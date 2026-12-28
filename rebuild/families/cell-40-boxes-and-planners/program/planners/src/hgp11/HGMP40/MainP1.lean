import HGMP40.PlanP1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `HGMP40.MainP1`: the program. `outer pat n i j k sw spread la lr dt` prints the outer tree (statistics behind `#`, parts behind `P`); `inner pat m1 l1 m2 l2 m3 l3 a1 a2 b1 b2 k1 i1 k2 i2 k3 i3 e sw budget md limit lx mxl hulls cubic small` prints the plan of a part for the box of masses `m1 l1 m2 l2 m3 l3` -/

open HGMP40 K40S.CutP11L K40W K40W.Flt PT PT.L35 in
def main (args : List String) : IO UInt32 := do
  match args with
  | "outer" :: r =>
    let d := (r.map (·.toNat!)).toArray
    if d.size < 10 then say "outer: pat n i j k sw spread la lr dt"; return 2
    let e := #[d[0]!, d[1]!, d[2]!, d[1]!, d[3]!, d[1]!, d[4]!]
    let w := mkW e (d[6]!.toFloat / 100)
    let w0 := HGM40.mkW e (d[6]!.toFloat / 100)
    let t0 ← IO.monoMsNow
    let lp := if d.size > 10 then d[10]! else 6
    let (s0, s) := outerQ w0 w lp d[5]! d[7]! d[8]! d[9]!
    let t1 ← IO.monoMsNow
    for x in s.pl do say x
    let mut i := 0
    for x in s0.parts do say s!"P {i} {x.1.a1} {x.1.a2} {x.1.b1} {x.1.b2} {bxS x.2.1} {x.2.2.1} {x.2.2.2}"; i := i + 1
    i := 0
    for x in s.parts do say s!"Q {i} {x.1.a1} {x.1.a2} {x.1.b1} {x.1.b2} {bxS x.2.1} {x.2.2.1} {x.2.2.2}"; i := i + 1
    say s!"# OUTER pat {d[0]!} n {d[1]!} i {d[2]!} j {d[3]!} k {d[4]!} sw {d[5]!} spread {d[6]!} la {d[7]!} lr {d[8]!} dt {d[9]!} parts {s0.parts.size} pparts {s.parts.size} lines {s.pl.size} off {s.off} soff {s.soff} sg {s.sg} sl {s.sl} sc2 {s.sc2} tried {s.tri} sheets {s.sheets} halves {s.half} deep {s.deep + s0.deep} why {s.why.foldl (fun (z : String) p => z ++ s!" {p.1}:{p.2}") ""} native_ms {t1 - t0}"
    return (if s.deep + s0.deep > 0 then 1 else 0)
  | "inner" :: r =>
    let d := (r.map (·.toNat!)).toArray
    if d.size < 27 then say "inner: pat m1 l1 m2 l2 m3 l3 a1 a2 b1 b2 k1 i1 k2 i2 k3 i3 e sw budget md limit lx mxl hulls cubic small"; return 2
    let w := { mkW d 1 with S := ⟨d[7]!, d[8]!, d[9]!, d[10]!⟩ }
    let B : BX := ⟨#[d[11]!, d[13]!, d[15]!], #[d[12]!, d[14]!, d[16]!]⟩
    let G (e : ℕ) := mkG e d[18]! d[19]! d[20]! d[21]! d[22]! d[23]! d[24]! d[25]! d[26]!
    let t0 ← IO.monoMsNow
    match inner w (G d[17]!) B with
    | none => say "NOCASES"; return 1
    | some a =>
      let e := d[17]!; let f0 := false
      let t1 ← IO.monoMsNow
      for x in a.plan do say x
      for x in a.dump do say x
      let lv : String := (List.range 16).foldl (fun s k => if a.nb[k]! > 0 then s ++ s!" {a.nb[k]!}/{a.lv[k]!}" else s) ""
      say s!"# INNER box {bxS B} e {e} first {f0} sw {d[18]!} closed {a.opn == 0 && !a.cut} boxes {a.boxes} evals {a.evs} filters {a.mc} open {a.opn} cut {a.cut} quiet_ms {tot a / 10} native_ms {t1 - t0} off {a.spot} c2 {a.c2} noreg {a.noreg} boxes/living{lv}"
      let mut sts := "#  tests (squares, ends by ev3, relation, mixA, bigJ, bigQ, bigF, fold)"
      for k in [0:24] do
        let row := (List.range 24).foldl (fun (r : Array ℕ) t => (Array.range 8).map fun i => r[i]! + a.ts[8 * (32 * t + k) + i]!) (Array.replicate 8 0)
        if row[0]! > 0 then sts := sts ++ s!" | k {k}:{arrS row}"
      say sts
      return (if a.opn > 0 || a.cut then 1 else 0)
  | _ => say "usage: outer .. | inner .."; return 2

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
    let w := { mkW e (d[6]!.toFloat / 100) with q := d.getD 11 0 == 1, h1 := d.getD 12 0, lh := d.getD 13 0 }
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
  | "tst" :: r =>
    -- tst pat n i j k k1 i1 k2 i2 k3 i3: the tests on one box of the ratio
    let d := (r.map (·.toNat!)).toArray
    let w := mkW #[d[0]!, d[1]!, d[2]!, d[1]!, d[3]!, d[1]!, d[4]!] 1
    let B : MBox := ⟨d[5]!, d[6]!, d[7]!, d[8]!, d[9]!, d[10]!⟩
    let fr (x : FR) : String := let a := (cz x.a).toFloat - OF.toFloat; let b := (cz x.b).toFloat - OF.toFloat; let u := Float.pow 2 x.q.toFloat; s!"({a / u}, {b / u}; {(oth 80 X1 x.m).toFloat / u}; q {x.q})"
    say s!"offR {HGM40.offR w.b2 w.b3 w.C B} offG {offG w.b2 w.b3 w.C B}"
    match (alF w.b2 w.b3 B fun al be => some (al, be) : Option (FR × FR)) with
    | none => say "alF none"
    | some (al, be) =>
      say s!"al {fr al} be {fr be}"
      let C := w.C
      let z : Option (FR × FR × FR × FR × FR × FR) := (HGM40.rgF (Nat.pow C.i1 6) (Nat.pow (Nat.add C.i1 1) 6) (Nat.mul 6 C.k1) fun X => HGM40.rgF (Nat.pow C.i2 6) (Nat.pow (Nat.add C.i2 1) 6) (Nat.mul 6 C.k2) fun Y =>
        coF C.k3 C.i3 HGM40.zvF fun s => mulF iF s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb => mulF kk kk fun k4 => mulF kb kb fun b4 =>
          mulF (selF w.b2 k4 b4) X fun p => mulF (selF w.b3 k4 b4) Y fun q => mulF al be fun ab => mulF k4 ab fun u => mulF p be fun v => mulF q al fun z => addF u v fun s1 => addF s1 z fun M => mulF M M fun M2 =>
            mulF p q fun pq => mulF pq ab fun N => mulF (natF 4 29) N fun N4 => subF M2 N4 fun G => some (Y, z, M, M2, N4, G))
      match z with
      | none => say "relation none"
      | some (Y, z, M, M2, N4, G) => say s!"Y {fr Y} z {fr z} M {fr M} M2 {fr M2} N4 {fr N4} G {fr G}"
    return 0
  | "tsw" :: r =>
    -- tsw pat n i j k a1 a2 b1 b2 k1 i1 k2 i2 k3 i3: the registers of one box of one sheet
    let d := (r.map (·.toNat!)).toArray
    let w := { mkW #[d[0]!, d[1]!, d[2]!, d[1]!, d[3]!, d[1]!, d[4]!] 1 with S := ⟨d[5]!, d[6]!, d[7]!, d[8]!⟩ }
    let B : MBox := ⟨d[9]!, d[10]!, d[11]!, d[12]!, d[13]!, d[14]!⟩
    let sz (z : FR) : Float := (restF z).toFloat / (Nat.max (adf (cz z.a) OF) (adf (cz z.b) OF) + 1).toFloat
    let fr (x : FR) : String := let z := midF x; let v := relM x; s!"({z.1}, {z.2}) rest {sz x} mov {v[0]!} {v[1]!} {v[2]!}"
    say s!"offR {HGM40.offR w.b2 w.b3 w.C B} offG {offG w.b2 w.b3 w.C B} offL {offL w.b2 w.b3 w.S w.C B} pt {let (a, _, b, _, r, _) := cenB B; ptF w a b r}"
    match (alF w.b2 w.b3 B fun al be => some (al, be) : Option (FR × FR)) with
    | none => say "alF none"
    | some (al, be) =>
      say s!"al {fr al}"; say s!"be {fr be}"
      match (chA w.b2 w.b3 w.S B al be fun x y w2 w3 => some (x, y, w2, w3) : Option (FR × FR × FR × FR)) with
      | none => say "chA none"
      | some (x, y, w2, w3) =>
        say s!"x {fr x}"; say s!"y {fr y}"; say s!"w2 {fr w2}"; say s!"w3 {fr w3}"; say s!"offM {HGM40.offM w.C x y} offS {HGM40.offS w.b2 w.b3 w.C w2 w3}"
        match (invF x fun ix => invF y fun iy => some (ix, iy) : Option (FR × FR)) with
        | none => say "invF of x or y none"
        | some (ix, iy) =>
          let sh (n : String) (o : Option FR) : IO Unit := say (match o with | none => s!"{n} NONE" | some z => s!"{n} {fr z}")
          let A2 : Option FR := bodF x ix w2 fun _ A _ _ _ => some A
          let A3 : Option FR := bodF y iy w3 fun _ A _ _ _ => some A
          sh "A2" A2; sh "A3" A3
          match A2, A3 with
          | some A2, some A3 =>
            let a1 : Option FR := subF A2 A3 fun a => some a
            let a2 : Option FR := subF A3 oneF fun a => some a
            let a3 : Option FR := subF oneF A2 fun a => some a
            sh "a1" a1; sh "a2" a2; sh "a3" a3
            sh "l1" (a1.bind fun a => letF a fun l => some l); sh "l2" (a2.bind fun a => letF a fun l => some l); sh "l3" (a3.bind fun a => letF a fun l => some l)
          | _, _ => say "no body"
    return 0
  | "ptree" :: r =>
    -- ptree pat n i j k sw spread la kr ir dt deep: the tree of the ratio only, with a limit of the depth
    let d := (r.map (·.toNat!)).toArray
    let w := mkW #[d[0]!, d[1]!, d[2]!, d[1]!, d[3]!, d[1]!, d[4]!] (d[6]!.toFloat / 100)
    let w := { w with sd := d.getD 12 60, q := d.getD 13 0 == 1, h1 := d.getD 14 0, lh := d.getD 15 0 }
    let s := outA w d[5]! d[7]! d[8]! d[10]! ⟨#[0, 0, d[8]!], #[0, 0, d[9]!]⟩ d[11]! {}
    let dl := s.pl.filter (·.startsWith "DEEP")
    for i in [0:dl.size] do if i % (dl.size / 30 + 1) == 0 then say dl[i]!
    say s!"# PTREE parts {s.parts.size} lines {s.pl.size} off {s.off} soff {s.soff} sg {s.sg} sl {s.sl} sheets {s.sheets} halves {s.half} deep {s.deep} why {s.why.foldl (fun (z : String) p => z ++ s!" {p.1}:{p.2}") ""}"
    return 0
  | "inner" :: r =>
    let d := (r.map (·.toNat!)).toArray
    if d.size < 27 then say "inner: pat m1 l1 m2 l2 m3 l3 a1 a2 b1 b2 k1 i1 k2 i2 k3 i3 e sw budget md limit lx mxl hulls cubic small"; return 2
    let w := { mkW d 1 with S := ⟨d[7]!, d[8]!, d[9]!, d[10]!⟩, q := d.getD 27 0 == 1, lh := d.getD 28 0, rl := d[26]! / 1000 }
    let B : BX := ⟨#[d[11]!, d[13]!, d[15]!], #[d[12]!, d[14]!, d[16]!]⟩
    let G (e : ℕ) := mkG e d[18]! d[19]! d[20]! d[21]! d[22]! d[23]! d[24]! d[25]! (d[26]! % 1000)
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
  | "dbg" :: r =>
    -- dbg pat m1 l1 m2 l2 m3 l3 a1 a2 b1 b2 k1 i1 k2 i2 k3 i3 c l1 l2 k X Y
    let d := (r.map (·.toNat!)).toArray
    let w := { mkW d 1 with S := ⟨d[7]!, d[8]!, d[9]!, d[10]!⟩, q := true, lh := 4 }
    let B : BX := ⟨#[d[11]!, d[13]!, d[15]!], #[d[12]!, d[14]!, d[16]!]⟩
    let c : Fin 6 := ⟨d[17]! % 6, Nat.mod_lt _ (by norm_num)⟩
    let pr (nm : String) (x : FR) : IO Unit := do
      let m := midF x; let u := Float.pow 2 x.q.toFloat; let l := relM x; let z := cabF m + 1.0e-30
      say s!"  {nm}: ({m.1}, {m.2}) |.| {z} box {l[0]!} {l[1]!} {l[2]!} rest {(restF x).toFloat / u / z} all {(oth 80 X1 x.m).toFloat / u / z}"
    match boxW w 0 B.box with
    | .ok C _ _ =>
      let R := C.R; let H := C.H
      let a : Cas := ⟨c, d[18]!, d[19]!, 0⟩
      let n : Nk := ⟨d[20]!, d[21]!, d[22]!⟩
      let o := smlR 2 R a
      match o.1, o.2 with
      | some ka, some Lr =>
        pr "kappa" ka; pr "L" Lr
        match (K40SX.unkN n fun U => K40SX.nodG ka Lr (slp c R) (slq c R) (slj c R) U fun N0 => nrmQ N0 fun NN => some (U, NN) : Option (FR × NR)) with
        | none =>
          say "NO REGISTERS"
          let q (o : Option Bool) : String := match o with | some b => toString b | none => "none"
          let gg := (K40SX.unkN n fun U => mulF U U fun u2 => mulF u2 U fun u3 => mulF ka u3 fun z => addF z oneF fun g => some (U, u3, g) : Option (FR × FR × FR))
          match gg with
          | none => say "  no g"
          | some (U, u3, g) =>
            pr "u" U; pr "u3" u3; pr "g = 1 + kappa u^3" g
            say s!"  rgL {K40SX.rgL (some ka) n} root {(K40SX.cbS g fun r => some r : Option FR).isSome}"
            match (K40SX.nodM ka Lr U fun v _ _ dp dq dj => some (v, dp, dq, dj) : Option (FR × FR × FR × FR)) with
            | none => say "  no v"
            | some (v, dp, dq, dj) =>
              pr "v" v; pr "dp" dp; pr "dq" dq; pr "dj" dj
              say s!"  roots p {(isqF dp fun s => some s : Option FR).isSome} q {(isqF dq fun s => some s : Option FR).isSome} j {(isqF dj fun s => some s : Option FR).isSome}"
          say s!"  msL {K40SX.msL (some ka) (some Lr) c R 0 n} {K40SX.msL (some ka) (some Lr) c R 1 n} {K40SX.msL (some ka) (some Lr) c R 2 n} qmL {K40S.CutP11L.qmL (some ka) (some Lr) c R H 0 n} {K40S.CutP11L.qmL (some ka) (some Lr) c R H 1 n} {K40S.CutP11L.qmL (some ka) (some Lr) c R H 2 n}"
        | some (U, NN) =>
          pr "u" U; pr "v" NN.v; pr "hp" NN.hp; pr "hq" NN.hq; pr "hj" NN.hj; pr "Aq" (saq c R); pr "Aj" (saj c R)
          say s!"QM {K40S.CutP11L.qmL (some ka) (some Lr) c R H 0 n} {K40S.CutP11L.qmL (some ka) (some Lr) c R H 1 n} {K40S.CutP11L.qmL (some ka) (some Lr) c R H 2 n}"
          say s!"MASKS rel {orZ (rkF c R 0 NN)} mixA {orZ (mixA c R H 0 NN)} mixB {mixB c R H 0 NN} J {orZ (bigJ c R H 0 NN)} Q {orZ (bigQ c R H 0 NN)} F {orZ (bigF c R H 0 NN)} SUM {orZ (sumF c R H 0 NN)} QS {orZ (qsF c R H 0 NN)} QK {orZ (qkF c R H 0 NN)} SMQ {orZ (K40S.CutP11L.smQ c R H 0 NN)} SMJ {orZ (K40S.CutP11L.smJ c R H 0 NN)} FD {orZ (K40S.CutP11L.fdF c R 0 NN)} SZF {orZ (K40S.CutP11L.szF c R H 0 NN)} SZG {orZ (K40S.CutP11L.szG c R H 0 NN)} SZP {orZ (K40S.CutP11L.szP c R H 0 NN)} S0 {H.S0.toFloat / 1048576} M1 {H.M1.toFloat / 1048576}"
          let z : Option (List (String × FR)) := mulF (sP1 c R) NN.v2 fun a => mulF (sP2 c R) NN.u2 fun b => subF a b fun B => mulF (sD1 c R) NN.u3 fun e => subF (sD0 c R) e fun D => mulF B D fun BD =>
            mulF NN.u2 NN.v2 fun w => mulF (sap c R) w fun g1 => mulF (saq c R) NN.v2 fun g2 => mulF (saj c R) NN.u2 fun g3 => addF g1 g2 fun g4 => addF g4 g3 fun g => qhF c R NN w fun Q => cubQ Q w fun q3 =>
              mulF NN.u3 NN.hj fun tj => mulF NN.v3 NN.hq fun tq => mulF (sCp c R) tj fun cj => mulF (sEp c R) tq fun eq => some [("B", B), ("D", D), ("g", g), ("Q", Q), ("q3", q3), ("tj", tj), ("tq", tq), ("cj", cj), ("eq", eq), ("BD", BD)]
          match z with
          | none => say "bigF: no pieces"
          | some l =>
            for x in l do pr x.1 x.2
            let f (s : String) : FR := (((l.filter fun y => y.1 == s).head?).map (·.2)).getD Lr
            for t in [true, false] do
              match (pmF (!t) (f "tj") (f "tq") fun T => mulF (f "g") T fun G => some (T, G) : Option (FR × FR)) with
              | none => say s!"t {t}: no T"
              | some (T, G) =>
                pr s!"t {t} T" T; pr s!"t {t} G" G
                match (invF G fun i => mulF (f "BD") i fun x => some x : Option FR) with
                | none => say s!"t {t}: G has no inverse"
                | some x =>
                  pr s!"t {t} psi" x
                  match (pmF (!t) (f "cj") (f "eq") fun k => mulF x k fun h => addF h (sWp c R) fun h => mulF h h fun h2 => mulF h2 (f "q3") fun W => some (h, W) : Option (FR × FR)) with
                  | none => say s!"t {t}: no W"
                  | some (h, W) => pr s!"t {t} th/f" h; pr s!"t {t} W" W; say s!"  t {t}: K1 {H.K1.toFloat / 1048576} M1 {H.M1.toFloat / 1048576} P0 {H.P0.toFloat / 1048576} upA {(upA x).toFloat / 16 / Float.pow 2 x.q.toFloat} upV {(upV W).toFloat / 16 / Float.pow 2 W.q.toFloat} bgT {bgT H.K1 H.M1 H.P0 x W} im {imT x} {imT W}"
      | _, _ => say "no kappa"
    | _ => say "box: no registers"
    return 0
  | _ => say "usage: outer .. | inner .."; return 2

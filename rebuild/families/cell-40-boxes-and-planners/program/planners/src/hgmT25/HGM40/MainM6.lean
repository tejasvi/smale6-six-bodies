import HGM40.PlanM6

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `HGM40.MainM6`: the program. `outer pat n i j k sw spread la lr dt` prints the outer tree (statistics behind `#`, parts behind `P`); `inner pat m1 l1 m2 l2 m3 l3 a1 a2 b1 b2 k1 i1 k2 i2 k3 i3 e sw budget md limit lx mxl hulls cubic small` prints the plan of a part for the box of masses `m1 l1 m2 l2 m3 l3` -/

open HGM40 K40S.CutP11L K40W K40W.Flt in
def main (args : List String) : IO UInt32 := do
  match args with
  | "outer" :: r =>
    let d := (r.map (·.toNat!)).toArray
    if d.size < 10 then say "outer: pat n i j k sw spread la lr dt"; return 2
    let w := mkW #[d[0]!, d[1]!, d[2]!, d[1]!, d[3]!, d[1]!, d[4]!] (d[6]!.toFloat / 100)
    let t0 ← IO.monoMsNow
    let s := outer w d[5]! d[7]! d[8]! d[9]!
    let t1 ← IO.monoMsNow
    for x in s.pl do say x
    let mut i := 0
    for x in s.parts do say s!"P {i} {x.1.a1} {x.1.a2} {x.1.b1} {x.1.b2} {bxS x.2.1} {x.2.2.1} {x.2.2.2}"; i := i + 1
    say s!"# OUTER pat {d[0]!} n {d[1]!} i {d[2]!} j {d[3]!} k {d[4]!} sw {d[5]!} spread {d[6]!} la {d[7]!} lr {d[8]!} dt {d[9]!} parts {s.parts.size} lines {s.pl.size} off {s.off} soff {s.soff} sg {s.sg} sl {s.sl} sc2 {s.sc2} tried {s.tri} sheets {s.sheets} halves {s.half} deep {s.deep} why {s.why.foldl (fun (z : String) p => z ++ s!" {p.1}:{p.2}") ""} native_ms {t1 - t0}"
    return (if s.deep > 0 then 1 else 0)
  | "inner" :: r =>
    let d := (r.map (·.toNat!)).toArray
    if d.size < 27 then say "inner: pat m1 l1 m2 l2 m3 l3 a1 a2 b1 b2 k1 i1 k2 i2 k3 i3 e sw budget md limit lx mxl hulls cubic small"; return 2
    let w := { mkW d 1 with S := ⟨d[7]!, d[8]!, d[9]!, d[10]!⟩, rl := d[26]! / 1000 }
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
  | "liv" :: r =>
    -- liv pat m1 l1 m2 l2 m3 l3 a1 a2 b1 b2 k1 i1 k2 i2 k3 i3 c l1 l2 k X Y depth e
    let d := (r.map (·.toNat!)).toArray
    let w := { mkW d 1 with S := ⟨d[7]!, d[8]!, d[9]!, d[10]!⟩ }
    let B : BX := ⟨#[d[11]!, d[13]!, d[15]!], #[d[12]!, d[14]!, d[16]!]⟩
    match boxW w 0 B.box with
    | .ok C w2 w3 => match casesW w2 w3 with
      | .error k => say s!"cases: cut {k}"; return 1
      | .ok cs => match (if d.size > 25 then #[(⟨⟨d[17]! % 6, Nat.mod_lt _ (by norm_num)⟩, d[18]!, d[19]!, d[25]!⟩ : Cas)] else cs.filter fun z => z.c.val == d[17]! && z.l1 == d[18]! && z.l2 == d[19]!)[0]? with
        | none => say s!"no such case; cases {cs.foldl (fun s z => s ++ s!" {z.c.val},{z.l1},{z.l2},{z.ys}") ""}"; return 1
        | some a => match C.recs.getD a.c.val none with
          | none => say "no record"; return 1
          | some Q =>
            let M := withL Q.M1 a.l1 a.l2 a.ys
            let F : Option FC := match C.fb with | some fb => fcG a.c C.R fb fun x => some x | none => none
            let sr := smlR 802 C.R a
            let W : SW1 := ⟨d[24]!, 0, false, #[], 0, 0, 0, sr.1, sr.2⟩
            let mut cur : Array Nk := #[⟨d[20]!, d[21]!, d[22]!⟩]
            for j in [0:d[23]!] do
              let mut nx : Array Nk := #[]
              for n in cur do
                for i in [0:4] do
                  let q := cutK n ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩
                  let (o, _) := tst W 0 a.c C.R C.H F M Q.M2 0 q { ts := #[] }
                  if o.isNone then nx := nx.push q
              say s!"LIV {j} {nx.size}{(nx.extract 0 24).foldl (fun s q => s ++ s!" {q.k},{q.X},{q.Y}") ""}"
              cur := nx
              if cur.size > 4000 then return 1
            return 0
    | _ => say "box: no registers"; return 1
  | "dbg" :: r =>
    -- dbg pat m1 l1 m2 l2 m3 l3 a1 a2 b1 b2 k1 i1 k2 i2 k3 i3 c l1 l2 k X Y
    let d := (r.map (·.toNat!)).toArray
    let w := { mkW d 1 with S := ⟨d[7]!, d[8]!, d[9]!, d[10]!⟩ }
    let B : BX := ⟨#[d[11]!, d[13]!, d[15]!], #[d[12]!, d[14]!, d[16]!]⟩
    let c : Fin 6 := ⟨d[17]! % 6, Nat.mod_lt _ (by norm_num)⟩
    let pr (nm : String) (x : FR) : IO Unit := do
      let m := midF x; let u := Float.pow 2 x.q.toFloat; let l := relM x; let z := cabF m + 1.0e-30
      say s!"  {nm}: ({m.1}, {m.2}) |.| {z} box {l[0]!} {l[1]!} {l[2]!} rest {(restF x).toFloat / u / z}"
    match boxW w 0 B.box with
    | .ok C _ _ =>
      let R := C.R; let H := C.H
      let cl (x : FR) : String := let u := (2 : Float) ^ x.q.toFloat; let k (i : ℕ) : Float := ((x.m >>> (80 * i)) % 2 ^ 80).toFloat / u; s!"|.| {cabF (midF x)} q {x.q} o1 {k 1} o2 {k 2} rest*1e9 {k 4 * 1.0e9}"
      for z in ([("w2", R.w2), ("w3", R.w3), ("j2", R.j2), ("j3", R.j3), ("A2", R.A2), ("A3", R.A3), ("a1", R.a1), ("a2", R.a2), ("a3", R.a3), ("l1", R.l1), ("l2", R.l2), ("l3", R.l3)] : List (String × FR)) do say s!"  REG {z.1} {cl z.2}"
      let S := w.S; let b2 := w.b2; let b3 := w.b3
      match (alF b2 b3 B.box fun al be => isqF al fun ga => sgF ga S.a1 S.a2 fun a => isqF be fun gb => sgF gb S.b1 S.b2 fun b => coF B.box.k3 B.box.i3 tF3 fun r => mulN r r fun r2 => mulN r2 r fun r3 => mulN r3 b fun rb => mulN iF rb fun w3 => addF oneF w3 fun z => invF z fun iz => mulN a iz fun u => mulN u (cjF u) fun V => icF V fun x => ihF V fun h => mulN h a fun w => some ([("al", al), ("be", be), ("ga", ga), ("gb", gb), ("r", r), ("r2", r2), ("r3", r3), ("rb", rb), ("w3", w3), ("z", z), ("iz", iz), ("u", u), ("V", V), ("x", x), ("h", h), ("w", w)] : List (String × FR)) : Option (List (String × FR))) with
      | none => say "chain chA: none"
      | some l => for z in l do say s!"  CHA {z.1} {cl z.2}"
      let a : Cas := ⟨c, d[18]!, d[19]!, 0⟩
      let n : Nk := ⟨d[20]!, d[21]!, d[22]!⟩
      let o := smlR 2 R a
      match o.1, o.2 with
      | some ka, some Lr =>
        pr "kappa" ka; pr "L" Lr
        match (K40SX.unkN n fun U => nodR ka Lr (slp c R) (slq c R) (slj c R) U fun N0 => nrmQ N0 fun NN => some (U, NN) : Option (FR × NR)) with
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
          for sg in ([(true, false), (true, true), (false, true), (false, false)] : List (Bool × Bool)) do
            match (rowR c R NN sg.1 sg.2 fun T BD r => some (T, BD, r) : Option (FR × FR × FR)) with
            | none => say s!"  RR {sg}: none"
            | some (T, BD, r) =>
              let sh (x : FR) : String := let n (z : Float × Float) : Float := Float.sqrt (z.1 * z.1 + z.2 * z.2); let u := (2 : Float) ^ x.q.toFloat
                s!"mid {dgR 0 x} |.| {n (dgR 0 x)} t1 {dgR 30 x} t2 {dgR 35 x} t3 {dgR 37 x} z {dgR 43 x} | orders {((x.m >>> 80) % 2 ^ 80).toFloat / u} {((x.m >>> 160) % 2 ^ 80).toFloat / u} {((x.m >>> 240) % 2 ^ 80).toFloat / u} rest {((x.m >>> 320) % 2 ^ 80).toFloat / u} lo {(MM49ZN.loR x).toFloat / 2 ^ 40} up {(MM49ZN.upR x).toFloat / 2 ^ 40}"
              say s!"  RR {sg} T {sh T}"; say s!"  RR {sg} BD {sh BD}"; say s!"  RR {sg} rel {sh r}"
              let l := lamR T r
              match (cstF l.1.toNat (-l.1).toNat l.2.toNat (-l.2).toNat 12 fun la => mulF la r fun y => subF T y fun T' => some T' : Option FR) with
              | none => say "  none"
              | some T' => say s!"  RR {sg} lam {l} T' {sh T'}"
          let nm (x : FR) : Option FR := finF x.a x.b x.m x.q some
          let rl (x : FR) : Float := let m := cabF (midF x) + 1.0e-30; (restF x).toFloat / Float.pow 2 x.q.toFloat / m
          let ch : Option (List (String × FR)) := mulN U U fun u2 => mulN u2 U fun u3 => mulN ka u3 fun z => K40G.addG z oneF fun g => K40SX.cbS g fun r => mulN Lr r fun v => mulN v v fun v2 => mulN v2 v fun v3 =>
            K40G.subG v2 u2 fun dp => K40G.subG oneF v2 fun dq => K40G.subG u2 oneF fun dj => isqF dp fun sp => isqF dq fun sq => isqF dj fun sj =>
            cuN (slp c R) sp fun hp => cuN (slq c R) sq fun hq => cuN (slj c R) sj fun hj => some [("ka", ka), ("Lr", Lr), ("u2", u2), ("u3", u3), ("z", z), ("g", g), ("r", r), ("v", v), ("v2", v2), ("v3", v3), ("dp", dp), ("dq", dq), ("dj", dj), ("sp", sp), ("sq", sq), ("sj", sj), ("lp", slp c R), ("lq", slq c R), ("lj", slj c R), ("hp", hp), ("hq", hq), ("hj", hj)]
          match ch with
          | none => say "chain: none"
          | some l =>
            for x in l do say s!"  CD {x.1}: |.| {cabF (midF x.2)} q {x.2.q} order1 {((x.2.m >>> 80) % 2 ^ 80).toFloat / Float.pow 2 x.2.q.toFloat} order2 {((x.2.m >>> 160) % 2 ^ 80).toFloat / Float.pow 2 x.2.q.toFloat} order3 {((x.2.m >>> 240) % 2 ^ 80).toFloat / Float.pow 2 x.2.q.toFloat} rest*1e9 {((x.2.m >>> 320) % 2 ^ 80).toFloat / Float.pow 2 x.2.q.toFloat * 1.0e9}"
            for x in l do say s!"  CH {x.1}: |.| {cabF (midF x.2)} q {x.2.q} total {rl x.2} read again {match nm x.2 with | some y => toString (rl y) | none => "none"} box {movF x.2 30 / Float.pow 2 31 / (cabF (midF x.2) + 1.0e-30)} {movF x.2 35 / Float.pow 2 31 / (cabF (midF x.2) + 1.0e-30)} {movF x.2 37 / Float.pow 2 31 / (cabF (midF x.2) + 1.0e-30)}"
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

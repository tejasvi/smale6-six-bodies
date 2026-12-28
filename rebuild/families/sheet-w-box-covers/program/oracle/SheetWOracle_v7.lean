/-
Upgraded native Lean 4.35.0 oracle binary (`sheetW_oracle_v2`):
  Same exact sealed pure-Init checkers of `CaseIpB2SheetWGlobalTree_v1`, with enhanced
  `*_AUTO` fallback trying qmode=1 (polyDisk) + qmode=0 (3-branch) + qmode=2 (B7BULK rankdrop)
  in one call so Python never misses a valid Lean certificate mode!
-/

import CaseIpB2SheetWGlobalTree_v1
import CaseIpB2SheetWPiUInvP_v1
import CaseIpB2SheetWR13S_v1

set_option Elab.async false
set_option autoImplicit false

open Smale6AllMasses.CaseIpB2.KronTM2
open Smale6AllMasses.CaseIpB2.SheetWKernel
open Smale6AllMasses.CaseIpB2.SheetWMainVieta
open Smale6AllMasses.CaseIpB2.SheetWXi
open Smale6AllMasses.CaseIpB2.SheetWPi
open Smale6AllMasses.CaseIpB2.SheetWUCorner
open Smale6AllMasses.CaseIpB2.SheetWB1
open Smale6AllMasses.CaseIpB2.SheetWB6
open Smale6AllMasses.CaseIpB2.SheetWAsymp
open Smale6AllMasses.CaseIpB2.SheetWP1
open Smale6AllMasses.CaseIpB2.SheetWGlobalTree
open Smale6AllMasses.CaseIpB2.SheetWPiUInvP
open Smale6AllMasses.CaseIpB2.SheetWR13S

def getI (a : Array String) (i : Nat) : Int :=
  match a[i]? with
  | some s => match s.toInt? with | some v => v | none => 0
  | none => 0

def getN (a : Array String) (i : Nat) : Nat :=
  match a[i]? with
  | some s => match s.toNat? with | some v => v | none => 0
  | none => 0

def parseBox (a : Array String) (off : Nat) : Box4I :=
  { a0 := getI a off, b0 := getI a (off+1),
    a1 := getI a (off+2), b1 := getI a (off+3),
    a2 := getI a (off+4), b2 := getI a (off+5),
    a3 := getI a (off+6), b3 := getI a (off+7) }

def parseUBase (a : Array String) (off : Nat) : UCornerBaseCert :=
  { urm := getN a off, urr := getN a (off+1), uim := getN a (off+2), uir := getN a (off+3),
    emode := getN a (off+4),
    id1re := getN a (off+5), id1im := getN a (off+6), id1yr := getN a (off+7), id1yi := getN a (off+8),
    id2re := getN a (off+9), id2im := getN a (off+10), id2yr := getN a (off+11), id2yi := getN a (off+12),
    iu2re := getN a (off+13), iu2im := getN a (off+14), iu2yr := getN a (off+15), iu2yi := getN a (off+16),
    m3re := getN a (off+17), m3im := getN a (off+18), m3yr := getN a (off+19), m3yi := getN a (off+20),
    im3re := getN a (off+21), im3im := getN a (off+22), im3yr := getN a (off+23), im3yi := getN a (off+24) }

def parseB9Wit (a : Array String) (off : Nat) : B9BranchWit :=
  { mode := getN a off, ire := getN a (off+1), iim := getN a (off+2),
    yir := getN a (off+3), yii := getN a (off+4), drad := getN a (off+5) }

def parseB4P1B0 (a : Array String) (off : Nat) : B4P1Branch0Cert :=
  { mode := getN a off,
    r12re := getN a (off+1), r12im := getN a (off+2), r12yr := getN a (off+3), r12yi := getN a (off+4),
    r13re := getN a (off+5), r13im := getN a (off+6), r13yr := getN a (off+7), r13yi := getN a (off+8),
    r23re := getN a (off+9), r23im := getN a (off+10), r23yr := getN a (off+11), r23yi := getN a (off+12),
    s_pp := getN a (off+13), s_pm := getN a (off+14), s_mp := getN a (off+15), s_mm := getN a (off+16),
    rere := getN a (off+17), reim := getN a (off+18), reyr := getN a (off+19), reyi := getN a (off+20),
    invre := getN a (off+21), invim := getN a (off+22), invyr := getN a (off+23), invyi := getN a (off+24) }

def findFirst (modes : List Nat) (f : Nat -> Bool) : Option Nat :=
  modes.find? f

def findMainMode (mc : MainCtx) (Q : KTM2) (hint trad : Nat) : Option Nat :=
  let base := [0, 1, 2, 3, 4, 5, 6, 7]
  let list := if trad > 0 then base ++ [8] else base
  let ord := if hint <= 8 then hint :: list.filter (fun m => m != hint) else list
  findFirst ord (fun m => checkMainBranch mc Q m trad)

def findPiMode (pc : PiCtx) (Qs : KTM2) (hint : Nat) : Option Nat :=
  let base := [0, 1, 2, 3, 4, 5, 6]
  let ord := if hint <= 6 then hint :: base.filter (fun m => m != hint) else base
  findFirst ord (fun m => checkPiBranch pc Qs m)

def findXiMode (xc : XiCtx) (Qs : KTM2) (hint : Nat) : Option Nat :=
  let base := [0, 1, 2, 3, 4]
  let ord := if hint <= 4 then hint :: base.filter (fun m => m != hint) else base
  findFirst ord (fun m => checkXiBranch xc Qs m)

def findB1M0 (bc : B1Ctx) (dQ Q0 : KTM2) (hint udiff : Nat) : Option Nat :=
  let base := if udiff > 0 then [3, 0, 1, 2, 4] else [3, 0, 1, 2]
  let ord := if hint <= 4 then hint :: base.filter (fun m => m != hint) else base
  findFirst ord (fun m => checkB1Branch0 bc dQ Q0 m udiff)

def findB6M0 (c : B6Ctx) (dQm Q0 : KTM2) (hint udiff : Nat) : Option Nat :=
  let base := if udiff > 0 then [4, 3, 0, 1, 2, 5] else [4, 3, 0, 1, 2]
  let ord := if hint <= 5 then hint :: base.filter (fun m => m != hint) else base
  findFirst ord (fun m => checkB6Branch0 c dQm Q0 m udiff)

def findB6M12 (c : B6Ctx) (Q : KTM2) (hint : Nat) : Option Nat :=
  let base := [3, 0, 1, 2]
  let ord := if hint <= 3 then hint :: base.filter (fun m => m != hint) else base
  findFirst ord (fun m => checkB6Branch12 c Q m)

def findB9Mode (c : XiCtx) (ze Qs : KTM2) (w : B9BranchWit) : Option Nat :=
  let base := if w.drad > 0 then [3, 0, 1, 2, 6, 4, 5] else [3, 0, 1, 2, 6, 4]
  let ord := if w.mode <= 6 then w.mode :: base.filter (fun m => m != w.mode) else base
  findFirst ord (fun m => checkB9Branch c ze Qs m w.ire w.iim w.yir w.yii w.drad)

def tryEarlyU (ub : UCornerBaseCert) : Option Nat :=
  findFirst [1, 2, 3, 4, 5, 6] (fun em =>
    match buildUCornerStage { ub with emode := em } with
    | .earlyOut => true
    | _ => false)


def parseR13SBranch (a : Array String) (k : Nat) : R13SBranchCert :=
  { mode := getN a k, trad := getN a (k+1),
    isre := getN a (k+2), isim := getN a (k+3), isyr := getN a (k+4), isyi := getN a (k+5),
    sdre := getN a (k+6), sdim := getN a (k+7), sdyr := getN a (k+8), sdyi := getN a (k+9),
    ipre := getN a (k+10), ipim := getN a (k+11), ipyr := getN a (k+12), ipyi := getN a (k+13),
    k1 := getN a (k+14), k2 := getN a (k+15) }

def findR13SBranchMode (mc : MainCtx) (Q : KTM2) (w : R13SBranchCert) : Option (Nat × Nat × Nat × Nat) :=
  let tr := S64 / 20
  match findMainMode mc Q 0 tr with
  | some r => some (r, if r == 8 then tr else 0, 0, 0)
  | none =>
    if checkMainBranchR13S mc Q { w with mode := 9 } then some (9, 0, 0, 0)
    else if checkMainBranchR13S mc Q { w with mode := 10, k1 := 0, k2 := 0 } then some (10, 0, 0, 0)
    else if checkMainBranchR13S mc Q { w with mode := 10, k1 := 0, k2 := 1 } then some (10, 0, 0, 1)
    else if checkMainBranchR13S mc Q { w with mode := 10, k1 := 1, k2 := 0 } then some (10, 0, 1, 0)
    else if checkMainBranchR13S mc Q { w with mode := 10, k1 := 1, k2 := 1 } then some (10, 0, 1, 1)
    else none

def evalLine (line : String) : String :=
  let a := ((line.replace "\r" "").splitOn " ").filter (fun s => !s.isEmpty) |>.toArray
  if a.size < 9 then "0"
  else
    let tag := a[0]!
    if tag == "CUT" then
      if a.size < 11 then "0"
      else
        let ch := a[1]!
        let ct := getN a 2
        let box := parseBox a 3
        let ok := match ch with
          | "B4P1_OUT" => okB4P1OutCut ct box
          | "B4P1_B12" => okB4P1B12Cut ct box
          | "B4" => okB4Cut ct box
          | "B7C" => okB7cCut ct box
          | "B3P1" => okB3P1Cut ct box
          | "B1" => okB1Cut ct box
          | "B2" => okB2Cut ct box
          | "B6SM" => okB6SmCut ct box
          | "B6OUT" => okB6OutCut ct box
          | "B8" => okB8Cut ct box
          | "B9" => okB9Cut ct box
          | "B7BULK" => okB7BulkCut ct box
          | _ => false
        if ok then "1" else "0"
    else
      let box := parseBox a 1
      let o := 9
      match tag with
      | "B8" =>
        let c : B8BoxCert := {
          x2m := getN a o, x2r := getN a (o+1), s3m := getN a (o+2), s3r := getN a (o+3),
          xirad := getN a (o+4), trad := getN a (o+5),
          wre := getN a (o+6), wim := getN a (o+7), ywr := getN a (o+8), ywi := getN a (o+9),
          qre := getN a (o+10), qim := getN a (o+11), yqr := getN a (o+12), yqi := getN a (o+13) }
        if okB8Leaf box c && checkB8Box c then "1" else "0"
      | "B6SM" =>
        let c : B6SmBoxCert := {
          x2m := getN a o, x2r := getN a (o+1), zrm := getN a (o+2), zim := getN a (o+3),
          zrad := getN a (o+4), pirad := getN a (o+5),
          wre := getN a (o+6), wim := getN a (o+7), ywr := getN a (o+8), ywi := getN a (o+9),
          dre := getN a (o+10), dim := getN a (o+11), ydr := getN a (o+12), ydi := getN a (o+13) }
        if okB6SmLeaf box c && checkB6SmBox c then "1" else "0"
      | "B2_AUTO" =>
        let c : MainBoxCert := {
          x2m := getN a o, x2r := getN a (o+1), s3m := getN a (o+2), s3r := getN a (o+3),
          prm := getN a (o+4), pim := getN a (o+5), prad := getN a (o+6),
          wre := getN a (o+7), wim := getN a (o+8), ywr := getN a (o+9), ywi := getN a (o+10),
          qmode := getN a (o+11), qre := getN a (o+12), qim := getN a (o+13),
          yqr := getN a (o+14), yqi := getN a (o+15), qrad := getN a (o+16),
          m0 := getN a (o+17), m1 := getN a (o+18), m2 := getN a (o+19) }
        if !okB2Leaf box c then "0"
        else
          let x2 := kVar P1 c.x2m c.x2r; let s3 := kVar P5 c.s3m c.s3r
          let P := kVarC c.prm c.pim c.prad
          if !(x2.ok && s3.ok && P.ok) then "0"
          else match kSolveWVieta x2 s3 c.wre c.wim c.ywr c.ywi with
            | none => "0"
            | some W =>
              let ctx := mkMainCtx x2 s3 W P
              let q1res : Option String :=
                if c.qrad > 0 && kQ0DiskCheck ctx.M ctx.rq c.qrad then
                  match findMainMode ctx (kDisk c.qrad) c.m0 c.qrad with
                  | some r0 => some s!"1 1 {r0} 0 0 {c.qrad}"
                  | none => none
                else none
              match q1res with
              | some out => out
              | none =>
                match kSolveQ0 ctx.M ctx.rq c.qre c.qim c.yqr c.yqi with
                | none => "0"
                | some Q0 =>
                  let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                  let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                  let tr := S64 / 20
                  if !(Q1.ok && Q2.ok) then "0"
                  else match findMainMode ctx Q0 c.m0 tr, findMainMode ctx Q1 c.m1 tr, findMainMode ctx Q2 c.m2 tr with
                    | some r0, some r1, some r2 =>
                      let qr := if r0 == 8 || r1 == 8 || r2 == 8 then tr else 0
                      s!"1 0 {r0} {r1} {r2} {qr}"
                    | _, _, _ => "0"
      | "B1_AUTO" =>
        let c : B1BoxCert := {
          x2m := getN a o, x2r := getN a (o+1), s3m := getN a (o+2), s3r := getN a (o+3),
          prm := getN a (o+4), pim := getN a (o+5), prad := getN a (o+6),
          wre := getN a (o+7), wim := getN a (o+8), ywr := getN a (o+9), ywi := getN a (o+10),
          dre := getN a (o+11), dim := getN a (o+12), ydr := getN a (o+13), ydi := getN a (o+14),
          m0 := getN a (o+15), udiff := getN a (o+16), m1 := getN a (o+17), m2 := getN a (o+18),
          trad := getN a (o+19) }
        if !okB1Leaf box c then "0"
        else
          let x2 := kVar P1 c.x2m c.x2r; let s3 := kVar P5 c.s3m c.s3r
          let P := kVarC c.prm c.pim c.prad
          if !(x2.ok && s3.ok && P.ok) then "0"
          else match kSolveWVieta x2 s3 c.wre c.wim c.ywr c.ywi with
            | none => "0"
            | some W =>
              let bc := mkB1Ctx x2 s3 W P
              let P3m1 := kSub bc.mc.P3 kOne
              match kSolveDQ_B1 bc.mc.M W P3m1 bc.s3_3 bc.s3_6 c.dre c.dim c.ydr c.ydi with
              | none => "0"
              | some dQ =>
                let Q0 := kAdd kOne (kMul bc.s3_3 dQ)
                let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                if !(Q0.ok && Q1.ok && Q2.ok) then "0"
                else match findB1M0 bc dQ Q0 c.m0 c.udiff, findMainMode bc.mc Q1 c.m1 c.trad, findMainMode bc.mc Q2 c.m2 c.trad with
                  | some r0, some r1, some r2 => s!"1 {r0} {r1} {r2}"
                  | _, _, _ => "0"
      | "B3P1_AUTO" =>
        let c : B3P1BoxCert := {
          x2m := getN a o, x2r := getN a (o+1), s3m := getN a (o+2), s3r := getN a (o+3),
          eprm := getN a (o+4), epim := getN a (o+5), eprad := getN a (o+6),
          wre := getN a (o+7), wim := getN a (o+8), ywr := getN a (o+9), ywi := getN a (o+10),
          dre := getN a (o+11), dim := getN a (o+12), ydr := getN a (o+13), ydi := getN a (o+14),
          b0mode := getN a (o+15), m1 := getN a (o+16), m2 := getN a (o+17), trad := getN a (o+18) }
        if !okB3P1Leaf box c then "0"
        else
          let x2 := kVar P1 c.x2m c.x2r; let s3 := kVar P5 c.s3m c.s3r
          let ep := kVarC c.eprm c.epim c.eprad; let P := kAdd kOne ep
          if !(x2.ok && s3.ok && ep.ok && P.ok) then "0"
          else match kSolveWVieta x2 s3 c.wre c.wim c.ywr c.ywi with
            | none => "0"
            | some W =>
              let bc := mkB1Ctx x2 s3 W P
              let D12_e := kAdd kTwo ep
              let P3m1_e := kAdd kThree (kMul ep (kAdd kThree ep))
              let eps3 := kMul ep bc.s3_3; let eps3_2 := kSq eps3
              match kSolveDQ_B1 bc.mc.M W P3m1_e eps3 eps3_2 c.dre c.dim c.ydr c.ydi with
              | none => "0"
              | some dq_e =>
                let Q0 := kAdd kOne (kMul eps3 dq_e)
                let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                if !(Q0.ok && Q1.ok && Q2.ok) then "0"
                else match findFirst [0, 1, 2] (fun m => checkB3P1Branch0 bc ep P3m1_e D12_e dq_e Q0 m),
                           findMainMode bc.mc Q1 c.m1 c.trad, findMainMode bc.mc Q2 c.m2 c.trad with
                  | some r0, some r1, some r2 => s!"1 {r0} {r1} {r2}"
                  | _, _, _ => "0"
      | "B6OUT_AUTO" =>
        let c : B6BoxCert := {
          x2m := getN a o, x2r := getN a (o+1), s3m := getN a (o+2), s3r := getN a (o+3),
          pirm := getN a (o+4), piim := getN a (o+5), pirad := getN a (o+6),
          ipre := getN a (o+7), ipim := getN a (o+8), yipr := getN a (o+9), yipi := getN a (o+10),
          wre := getN a (o+11), wim := getN a (o+12), ywr := getN a (o+13), ywi := getN a (o+14),
          dre := getN a (o+15), dim := getN a (o+16), ydr := getN a (o+17), ydi := getN a (o+18),
          m0 := getN a (o+19), udiff := getN a (o+20), m1 := getN a (o+21), m2 := getN a (o+22) }
        if !okB6OutLeaf box c then "0"
        else
          let x2 := kVar P1 c.x2m c.x2r; let s3 := kVar P5 c.s3m c.s3r
          let Pi := kVarC c.pirm c.piim c.pirad
          if !(x2.ok && s3.ok && Pi.ok) then "0"
          else match kInv Pi c.ipre c.ipim c.yipr c.yipi with
            | none => "0"
            | some inv_Pi =>
              match kSolveWVieta x2 s3 c.wre c.wim c.ywr c.ywi with
              | none => "0"
              | some W =>
                let ctx := mkB6Ctx x2 s3 W Pi inv_Pi
                match kSolveDQ_B6 ctx.M W ctx.Pi3 ctx.Z3 c.dre c.dim c.ydr c.ydi with
                | none => "0"
                | some dQm =>
                  let Q0 := kAdd kOne (kMul ctx.Z3 dQm)
                  let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                  let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                  if !(Q0.ok && Q1.ok && Q2.ok) then "0"
                  else match findB6M0 ctx dQm Q0 c.m0 c.udiff, findB6M12 ctx Q1 c.m1, findB6M12 ctx Q2 c.m2 with
                    | some r0, some r1, some r2 => s!"1 {r0} {r1} {r2}"
                    | _, _, _ => "0"
      | "B9_AUTO" =>
        let c : B9BoxCert := {
          x2m := getN a o, x2r := getN a (o+1), s3m := getN a (o+2), s3r := getN a (o+3),
          zerm := getN a (o+4), zeim := getN a (o+5), zerad := getN a (o+6),
          wre := getN a (o+7), wim := getN a (o+8), ywr := getN a (o+9), ywi := getN a (o+10),
          qre := getN a (o+11), qim := getN a (o+12), yqr := getN a (o+13), yqi := getN a (o+14),
          b0 := parseB9Wit a (o+15), b1 := parseB9Wit a (o+21), b2 := parseB9Wit a (o+27) }
        if !okB9Leaf box c then "0"
        else
          let x2 := kVar P1 c.x2m c.x2r; let s3 := kVar P5 c.s3m c.s3r
          let ze := kVarC c.zerm c.zeim c.zerad
          let x2_3 := kCb x2; let s3_6 := kSq (kCb s3); let a23 := kMul x2_3 s3_6
          let Xi := kMul a23 ze
          if !(x2.ok && s3.ok && ze.ok && Xi.ok) then "0"
          else match kSolveWVieta x2 s3 c.wre c.wim c.ywr c.ywi with
            | none => "0"
            | some W =>
              let ctx := mkXiCtx x2 s3 W Xi
              match kSolveQ0 ctx.M ctx.rqs c.qre c.qim c.yqr c.yqi with
              | none => "0"
              | some Qs0 =>
                let Qs1 := kMulUnit K_OM1_RE K_OM1_IM Qs0
                let Qs2 := kMulUnit K_OM2_RE K_OM2_IM Qs0
                if !(Qs1.ok && Qs2.ok) then "0"
                else match findB9Mode ctx ze Qs0 c.b0, findB9Mode ctx ze Qs1 c.b1, findB9Mode ctx ze Qs2 c.b2 with
                  | some r0, some r1, some r2 => s!"1 {r0} {r1} {r2}"
                  | _, _, _ => "0"
      | "B4_AUTO" =>
        let ub := parseUBase a o
        let k := o + 25
        let c : UCornerBoxCert := {
          base := ub, prm := getN a k, pim := getN a (k+1), prad := getN a (k+2),
          qmode := getN a (k+3), qre := getN a (k+4), qim := getN a (k+5),
          yqr := getN a (k+6), yqi := getN a (k+7), qrad := getN a (k+8),
          m0 := getN a (k+9), m1 := getN a (k+10), m2 := getN a (k+11) }
        if !okB4Leaf box c then "0"
        else match tryEarlyU ub with
          | some em => s!"1 {em} 0 0 0 0 0"
          | none =>
            match buildUCornerStage { ub with emode := 0 } with
            | .earlyOut => "1 0 0 0 0 0 0"
            | .failed => "0"
            | .ready b =>
              let P := kVarC c.prm c.pim c.prad
              if !P.ok then "0"
              else
                let mc := mkUCornerMainCtx b P
                let q1res : Option String :=
                  if c.qrad > 0 && kQ0DiskCheck mc.M mc.rq c.qrad then
                    match findMainMode mc (kDisk c.qrad) c.m0 c.qrad with
                    | some r0 => some s!"1 0 1 {r0} 0 0 {c.qrad}"
                    | none => none
                  else none
                match q1res with
                | some out => out
                | none =>
                  match kSolveQ0 mc.M mc.rq c.qre c.qim c.yqr c.yqi with
                  | none => "0"
                  | some Q0 =>
                    let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                    let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                    let tr := S64 / 20
                    if !(Q1.ok && Q2.ok) then "0"
                    else match findMainMode mc Q0 c.m0 tr, findMainMode mc Q1 c.m1 tr, findMainMode mc Q2 c.m2 tr with
                      | some r0, some r1, some r2 =>
                        let qr := if r0 == 8 || r1 == 8 || r2 == 8 then tr else 0
                        s!"1 0 0 {r0} {r1} {r2} {qr}"
                      | _, _, _ => "0"
      | "B7C_AUTO" =>
        let ub := parseUBase a o
        let k := o + 25
        let c : PiUBoxCert := {
          base := ub, pirm := getN a k, piim := getN a (k+1), pirad := getN a (k+2),
          qmode := getN a (k+3), qre := getN a (k+4), qim := getN a (k+5),
          yqr := getN a (k+6), yqi := getN a (k+7), qrad := getN a (k+8),
          m0 := getN a (k+9), m1 := getN a (k+10), m2 := getN a (k+11) }
        if !okB7cLeaf box c then "0"
        else match tryEarlyU ub with
          | some em => s!"1 {em} 0 0 0 0"
          | none =>
            match buildUCornerStage { ub with emode := 0 } with
            | .earlyOut => "1 0 0 0 0 0"
            | .failed => "0"
            | .ready b =>
              let Pi := kVarC c.pirm c.piim c.pirad
              if !Pi.ok then "0"
              else
                let pc := mkPiCtxFromU b Pi
                if c.qrad > 0 && checkPiQStage pc 1 c.qre c.qim c.yqr c.yqi c.qrad 0 0 0 then "1 0 1 0 0 0"
                else match kSolveQ0 pc.M pc.rqs c.qre c.qim c.yqr c.yqi with
                  | none => "0"
                  | some Qs0 =>
                    let Qs1 := kMulUnit K_OM1_RE K_OM1_IM Qs0
                    let Qs2 := kMulUnit K_OM2_RE K_OM2_IM Qs0
                    if !(Qs1.ok && Qs2.ok) then "0"
                    else match findPiMode pc Qs0 c.m0, findPiMode pc Qs1 c.m1, findPiMode pc Qs2 c.m2 with
                      | some r0, some r1, some r2 => s!"1 0 0 {r0} {r1} {r2}"
                      | _, _, _ => "0"
      | "B7C_INVP_AUTO" =>
        let ub := parseUBase a o
        let k := o + 25
        let c : PiUInvPBoxCert := {
          base := ub, pirm := getN a k, piim := getN a (k+1), pirad := getN a (k+2),
          pre := getN a (k+3), pim := getN a (k+4), ypr := getN a (k+5), ypi := getN a (k+6),
          qmode := getN a (k+7), qre := getN a (k+8), qim := getN a (k+9),
          yqr := getN a (k+10), yqi := getN a (k+11), qrad := getN a (k+12),
          m0 := getN a (k+13), m1 := getN a (k+14), m2 := getN a (k+15) }
        if !okB7cInvPLeaf box c then "0"
        else
          let Pi := kVarC c.pirm c.piim c.pirad
          if !Pi.ok then "0"
          else match tryEarlyU ub with
            | some em => s!"1 {em} 0 0 0 0 0"
            | none =>
              match buildUCornerStage { ub with emode := 0 } with
              | .earlyOut => "1 0 0 0 0 0 0"
              | .failed => "0"
              | .ready b =>
                match kInv Pi c.pre c.pim c.ypr c.ypi with
                | none => "0"
                | some P =>
                  let mc := mkUCornerMainCtx b P
                  let q1res : Option String :=
                    if c.qrad > 0 && kQ0DiskCheck mc.M mc.rq c.qrad then
                      match findMainMode mc (kDisk c.qrad) c.m0 c.qrad with
                      | some r0 => some s!"1 0 1 {r0} 0 0 {c.qrad}"
                      | none => none
                    else none
                  match q1res with
                  | some out => out
                  | none =>
                    match kSolveQ0 mc.M mc.rq c.qre c.qim c.yqr c.yqi with
                    | none => "0"
                    | some Q0 =>
                      let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                      let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                      let tr := S64 / 20
                      if !(Q1.ok && Q2.ok) then "0"
                      else match findMainMode mc Q0 c.m0 tr, findMainMode mc Q1 c.m1 tr, findMainMode mc Q2 c.m2 tr with
                        | some r0, some r1, some r2 =>
                          let qr := if r0 == 8 || r1 == 8 || r2 == 8 then tr else 0
                          s!"1 0 0 {r0} {r1} {r2} {qr}"
                        | _, _, _ => "0"
      | "B7BULK_AUTO" =>
        let c : XiBoxCert := {
          x2m := getN a o, x2r := getN a (o+1), s3m := getN a (o+2), s3r := getN a (o+3),
          xirm := getN a (o+4), xiim := getN a (o+5), xirad := getN a (o+6),
          wre := getN a (o+7), wim := getN a (o+8), ywr := getN a (o+9), ywi := getN a (o+10),
          qmode := getN a (o+11), qsrad := getN a (o+12),
          qre := getN a (o+13), qim := getN a (o+14), yqr := getN a (o+15), yqi := getN a (o+16),
          m0 := getN a (o+17), m1 := getN a (o+18), m2 := getN a (o+19),
          pre := getN a (o+20), pim := getN a (o+21), ypr := getN a (o+22), ypi := getN a (o+23),
          trad := getN a (o+24) }
        if !okB7BulkLeaf box c then "0"
        else
          let x2 := kVar P1 c.x2m c.x2r; let s3 := kVar P5 c.s3m c.s3r
          let Xi := kVarC c.xirm c.xiim c.xirad
          if !(x2.ok && s3.ok && Xi.ok) then "0"
          else match kSolveWVieta x2 s3 c.wre c.wim c.ywr c.ywi with
            | none => "0"
            | some W =>
              if c.qsrad > 0 && checkXiQStage x2 s3 W Xi { c with qmode := 1 } then "1 1 0 0 0"
              else
                let xc := mkXiCtx x2 s3 W Xi
                let try0 : Option String :=
                  match kSolveQ0 xc.M xc.rqs c.qre c.qim c.yqr c.yqi with
                  | none => none
                  | some Qs0 =>
                    let Qs1 := kMulUnit K_OM1_RE K_OM1_IM Qs0
                    let Qs2 := kMulUnit K_OM2_RE K_OM2_IM Qs0
                    if !(Qs1.ok && Qs2.ok) then none
                    else match findXiMode xc Qs0 c.m0, findXiMode xc Qs1 c.m1, findXiMode xc Qs2 c.m2 with
                      | some r0, some r1, some r2 => some s!"1 0 {r0} {r1} {r2}"
                      | _, _, _ => none
                match try0 with
                | some s => s
                | none =>
                  if c.qmode == 2 then
                    let s3Xi := kMul s3 Xi
                    match kInv s3Xi c.pre c.pim c.ypr c.ypi with
                    | none => "0"
                    | some P =>
                      let mc := mkMainCtx x2 s3 W P
                      match kSolveQ0 mc.M mc.rq c.qre c.qim c.yqr c.yqi with
                      | none => "0"
                      | some Q0 =>
                        let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                        let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                        let tr := S64 / 20
                        if !(Q1.ok && Q2.ok) then "0"
                        else match findMainMode mc Q0 c.m0 tr, findMainMode mc Q1 c.m1 tr, findMainMode mc Q2 c.m2 tr with
                          | some r0, some r1, some r2 =>
                            let qtr := if r0 == 8 || r1 == 8 || r2 == 8 then tr else 0
                            s!"1 2 {r0} {r1} {r2} {qtr}"
                          | _, _, _ => "0"
                  else "0"
      | "B4P1_B12_AUTO" =>
        let ub := parseUBase a o
        let k := o + 25
        let c : B4P1B12BoxCert := {
          base := ub, eprm := getN a k, epim := getN a (k+1), eprad := getN a (k+2),
          dre := getN a (k+3), dim := getN a (k+4), ydr := getN a (k+5), ydi := getN a (k+6),
          m1 := getN a (k+7), m2 := getN a (k+8), trad := getN a (k+9) }
        if !okB4P1B12Leaf box c then "0"
        else match tryEarlyU ub with
          | some em => s!"1 {em} 0 0"
          | none =>
            match buildUCornerStage { ub with emode := 0 } with
            | .earlyOut => "1 0 0 0"
            | .failed => "0"
            | .ready b =>
              let ep := kVarC c.eprm c.epim c.eprad; let P := kAdd kOne ep
              if !(ep.ok && P.ok) then "0"
              else
                let ep2 := kSq ep; let P3m1_e := kAdd kThree (kMul ep (kAdd kThree ep))
                match kSolveDQ_B1 b.M b.s33W P3m1_e ep ep2 c.dre c.dim c.ydr c.ydi with
                | none => "0"
                | some dQ =>
                  let epdQ := kMul ep dQ; let Q0 := kAdd kOne epdQ
                  let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                  let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                  let mc := mkUCornerMainCtx b P
                  if !(epdQ.ok && Q0.ok && Q1.ok && Q2.ok && decide (kHi epdQ <= S64 / 2)) then "0"
                  else match findMainMode mc Q1 c.m1 c.trad, findMainMode mc Q2 c.m2 c.trad with
                    | some r1, some r2 => s!"1 0 {r1} {r2}"
                    | _, _ => "0"
      | "B4P1_OUT_AUTO" =>
        let ub := parseUBase a o
        let k := o + 25
        let b0 := parseB4P1B0 a (k+7)
        let j := k + 32
        let c : B4P1BoxCert := {
          base := ub, eprm := getN a k, epim := getN a (k+1), eprad := getN a (k+2),
          dre := getN a (k+3), dim := getN a (k+4), ydr := getN a (k+5), ydi := getN a (k+6),
          b0 := b0, m1 := getN a j, m2 := getN a (j+1), trad := getN a (j+2) }
        if !okB4P1Leaf box c then "0"
        else match tryEarlyU ub with
          | some em => s!"1 {em} 0 0 0"
          | none =>
            match buildUCornerStage { ub with emode := 0 } with
            | .earlyOut => "1 0 0 0 0"
            | .failed => "0"
            | .ready b =>
              let ep := kVarC c.eprm c.epim c.eprad; let P := kAdd kOne ep
              if !(ep.ok && P.ok) then "0"
              else
                let P2 := kSq P; let P3 := kMul P2 P; let ep2 := kSq ep
                let D12_e := kAdd kTwo ep; let P3m1_e := kAdd kThree (kMul ep (kAdd kThree ep))
                let rq := kAdd kOne (kMul b.s33W P3)
                match kSolveDQ_B1 b.M b.s33W P3m1_e ep ep2 c.dre c.dim c.ydr c.ydi with
                | none => "0"
                | some dQ =>
                  let Q0 := kAdd kOne (kMul ep dQ)
                  let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                  let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                  let mc := mkUCornerMainCtx b P
                  if !(Q0.ok && Q1.ok && Q2.ok) then "0"
                  else
                    if b0.mode >= 4 && b0.mode <= 6 then
                      if checkB4P1Branch0 b ep P P2 P3m1_e D12_e rq dQ Q0 b0 then
                        match findMainMode mc Q1 c.m1 0, findMainMode mc Q2 c.m2 0 with
                        | some r1, some r2 => s!"1 0 {b0.mode} {r1} {r2} 0 0 0 0 0"
                        | _, _ => "0"
                      else "0"
                    else
                      match findFirst [0, 1, 2] (fun bm => checkB4P1Branch0 b ep P P2 P3m1_e D12_e rq dQ Q0 { b0 with mode := bm }) with
                      | none => "0"
                      | some r0 =>
                        match findMainMode mc Q1 c.m1 0, findMainMode mc Q2 c.m2 0 with
                        | some r1, some r2 => s!"1 0 {r0} {r1} {r2} 0 0 0 0 0"
                        | _, _ => "0"
      | "B4_R13S_AUTO" =>
        let ub := parseUBase a o
        let k := o + 25
        let b0 := parseR13SBranch a (k+7)
        let b1 := parseR13SBranch a (k+23)
        let b2 := parseR13SBranch a (k+39)
        let c : B4R13SBoxCert := {
          base := ub, prm := getN a k, pim := getN a (k+1), prad := getN a (k+2),
          qre := getN a (k+3), qim := getN a (k+4), yqr := getN a (k+5), yqi := getN a (k+6),
          b0 := b0, b1 := b1, b2 := b2 }
        if !okB4R13SLeaf box c then "0"
        else match tryEarlyU ub with
          | some em => s!"1 {em} 0 0 0 0 0 0 0 0 0 0 0 0"
          | none =>
            let P := kVarC c.prm c.pim c.prad
            if !P.ok then "0"
            else match buildUCornerStage { ub with emode := 0 } with
              | .earlyOut => "1 0 0 0 0 0 0 0 0 0 0 0 0 0"
              | .failed => "0"
              | .ready b =>
                let mc := mkUCornerMainCtx b P
                match kSolveQ0 mc.M mc.rq c.qre c.qim c.yqr c.yqi with
                | none => "0"
                | some Q0 =>
                  let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                  let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                  if !(Q1.ok && Q2.ok) then "0"
                  else match findR13SBranchMode mc Q0 b0, findR13SBranchMode mc Q1 b1, findR13SBranchMode mc Q2 b2 with
                    | some (m0,t0,a0,c0), some (m1,t1,a1,c1), some (m2,t2,a2,c2) =>
                      s!"1 0 {m0} {t0} {a0} {c0} {m1} {t1} {a1} {c1} {m2} {t2} {a2} {c2}"
                    | _, _, _ => "0"
      | "B7BULK_R13S_AUTO" =>
        let k := o
        let b0 := parseR13SBranch a (k+19)
        let b1 := parseR13SBranch a (k+35)
        let b2 := parseR13SBranch a (k+51)
        let c : B7BulkR13SBoxCert := {
          x2m := getN a k, x2r := getN a (k+1), s3m := getN a (k+2), s3r := getN a (k+3),
          xirm := getN a (k+4), xiim := getN a (k+5), xirad := getN a (k+6),
          wre := getN a (k+7), wim := getN a (k+8), ywr := getN a (k+9), ywi := getN a (k+10),
          pre := getN a (k+11), pim := getN a (k+12), ypr := getN a (k+13), ypi := getN a (k+14),
          qre := getN a (k+15), qim := getN a (k+16), yqr := getN a (k+17), yqi := getN a (k+18),
          b0 := b0, b1 := b1, b2 := b2 }
        if !okB7BulkR13SLeaf box c then "0"
        else
          let x2 := kVar P1 c.x2m c.x2r
          let s3 := kVar P5 c.s3m c.s3r
          let Xi := kVarC c.xirm c.xiim c.xirad
          if !(x2.ok && s3.ok && Xi.ok) then "0"
          else match kSolveWVieta x2 s3 c.wre c.wim c.ywr c.ywi with
            | none => "0"
            | some W =>
              let s3Xi := kMul s3 Xi
              if !s3Xi.ok then "0"
              else match kInv s3Xi c.pre c.pim c.ypr c.ypi with
                | none => "0"
                | some P =>
                  let mc := mkMainCtx x2 s3 W P
                  match kSolveQ0 mc.M mc.rq c.qre c.qim c.yqr c.yqi with
                  | none => "0"
                  | some Q0 =>
                    let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                    let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                    if !(Q1.ok && Q2.ok) then "0"
                    else match findR13SBranchMode mc Q0 b0, findR13SBranchMode mc Q1 b1, findR13SBranchMode mc Q2 b2 with
                      | some (m0,t0,a0,c0), some (m1,t1,a1,c1), some (m2,t2,a2,c2) =>
                        s!"1 0 {m0} {t0} {a0} {c0} {m1} {t1} {a1} {c1} {m2} {t2} {a2} {c2}"
                      | _, _, _ => "0"
      | "B7C_R13S_AUTO" =>
        let ub := parseUBase a o
        let k := o + 25
        let b0 := parseR13SBranch a (k+11)
        let b1 := parseR13SBranch a (k+27)
        let b2 := parseR13SBranch a (k+43)
        let c : B7cR13SBoxCert := {
          base := ub, pirm := getN a k, piim := getN a (k+1), pirad := getN a (k+2),
          pre := getN a (k+3), pim := getN a (k+4), ypr := getN a (k+5), ypi := getN a (k+6),
          qre := getN a (k+7), qim := getN a (k+8), yqr := getN a (k+9), yqi := getN a (k+10),
          b0 := b0, b1 := b1, b2 := b2 }
        if !okB7cR13SLeaf box c then "0"
        else match tryEarlyU ub with
          | some em => s!"1 {em} 0 0 0 0 0 0 0 0 0 0 0 0"
          | none =>
            let Pi := kVarC c.pirm c.piim c.pirad
            if !Pi.ok then "0"
            else match buildUCornerStage { ub with emode := 0 } with
              | .earlyOut => "1 0 0 0 0 0 0 0 0 0 0 0 0 0"
              | .failed => "0"
              | .ready b =>
                match kInv Pi c.pre c.pim c.ypr c.ypi with
                | none => "0"
                | some P =>
                  let mc := mkUCornerMainCtx b P
                  match kSolveQ0 mc.M mc.rq c.qre c.qim c.yqr c.yqi with
                  | none => "0"
                  | some Q0 =>
                    let Q1 := kMulUnit K_OM1_RE K_OM1_IM Q0
                    let Q2 := kMulUnit K_OM2_RE K_OM2_IM Q0
                    if !(Q1.ok && Q2.ok) then "0"
                    else match findR13SBranchMode mc Q0 b0, findR13SBranchMode mc Q1 b1, findR13SBranchMode mc Q2 b2 with
                      | some (m0,t0,a0,c0), some (m1,t1,a1,c1), some (m2,t2,a2,c2) =>
                        s!"1 0 {m0} {t0} {a0} {c0} {m1} {t1} {a1} {c1} {m2} {t2} {a2} {c2}"
                      | _, _, _ => "0"
      | _ => "0"

def main (args : List String) : IO Unit := do
  let content <- match args with
    | [path] => IO.FS.readFile path
    | _ => do
      let stdin <- IO.getStdin
      stdin.readToEnd
  let stdout <- IO.getStdout
  for l in content.splitOn "\n" do
    if !(l.replace "\r" "").isEmpty then
      stdout.putStr (evalLine l ++ "\n")

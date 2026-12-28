import PTMCore_v1

set_option autoImplicit false

/-!
# PTM kills and class disjointness (`PTMKill_v1.lean`)

Computational checks on top of `PTMCore_v1`.
* `dig0`: the constant coefficient of a packed component; `loOk x l`: the certified lower bound `|f| ≥ l / 2^SC`
  on the polydisc (`(l + R)^2 ≤ re0^2 + im0^2`, `R` = l1 of the other coefficients plus `e`); `imGt x T`:
  `|Im f| > T / 2^SC` at REAL base points; `hiV x`: exact `l1 + e`.
* `killCheck`: the five `CHTail.KillFormsV1.KillAt` tests on the outputs `A1, M5x, L0x, num` of a kill program
  evaluated over the tube (fibre inputs = centres with remainders = radii).
* `disjCheck`: class disjointness, one separating coordinate per pair: `|c_i k - c_j k| > r_i k + r_j k`.
-/

noncomputable section

namespace PTM

open PT

/-- conjugate coefficients (sound at real base points only) -/
def conjR (x : CM) : CM := ⟨x.re, ineg x.im, x.L, x.e⟩

/-- constant digit of a packed component with balanced digits -/
def dig0 (ly : Lay) (P : Int) : Int :=
  isub (imodN (iadd P (Int.ofNat ly.HALF)) (Nat.shiftLeft 1 ly.s)) (Int.ofNat ly.HALF)

/-- `l1 + e` with the exact l1; guard `L < 2^(s-1)` -/
def hiV (ly : Lay) (x : CM) : Nat := Nat.add (Nat.add (l1N ly x.re) (l1N ly x.im)) x.e

/-- `|f z| ≥ l / 2^SC` on the polydisc: `(l + R)^2 ≤ re0^2 + im0^2` with `R = l1 - |re0| - |im0| + e` -/
def loOk (ly : Lay) (x : CM) (l : Nat) : Bool :=
  let r0 := natAbsI (dig0 ly x.re)
  let i0 := natAbsI (dig0 ly x.im)
  let R := Nat.add (Nat.sub (Nat.add (l1N ly x.re) (l1N ly x.im)) (Nat.add r0 i0)) x.e
  let t := Nat.add l R
  and (Nat.blt x.L ly.HALF) (Nat.ble (Nat.mul t t) (Nat.add (Nat.mul r0 r0) (Nat.mul i0 i0)))

/-- `|Im f| > T / 2^SC` at real base points: `|im0| > (l1(im) - |im0|) + e + T` -/
def imGt (ly : Lay) (x : CM) (T : Nat) : Bool :=
  let i0 := natAbsI (dig0 ly x.im)
  and (Nat.blt x.L ly.HALF) (Nat.blt (Nat.add (Nat.add (Nat.sub (l1N ly x.im) i0) x.e) T) i0)

/-- certified lower bounds and the test number for one kill -/
structure KData where
  test : Nat
  lM5 : Nat
  lL0 : Nat
  lNum : Nat
deriving DecidableEq, Repr

/-- the five KillAt tests on `A1, M5x, L0x, num`; `dU ≥ delta 2^SC` -/
def killTest (ly : Lay) (dU : Nat) (A1 M5 L0 Nm : CM) (k : KData) : Bool :=
  match k.test with
  | 1 => and (loOk ly A1 1) (imGt ly M5 0)
  | 2 => and (loOk ly A1 1) (and (loOk ly M5 k.lM5) (Nat.ble dU (Nat.mul 9 k.lM5)))
  | 3 => let p := mul ly Nm (conjR L0); and p.2 (imGt ly p.1 0)
  | 4 => and (Nat.blt Nm.L ly.HALF) (and (loOk ly L0 k.lL0) (Nat.blt (hiV ly Nm) (Nat.mul 9 k.lL0)))
  | 5 => and (loOk ly A1 1) (and (Nat.blt 0 k.lL0) (and (loOk ly L0 k.lL0) (and (loOk ly M5 k.lM5)
      (and (loOk ly Nm k.lNum) (Nat.ble (Nat.mul dU (hiV ly L0)) (Nat.mul k.lM5 k.lNum))))))
  | _ => false

/-- kill check of one tube: program `KP` with outputs `KO = [A1, M5x, L0x, num]` over the tube -/
def killCheck (ly : Lay) (dU : Nat) (KP : List Node) (KO : List Nat) (cenD : List (Int × Int)) (rad : List Nat)
    (pins : List CM) (seedD : List (Int × Int)) (k : KData) : Bool :=
  let cen := mkAll ly cenD
  let seeds := mkAll ly seedD
  let r := evalP ly KP (List.zipWith adde cen.1 rad) pins seeds.1
  and (Nat.beq KO.length 4) (and (Nat.beq rad.length cenD.length) (and cen.2 (and seeds.2 (and r.2
    (killTest ly dU (nodeAt r.1 (KO.getD 0 0)) (nodeAt r.1 (KO.getD 1 0)) (nodeAt r.1 (KO.getD 2 0))
      (nodeAt r.1 (KO.getD 3 0)) k)))))

/-- `|f| > T / 2^SC` on the polydisc from the constant term (squares, no root) -/
def loGt (ly : Lay) (x : CM) (T : Nat) : Bool := loOk ly x (Nat.succ T)

/-- class disjointness: for each pair `(i, j, k)` the coordinate-`k` enclosures of classes `i` and `j` are apart -/
def disjCheck (ly : Lay) (cens : List (List (Int × Int))) (rads : List (List Nat)) (pairs : List (Nat × Nat × Nat)) :
    Bool :=
  pairs.all (fun p =>
    let ci := (cens.getD p.1 []).getD p.2.2 (0, 0)
    let cj := (cens.getD p.2.1 []).getD p.2.2 (0, 0)
    let a := mk ly ci.1 ci.2
    let b := mk ly cj.1 cj.2
    and a.2 (and b.2 (loGt ly (sub a.1 b.1)
      (Nat.add ((rads.getD p.1 []).getD p.2.2 0) ((rads.getD p.2.1 []).getD p.2.2 0)))))

end PTM

import PTCore_v1

set_option autoImplicit false

/-!
# PTM core: packed complex Taylor models on a polydisc (`PTMCore_v1.lean`)

Computational definitions of the PTM checker, mirrored integer for integer by a second program. Core Lean only:
the kernel evaluates these definitions in `decide +kernel` leaves. Int work uses the recursor operations of
`PTCore_v1` (`iadd`, `isub`, `imul`, `ineg`, `toN`, `ile`), Nat work the GMP-backed primitives.

A complex model `⟨re, im, L, e⟩` in `n` base variables on the polydisc `|z_i| ≤ 1`: `re` and `im` pack the real and
imaginary parts of the coefficients `c a` (total degree `≤ d`) as `∑ c a * 2 ^ (s * idx a)` with
`idx a = ∑ a_i D ^ i`, `D = 2 d + 1`; the polynomial is `∑ c a z ^ a / 2 ^ SC`; `L ≥ ∑ (|Re c a| + |Im c a|)`;
`e` bounds the remainder in units `2 ^ -SC`. Every operation that needs a guard returns `(model, ok)`.
-/

noncomputable section

namespace PTM

open PT

/-- `Int.natAbs` by recursion (kernel friendly). -/
def natAbsI (a : Int) : Nat :=
  Int.rec (motive := fun _ => Nat) (fun m => m) (fun m => Nat.succ m) a

/-- `⌈z / 2 ^ k⌉`. -/
def cdivN (z k : Nat) : Nat := Nat.shiftRight (Nat.add z (Nat.sub (Nat.shiftLeft 1 k) 1)) k

/-- Packed layout: `n` variables, kept total degree `d`, scale `2 ^ SC`, slot width `s`, and the slot constants.
`layOK` checks every constant against its definition. -/
structure Lay where
  n : Nat
  d : Nat
  SC : Nat
  s : Nat
  NK : Nat
  NKpos : Nat
  NFpos : Nat
  VSH : List Nat
  ONE : Nat
  HALF : Nat
  MS : Nat
  TOPK : Nat
  ONESF : Nat
  BIASF : Nat
  ONESK : Nat
  BIASKF : Nat
  KEEPF : Nat
  BIASK : Nat
  KEEPALL : Nat
  HIGH : Nat
  BAD : Nat

/-- Complex model. -/
structure CM where
  re : Int
  im : Int
  L : Nat
  e : Nat
deriving DecidableEq, Repr

def zero : CM := ⟨0, 0, 0, 0⟩

/-- the constant `(a + b i) / 2 ^ SC` -/
def cst (a b : Int) : CM := ⟨a, b, Nat.add (natAbsI a) (natAbsI b), 0⟩

/-- the base variable `z_i` -/
def bvar (ly : Lay) (i : Nat) : CM := ⟨Int.ofNat (Nat.shiftLeft ly.ONE (ly.VSH.getD i 0)), 0, ly.ONE, 0⟩

def add (x y : CM) : CM := ⟨iadd x.re y.re, iadd x.im y.im, Nat.add x.L y.L, Nat.add x.e y.e⟩
def sub (x y : CM) : CM := ⟨isub x.re y.re, isub x.im y.im, Nat.add x.L y.L, Nat.add x.e y.e⟩
def neg (x : CM) : CM := ⟨ineg x.re, ineg x.im, x.L, x.e⟩
def smul (k : Int) (x : CM) : CM := ⟨imul k x.re, imul k x.im, Nat.mul (natAbsI k) x.L, Nat.mul (natAbsI k) x.e⟩
def adde (x : CM) (r : Nat) : CM := ⟨x.re, x.im, x.L, Nat.add x.e r⟩
/-- `sup |f| ≤ hi / 2 ^ SC` -/
def hi (x : CM) : Nat := Nat.add x.L x.e

/-- result of `part`: floored kept digits, l1 of the kept digits, l1 of the dropped digits -/
structure PartR where
  P : Int
  ks : Nat
  drop : Nat

/-- one exact product `x` at scale `2 ^ (2 SC)` with balanced digits on the product grid -/
def part (ly : Lay) (x : Int) : PartR :=
  let q := toN (iadd x (Int.ofNat ly.BIASF))
  let A := absDig q (Nat.sub ly.s 1) ly.ONESF ly.BIASF
  ⟨isub (Int.ofNat (Nat.land (Nat.shiftRight q ly.SC) ly.KEEPF)) (Int.ofNat ly.BIASK),
    Nat.mod (Nat.land A ly.KEEPALL) ly.MS, Nat.mod (Nat.land A ly.HIGH) ly.MS⟩

/-- product (Karatsuba: three exact packed products, one `part` per component); guard `(La+1)(Lb+1) < 2^(s-1)` -/
def mul (ly : Lay) (a b : CM) : CM × Bool :=
  let k1 := imul b.re (iadd a.re a.im)
  let k2 := imul a.re (isub b.im b.re)
  let k3 := imul a.im (iadd b.re b.im)
  let pr := part ly (isub k1 k3)
  let pi := part ly (iadd k1 k2)
  let T := Nat.add (Nat.mul a.e (Nat.add b.L b.e)) (Nat.mul b.e a.L)
  let nk2 := Nat.add ly.NK ly.NK
  (⟨pr.P, pi.P, Nat.add (cdivN (Nat.add pr.ks pi.ks) ly.SC) nk2,
      Nat.add (cdivN (Nat.add (Nat.add pr.drop pi.drop) T) ly.SC) nk2⟩,
    Nat.blt (Nat.mul (Nat.succ a.L) (Nat.succ b.L)) ly.HALF)

/-- exact l1 of the digits of a packed component (balanced digits on the kept range) -/
def l1N (ly : Lay) (P : Int) : Nat :=
  Nat.mod (absDig (toN (iadd P (Int.ofNat ly.BIASKF))) (Nat.sub ly.s 1) ly.ONESK ly.BIASKF) ly.MS

/-- recompute `L` exactly; the guard `L < 2^(s-1)` makes every digit balanced -/
def norm (ly : Lay) (x : CM) : CM × Bool :=
  (⟨x.re, x.im, Nat.add (l1N ly x.re) (l1N ly x.im), x.e⟩, Nat.blt x.L ly.HALF)

/-- data layout check of one packed component -/
def mkOk1 (ly : Lay) (P : Int) : Bool :=
  let qi := iadd P (Int.ofNat ly.BIASKF)
  let q := toN qi
  and (ile 0 qi) (and (Nat.beq (Nat.shiftRight q ly.TOPK) 0)
    (Nat.beq (Nat.land (absDig q (Nat.sub ly.s 1) ly.ONESK ly.BIASKF) ly.BAD) 0))

/-- a data model: layout checked, `L` exact, `e = 0` -/
def mk (ly : Lay) (re im : Int) : CM × Bool :=
  (⟨re, im, Nat.add (l1N ly re) (l1N ly im), 0⟩, and (mkOk1 ly re) (mkOk1 ly im))

/-- `1 / f` from the data seed `r` (`e = 0`): `sigma = hi (norm (1 - p r)) < 2 ^ SC` -/
def rcp (ly : Lay) (a r : CM) : CM × Bool :=
  let pm := mul ly a r
  let sn := norm ly (sub (cst (Int.ofNat ly.ONE) 0) pm.1)
  let sig := hi sn.1
  let den := Nat.sub ly.ONE sig
  (⟨r.re, r.im, r.L, Nat.div (Nat.sub (Nat.add (Nat.mul r.L sig) den) 1) den⟩,
    and pm.2 (and sn.2 (and (Nat.blt sig ly.ONE) (Nat.beq r.e 0))))

/-! ## Term programs -/

/-- program node; `x y` are back-references (`1` = previous node), `r` indexes the seed list -/
inductive Node where
  | bv (i : Nat)
  | fv (j : Nat)
  | pv (k : Nat)
  | cst (a b : Int)
  | add (x y : Nat)
  | sub (x y : Nat)
  | neg (x : Nat)
  | mul (x y : Nat)
  | smul (k : Int) (x : Nat)
  | rcp (x r : Nat)
  | norm (x : Nat)
deriving DecidableEq, Repr

/-- back-reference into the newest-first result list -/
def getB (l : List CM) (x : Nat) : CM := l.getD (Nat.sub x 1) zero

def step (ly : Lay) (fins pins seeds : List CM) (acc : List CM × Bool) : Node → List CM × Bool
  | .bv i => (bvar ly i :: acc.1, acc.2)
  | .fv j => (fins.getD j zero :: acc.1, acc.2)
  | .pv k => (pins.getD k zero :: acc.1, acc.2)
  | .cst a b => (PTM.cst a b :: acc.1, acc.2)
  | .add x y => (PTM.add (getB acc.1 x) (getB acc.1 y) :: acc.1, acc.2)
  | .sub x y => (PTM.sub (getB acc.1 x) (getB acc.1 y) :: acc.1, acc.2)
  | .neg x => (PTM.neg (getB acc.1 x) :: acc.1, acc.2)
  | .mul x y =>
      let r := PTM.mul ly (getB acc.1 x) (getB acc.1 y)
      (r.1 :: acc.1, and acc.2 r.2)
  | .smul k x => (PTM.smul k (getB acc.1 x) :: acc.1, acc.2)
  | .rcp x r =>
      let q := PTM.rcp ly (getB acc.1 x) (seeds.getD r zero)
      (q.1 :: acc.1, and acc.2 q.2)
  | .norm x =>
      let q := PTM.norm ly (getB acc.1 x)
      (q.1 :: acc.1, and acc.2 q.2)

/-- evaluate a program: results newest first, and the AND of all guards -/
def evalP (ly : Lay) (prog : List Node) (fins pins seeds : List CM) : List CM × Bool :=
  prog.foldl (step ly fins pins seeds) ([], true)

/-- node `k` (absolute, `0` = first node) of a newest-first result list -/
def nodeAt (res : List CM) (k : Nat) : CM := res.getD (Nat.sub (Nat.sub res.length 1) k) zero

/-! ## Tube check -/

/-- data models from `(re, im)` pairs -/
def mkAll (ly : Lay) (ds : List (Int × Int)) : List CM × Bool :=
  ds.foldr (fun p acc => let m := mk ly p.1 p.2; (m.1 :: acc.1, and m.2 acc.2)) ([], true)

/-- `∑_j row_j v_j` -/
def dotM (ly : Lay) (row v : List CM) : CM × Bool :=
  (List.zip row v).foldl (fun acc p => let m := mul ly p.1 p.2; (add acc.1 m.1, and acc.2 m.2)) (zero, true)

/-- column `j` of a matrix given by rows -/
def colOf (Jt : List (List CM)) (j : Nat) : List CM := Jt.map (fun row => row.getD j zero)

/-- row `i` of the Krawczyk test: `rho_i 2^SC + ∑_j B_ij r_j < r_i 2^SC` with `rho_i = hi (norm (Y_i Fc))` and
`B_ij = hi (norm (delta_ij - Y_i Jt_.j))` -/
def rowCheck (ly : Lay) (Fc : List CM) (Jt : List (List CM)) (rad : List Nat) (Yi : List CM) (i : Nat) : Bool :=
  let yf := dotM ly Yi Fc
  let rn := norm ly yf.1
  let bs := (List.range rad.length).foldl (fun acc j =>
      let dj := dotM ly Yi (colOf Jt j)
      let mn := norm ly (sub (cond (Nat.beq i j) (cst (Int.ofNat ly.ONE) 0) zero) dj.1)
      (Nat.add acc.1 (Nat.mul (hi mn.1) (rad.getD j 0)), and acc.2 (and dj.2 mn.2))) (0, true)
  and yf.2 (and rn.2 (and bs.2
    (Nat.blt (Nat.add (Nat.mul (hi rn.1) ly.ONE) bs.1) (Nat.mul (rad.getD i 0) ly.ONE))))

/-- shapes: `n > 0` equations, radii, outputs and preconditioner rows all of length `n` -/
def shapeOK (n : Nat) (Fo : List Nat) (Jo : List (List Nat)) (rad : List Nat) (YD : List (List (Int × Int))) :
    Bool :=
  and (Nat.blt 0 n) (and (Nat.beq Fo.length n) (and (Nat.beq Jo.length n) (and (Nat.beq rad.length n)
    (and (Nat.beq YD.length n) (and (Jo.all (fun r => Nat.beq r.length n))
      (and (YD.all (fun r => Nat.beq r.length n)) (rad.all (fun r => Nat.blt 0 r))))))))

/-- the Krawczyk tube check. `cenD`: centre data, `rad`: radii (units `2^-SC`), `YD`: preconditioner data
(polynomial models), `pins`: parameter models with remainders, `seedD`: reciprocal seeds. -/
def tubeCheck (ly : Lay) (Fp : List Node) (Fo : List Nat) (Jp : List Node) (Jo : List (List Nat))
    (cenD : List (Int × Int)) (rad : List Nat) (YD : List (List (Int × Int))) (pins : List CM)
    (seedD : List (Int × Int)) : Bool :=
  let n := cenD.length
  let cen := mkAll ly cenD
  let seeds := mkAll ly seedD
  let Y := YD.map (mkAll ly)
  let rF := evalP ly Fp cen.1 pins seeds.1
  let Fc := Fo.map (nodeAt rF.1)
  let rJ := evalP ly Jp (List.zipWith adde cen.1 rad) pins seeds.1
  let Jt := Jo.map (fun row => row.map (nodeAt rJ.1))
  and (shapeOK n Fo Jo rad YD) (and cen.2 (and seeds.2 (and (Y.all (fun r => r.2)) (and rF.2 (and rJ.2
    ((List.range n).all (fun i => rowCheck ly Fc Jt rad ((Y.getD i ([], false)).1) i)))))))

/-! ## Layout constants -/

/-- slot indices of the kept monomials (`k` variables left, degree budget `b`, current power `Dp = D ^ i`) -/
def keptIdx (D : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => [0]
  | k + 1, b, Dp => (List.range (b + 1)).flatMap (fun a => (keptIdx D k (b - a) (Dp * D)).map (fun j => j + a * Dp))

/-- `∑_{j ∈ js} v 2 ^ (s j)` for `v < 2 ^ s` and distinct `js` -/
def slots (s : Nat) (js : List Nat) (v : Nat) : Nat := js.foldl (fun acc j => Nat.lor acc (Nat.shiftLeft v (s * j))) 0

/-- every layout constant recomputed from `n d SC s` (badbits = 10) -/
def layOK (ly : Lay) : Bool :=
  let D := 2 * ly.d + 1
  let s := ly.s
  let kept := keptIdx D ly.n ly.d 1
  let ms := 2 ^ s - 1
  let nkpos := kept.foldl max 0 + 1
  let all := List.range ly.NFpos
  let allK := List.range nkpos
  let top := Nat.xor ms (2 ^ (s - 10) - 1)
  [Nat.blt (ly.SC + 10) s, ly.NK == kept.length, ly.NKpos == nkpos, ly.NFpos == D ^ ly.n,
    ly.VSH == (List.range ly.n).map (fun i => s * D ^ i), ly.ONE == 2 ^ ly.SC, ly.HALF == 2 ^ (s - 1),
    ly.MS == ms, ly.TOPK == s * nkpos, ly.ONESF == slots s all 1, ly.BIASF == slots s all (2 ^ (s - 1)),
    ly.ONESK == slots s allK 1, ly.BIASKF == slots s allK (2 ^ (s - 1)),
    ly.KEEPF == slots s kept (2 ^ (s - ly.SC) - 1), ly.BIASK == slots s kept (2 ^ (s - 1 - ly.SC)),
    ly.KEEPALL == slots s kept ms, ly.HIGH == slots s (all.filter (fun j => !kept.contains j)) ms,
    ly.BAD == slots s allK ms - slots s kept (ms - top)].all id

end PTM

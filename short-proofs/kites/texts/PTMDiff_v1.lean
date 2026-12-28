import PTMCore_v1

set_option autoImplicit false

/-!
# PTM forward-mode differentiation of term programs (`PTMDiff_v1.lean`)

`diffP one nf prog` turns a program over `nf` fibre variables into one program that computes every node value and
every nonzero partial derivative in the fibre variables, mirrored node for node by a second program.
Output layout: node 0 is `cst one 0` (the derivative of a fibre variable in its own direction), node 1 is `cst 0 0`
(the zero derivative), then the transformed nodes in input order. Derivative entries are tracked as `Option Nat`
(absolute output positions); `none` is the zero derivative and emits nothing.
Rules: `fv k` has derivative node 0 in direction `k`; `bv`, `pv`, `cst` have none; `add`, `sub`, `neg`, `smul` act
on derivatives; `mul` uses the product rule; `rcp` uses `d (1/f) = -(1/f)^2 df`; `norm` keeps the derivative of its
argument. A per-system theorem `diffP one nf FP = ...` (by decide) ties a Jacobian program to its function program.
-/

noncomputable section

namespace PTM

/-- per input node: absolute output position of the value and the derivative entries -/
structure DEnt where
  v : Nat
  d : List (Option Nat)
deriving DecidableEq, Repr

/-- state: output program (reversed), its length, and the entries of the processed input nodes (newest first) -/
structure DSt where
  out : List Node
  len : Nat
  ents : List DEnt
deriving Repr

def DSt.emit (st : DSt) (t : Node) : DSt := ⟨t :: st.out, st.len + 1, st.ents⟩

/-- back-reference from the next output position to absolute position `p` -/
def DSt.br (st : DSt) (p : Nat) : Nat := st.len - p

def entB (st : DSt) (x : Nat) : DEnt := st.ents.getD (x - 1) ⟨1, []⟩

/-- emit a node built from back-references and return its absolute position -/
def emitN (st : DSt) (t : Node) : DSt × Nat := (st.emit t, st.len)

/-- derivative of a sum-like node in one direction: combine two optional derivatives -/
def dAdd (st : DSt) (a b : Option Nat) : DSt × Option Nat :=
  match a, b with
  | none, none => (st, none)
  | some p, none => (st, some p)
  | none, some q => (st, some q)
  | some p, some q => let r := emitN st (.add (st.br p) (st.br q)); (r.1, some r.2)

def dSub (st : DSt) (a b : Option Nat) : DSt × Option Nat :=
  match a, b with
  | none, none => (st, none)
  | some p, none => (st, some p)
  | none, some q => let r := emitN st (.neg (st.br q)); (r.1, some r.2)
  | some p, some q => let r := emitN st (.sub (st.br p) (st.br q)); (r.1, some r.2)

def dNeg (st : DSt) (a : Option Nat) : DSt × Option Nat :=
  match a with
  | none => (st, none)
  | some p => let r := emitN st (.neg (st.br p)); (r.1, some r.2)

def dSmul (st : DSt) (k : Int) (a : Option Nat) : DSt × Option Nat :=
  match a with
  | none => (st, none)
  | some p => let r := emitN st (.smul k (st.br p)); (r.1, some r.2)

/-- product rule in one direction: `da * vy + vx * db` -/
def dMul (st : DSt) (vx vy : Nat) (a b : Option Nat) : DSt × Option Nat :=
  match a, b with
  | none, none => (st, none)
  | some p, none => let r := emitN st (.mul (st.br p) (st.br vy)); (r.1, some r.2)
  | none, some q => let r := emitN st (.mul (st.br vx) (st.br q)); (r.1, some r.2)
  | some p, some q =>
      let r1 := emitN st (.mul (st.br p) (st.br vy))
      let r2 := emitN r1.1 (.mul (r1.1.br vx) (r1.1.br q))
      let r3 := emitN r2.1 (.add (r2.1.br r1.2) (r2.1.br r2.2))
      (r3.1, some r3.2)

/-- reciprocal rule in one direction: `-(q * da)` with `q = (1/f)^2` at position `qp` -/
def dRcp (st : DSt) (qp : Nat) (a : Option Nat) : DSt × Option Nat :=
  match a with
  | none => (st, none)
  | some p =>
      let r1 := emitN st (.mul (st.br qp) (st.br p))
      let r2 := emitN r1.1 (.neg (r1.1.br r1.2))
      (r2.1, some r2.2)

/-- map a one-direction rule over all directions, threading the state -/
def dMap (st : DSt) (f : DSt → Nat → DSt × Option Nat) : Nat → Nat → DSt × List (Option Nat)
  | 0, _ => (st, [])
  | k + 1, j => let r := f st j; let rs := dMap r.1 f k (j + 1); (rs.1, r.2 :: rs.2)

def dGet (e : DEnt) (j : Nat) : Option Nat := e.d.getD j none

/-- process one input node -/
def dStep (nf : Nat) (st : DSt) : Node → DSt
  | .fv k =>
      let r := emitN st (.fv k)
      ⟨r.1.out, r.1.len, ⟨r.2, (List.range nf).map (fun j => if j = k then some 0 else none)⟩ :: st.ents⟩
  | .bv i => let r := emitN st (.bv i); ⟨r.1.out, r.1.len, ⟨r.2, List.replicate nf none⟩ :: st.ents⟩
  | .pv k => let r := emitN st (.pv k); ⟨r.1.out, r.1.len, ⟨r.2, List.replicate nf none⟩ :: st.ents⟩
  | .cst a b => let r := emitN st (.cst a b); ⟨r.1.out, r.1.len, ⟨r.2, List.replicate nf none⟩ :: st.ents⟩
  | .add x y =>
      let ex := entB st x
      let ey := entB st y
      let r := emitN st (.add (st.br ex.v) (st.br ey.v))
      let ds := dMap r.1 (fun s j => dAdd s (dGet ex j) (dGet ey j)) nf 0
      ⟨ds.1.out, ds.1.len, ⟨r.2, ds.2⟩ :: st.ents⟩
  | .sub x y =>
      let ex := entB st x
      let ey := entB st y
      let r := emitN st (.sub (st.br ex.v) (st.br ey.v))
      let ds := dMap r.1 (fun s j => dSub s (dGet ex j) (dGet ey j)) nf 0
      ⟨ds.1.out, ds.1.len, ⟨r.2, ds.2⟩ :: st.ents⟩
  | .neg x =>
      let ex := entB st x
      let r := emitN st (.neg (st.br ex.v))
      let ds := dMap r.1 (fun s j => dNeg s (dGet ex j)) nf 0
      ⟨ds.1.out, ds.1.len, ⟨r.2, ds.2⟩ :: st.ents⟩
  | .smul k x =>
      let ex := entB st x
      let r := emitN st (.smul k (st.br ex.v))
      let ds := dMap r.1 (fun s j => dSmul s k (dGet ex j)) nf 0
      ⟨ds.1.out, ds.1.len, ⟨r.2, ds.2⟩ :: st.ents⟩
  | .mul x y =>
      let ex := entB st x
      let ey := entB st y
      let r := emitN st (.mul (st.br ex.v) (st.br ey.v))
      let ds := dMap r.1 (fun s j => dMul s ex.v ey.v (dGet ex j) (dGet ey j)) nf 0
      ⟨ds.1.out, ds.1.len, ⟨r.2, ds.2⟩ :: st.ents⟩
  | .rcp x rr =>
      let ex := entB st x
      let r := emitN st (.rcp (st.br ex.v) rr)
      let q := emitN r.1 (.mul 1 1)
      let ds := dMap q.1 (fun s j => dRcp s q.2 (dGet ex j)) nf 0
      ⟨ds.1.out, ds.1.len, ⟨r.2, ds.2⟩ :: st.ents⟩
  | .norm x =>
      let ex := entB st x
      let r := emitN st (.norm (st.br ex.v))
      ⟨r.1.out, r.1.len, ⟨r.2, ex.d⟩ :: st.ents⟩

/-- the differentiated program, and the entries of every input node (in input order) -/
def diffP (one : Int) (nf : Nat) (prog : List Node) : List Node × List DEnt :=
  let st0 : DSt := ⟨[.cst 0 0, .cst one 0], 2, []⟩
  let st := prog.foldl (dStep nf) st0
  (st.out.reverse, st.ents.reverse)

/-- Jacobian outputs: entry `(i, j)` is the derivative of output node `Fo i` in direction `j` (node 1 if zero) -/
def jacOut (ents : List DEnt) (Fo : List Nat) (nf : Nat) : List (List Nat) :=
  Fo.map (fun k => (List.range nf).map (fun j => ((ents.getD k ⟨1, []⟩).d.getD j none).getD 1))

/-- value outputs: the output position of input node `Fo i` -/
def valOut (ents : List DEnt) (Fo : List Nat) : List Nat := Fo.map (fun k => (ents.getD k ⟨1, []⟩).v)

end PTM

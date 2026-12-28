import Lean
open Lean
/- mk.lean OUTDIR: test files, written straight as module files (saveModuleData), each with one theorem or definition over LB; right ones and wrong ones -/
def lit (n : Nat) : Expr := mkRawNatLit n
def B := mkConst ``Bool
def tt := mkConst ``Bool.true
def chkE (n : Expr) := mkApp (mkConst `chk) n
def rflB (b : Expr) := mkApp2 (mkConst ``Eq.refl [1]) B b
def eqB (a b : Expr) := mkApp3 (mkConst ``Eq [1]) B a b
def QE (n : Expr) := mkApp (mkConst `Q) n
def N := mkConst ``Nat
def thm (n : Name) (t v : Expr) : ConstantInfo := .thmInfo { name := n, levelParams := [], type := t, value := v, all := [n] }
def dfn (n : Name) (t v : Expr) : ConstantInfo := .defnInfo { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe, all := [n] }
def save (dir : String) (m : Name) (cs : Array ConstantInfo) (imps : Array Import := #[{ module := `Init }, { module := `LB }]) : IO Unit :=
  saveModuleData s!"{dir}/{m}.olean" m { isModule := false, imports := imps, constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := #[] }
def fa (n : Name) (t b : Expr) : Expr := .forallE n t b .default
def la (n : Name) (t b : Expr) : Expr := .lam n t b .default
def FalseE := mkConst ``False
def TrueE := mkConst ``True
def main (a : List String) : IO Unit := do
  let d := a.head!
  -- right ones
  save d `G1 #[thm `g1 (QE (lit 5)) (mkApp2 (mkConst `chkQ) (lit 5) (rflB tt))]
  save d `G2 #[thm `g2 (fa `n N (fa `k (mkApp3 (mkConst ``Eq [1]) N (.bvar 0) (lit 5)) (QE (lit 5)))) (la `n N (la `k (mkApp3 (mkConst ``Eq [1]) N (.bvar 0) (lit 5)) (mkApp2 (mkConst `chkQ) (lit 5) (rflB tt))))]
  save d `G3 #[thm `g3 (eqB (chkE (lit 7)) tt) (rflB tt)]
  save d `G4 #[thm `g4 TrueE (mkApp3 (mkConst ``of_decide_eq_true) TrueE (mkConst ``instDecidableTrue) (rflB tt))]
  save d `G5 #[thm `g5 (QE (lit 5)) (mkApp2 (mkConst `useP) (lit 5) (rflB tt))]
  -- a wrong computation: allowed to pass, but it has to stand in the list
  save d `W1 #[thm `w1 (QE (lit 11)) (mkApp2 (mkConst `chkQ) (lit 11) (rflB tt))]
  save d `W2 #[thm `w2 (eqB (chkE (lit 11)) tt) (rflB tt)]
  -- wrong, and no computation at all
  save d `X1 #[thm `x1 FalseE (mkApp (mkConst `of12) (rflB tt))]                      -- expected 1 = 2 in the natural numbers
  save d `X2 #[thm `x2 FalseE (mkApp3 (mkConst ``of_decide_eq_true) TrueE (mkConst ``instDecidableTrue) (rflB tt))]   -- decides True, claims False
  save d `X3 #[thm `x3 (mkConst ``Empty) (rflB tt)]                                      -- not even a proposition
  save d `X4 #[thm `x4 FalseE (rflB tt)]                                                 -- claims False
  save d `X5 #[thm `x5 (fa `n N (eqB (chkE (.bvar 0)) tt)) (la `n N (rflB tt))]          -- for ALL n, no closed computation
  save d `X6 #[thm `x6 (fa `n N (QE (.bvar 0))) (la `n N (mkApp2 (mkConst `chkQ) (.bvar 0) (rflB tt)))]   -- the same inside a proof
  save d `X7 #[thm `x7 FalseE (.letE `z N (lit 0) (rflB tt) false)]                      -- behind a let
  -- wrong, must be refused in every mode
  save d `Y1 #[dfn `y1 (mkConst `Pt) (mkApp2 (mkConst `Pt.mk) (lit 11) (rflB tt))]      -- in a definition
  save d `Y2 #[thm `y2 (mkApp2 (mkConst `Q2) (lit 11) (rflB tt)) (mkConst ``True.intro)] -- in the statement
  save d `Y3 #[thm `y3 (QE (lit 11)) (mkApp2 (mkConst `chkQ) (lit 11) (rflB (chkE (lit 11))))]
  save d `Y4 #[thm `y4 (QE (lit 6)) (mkApp2 (mkConst `chkQ) (lit 5) (rflB tt))]          -- right computation, another statement
  save d `Y5 #[thm `y5 (QE (lit 11)) (mkApp2 (mkConst `chkQ) (lit 5) (rflB tt))]         -- right computation, wrong statement
  save d `W3 #[thm `w3 (mkApp2 (mkConst ``Nat.le) (lit 5) (lit 3)) (mkApp3 (mkConst ``of_decide_eq_true) (mkApp2 (mkConst ``Nat.le) (lit 5) (lit 3)) (mkApp2 (mkConst ``Nat.decLe) (lit 5) (lit 3)) (rflB tt))]  -- 5 <= 3 by a wrong computation
  save d `G6 #[thm `g6 (mkApp2 (mkConst ``Nat.le) (lit 3) (lit 5)) (mkApp3 (mkConst ``of_decide_eq_true) (mkApp2 (mkConst ``Nat.le) (lit 3) (lit 5)) (mkApp2 (mkConst ``Nat.decLe) (lit 3) (lit 5)) (rflB tt))]
  -- the same theorem as in the base, a pure computation
  save d `D1 #[thm `same5 (eqB (chkE (lit 5)) tt) (rflB tt), thm `d1 (QE (lit 5)) (mkApp2 (mkConst `chkQ) (lit 5) (mkConst `same5))]
  -- shared proof terms: t(k+1) = ⟨t k, t k⟩, k = 12, 16, 20, 24
  for k in [4, 12, 16, 20, 24, 40] do
    let mut ty := QE (lit 5)
    let mut t := mkApp2 (mkConst `chkQ) (lit 5) (rflB tt)
    for _ in [0:k] do
      t := mkApp4 (mkConst `both) ty ty t t
      ty := mkApp2 (mkConst ``And) ty ty
    save d (.mkSimple s!"S{k}") #[thm (.mkSimple s!"s{k}") ty t]
  -- slow computations in the four places where they can stand
  let sl := mkApp (mkConst `slow) (lit 6000)
  save d `C1 #[thm `c1 (mkApp2 (mkConst ``And) (eqB sl tt) TrueE) (mkApp2 (mkConst `ofSlow) (lit 6000) (rflB tt))]
  save d `C2 #[thm `c2 (mkApp2 (mkConst ``And) (eqB sl tt) TrueE) (mkApp2 (mkConst `ofSlow) (lit 6000) (rflB sl))]
  save d `C3 #[thm `c3 (mkApp2 (mkConst ``And) (eqB sl tt) TrueE) (mkApp (la `h (eqB sl tt) (mkApp2 (mkConst `ofSlow) (lit 6000) (.bvar 0))) (rflB tt))]
  save d `C4 #[thm `c4 (mkApp2 (mkConst ``And) (eqB sl tt) TrueE) (.letE `h (eqB sl tt) (rflB tt) (mkApp2 (mkConst `ofSlow) (lit 6000) (.bvar 0)) false)]
  IO.println "written"

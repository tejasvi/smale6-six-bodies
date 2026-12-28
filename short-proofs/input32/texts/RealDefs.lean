import LinRows

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # RealDefs (INPUT 32): the real classes (`s_k = t_k`, `mu = 1`), first and second order and T4 in the letters, as definitions (STRIP.md section 10)

All polynomial. `y0 .. y3` with `y_k^2 |N_k| = 1`, `s2, s3 = 1 or -1`, `k = (2 n0)^(1/3) P01 > 0` (so `n = n0 P01^3 = k^3/2`).  First order displacement
`(al, be)`: real, the one of the full proof is one complex number times it; second order `(al2, be2)`: the same with the square of that number.
`T4L = 0` is T4: `coreT4` is a number that is not 0 times `T4L` (compared in numbers with coreT4, ord2Sys and the rows of the full proof). -/

namespace P32L

variable {K : Type*} [Field K]

/-- `M' = R + 1 + l2 + l3` -/
def Pt.Mp (p : Pt K) : K := p.R + 1 + p.l2 + p.l3
/-- `Nb_k`: the numbers `N_k` of the second coordinate, with sign -/
def Pt.nb (p : Pt K) : Fin 4 → K :=
  ![-(1 + p.l2*(1+p.b2) + p.l3*(1+p.b3)), p.R - p.l2*p.b2 - p.l3*p.b3, (p.R - p.l2*p.b2 - p.l3*p.b3) + p.Mp*p.b2, (p.R - p.l2*p.b2 - p.l3*p.b3) + p.Mp*p.b3]

/-- `sum m'_k f_k` -/
def sm (p : Pt K) (f : Fin 4 → K) : K := p.R * f 0 + f 1 + p.l2 * f 2 + p.l3 * f 3
/-- sum over the six pairs with the masses -/
def smp (p : Pt K) (f : Fin 4 → Fin 4 → K) : K :=
  p.R * f 0 1 + p.R * p.l2 * f 0 2 + p.R * p.l3 * f 0 3 + p.l2 * f 1 2 + p.l3 * f 1 3 + p.l2 * p.l3 * f 2 3

/-! the vectors of the roots: `s y`, `s y^3`, `eps s y^3`, `s y^5`, `eps s y^5`, `s y^7`, `eps = (-1, 1, 1, 1)` = sign of `N_k` -/
section
variable (y0 y1 y2 y3 s2 s3 : K)
def w1 : Fin 4 → K := ![y0, y1, s2*y2, s3*y3]
def w3 : Fin 4 → K := ![y0^3, y1^3, s2*y2^3, s3*y3^3]
def e3 : Fin 4 → K := ![-y0^3, y1^3, s2*y2^3, s3*y3^3]
def w5 : Fin 4 → K := ![y0^5, y1^5, s2*y2^5, s3*y3^5]
def e5 : Fin 4 → K := ![-y0^5, y1^5, s2*y2^5, s3*y3^5]
def w7 : Fin 4 → K := ![y0^7, y1^7, s2*y2^7, s3*y3^7]
end

/-! the pairs: `uu = al/a`, `ww = be/b` of the pair -/
section
variable (p : Pt K) (al be al2 be2 : Fin 4 → K) (i j : Fin 4)
def uu (al : Fin 4 → K) : K := (al i - al j) * (p.bb i - p.bb j) * p.xx i j ^ 2
def ww (be : Fin 4 → K) : K := (be i - be j) * (p.aa i - p.aa j) * p.xx i j ^ 2
/-- the pair of T4 -/
def k4 : K :=
  p.xx i j * (3/4 * ((5 * uu p i j al ^ 2 + 2 * uu p i j al * ww p i j be + ww p i j be ^ 2) * uu p i j al2
      + (uu p i j al ^ 2 + 2 * uu p i j al * ww p i j be + 5 * ww p i j be ^ 2) * ww p i j be2)
    - 1/16 * (35 * uu p i j al ^ 4 + 20 * uu p i j al ^ 3 * ww p i j be + 18 * uu p i j al ^ 2 * ww p i j be ^ 2 + 20 * uu p i j al * ww p i j be ^ 3 + 35 * ww p i j be ^ 4))
/-- the sources of the second order, a pair -/
def qz : K := p.xx i j ^ 3 * (p.aa i - p.aa j) * (3/8 * uu p i j al ^ 2 + 3/4 * uu p i j al * ww p i j be + 15/8 * ww p i j be ^ 2)
def qw : K := p.xx i j ^ 3 * (p.bb i - p.bb j) * (15/8 * uu p i j al ^ 2 + 3/4 * uu p i j al * ww p i j be + 3/8 * ww p i j be ^ 2)
end

/-- **T4** in the letters -/
def T4L (p : Pt K) (y0 y1 y2 y3 s2 s3 k : K) (al be al2 be2 : Fin 4 → K) : K :=
  16 * p.R * y0 * sm p (w3 y0 y1 y2 y3 s2 s3)
    + 4 * k^3 * p.L^2 * p.Mp * (2 * sm p (fun i => w1 y0 y1 y2 y3 s2 s3 i * be i) - sm p (fun i => e3 y0 y1 y2 y3 s2 s3 i * al i * p.nb i)
      - 3/4 * k^2 * p.Mp^2 * sm p (fun i => w5 y0 y1 y2 y3 s2 s3 i * al i))
    + k^9 * p.L^4 * p.Mp^4 * (3 * p.Mp^2 * sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * al i * al2 i) - 5/2 * p.Mp^3 * sm p (fun i => w7 y0 y1 y2 y3 s2 s3 i * al i ^ 3)
      - smp p (k4 p al be al2 be2))

/-- the right sides of the second order rows, `i` = body -/
def r2A (p : Pt K) (al be : Fin 4 → K) (i : Fin 4) : K := -∑ j, p.mm j * qz p al be i j
def r2B (p : Pt K) (y0 y1 y2 y3 s2 s3 : K) (al be : Fin 4 → K) (i : Fin 4) : K :=
  -(∑ j, p.mm j * qw p al be i j) + 3/2 * p.Mp * (p.Mp * (e5 y0 y1 y2 y3 s2 s3 i * al i) - sm p (fun j => e5 y0 y1 y2 y3 s2 s3 j * al j))

/-- **first and second order of a real class, with T4** : what `CoreLinkF` gives when `s2 = t2`, `s3 = t3` (gauge `al 0 = 0`, `al2 0 = 0`) -/
structure RealOrd (p : Pt K) (y0 y1 y2 y3 s2 s3 k : K) (al be al2 be2 : Fin 4 → K) : Prop where
  g1 : al 0 = 0
  a1 : sm p al = 0
  b1 : p.L * sm p be = sm p (w3 y0 y1 y2 y3 s2 s3)
  A1 : ∀ i, rowA p al be i = 0
  B1 : ∀ i, rowB p al be i = -∑ j, p.mm j * (w3 y0 y1 y2 y3 s2 s3 i - w3 y0 y1 y2 y3 s2 s3 j)
  H1 : sm p (fun i => w3 y0 y1 y2 y3 s2 s3 i * al i) = 0
  g2 : al2 0 = 0
  a2 : sm p al2 = 0
  b2 : p.L * sm p be2 = -(3/2) * p.Mp * sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * al i)
  A2 : ∀ i, rowA p al2 be2 i = r2A p al be i
  B2 : ∀ i, rowB p al2 be2 i = r2B p y0 y1 y2 y3 s2 s3 al be i
  T4 : T4L p y0 y1 y2 y3 s2 s3 k al be al2 be2 = 0

end P32L

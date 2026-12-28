import KE

set_option autoImplicit false

/-!
# KP.lean (written by a program): the kite program over any numbers

Stages in order: a body, the root free tests, chart 1, the program after the charts (F, K, masses, roots, relation), the masses for large n,
the end of a curve (scaled form, columns, forcings), the charts 3 and 4.
-/

noncomputable section

namespace KS

structure SKit (α : Type) where
  (T s E u v ka B2 B3 d S22 S2 Sq a2 a3 : α)
structure SKitE (α : Type) where
  (R2 L2 R3 L3 et2 et3 : α)

structure SBody (α : Type) where
  (st z q D La w w2 rr iD e ee i : α)
  (J u : α)

def body {α β : Type} (O : Num α β) (s : α) (t : α) : SBody α :=
  bnd (O.mul s t) fun st =>
  bnd (O.mul st t) fun z =>
  bnd (O.nrm (O.add (O.add (O.add (O.num 1 0) (O.smul (-3) t)) (O.smul (-3) z)) (O.mul z t))) fun q =>
  bnd (O.add (O.num 1 0) z) fun D =>
  bnd (O.nrm (O.sub (O.add (O.num 1 0) (O.smul 2 st)) z)) fun La =>
  bnd (O.root 3 q) fun w =>
  bnd (O.mul w w) fun w2 =>
  bnd (O.mul q w2) fun rr =>
  bnd (O.root 1 D) fun iD =>
  bnd (O.mul rr iD) fun e =>
  bnd (O.mul e e) fun ee =>
  bnd (O.smul (-2) (O.mul t ee)) fun i =>
  bnd (O.mul ee La) fun J =>
  bnd (O.mul (O.mul t (O.sub (O.num 3 0) z)) (O.mul w2 w)) fun u =>
  ⟨st, z, q, D, La, w, w2, rr, iD, e, ee, i, J, u⟩

structure SPoly (α : Type) where
  (st z q D La W pj : α)

def poly {α β : Type} (O : Num α β) (s : α) (t : α) : SPoly α :=
  bnd (O.mul s t) fun st =>
  bnd (O.mul st t) fun z =>
  bnd (O.nrm (O.add (O.add (O.add (O.num 1 0) (O.smul (-3) t)) (O.smul (-3) z)) (O.mul z t))) fun q =>
  bnd (O.add (O.num 1 0) z) fun D =>
  bnd (O.nrm (O.sub (O.add (O.num 1 0) (O.smul 2 st)) z)) fun La =>
  bnd (O.mul (O.add (O.num 1 0) s) (O.mul D D)) fun W =>
  bnd (O.nrm (O.add (O.mul (O.mul W W) W) (O.smul (-64) (O.mul (O.mul q q) (O.mul (O.mul La La) La))))) fun pj =>
  ⟨st, z, q, D, La, W, pj⟩

structure SCorn (α : Type) where
  (c : α)

def corn {α β : Type} (O : Num α β) (a : SPoly α) : SCorn α :=
  bnd (O.nrm (O.sub (O.mul (O.num 531441 24) (O.mul a.q a.q)) (O.mul (O.mul a.D a.D) a.D))) fun c =>
  ⟨c⟩

structure SChA (α : Type) where
  (E De ab sab q23 ir dr de dee dt d jt : α)
  (dis c2 c1 c0 di rt ka kan S22 B2 B3 : α)

def chA {α β : Type} (O : Num α β) (s : α) (a : α) (b : α) (c : SBody α) (e : SBody α) : SChA α :=
  bnd (O.add (O.num 1 0) s) fun E =>
  bnd (O.sub b a) fun De =>
  bnd (O.add a b) fun ab =>
  bnd (O.mul s ab) fun sab =>
  bnd (O.nrm (O.sub (O.add (O.add (O.num (-3) 0) (O.smul (-3) sab)) (O.mul sab ab)) (O.mul c.st b))) fun q23 =>
  bnd (O.root 1 (O.nrm (O.add (O.add (O.mul c.rr c.rr) (O.mul c.rr e.rr)) (O.mul e.rr e.rr)))) fun ir =>
  bnd (O.mul q23 ir) fun dr =>
  bnd (O.mul (O.nrm (O.sub (O.mul dr c.D) (O.mul c.rr sab))) (O.mul c.iD e.iD)) fun de =>
  bnd (O.mul de (O.add c.e e.e)) fun dee =>
  bnd (O.nrm (O.add (O.smul 2 e.ee) (O.smul 2 (O.mul a dee)))) fun dt =>
  bnd (O.mul De dt) fun d =>
  bnd (O.nrm (O.sub (O.neg (O.mul dee c.La)) (O.mul e.ee (O.sub (O.smul 2 s) sab)))) fun jt =>
  bnd (O.mul dt (O.add c.i e.i)) fun dis =>
  bnd (O.nrm (O.add (O.smul 4 jt) (O.smul 4 (O.mul E dt)))) fun c2 =>
  bnd (O.nrm (O.add (O.add (O.smul 4 (O.mul jt e.i)) (O.smul (-4) (O.mul e.J dt))) (O.mul E dis))) fun c1 =>
  bnd (O.nrm (O.sub (O.mul jt (O.mul e.i e.i)) (O.mul e.J dis))) fun c0 =>
  bnd (O.nrm (O.add (O.mul c1 c1) (O.smul (-4) (O.mul c2 c0)))) fun di =>
  bnd (O.mul di (O.root 2 di)) fun rt =>
  bnd (O.mul (O.nrm (O.sub rt c1)) (O.root 1 (O.smul 2 c2))) fun ka =>
  bnd (O.nrm ka) fun kan =>
  bnd (O.nrm (O.sub c.J (O.mul E ka))) fun S22 =>
  bnd (O.nrm (O.add c.i (O.smul 2 ka))) fun B2 =>
  bnd (O.nrm (O.add e.i (O.smul 2 ka))) fun B3 =>
  ⟨E, De, ab, sab, q23, ir, dr, de, dee, dt, d, jt, dis, c2, c1, c0, di, rt, ka, kan, S22, B2, B3⟩

structure SPrF (α : Type) where
  (iq K t0 iB2 nu x ga2 g3 om F : α)

def prF {α β : Type} (O : Num α β) (k : SKit α) : SPrF α :=
  bnd (O.root 2 k.ka) fun iq =>
  bnd (O.mul iq iq) fun K =>
  bnd (O.nrm (O.add (O.mul (O.num 1 3) (O.mul K iq)) (O.num (-1) 0))) fun t0 =>
  bnd (O.root 1 k.B2) fun iB2 =>
  bnd (O.mul k.S2 iB2) fun nu =>
  bnd (O.mul iB2 k.d) fun x =>
  bnd (O.mul k.Sq (O.mul x x)) fun ga2 =>
  bnd (O.mul (O.mul k.S2 x) ga2) fun g3 =>
  bnd (O.nrm (O.sub (O.num 1 0) g3)) fun om =>
  bnd (O.nrm (O.sub (O.mul t0 om) (O.mul (O.mul k.u k.v) (O.mul k.E g3)))) fun F =>
  ⟨iq, K, t0, iB2, nu, x, ga2, g3, om, F⟩


def prFn {α β : Type} (O : Num α β) (k : SKit α) : SPrF α :=
  bnd (O.root 2 k.ka) fun iq =>
  bnd (O.mul iq iq) fun K =>
  bnd (O.nrm (O.add (O.neg (O.mul (O.num 1 3) (O.mul K iq))) (O.num (-1) 0))) fun t0 =>
  bnd (O.root 1 k.B2) fun iB2 =>
  bnd (O.mul k.S2 iB2) fun nu =>
  bnd (O.mul iB2 k.d) fun x =>
  bnd (O.mul k.Sq (O.mul x x)) fun ga2 =>
  bnd (O.mul (O.mul k.S2 x) ga2) fun g3 =>
  bnd (O.nrm (O.sub (O.num 1 0) g3)) fun om =>
  bnd (O.nrm (O.sub (O.mul t0 om) (O.mul (O.mul k.u k.v) (O.mul k.E g3)))) fun F =>
  ⟨iq, K, t0, iB2, nu, x, ga2, g3, om, F⟩

structure SPrK (α : Type) where
  (A n2 w rt xi X2 X3 x2 x3 L gd vB : α)
  (kz : α)

def prK {α β : Type} (O : Num α β) (k : SKit α) (f : SPrF α) : SPrK α :=
  bnd (O.mul k.T f.K) fun A =>
  bnd (O.mul k.Sq (O.mul f.iB2 f.iB2)) fun n2 =>
  bnd (O.nrm (O.add (O.mul A A) (O.smul 4 (O.mul f.K n2)))) fun w =>
  bnd (O.mul w (O.root 2 w)) fun rt =>
  bnd (O.mul (O.num 1 1) (O.nrm (O.add A rt))) fun xi =>
  bnd (O.mul xi k.B2) fun X2 =>
  bnd (O.mul xi k.B3) fun X3 =>
  bnd (O.nrm (O.sub X2 k.T)) fun x2 =>
  bnd (O.nrm (O.sub X3 k.T)) fun x3 =>
  bnd (O.mul xi k.d) fun L =>
  bnd (O.mul f.ga2 f.nu) fun gd =>
  bnd (O.mul k.v k.B3) fun vB =>
  bnd (O.nrm (O.sub (O.mul x3 f.om) (O.mul vB (O.mul gd L)))) fun kz =>
  ⟨A, n2, w, rt, xi, X2, X3, x2, x3, L, gd, vB, kz⟩


def prKn {α β : Type} (O : Num α β) (k : SKit α) (f : SPrF α) : SPrK α :=
  bnd (O.mul k.T f.K) fun A =>
  bnd (O.mul k.Sq (O.mul f.iB2 f.iB2)) fun n2 =>
  bnd (O.nrm (O.add (O.mul A A) (O.smul 4 (O.mul f.K n2)))) fun w =>
  bnd (O.mul w (O.root 2 w)) fun rt =>
  bnd (O.smul 2 (O.mul (O.mul f.K n2) (O.root 1 (O.sub rt A)))) fun xi =>
  bnd (O.mul xi k.B2) fun X2 =>
  bnd (O.mul xi k.B3) fun X3 =>
  bnd (O.nrm (O.sub X2 k.T)) fun x2 =>
  bnd (O.nrm (O.sub X3 k.T)) fun x3 =>
  bnd (O.mul xi k.d) fun L =>
  bnd (O.mul f.ga2 f.nu) fun gd =>
  bnd (O.mul k.v k.B3) fun vB =>
  bnd (O.nrm (O.sub (O.mul x3 f.om) (O.mul vB (O.mul gd L)))) fun kz =>
  ⟨A, n2, w, rt, xi, X2, X3, x2, x3, L, gd, vB, kz⟩

structure SPrM (α : Type) where
  (io go m n M z2 z3 nn : α)

def prM {α β : Type} (O : Num α β) (k : SKit α) (f : SPrF α) (j : SPrK α) : SPrM α :=
  bnd (O.root 1 f.om) fun io =>
  bnd (O.mul j.gd io) fun go =>
  bnd (O.smul 2 (O.mul j.vB go)) fun m =>
  bnd (O.smul (-2) (O.mul (O.mul k.u k.B2) go)) fun n =>
  bnd (O.add (O.add (O.num 2 0) m) n) fun M =>
  bnd (O.nrm (O.add (O.smul 2 j.x2) (O.mul n j.L))) fun z2 =>
  bnd (O.nrm (O.sub (O.smul 2 j.x3) (O.mul m j.L))) fun z3 =>
  bnd (O.mul n n) fun nn =>
  ⟨io, go, m, n, M, z2, z3, nn⟩

structure SPrR (α : Type) where
  (c0 h ir rho y2 t2 hq iq0 R J : α)

def prR {α β : Type} (O : Num α β) (j : SPrK α) (a : SPrM α) : SPrR α :=
  bnd (O.nrm (O.add (O.mul a.m j.x2) (O.mul a.n j.x3))) fun c0 =>
  bnd (O.nrm (O.add (O.mul c0 c0) (O.mul a.M a.M))) fun h =>
  bnd (O.root 2 h) fun ir =>
  bnd (O.mul h ir) fun rho =>
  bnd (O.root 2 a.z2) fun y2 =>
  bnd (O.mul a.m y2) fun t2 =>
  bnd (O.mul (O.num 1 1) (O.nrm (O.add rho c0))) fun hq =>
  bnd (O.root 2 hq) fun iq0 =>
  bnd (O.mul (O.mul a.M iq0) ir) fun R =>
  bnd (O.smul 2 (O.mul (O.mul hq iq0) ir)) fun J =>
  ⟨c0, h, ir, rho, y2, t2, hq, iq0, R, J⟩

structure SG1 (α : Type) where
  (t3 G : α)

def g1 {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) : SG1 α :=
  bnd (O.nrm (O.add r.R r.t2)) fun t3 =>
  bnd (O.nrm (O.sub a.nn (O.mul a.z3 (O.mul t3 t3)))) fun G =>
  ⟨t3, G⟩

structure SG2 (α : Type) where
  (t3 G : α)

def g2 {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) : SG2 α :=
  bnd (O.nrm (O.sub r.R r.t2)) fun t3 =>
  bnd (O.nrm (O.sub a.nn (O.mul a.z3 (O.mul t3 t3)))) fun G =>
  ⟨t3, G⟩

structure SG3 (α : Type) where
  (G : α)

def g3 {α β : Type} (O : Num α β) (a : SPrM α) : SG3 α :=
  bnd (O.nrm (O.sub (O.mul a.nn a.z2) (O.mul (O.mul a.m a.m) a.z3))) fun G =>
  ⟨G⟩

structure SG4 (α : Type) where
  (s2 G : α)

def g4 {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) : SG4 α :=
  bnd (O.nrm (O.add (O.mul r.t2 r.t2) (O.mul r.J r.J))) fun s2 =>
  bnd (O.nrm (O.sub a.nn (O.mul a.z3 s2))) fun G =>
  ⟨s2, G⟩

structure SG5 (α : Type) where
  (s2 G : α)

def g5 {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) : SG5 α :=
  bnd (O.nrm (O.sub (O.mul r.t2 r.t2) (O.mul r.J r.J))) fun s2 =>
  bnd (O.nrm (O.sub a.nn (O.mul a.z3 s2))) fun G =>
  ⟨s2, G⟩

structure SG7 (α : Type) where
  (t3 G : α)

def g7 {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) : SG7 α :=
  bnd (O.nrm (O.add r.J r.t2)) fun t3 =>
  bnd (O.nrm (O.sub a.nn (O.mul a.z3 (O.mul t3 t3)))) fun G =>
  ⟨t3, G⟩

structure SG8 (α : Type) where
  (t3 G : α)

def g8 {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) : SG8 α :=
  bnd (O.nrm (O.sub r.J r.t2)) fun t3 =>
  bnd (O.nrm (O.sub a.nn (O.mul a.z3 (O.mul t3 t3)))) fun G =>
  ⟨t3, G⟩

structure SG9 (α : Type) where
  (t3 G : α)

def g9 {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) : SG9 α :=
  bnd (O.add (O.add r.R r.J) r.t2) fun t3 =>
  bnd (O.nrm (O.sub a.nn (O.mul a.z3 (O.mul t3 t3)))) fun G =>
  ⟨t3, G⟩

structure SHol (α : Type) where
  (c Hc : α)

def hol {α β : Type} (O : Num α β) (k : SKit α) (f : SPrF α) (a : SPrM α) : SHol α :=
  bnd (O.mul f.nu k.d) fun c =>
  bnd (O.nrm (O.sub (O.mul c (O.nrm (O.add (O.add (O.add (O.num 1 0) (O.mul (O.num 1 1) f.iq)) (O.smul 2 (O.mul a.m (O.nrm (O.sub (O.num 1 0) k.a2))))) (O.smul 2 (O.mul a.n (O.nrm (O.sub (O.num 1 0) k.a3))))))) (O.mul (O.mul a.m a.n) (O.nrm (O.sub (O.num 1 0) c))))) fun Hc =>
  ⟨c, Hc⟩

structure SPrW (α : Type) where
  (ed w mw m z3 z2 w3 : α)

def prW {α β : Type} (O : Num α β) (k : SKit α) (f : SPrF α) (j : SPrK α) : SPrW α :=
  bnd (O.mul k.E k.d) fun ed =>
  bnd (O.neg (O.mul (O.num 1 1) (O.mul (O.mul k.v ed) (O.root 1 (O.mul f.t0 k.B2))))) fun w =>
  bnd (O.neg (O.mul j.vB (O.root 1 (O.mul k.u k.B2)))) fun mw =>
  bnd (O.smul 2 (O.mul (O.mul f.t0 k.B3) (O.root 1 (O.mul k.u ed)))) fun m =>
  bnd (O.nrm (O.sub (O.smul 2 j.x3) (O.mul m j.L))) fun z3 =>
  bnd (O.nrm (O.add (O.smul 2 (O.mul w j.x2)) j.L)) fun z2 =>
  bnd (O.mul w (O.mul w w)) fun w3 =>
  ⟨ed, w, mw, m, z3, z2, w3⟩

structure SW1 (α : Type) where
  (M c0 h ir rho y2 t2 hq iq0 y0 t3 G : α)

def w1 {α β : Type} (O : Num α β) (j : SPrK α) (a : SPrW α) : SW1 α :=
  bnd (O.add (O.add (O.num 1 0) (O.smul 2 a.w)) a.mw) fun M =>
  bnd (O.nrm (O.add (O.mul a.mw j.x2) j.x3)) fun c0 =>
  bnd (O.nrm (O.add (O.mul c0 c0) (O.mul M M))) fun h =>
  bnd (O.root 2 h) fun ir =>
  bnd (O.mul h ir) fun rho =>
  bnd (O.root 2 a.z2) fun y2 =>
  bnd (O.mul a.m y2) fun t2 =>
  bnd (O.mul (O.num 1 1) (O.nrm (O.add rho c0))) fun hq =>
  bnd (O.root 2 hq) fun iq0 =>
  bnd (O.mul (O.mul M iq0) ir) fun y0 =>
  bnd (O.nrm (O.add y0 t2)) fun t3 =>
  bnd (O.nrm (O.sub (O.num 1 0) (O.mul a.w3 (O.mul a.z3 (O.mul t3 t3))))) fun G =>
  ⟨M, c0, h, ir, rho, y2, t2, hq, iq0, y0, t3, G⟩

structure SW2 (α : Type) where
  (M c0 h ir rho y2 t2 hq iq0 y0 t3 G : α)

def w2 {α β : Type} (O : Num α β) (j : SPrK α) (a : SPrW α) : SW2 α :=
  bnd (O.add (O.add (O.num 1 0) (O.smul 2 a.w)) a.mw) fun M =>
  bnd (O.nrm (O.add (O.mul a.mw j.x2) j.x3)) fun c0 =>
  bnd (O.nrm (O.add (O.mul c0 c0) (O.mul M M))) fun h =>
  bnd (O.root 2 h) fun ir =>
  bnd (O.mul h ir) fun rho =>
  bnd (O.root 2 a.z2) fun y2 =>
  bnd (O.mul a.m y2) fun t2 =>
  bnd (O.mul (O.num 1 1) (O.nrm (O.add rho c0))) fun hq =>
  bnd (O.root 2 hq) fun iq0 =>
  bnd (O.mul (O.mul M iq0) ir) fun y0 =>
  bnd (O.nrm (O.sub y0 t2)) fun t3 =>
  bnd (O.nrm (O.sub (O.num 1 0) (O.mul a.w3 (O.mul a.z3 (O.mul t3 t3))))) fun G =>
  ⟨M, c0, h, ir, rho, y2, t2, hq, iq0, y0, t3, G⟩

structure SW3 (α : Type) where
  (G : α)

def w3 {α β : Type} (O : Num α β) (j : SPrK α) (a : SPrW α) : SW3 α :=
  bnd (O.nrm (O.sub a.z2 (O.mul a.w3 (O.mul (O.mul a.m a.m) a.z3)))) fun G =>
  ⟨G⟩

structure SW4 (α : Type) where
  (M c0 h ir rho y2 t2 hq s2 G : α)

def w4 {α β : Type} (O : Num α β) (j : SPrK α) (a : SPrW α) : SW4 α :=
  bnd (O.add (O.add (O.num 1 0) (O.smul 2 a.w)) a.mw) fun M =>
  bnd (O.nrm (O.add (O.mul a.mw j.x2) j.x3)) fun c0 =>
  bnd (O.nrm (O.add (O.mul c0 c0) (O.mul M M))) fun h =>
  bnd (O.root 2 h) fun ir =>
  bnd (O.mul h ir) fun rho =>
  bnd (O.root 2 a.z2) fun y2 =>
  bnd (O.mul a.m y2) fun t2 =>
  bnd (O.mul (O.num 1 1) (O.nrm (O.add rho c0))) fun hq =>
  bnd (O.nrm (O.add (O.mul t2 t2) (O.smul 4 (O.mul hq (O.mul ir ir))))) fun s2 =>
  bnd (O.nrm (O.sub (O.num 1 0) (O.mul a.w3 (O.mul a.z3 s2)))) fun G =>
  ⟨M, c0, h, ir, rho, y2, t2, hq, s2, G⟩

structure SW5 (α : Type) where
  (M c0 h ir rho y2 t2 hq s2 G : α)

def w5 {α β : Type} (O : Num α β) (j : SPrK α) (a : SPrW α) : SW5 α :=
  bnd (O.add (O.add (O.num 1 0) (O.smul 2 a.w)) a.mw) fun M =>
  bnd (O.nrm (O.add (O.mul a.mw j.x2) j.x3)) fun c0 =>
  bnd (O.nrm (O.add (O.mul c0 c0) (O.mul M M))) fun h =>
  bnd (O.root 2 h) fun ir =>
  bnd (O.mul h ir) fun rho =>
  bnd (O.root 2 a.z2) fun y2 =>
  bnd (O.mul a.m y2) fun t2 =>
  bnd (O.mul (O.num 1 1) (O.nrm (O.add rho c0))) fun hq =>
  bnd (O.nrm (O.add (O.mul t2 t2) (O.smul (-4) (O.mul hq (O.mul ir ir))))) fun s2 =>
  bnd (O.nrm (O.sub (O.num 1 0) (O.mul a.w3 (O.mul a.z3 s2)))) fun G =>
  ⟨M, c0, h, ir, rho, y2, t2, hq, s2, G⟩

structure SW7 (α : Type) where
  (M c0 h ir rho y2 t2 hq iq0 y0 t3 G : α)

def w7 {α β : Type} (O : Num α β) (j : SPrK α) (a : SPrW α) : SW7 α :=
  bnd (O.add (O.add (O.num 1 0) (O.smul 2 a.w)) a.mw) fun M =>
  bnd (O.nrm (O.add (O.mul a.mw j.x2) j.x3)) fun c0 =>
  bnd (O.nrm (O.add (O.mul c0 c0) (O.mul M M))) fun h =>
  bnd (O.root 2 h) fun ir =>
  bnd (O.mul h ir) fun rho =>
  bnd (O.root 2 a.z2) fun y2 =>
  bnd (O.mul a.m y2) fun t2 =>
  bnd (O.mul (O.num 1 1) (O.nrm (O.add rho c0))) fun hq =>
  bnd (O.root 2 hq) fun iq0 =>
  bnd (O.smul 2 (O.mul (O.mul hq iq0) ir)) fun y0 =>
  bnd (O.nrm (O.add y0 t2)) fun t3 =>
  bnd (O.nrm (O.sub (O.num 1 0) (O.mul a.w3 (O.mul a.z3 (O.mul t3 t3))))) fun G =>
  ⟨M, c0, h, ir, rho, y2, t2, hq, iq0, y0, t3, G⟩

structure SW8 (α : Type) where
  (M c0 h ir rho y2 t2 hq iq0 y0 t3 G : α)

def w8 {α β : Type} (O : Num α β) (j : SPrK α) (a : SPrW α) : SW8 α :=
  bnd (O.add (O.add (O.num 1 0) (O.smul 2 a.w)) a.mw) fun M =>
  bnd (O.nrm (O.add (O.mul a.mw j.x2) j.x3)) fun c0 =>
  bnd (O.nrm (O.add (O.mul c0 c0) (O.mul M M))) fun h =>
  bnd (O.root 2 h) fun ir =>
  bnd (O.mul h ir) fun rho =>
  bnd (O.root 2 a.z2) fun y2 =>
  bnd (O.mul a.m y2) fun t2 =>
  bnd (O.mul (O.num 1 1) (O.nrm (O.add rho c0))) fun hq =>
  bnd (O.root 2 hq) fun iq0 =>
  bnd (O.smul 2 (O.mul (O.mul hq iq0) ir)) fun y0 =>
  bnd (O.nrm (O.sub y0 t2)) fun t3 =>
  bnd (O.nrm (O.sub (O.num 1 0) (O.mul a.w3 (O.mul a.z3 (O.mul t3 t3))))) fun G =>
  ⟨M, c0, h, ir, rho, y2, t2, hq, iq0, y0, t3, G⟩

structure SW9 (α : Type) where
  (M c0 h ir rho y2 t2 hq iq0 t3 G : α)

def w9 {α β : Type} (O : Num α β) (j : SPrK α) (a : SPrW α) : SW9 α :=
  bnd (O.add (O.add (O.num 1 0) (O.smul 2 a.w)) a.mw) fun M =>
  bnd (O.nrm (O.add (O.mul a.mw j.x2) j.x3)) fun c0 =>
  bnd (O.nrm (O.add (O.mul c0 c0) (O.mul M M))) fun h =>
  bnd (O.root 2 h) fun ir =>
  bnd (O.mul h ir) fun rho =>
  bnd (O.root 2 a.z2) fun y2 =>
  bnd (O.mul a.m y2) fun t2 =>
  bnd (O.mul (O.num 1 1) (O.nrm (O.add rho c0))) fun hq =>
  bnd (O.root 2 hq) fun iq0 =>
  bnd (O.add (O.add (O.mul (O.mul M iq0) ir) (O.smul 2 (O.mul (O.mul hq iq0) ir))) t2) fun t3 =>
  bnd (O.nrm (O.sub (O.num 1 0) (O.mul a.w3 (O.mul a.z3 (O.mul t3 t3))))) fun G =>
  ⟨M, c0, h, ir, rho, y2, t2, hq, iq0, t3, G⟩

structure SBodyE (α : Type) where
  (zz e5 R L et : α)

def bodyE {α β : Type} (O : Num α β) (b : SBody α) (t : α) : SBodyE α :=
  bnd (O.mul b.z b.z) fun zz =>
  bnd (O.mul (O.mul b.ee b.ee) b.e) fun e5 =>
  bnd (O.mul e5 (O.nrm (O.add (O.add (O.num 1 0) (O.smul (-10) b.z)) (O.smul 5 zz)))) fun R =>
  bnd (O.neg (O.mul (O.mul t e5) (O.nrm (O.add (O.add (O.num 5 0) (O.smul (-10) b.z)) zz)))) fun L =>
  bnd (O.smul (-8) (O.mul (O.mul (O.mul t t) t) (O.mul (O.mul b.ee (O.nrm (O.add (O.add (O.num 5 0) (O.smul (-2) b.z)) zz))) (O.mul (O.mul b.iD b.iD) b.iD)))) fun et =>
  ⟨zz, e5, R, L, et⟩

structure SForm (α : Type) where
  (t0 k1 id iE w P2 P3 us tk uE Bs BB : α)
  (x sL2 sL3 P2b P3b ee ew ea ww wa aa c11 : α)
  (c12 c13 c22 c23 c33 Dh : α)

def form {α β : Type} (O : Num α β) (k : SKit α) (l : SKitE α) (f : SPrF α) (a : SPrM α) : SForm α :=
  bnd (O.mul (O.mul k.u k.v) (O.mul k.E (O.mul f.g3 a.io))) fun t0 =>
  bnd (O.smul 32 (O.mul (O.mul (O.mul k.ka k.ka) k.ka) f.iq)) fun k1 =>
  bnd (O.root 1 k.d) fun id =>
  bnd (O.root 1 k.E) fun iE =>
  bnd (O.smul 4 (O.mul iE id)) fun w =>
  bnd (O.mul w (O.mul k.u k.B3)) fun P2 =>
  bnd (O.mul w (O.mul k.v k.B2)) fun P3 =>
  bnd (O.sub (O.num 1 0) k.s) fun us =>
  bnd (O.mul t0 k1) fun tk =>
  bnd (O.mul us iE) fun uE =>
  bnd (O.nrm (O.add k.B2 k.B3)) fun Bs =>
  bnd (O.mul k.B2 k.B3) fun BB =>
  bnd (O.mul k.B3 f.iB2) fun x =>
  bnd (O.mul k.s l.L2) fun sL2 =>
  bnd (O.mul k.s l.L3) fun sL3 =>
  bnd (O.mul P2 k.B3) fun P2b =>
  bnd (O.mul P3 k.B2) fun P3b =>
  bnd (O.nrm (O.add (O.add (O.sub (O.add (O.mul tk (O.mul uE uE)) (O.mul P2 l.R2)) (O.mul P3 l.R3)) (O.smul (-4) (O.mul (O.mul f.om (O.mul k.S22 x)) iE))) (O.smul (-12) (O.mul (O.mul k.s k.ka) iE)))) fun ee =>
  bnd (O.nrm (O.add (O.sub (O.add (O.mul tk (O.mul uE Bs)) (O.mul P2b (O.nrm (O.sub l.R2 sL2)))) (O.mul P3b (O.nrm (O.sub l.R3 sL3)))) (O.smul 6 (O.mul (O.mul k.s BB) iE)))) fun ew =>
  bnd (O.nrm (O.add (O.add (O.sub (O.smul 2 (O.mul tk (O.mul uE iE))) (O.mul P2 l.L2)) (O.mul P3 l.L3)) (O.smul 12 (O.mul k.ka iE)))) fun ea =>
  bnd (O.nrm (O.add (O.sub (O.add (O.mul tk (O.mul Bs Bs)) (O.mul (O.mul P2b k.B3) (O.nrm (O.add (O.mul us l.R2) (O.smul (-2) sL2))))) (O.mul (O.mul P3b k.B2) (O.nrm (O.add (O.mul us l.R3) (O.smul (-2) sL3))))) (O.smul 12 (O.mul (O.mul k.S22 (O.mul k.B3 k.B3)) iE)))) fun ww =>
  bnd (O.nrm (O.add (O.add (O.sub (O.smul 2 (O.mul tk (O.mul Bs iE))) (O.mul P2b (O.nrm (O.add l.R2 l.L2)))) (O.mul P3b (O.nrm (O.add l.R3 l.L3)))) (O.smul (-6) (O.mul BB iE)))) fun wa =>
  bnd (O.smul 4 (O.mul iE (O.nrm (O.sub (O.mul tk iE) (O.mul (O.nrm (O.sub (O.mul k.B3 l.et2) (O.mul k.B2 l.et3))) id))))) fun aa =>
  bnd (O.nrm (O.sub (O.mul ww aa) (O.mul wa wa))) fun c11 =>
  bnd (O.nrm (O.sub (O.mul wa ea) (O.mul ew aa))) fun c12 =>
  bnd (O.nrm (O.sub (O.mul ew wa) (O.mul ww ea))) fun c13 =>
  bnd (O.nrm (O.sub (O.mul ee aa) (O.mul ea ea))) fun c22 =>
  bnd (O.nrm (O.sub (O.mul ew ea) (O.mul ee wa))) fun c23 =>
  bnd (O.nrm (O.sub (O.mul ee ww) (O.mul ew ew))) fun c33 =>
  bnd (O.nrm (O.add (O.add (O.mul ee c11) (O.mul ew c12)) (O.mul ea c13))) fun Dh =>
  ⟨t0, k1, id, iE, w, P2, P3, us, tk, uE, Bs, BB, x, sL2, sL3, P2b, P3b, ee, ew, ea, ww, wa, aa, c11, c12, c13, c22, c23, c33, Dh⟩

structure SCol (α : Type) where
  (iv TK SB cc TL h gg f2 f3 r3 j3 om : α)
  (al mu mB tuE tB tT ao a0 a1 a2 b0 b1 : α)
  (b2 q22 q23 q33 d0 d1 d2 e0 e1 e2 wD n22 : α)
  (n23 n33 : α)

def col {α β : Type} (O : Num α β) (k : SKit α) (l : SKitE α) (f : SPrF α) (j : SPrK α) (a : SPrM α) (g : SForm α) : SCol α :=
  bnd (O.root 1 k.v) fun iv =>
  bnd (O.mul (O.num 1 1) (O.mul (O.mul k.T f.K) g.BB)) fun TK =>
  bnd (O.mul f.K (O.mul k.S22 (O.mul k.B3 k.B3))) fun SB =>
  bnd (O.smul 12 (O.mul (O.mul g.t0 k.ka) g.iE)) fun cc =>
  bnd (O.mul k.T l.L2) fun TL =>
  bnd (O.nrm (O.sub j.X3 (O.mul g.x k.T))) fun h =>
  bnd (O.mul k.u iv) fun gg =>
  bnd (O.neg (O.mul (O.num 1 1) (O.mul a.m (O.add (O.num 1 0) (O.mul j.x2 j.x2))))) fun f2 =>
  bnd (O.neg (O.mul (O.num 1 1) (O.mul a.n (O.add (O.mul h h) (O.mul g.x g.x))))) fun f3 =>
  bnd (O.neg (O.mul gg g.x)) fun r3 =>
  bnd (O.mul gg h) fun j3 =>
  bnd (O.neg (O.mul iv f.iB2)) fun om =>
  bnd (O.mul j.X3 iv) fun al =>
  bnd (O.smul 2 (O.mul a.m k.u)) fun mu =>
  bnd (O.mul mu k.B3) fun mB =>
  bnd (O.mul (O.mul g.tk g.us) g.iE) fun tuE =>
  bnd (O.mul g.tk g.Bs) fun tB =>
  bnd (O.smul 2 (O.mul (O.mul g.tk k.T) g.iE)) fun tT =>
  bnd (O.nrm (O.add al (O.mul TK om))) fun ao =>
  bnd (O.mul k.T (O.nrm (O.add (O.mul tuE f2) (O.mul mu (O.nrm (O.add l.R2 (O.mul j.x2 TL))))))) fun a0 =>
  bnd (O.mul k.T (O.nrm (O.add (O.mul tB f2) (O.mul mB (O.nrm (O.add (O.mul (O.add (O.num 1 0) (O.mul k.T j.x2)) l.R2) (O.mul (O.sub j.x2 k.T) TL))))))) fun a1 =>
  bnd (O.nrm (O.add (O.mul tT f2) (O.mul mu (O.nrm (O.sub (O.mul j.x2 l.R2) TL))))) fun a2 =>
  bnd (O.mul k.T (O.nrm (O.add (O.add (O.mul tuE f3) (O.mul mu (O.nrm (O.sub (O.mul r3 l.R2) (O.mul j3 TL))))) (O.mul cc (O.mul k.T ao))))) fun b0 =>
  bnd (O.mul k.T (O.nrm (O.sub (O.add (O.mul tB f3) (O.mul mB (O.nrm (O.sub (O.mul (O.nrm (O.sub r3 (O.mul k.T j3))) l.R2) (O.mul (O.nrm (O.add j3 (O.mul k.T r3))) TL))))) (O.mul cc (O.nrm (O.sub (O.mul TK al) (O.mul SB om))))))) fun b1 =>
  bnd (O.nrm (O.sub (O.sub (O.mul tT f3) (O.mul mu (O.nrm (O.add (O.mul j3 l.R2) (O.mul r3 TL))))) (O.mul cc ao))) fun b2 =>
  bnd (O.nrm (O.add (O.mul (O.mul f2 f2) g.k1) (O.smul 2 (O.mul a.m (O.nrm (O.add (O.mul (O.sub (O.num 1 0) (O.mul j.x2 j.x2)) l.R2) (O.smul 2 (O.mul j.x2 TL)))))))) fun q22 =>
  bnd (O.nrm (O.add (O.mul (O.mul f2 f3) g.k1) (O.smul 2 (O.mul a.m (O.nrm (O.sub (O.mul (O.nrm (O.add r3 (O.mul j.x2 j3))) l.R2) (O.mul (O.nrm (O.sub j3 (O.mul j.x2 r3))) TL))))))) fun q23 =>
  bnd (O.nrm (O.sub (O.add (O.mul (O.mul f3 f3) g.k1) (O.smul 2 (O.mul a.m (O.nrm (O.add (O.mul (O.nrm (O.sub (O.mul r3 r3) (O.mul j3 j3))) l.R2) (O.smul (-2) (O.mul (O.mul r3 j3) TL))))))) (O.mul cc (O.nrm (O.sub (O.add (O.mul al al) (O.smul 2 (O.mul TK (O.mul al om)))) (O.mul SB (O.mul om om))))))) fun q33 =>
  bnd (O.nrm (O.add (O.add (O.mul g.c11 a0) (O.mul g.c12 a1)) (O.mul g.c13 a2))) fun d0 =>
  bnd (O.nrm (O.add (O.add (O.mul g.c12 a0) (O.mul g.c22 a1)) (O.mul g.c23 a2))) fun d1 =>
  bnd (O.nrm (O.add (O.add (O.mul g.c13 a0) (O.mul g.c23 a1)) (O.mul g.c33 a2))) fun d2 =>
  bnd (O.nrm (O.add (O.add (O.mul g.c11 b0) (O.mul g.c12 b1)) (O.mul g.c13 b2))) fun e0 =>
  bnd (O.nrm (O.add (O.add (O.mul g.c12 b0) (O.mul g.c22 b1)) (O.mul g.c23 b2))) fun e1 =>
  bnd (O.nrm (O.add (O.add (O.mul g.c13 b0) (O.mul g.c23 b1)) (O.mul g.c33 b2))) fun e2 =>
  bnd (O.mul (O.mul g.t0 k.s) g.Dh) fun wD =>
  bnd (O.nrm (O.sub (O.sub (O.sub (O.mul wD q22) (O.mul a0 d0)) (O.mul a1 d1)) (O.mul a2 d2))) fun n22 =>
  bnd (O.nrm (O.sub (O.sub (O.sub (O.mul wD q23) (O.mul b0 d0)) (O.mul b1 d1)) (O.mul b2 d2))) fun n23 =>
  bnd (O.nrm (O.sub (O.sub (O.sub (O.mul wD q33) (O.mul b0 e0)) (O.mul b1 e1)) (O.mul b2 e2))) fun n33 =>
  ⟨iv, TK, SB, cc, TL, h, gg, f2, f3, r3, j3, om, al, mu, mB, tuE, tB, tT, ao, a0, a1, a2, b0, b1, b2, q22, q23, q33, d0, d1, d2, e0, e1, e2, wD, n22, n23, n33⟩

structure SPw (α : Type) where
  (ny c2 c3 p q pp qq n3 cr ci : α)

def pw {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) (t3 : α) : SPw α :=
  bnd (O.mul a.n r.y2) fun ny =>
  bnd (O.mul ny (O.mul ny ny)) fun c2 =>
  bnd (O.mul t3 (O.mul t3 t3)) fun c3 =>
  bnd (O.mul (O.num 1 1) r.R) fun p =>
  bnd (O.neg (O.mul (O.num 1 1) r.J)) fun q =>
  bnd (O.mul p p) fun pp =>
  bnd (O.mul q q) fun qq =>
  bnd (O.mul a.nn a.n) fun n3 =>
  bnd (O.mul n3 (O.mul p (O.nrm (O.add pp (O.smul (-3) qq))))) fun cr =>
  bnd (O.mul n3 (O.mul q (O.nrm (O.sub (O.smul 3 pp) qq)))) fun ci =>
  ⟨ny, c2, c3, p, q, pp, qq, n3, cr, ci⟩

structure SPw3 (α : Type) where
  (t3 y3 c2 c3 p q pp qq cr ci : α)

def pw3 {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) : SPw3 α :=
  bnd (O.nrm r.t2) fun t3 =>
  bnd (O.mul r.t2 (O.root 1 a.n)) fun y3 =>
  bnd (O.mul r.y2 (O.mul r.y2 r.y2)) fun c2 =>
  bnd (O.mul y3 (O.mul y3 y3)) fun c3 =>
  bnd (O.mul (O.num 1 1) r.R) fun p =>
  bnd (O.neg (O.mul (O.num 1 1) r.J)) fun q =>
  bnd (O.mul p p) fun pp =>
  bnd (O.mul q q) fun qq =>
  bnd (O.mul p (O.nrm (O.add pp (O.smul (-3) qq)))) fun cr =>
  bnd (O.mul q (O.nrm (O.sub (O.smul 3 pp) qq))) fun ci =>
  ⟨t3, y3, c2, c3, p, q, pp, qq, cr, ci⟩

structure SPw4 (α : Type) where
  (h t3 ny c2 c3 p q pp qq n3 cr ci : α)

def pw4 {α β : Type} (O : Num α β) (a : SPrM α) (r : SPrR α) : SPw4 α :=
  bnd (O.nrm (O.add (O.mul r.t2 r.t2) (O.mul r.J r.J))) fun h =>
  bnd (O.mul h (O.root 2 h)) fun t3 =>
  bnd (O.mul a.n r.y2) fun ny =>
  bnd (O.mul ny (O.mul ny ny)) fun c2 =>
  bnd (O.mul t3 (O.mul t3 t3)) fun c3 =>
  bnd (O.mul (O.num 1 1) r.R) fun p =>
  bnd (O.neg (O.mul (O.num 1 1) r.J)) fun q =>
  bnd (O.mul p p) fun pp =>
  bnd (O.mul q q) fun qq =>
  bnd (O.mul a.nn a.n) fun n3 =>
  bnd (O.mul n3 (O.mul p (O.nrm (O.add pp (O.smul (-3) qq))))) fun cr =>
  bnd (O.mul n3 (O.mul q (O.nrm (O.sub (O.smul 3 pp) qq)))) fun ci =>
  ⟨h, t3, ny, c2, c3, p, q, pp, qq, n3, cr, ci⟩

structure SAbr1 (α : Type) where
  (et W2 W3 dW w2 w3 w0 Ab : α)

def abr1 {α β : Type} (O : Num α β) (k : SKit α) (j : SPrK α) (a : SPrM α) (r : SPrR α) (t3 : α) : SAbr1 α :=
  bnd (O.nrm (O.sub j.A j.xi)) fun et =>
  bnd (O.nrm (O.sub (O.mul et k.B2) k.T)) fun W2 =>
  bnd (O.nrm (O.sub (O.mul et k.B3) k.T)) fun W3 =>
  bnd (O.mul et k.d) fun dW =>
  bnd (O.nrm (O.add (O.smul 2 W2) (O.mul a.n dW))) fun w2 =>
  bnd (O.nrm (O.sub (O.smul 2 W3) (O.mul a.m dW))) fun w3 =>
  bnd (O.nrm (O.add (O.mul a.m W2) (O.mul a.n W3))) fun w0 =>
  bnd (O.nrm (O.sub (O.add (O.sub (O.mul a.M r.J) (O.mul w0 r.R)) (O.mul w2 r.t2)) (O.mul w3 t3))) fun Ab =>
  ⟨et, W2, W3, dW, w2, w3, w0, Ab⟩

structure SAbr2 (α : Type) where
  (et W2 W3 dW w2 w3 w0 Ab : α)

def abr2 {α β : Type} (O : Num α β) (k : SKit α) (j : SPrK α) (a : SPrM α) (r : SPrR α) (t3 : α) : SAbr2 α :=
  bnd (O.nrm (O.sub j.A j.xi)) fun et =>
  bnd (O.nrm (O.sub (O.mul et k.B2) k.T)) fun W2 =>
  bnd (O.nrm (O.sub (O.mul et k.B3) k.T)) fun W3 =>
  bnd (O.mul et k.d) fun dW =>
  bnd (O.nrm (O.add (O.smul 2 W2) (O.mul a.n dW))) fun w2 =>
  bnd (O.nrm (O.sub (O.smul 2 W3) (O.mul a.m dW))) fun w3 =>
  bnd (O.nrm (O.add (O.mul a.m W2) (O.mul a.n W3))) fun w0 =>
  bnd (O.nrm (O.sub (O.sub (O.sub (O.mul a.M r.J) (O.mul w0 r.R)) (O.mul w2 r.t2)) (O.mul w3 t3))) fun Ab =>
  ⟨et, W2, W3, dW, w2, w3, w0, Ab⟩

structure SPhi (α : Type) where
  (S a_ b_ : α)

def phi {α β : Type} (O : Num α β) (k : SKit α) (a : SPrM α) (c0 : α) (c2 : α) (c3 : α) : SPhi α :=
  bnd (O.nrm (O.add (O.add (O.smul 2 c0) (O.mul a.m c2)) (O.mul a.n c3))) fun S =>
  bnd (O.mul (O.nrm (O.sub (O.mul a.M c2) S)) k.B3) fun a_ =>
  bnd (O.mul (O.nrm (O.sub (O.mul a.M c3) S)) k.B2) fun b_ =>
  ⟨S, a_, b_⟩

structure SPhj (α : Type) where
  (S a_ b_ : α)

def phj {α β : Type} (O : Num α β) (k : SKit α) (a : SPrM α) (c2 : α) (c3 : α) : SPhj α :=
  bnd (O.nrm (O.add (O.mul a.m c2) (O.mul a.n c3))) fun S =>
  bnd (O.mul (O.nrm (O.sub (O.mul a.M c2) S)) k.B3) fun a_ =>
  bnd (O.mul (O.nrm (O.sub (O.mul a.M c3) S)) k.B2) fun b_ =>
  ⟨S, a_, b_⟩

structure SHh (α : Type) where
  (H : α)

def hh {α β : Type} (O : Num α β) (c : SCol α) (x : SPhi α) (y : SPhi α) : SHh α :=
  bnd (O.nrm (O.add (O.add (O.mul c.n22 (O.mul x.a_ y.a_)) (O.mul c.n23 (O.nrm (O.add (O.mul x.a_ y.b_) (O.mul x.b_ y.a_))))) (O.mul c.n33 (O.mul x.b_ y.b_)))) fun H =>
  ⟨H⟩

structure SFor3pp (α : Type) where
  (Pr b0 b2 b3 d2 d3 : α)

def for3pp {α β : Type} (O : Num α β) (r : SPrR α) (w : SPw3 α) : SFor3pp α :=
  bnd (O.nrm (O.add (O.add r.R r.t2) w.t3)) fun Pr =>
  bnd (O.nrm (O.sub (O.neg (O.mul r.J w.cr)) (O.mul Pr w.ci))) fun b0 =>
  bnd (O.neg (O.mul r.J w.c2)) fun b2 =>
  bnd (O.neg (O.mul r.J w.c3)) fun b3 =>
  bnd (O.mul Pr w.c2) fun d2 =>
  bnd (O.neg (O.mul Pr w.c3)) fun d3 =>
  ⟨Pr, b0, b2, b3, d2, d3⟩

structure SFor3pm (α : Type) where
  (Pr b0 b2 b3 d2 d3 : α)

def for3pm {α β : Type} (O : Num α β) (r : SPrR α) (w : SPw3 α) : SFor3pm α :=
  bnd (O.nrm (O.sub (O.add r.R r.t2) w.t3)) fun Pr =>
  bnd (O.nrm (O.sub (O.neg (O.mul r.J w.cr)) (O.mul Pr w.ci))) fun b0 =>
  bnd (O.neg (O.mul r.J w.c2)) fun b2 =>
  bnd (O.mul r.J w.c3) fun b3 =>
  bnd (O.mul Pr w.c2) fun d2 =>
  bnd (O.neg (O.mul Pr w.c3)) fun d3 =>
  ⟨Pr, b0, b2, b3, d2, d3⟩

structure SFor3mp (α : Type) where
  (Pr b0 b2 b3 d2 d3 : α)

def for3mp {α β : Type} (O : Num α β) (r : SPrR α) (w : SPw3 α) : SFor3mp α :=
  bnd (O.nrm (O.add (O.sub r.R r.t2) w.t3)) fun Pr =>
  bnd (O.nrm (O.sub (O.neg (O.mul r.J w.cr)) (O.mul Pr w.ci))) fun b0 =>
  bnd (O.mul r.J w.c2) fun b2 =>
  bnd (O.neg (O.mul r.J w.c3)) fun b3 =>
  bnd (O.mul Pr w.c2) fun d2 =>
  bnd (O.neg (O.mul Pr w.c3)) fun d3 =>
  ⟨Pr, b0, b2, b3, d2, d3⟩

structure SFor3mm (α : Type) where
  (Pr b0 b2 b3 d2 d3 : α)

def for3mm {α β : Type} (O : Num α β) (r : SPrR α) (w : SPw3 α) : SFor3mm α :=
  bnd (O.nrm (O.sub (O.sub r.R r.t2) w.t3)) fun Pr =>
  bnd (O.nrm (O.sub (O.neg (O.mul r.J w.cr)) (O.mul Pr w.ci))) fun b0 =>
  bnd (O.mul r.J w.c2) fun b2 =>
  bnd (O.mul r.J w.c3) fun b3 =>
  bnd (O.mul Pr w.c2) fun d2 =>
  bnd (O.neg (O.mul Pr w.c3)) fun d3 =>
  ⟨Pr, b0, b2, b3, d2, d3⟩

structure SFor4pp (α : Type) where
  (Sa b0 b2 b3 d0 d2 d3 : α)

def for4pp {α β : Type} (O : Num α β) (r : SPrR α) (w : SPw4 α) : SFor4pp α :=
  bnd (O.nrm (O.add r.t2 w.t3)) fun Sa =>
  bnd (O.neg (O.mul r.J w.ci)) fun b0 =>
  bnd (O.mul Sa w.c2) fun b2 =>
  bnd (O.neg (O.mul Sa w.c3)) fun b3 =>
  bnd (O.mul Sa w.ci) fun d0 =>
  bnd (O.mul r.J w.c2) fun d2 =>
  bnd (O.mul r.J w.c3) fun d3 =>
  ⟨Sa, b0, b2, b3, d0, d2, d3⟩

structure SFor4pm (α : Type) where
  (Sa b0 b2 b3 d0 d2 d3 : α)

def for4pm {α β : Type} (O : Num α β) (r : SPrR α) (w : SPw4 α) : SFor4pm α :=
  bnd (O.nrm (O.sub r.t2 w.t3)) fun Sa =>
  bnd (O.neg (O.mul r.J w.ci)) fun b0 =>
  bnd (O.mul Sa w.c2) fun b2 =>
  bnd (O.mul Sa w.c3) fun b3 =>
  bnd (O.mul Sa w.ci) fun d0 =>
  bnd (O.mul r.J w.c2) fun d2 =>
  bnd (O.neg (O.mul r.J w.c3)) fun d3 =>
  ⟨Sa, b0, b2, b3, d0, d2, d3⟩

structure SChZ (α : Type) where
  (r33 wr rs rr2 kap p2 p3 c2 d2 : α)

def chZ {α β : Type} (O : Num α β) (p : α) (dk : α) (b : α) : SChZ α :=
  bnd (O.nrm (O.add (O.num 1 0) (O.smul (-3) b))) fun r33 =>
  bnd (O.root 3 r33) fun wr =>
  bnd (O.mul r33 (O.mul wr wr)) fun rs =>
  bnd (O.mul rs rs) fun rr2 =>
  bnd (O.nrm (O.add rr2 dk)) fun kap =>
  bnd (O.mul p p) fun p2 =>
  bnd (O.mul p2 p) fun p3 =>
  bnd (O.mul p2 kap) fun c2 =>
  bnd (O.nrm (O.sub (O.num 1 0) (O.mul c2 c2))) fun d2 =>
  ⟨r33, wr, rs, rr2, kap, p2, p3, c2, d2⟩

structure SChC (α : Type) where
  (ch ic co si c3 t21 s3 uh iu Th T s : α)
  (E u i2h ip ip2 ip5 i2 pch J2 ii ij : α)

def chC {α β : Type} (O : Num α β) (z : SChZ α) (p : α) (s2 : α) : SChC α :=
  bnd (O.mul (O.num 1 1) (O.add (O.num 1 0) z.c2)) fun ch =>
  bnd (O.root 2 ch) fun ic =>
  bnd (O.mul ch ic) fun co =>
  bnd (O.mul (O.num 1 1) (O.mul s2 ic)) fun si =>
  bnd (O.mul co (O.nrm (O.add (O.smul 2 z.c2) (O.num (-1) 0)))) fun c3 =>
  bnd (O.add (O.smul 2 z.c2) (O.num 1 0)) fun t21 =>
  bnd (O.mul si t21) fun s3 =>
  bnd (O.nrm (O.sub (O.num 1 0) (O.mul z.p3 c3))) fun uh =>
  bnd (O.root 1 uh) fun iu =>
  bnd (O.neg (O.mul s3 iu)) fun Th =>
  bnd (O.mul z.p3 Th) fun T =>
  bnd (O.mul T T) fun s =>
  bnd (O.add (O.num 1 0) s) fun E =>
  bnd (O.neg uh) fun u =>
  bnd (O.smul 2 (O.mul co (O.mul uh (O.root 1 t21)))) fun i2h =>
  bnd (O.root 1 p) fun ip =>
  bnd (O.mul ip ip) fun ip2 =>
  bnd (O.mul (O.mul ip2 ip2) ip) fun ip5 =>
  bnd (O.mul ip5 i2h) fun i2 =>
  bnd (O.mul p (O.neg (O.mul Th s2))) fun pch =>
  bnd (O.nrm (O.sub z.kap pch)) fun J2 =>
  bnd (O.mul (O.mul z.p2 z.p3) (O.mul iu (O.mul (O.mul (O.num 1 1) t21) ic))) fun ii =>
  bnd (O.mul ii ii) fun ij =>
  ⟨ch, ic, co, si, c3, t21, s3, uh, iu, Th, T, s, E, u, i2h, ip, ip2, ip5, i2, pch, J2, ii, ij⟩

structure SChD (α : Type) where
  (bb ig g de ie C1 C0 C2 di rt ka B2 : α)
  (B3 d x S22 : α)

def chD {α β : Type} (O : Num α β) (z : SChZ α) (c : SChC α) (dk : α) (b : α) (e : SBody α) : SChD α :=
  bnd (O.mul b b) fun bb =>
  bnd (O.root 1 (O.add (O.add (O.mul e.rr e.rr) (O.mul e.rr z.rs)) z.rr2)) fun ig =>
  bnd (O.mul (O.mul bb (O.nrm (O.add b (O.num (-3) 0)))) (O.mul (O.add e.rr z.rs) ig)) fun g =>
  bnd (O.mul (O.nrm (O.add (O.mul g e.La) (O.mul z.rr2 (O.nrm (O.sub (O.add (O.smul 2 b) (O.smul (-3) bb)) (O.mul e.z bb)))))) (O.mul e.iD e.iD)) fun de =>
  bnd (O.mul e.i e.i) fun ie =>
  bnd (O.nrm (O.add (O.add c.E (O.smul (-4) (O.mul e.J c.ii))) (O.mul c.ij (O.nrm (O.sub (O.smul 4 (O.mul c.J2 e.i)) (O.mul c.E ie)))))) fun C1 =>
  bnd (O.nrm (O.sub e.J (O.mul c.ij (O.mul c.J2 ie)))) fun C0 =>
  bnd (O.nrm (O.add (O.smul 4 (O.mul c.E c.ii)) (O.smul 4 (O.mul c.ij (O.nrm (O.sub (O.sub c.J2 e.J) (O.mul c.E e.i))))))) fun C2 =>
  bnd (O.nrm (O.add (O.mul C1 C1) (O.smul 4 (O.mul C2 C0)))) fun di =>
  bnd (O.mul di (O.root 2 di)) fun rt =>
  bnd (O.smul 2 (O.mul C0 (O.root 1 (O.nrm (O.add C1 rt))))) fun ka =>
  bnd (O.nrm (O.add c.i2 (O.smul 2 ka))) fun B2 =>
  bnd (O.nrm (O.add e.i (O.smul 2 ka))) fun B3 =>
  bnd (O.nrm (O.sub c.i2 e.i)) fun d =>
  bnd (O.mul B3 (O.root 1 B2)) fun x =>
  bnd (O.mul (O.nrm (O.sub (O.sub dk c.pch) (O.mul c.s de))) (O.root 1 (O.nrm (O.sub (O.num 1 0) (O.mul x x))))) fun S22 =>
  ⟨bb, ig, g, de, ie, C1, C0, C2, di, rt, ka, B2, B3, d, x, S22⟩

structure SChE (α : Type) where
  (cc c5 s5 R2 iT p8 L2 et2 : α)

def chE {α β : Type} (O : Num α β) (z : SChZ α) (c : SChC α) : SChE α :=
  bnd (O.smul 4 (O.mul z.c2 z.c2)) fun cc =>
  bnd (O.mul c.co (O.nrm (O.add (O.add cc (O.smul (-2) z.c2)) (O.num (-1) 0)))) fun c5 =>
  bnd (O.mul c.si (O.nrm (O.add (O.add cc (O.smul 2 z.c2)) (O.num (-1) 0)))) fun s5 =>
  bnd (O.mul c.ip5 c5) fun R2 =>
  bnd (O.root 1 c.Th) fun iT =>
  bnd (O.mul c.ip5 (O.mul c.ip2 c.ip)) fun p8 =>
  bnd (O.neg (O.mul p8 (O.mul s5 iT))) fun L2 =>
  bnd (O.mul (O.mul p8 (O.mul c.ip2 c.ip)) (O.mul (O.nrm (O.sub (O.mul (O.num 3 1) c.i2h) (O.mul c.uh c5))) (O.mul iT iT))) fun et2 =>
  ⟨cc, c5, s5, R2, iT, p8, L2, et2⟩

end KS

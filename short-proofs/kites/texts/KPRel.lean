import KP

set_option autoImplicit false

/-!
# KPRel.lean (written by a program): the program respects every relation that its operations respect
-/

namespace KS

/-- two sets of operations, related by `r` on numbers and `q` on truth values -/
structure Num.Rl {α β α' β' : Type} (A : Num α β) (A' : Num α' β') (r : α → α' → Prop) (q : β → β' → Prop) : Prop where
  num : ∀ n k, r (A.num n k) (A'.num n k)
  add : ∀ {a a' b b'}, r a a' → r b b' → r (A.add a b) (A'.add a' b')
  sub : ∀ {a a' b b'}, r a a' → r b b' → r (A.sub a b) (A'.sub a' b')
  neg : ∀ {a a'}, r a a' → r (A.neg a) (A'.neg a')
  smul : ∀ n {a a'}, r a a' → r (A.smul n a) (A'.smul n a')
  mul : ∀ {a a' b b'}, r a a' → r b b' → r (A.mul a b) (A'.mul a' b')
  nrm : ∀ {a a'}, r a a' → r (A.nrm a) (A'.nrm a')
  root : ∀ k {a a'}, r a a' → r (A.root k a) (A'.root k a')
  sqrt : ∀ {a a'}, r a a' → r (A.sqrt a) (A'.sqrt a')
  pos : ∀ {a a'}, r a a' → q (A.pos a) (A'.pos a')
  ng : ∀ {a a'}, r a a' → q (A.ng a) (A'.ng a')
  bor : ∀ {a a' b b'}, q a a' → q b b' → q (A.bor a b) (A'.bor a' b')
  band : ∀ {a a' b b'}, q a a' → q b b' → q (A.band a b) (A'.band a' b')

theorem bnd_rl {α α' β β' : Type} {r : α → α' → Prop} {Q : β → β' → Prop} {x : α} {x' : α'} {f : α → β} {f' : α' → β'}
    (h : r x x') (hf : ∀ y y', r y y' → Q (f y) (f' y')) : Q (bnd x f) (bnd x' f') := hf x x' h

theorem Num.Rl.nz {α β α' β' : Type} {A : Num α β} {A' : Num α' β'} {r : α → α' → Prop} {q : β → β' → Prop} (R : Num.Rl A A' r q)
    {a : α} {a' : α'} (h : r a a') : q (A.nz a) (A'.nz a') := R.bor (R.pos h) (R.ng h)

structure SKit.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SKit α) (y_ : SKit α') : Prop where
  T : R_ x_.T y_.T
  s : R_ x_.s y_.s
  E : R_ x_.E y_.E
  u : R_ x_.u y_.u
  v : R_ x_.v y_.v
  ka : R_ x_.ka y_.ka
  B2 : R_ x_.B2 y_.B2
  B3 : R_ x_.B3 y_.B3
  d : R_ x_.d y_.d
  S22 : R_ x_.S22 y_.S22
  S2 : R_ x_.S2 y_.S2
  Sq : R_ x_.Sq y_.Sq
  a2 : R_ x_.a2 y_.a2
  a3 : R_ x_.a3 y_.a3
structure SKitE.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SKitE α) (y_ : SKitE α') : Prop where
  R2 : R_ x_.R2 y_.R2
  L2 : R_ x_.L2 y_.L2
  R3 : R_ x_.R3 y_.R3
  L3 : R_ x_.L3 y_.L3
  et2 : R_ x_.et2 y_.et2
  et3 : R_ x_.et3 y_.et3

structure SBody.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SBody α) (y_ : SBody α') : Prop where
  st : R_ x_.st y_.st
  z : R_ x_.z y_.z
  q : R_ x_.q y_.q
  D : R_ x_.D y_.D
  La : R_ x_.La y_.La
  w : R_ x_.w y_.w
  w2 : R_ x_.w2 y_.w2
  rr : R_ x_.rr y_.rr
  iD : R_ x_.iD y_.iD
  e : R_ x_.e y_.e
  ee : R_ x_.ee y_.ee
  i : R_ x_.i y_.i
  J : R_ x_.J y_.J
  u : R_ x_.u y_.u

theorem body_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {s : α} {s' : α'} {t : α} {t' : α'} (h_s : rN s s') (h_t : rN t t') :
    SBody.Rl rN (body O s t) (body O' s' t') := by
  unfold body
  refine bnd_rl (HL.mul h_s h_t) fun st st' h_st => ?_
  refine bnd_rl (HL.mul h_st h_t) fun z z' h_z => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.add (HL.num 1 0) (HL.smul (-3) h_t)) (HL.smul (-3) h_z)) (HL.mul h_z h_t))) fun q q' h_q => ?_
  refine bnd_rl (HL.add (HL.num 1 0) h_z) fun D D' h_D => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.num 1 0) (HL.smul 2 h_st)) h_z)) fun La La' h_La => ?_
  refine bnd_rl (HL.root 3 h_q) fun w w' h_w => ?_
  refine bnd_rl (HL.mul h_w h_w) fun w2 w2' h_w2 => ?_
  refine bnd_rl (HL.mul h_q h_w2) fun rr rr' h_rr => ?_
  refine bnd_rl (HL.root 1 h_D) fun iD iD' h_iD => ?_
  refine bnd_rl (HL.mul h_rr h_iD) fun e e' h_e => ?_
  refine bnd_rl (HL.mul h_e h_e) fun ee ee' h_ee => ?_
  refine bnd_rl (HL.smul (-2) (HL.mul h_t h_ee)) fun i i' h_i => ?_
  refine bnd_rl (HL.mul h_ee h_La) fun J J' h_J => ?_
  refine bnd_rl (HL.mul (HL.mul h_t (HL.sub (HL.num 3 0) h_z)) (HL.mul h_w2 h_w)) fun u u' h_u => ?_
  exact ⟨h_st, h_z, h_q, h_D, h_La, h_w, h_w2, h_rr, h_iD, h_e, h_ee, h_i, h_J, h_u⟩

structure SPoly.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPoly α) (y_ : SPoly α') : Prop where
  st : R_ x_.st y_.st
  z : R_ x_.z y_.z
  q : R_ x_.q y_.q
  D : R_ x_.D y_.D
  La : R_ x_.La y_.La
  W : R_ x_.W y_.W
  pj : R_ x_.pj y_.pj

theorem poly_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {s : α} {s' : α'} {t : α} {t' : α'} (h_s : rN s s') (h_t : rN t t') :
    SPoly.Rl rN (poly O s t) (poly O' s' t') := by
  unfold poly
  refine bnd_rl (HL.mul h_s h_t) fun st st' h_st => ?_
  refine bnd_rl (HL.mul h_st h_t) fun z z' h_z => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.add (HL.num 1 0) (HL.smul (-3) h_t)) (HL.smul (-3) h_z)) (HL.mul h_z h_t))) fun q q' h_q => ?_
  refine bnd_rl (HL.add (HL.num 1 0) h_z) fun D D' h_D => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.num 1 0) (HL.smul 2 h_st)) h_z)) fun La La' h_La => ?_
  refine bnd_rl (HL.mul (HL.add (HL.num 1 0) h_s) (HL.mul h_D h_D)) fun W W' h_W => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul (HL.mul h_W h_W) h_W) (HL.smul (-64) (HL.mul (HL.mul h_q h_q) (HL.mul (HL.mul h_La h_La) h_La))))) fun pj pj' h_pj => ?_
  exact ⟨h_st, h_z, h_q, h_D, h_La, h_W, h_pj⟩

structure SCorn.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SCorn α) (y_ : SCorn α') : Prop where
  c : R_ x_.c y_.c

theorem corn_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPoly α} {a' : SPoly α'} (h_a : SPoly.Rl rN a a') :
    SCorn.Rl rN (corn O a) (corn O' a') := by
  unfold corn
  refine bnd_rl (HL.nrm (HL.sub (HL.mul (HL.num 531441 24) (HL.mul h_a.q h_a.q)) (HL.mul (HL.mul h_a.D h_a.D) h_a.D))) fun c c' h_c => ?_
  exact ⟨h_c⟩

structure SChA.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SChA α) (y_ : SChA α') : Prop where
  E : R_ x_.E y_.E
  De : R_ x_.De y_.De
  ab : R_ x_.ab y_.ab
  sab : R_ x_.sab y_.sab
  q23 : R_ x_.q23 y_.q23
  ir : R_ x_.ir y_.ir
  dr : R_ x_.dr y_.dr
  de : R_ x_.de y_.de
  dee : R_ x_.dee y_.dee
  dt : R_ x_.dt y_.dt
  d : R_ x_.d y_.d
  jt : R_ x_.jt y_.jt
  dis : R_ x_.dis y_.dis
  c2 : R_ x_.c2 y_.c2
  c1 : R_ x_.c1 y_.c1
  c0 : R_ x_.c0 y_.c0
  di : R_ x_.di y_.di
  rt : R_ x_.rt y_.rt
  ka : R_ x_.ka y_.ka
  kan : R_ x_.kan y_.kan
  S22 : R_ x_.S22 y_.S22
  B2 : R_ x_.B2 y_.B2
  B3 : R_ x_.B3 y_.B3

theorem chA_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {s : α} {s' : α'} {a : α} {a' : α'} {b : α} {b' : α'} {c : SBody α} {c' : SBody α'} {e : SBody α} {e' : SBody α'} (h_s : rN s s') (h_a : rN a a') (h_b : rN b b') (h_c : SBody.Rl rN c c') (h_e : SBody.Rl rN e e') :
    SChA.Rl rN (chA O s a b c e) (chA O' s' a' b' c' e') := by
  unfold chA
  refine bnd_rl (HL.add (HL.num 1 0) h_s) fun E E' h_E => ?_
  refine bnd_rl (HL.sub h_b h_a) fun De De' h_De => ?_
  refine bnd_rl (HL.add h_a h_b) fun ab ab' h_ab => ?_
  refine bnd_rl (HL.mul h_s h_ab) fun sab sab' h_sab => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.add (HL.num (-3) 0) (HL.smul (-3) h_sab)) (HL.mul h_sab h_ab)) (HL.mul h_c.st h_b))) fun q23 q23' h_q23 => ?_
  refine bnd_rl (HL.root 1 (HL.nrm (HL.add (HL.add (HL.mul h_c.rr h_c.rr) (HL.mul h_c.rr h_e.rr)) (HL.mul h_e.rr h_e.rr)))) fun ir ir' h_ir => ?_
  refine bnd_rl (HL.mul h_q23 h_ir) fun dr dr' h_dr => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub (HL.mul h_dr h_c.D) (HL.mul h_c.rr h_sab))) (HL.mul h_c.iD h_e.iD)) fun de de' h_de => ?_
  refine bnd_rl (HL.mul h_de (HL.add h_c.e h_e.e)) fun dee dee' h_dee => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 h_e.ee) (HL.smul 2 (HL.mul h_a h_dee)))) fun dt dt' h_dt => ?_
  refine bnd_rl (HL.mul h_De h_dt) fun d d' h_d => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_dee h_c.La)) (HL.mul h_e.ee (HL.sub (HL.smul 2 h_s) h_sab)))) fun jt jt' h_jt => ?_
  refine bnd_rl (HL.mul h_dt (HL.add h_c.i h_e.i)) fun dis dis' h_dis => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 4 h_jt) (HL.smul 4 (HL.mul h_E h_dt)))) fun c2 c2' h_c2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.smul 4 (HL.mul h_jt h_e.i)) (HL.smul (-4) (HL.mul h_e.J h_dt))) (HL.mul h_E h_dis))) fun c1 c1' h_c1 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_jt (HL.mul h_e.i h_e.i)) (HL.mul h_e.J h_dis))) fun c0 c0' h_c0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_c1 h_c1) (HL.smul (-4) (HL.mul h_c2 h_c0)))) fun di di' h_di => ?_
  refine bnd_rl (HL.mul h_di (HL.root 2 h_di)) fun rt rt' h_rt => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub h_rt h_c1)) (HL.root 1 (HL.smul 2 h_c2))) fun ka ka' h_ka => ?_
  refine bnd_rl (HL.nrm h_ka) fun kan kan' h_kan => ?_
  refine bnd_rl (HL.nrm (HL.sub h_c.J (HL.mul h_E h_ka))) fun S22 S22' h_S22 => ?_
  refine bnd_rl (HL.nrm (HL.add h_c.i (HL.smul 2 h_ka))) fun B2 B2' h_B2 => ?_
  refine bnd_rl (HL.nrm (HL.add h_e.i (HL.smul 2 h_ka))) fun B3 B3' h_B3 => ?_
  exact ⟨h_E, h_De, h_ab, h_sab, h_q23, h_ir, h_dr, h_de, h_dee, h_dt, h_d, h_jt, h_dis, h_c2, h_c1, h_c0, h_di, h_rt, h_ka, h_kan, h_S22, h_B2, h_B3⟩

structure SPrF.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPrF α) (y_ : SPrF α') : Prop where
  iq : R_ x_.iq y_.iq
  K : R_ x_.K y_.K
  t0 : R_ x_.t0 y_.t0
  iB2 : R_ x_.iB2 y_.iB2
  nu : R_ x_.nu y_.nu
  x : R_ x_.x y_.x
  ga2 : R_ x_.ga2 y_.ga2
  g3 : R_ x_.g3 y_.g3
  om : R_ x_.om y_.om
  F : R_ x_.F y_.F

theorem prF_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} (h_k : SKit.Rl rN k k') :
    SPrF.Rl rN (prF O k) (prF O' k') := by
  unfold prF
  refine bnd_rl (HL.root 2 h_k.ka) fun iq iq' h_iq => ?_
  refine bnd_rl (HL.mul h_iq h_iq) fun K K' h_K => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul (HL.num 1 3) (HL.mul h_K h_iq)) (HL.num (-1) 0))) fun t0 t0' h_t0 => ?_
  refine bnd_rl (HL.root 1 h_k.B2) fun iB2 iB2' h_iB2 => ?_
  refine bnd_rl (HL.mul h_k.S2 h_iB2) fun nu nu' h_nu => ?_
  refine bnd_rl (HL.mul h_iB2 h_k.d) fun x x' h_x => ?_
  refine bnd_rl (HL.mul h_k.Sq (HL.mul h_x h_x)) fun ga2 ga2' h_ga2 => ?_
  refine bnd_rl (HL.mul (HL.mul h_k.S2 h_x) h_ga2) fun g3 g3' h_g3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) h_g3)) fun om om' h_om => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_t0 h_om) (HL.mul (HL.mul h_k.u h_k.v) (HL.mul h_k.E h_g3)))) fun F F' h_F => ?_
  exact ⟨h_iq, h_K, h_t0, h_iB2, h_nu, h_x, h_ga2, h_g3, h_om, h_F⟩


theorem prFn_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} (h_k : SKit.Rl rN k k') :
    SPrF.Rl rN (prFn O k) (prFn O' k') := by
  unfold prFn
  refine bnd_rl (HL.root 2 h_k.ka) fun iq iq' h_iq => ?_
  refine bnd_rl (HL.mul h_iq h_iq) fun K K' h_K => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.neg (HL.mul (HL.num 1 3) (HL.mul h_K h_iq))) (HL.num (-1) 0))) fun t0 t0' h_t0 => ?_
  refine bnd_rl (HL.root 1 h_k.B2) fun iB2 iB2' h_iB2 => ?_
  refine bnd_rl (HL.mul h_k.S2 h_iB2) fun nu nu' h_nu => ?_
  refine bnd_rl (HL.mul h_iB2 h_k.d) fun x x' h_x => ?_
  refine bnd_rl (HL.mul h_k.Sq (HL.mul h_x h_x)) fun ga2 ga2' h_ga2 => ?_
  refine bnd_rl (HL.mul (HL.mul h_k.S2 h_x) h_ga2) fun g3 g3' h_g3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) h_g3)) fun om om' h_om => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_t0 h_om) (HL.mul (HL.mul h_k.u h_k.v) (HL.mul h_k.E h_g3)))) fun F F' h_F => ?_
  exact ⟨h_iq, h_K, h_t0, h_iB2, h_nu, h_x, h_ga2, h_g3, h_om, h_F⟩

structure SPrK.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPrK α) (y_ : SPrK α') : Prop where
  A : R_ x_.A y_.A
  n2 : R_ x_.n2 y_.n2
  w : R_ x_.w y_.w
  rt : R_ x_.rt y_.rt
  xi : R_ x_.xi y_.xi
  X2 : R_ x_.X2 y_.X2
  X3 : R_ x_.X3 y_.X3
  x2 : R_ x_.x2 y_.x2
  x3 : R_ x_.x3 y_.x3
  L : R_ x_.L y_.L
  gd : R_ x_.gd y_.gd
  vB : R_ x_.vB y_.vB
  kz : R_ x_.kz y_.kz

theorem prK_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') :
    SPrK.Rl rN (prK O k f) (prK O' k' f') := by
  unfold prK
  refine bnd_rl (HL.mul h_k.T h_f.K) fun A A' h_A => ?_
  refine bnd_rl (HL.mul h_k.Sq (HL.mul h_f.iB2 h_f.iB2)) fun n2 n2' h_n2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_A h_A) (HL.smul 4 (HL.mul h_f.K h_n2)))) fun w w' h_w => ?_
  refine bnd_rl (HL.mul h_w (HL.root 2 h_w)) fun rt rt' h_rt => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.nrm (HL.add h_A h_rt))) fun xi xi' h_xi => ?_
  refine bnd_rl (HL.mul h_xi h_k.B2) fun X2 X2' h_X2 => ?_
  refine bnd_rl (HL.mul h_xi h_k.B3) fun X3 X3' h_X3 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_X2 h_k.T)) fun x2 x2' h_x2 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_X3 h_k.T)) fun x3 x3' h_x3 => ?_
  refine bnd_rl (HL.mul h_xi h_k.d) fun L L' h_L => ?_
  refine bnd_rl (HL.mul h_f.ga2 h_f.nu) fun gd gd' h_gd => ?_
  refine bnd_rl (HL.mul h_k.v h_k.B3) fun vB vB' h_vB => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_x3 h_f.om) (HL.mul h_vB (HL.mul h_gd h_L)))) fun kz kz' h_kz => ?_
  exact ⟨h_A, h_n2, h_w, h_rt, h_xi, h_X2, h_X3, h_x2, h_x3, h_L, h_gd, h_vB, h_kz⟩


theorem prKn_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') :
    SPrK.Rl rN (prKn O k f) (prKn O' k' f') := by
  unfold prKn
  refine bnd_rl (HL.mul h_k.T h_f.K) fun A A' h_A => ?_
  refine bnd_rl (HL.mul h_k.Sq (HL.mul h_f.iB2 h_f.iB2)) fun n2 n2' h_n2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_A h_A) (HL.smul 4 (HL.mul h_f.K h_n2)))) fun w w' h_w => ?_
  refine bnd_rl (HL.mul h_w (HL.root 2 h_w)) fun rt rt' h_rt => ?_
  refine bnd_rl (HL.smul 2 (HL.mul (HL.mul h_f.K h_n2) (HL.root 1 (HL.sub h_rt h_A)))) fun xi xi' h_xi => ?_
  refine bnd_rl (HL.mul h_xi h_k.B2) fun X2 X2' h_X2 => ?_
  refine bnd_rl (HL.mul h_xi h_k.B3) fun X3 X3' h_X3 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_X2 h_k.T)) fun x2 x2' h_x2 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_X3 h_k.T)) fun x3 x3' h_x3 => ?_
  refine bnd_rl (HL.mul h_xi h_k.d) fun L L' h_L => ?_
  refine bnd_rl (HL.mul h_f.ga2 h_f.nu) fun gd gd' h_gd => ?_
  refine bnd_rl (HL.mul h_k.v h_k.B3) fun vB vB' h_vB => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_x3 h_f.om) (HL.mul h_vB (HL.mul h_gd h_L)))) fun kz kz' h_kz => ?_
  exact ⟨h_A, h_n2, h_w, h_rt, h_xi, h_X2, h_X3, h_x2, h_x3, h_L, h_gd, h_vB, h_kz⟩

structure SPrM.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPrM α) (y_ : SPrM α') : Prop where
  io : R_ x_.io y_.io
  go : R_ x_.go y_.go
  m : R_ x_.m y_.m
  n : R_ x_.n y_.n
  M : R_ x_.M y_.M
  z2 : R_ x_.z2 y_.z2
  z3 : R_ x_.z3 y_.z3
  nn : R_ x_.nn y_.nn

theorem prM_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') (h_j : SPrK.Rl rN j j') :
    SPrM.Rl rN (prM O k f j) (prM O' k' f' j') := by
  unfold prM
  refine bnd_rl (HL.root 1 h_f.om) fun io io' h_io => ?_
  refine bnd_rl (HL.mul h_j.gd h_io) fun go go' h_go => ?_
  refine bnd_rl (HL.smul 2 (HL.mul h_j.vB h_go)) fun m m' h_m => ?_
  refine bnd_rl (HL.smul (-2) (HL.mul (HL.mul h_k.u h_k.B2) h_go)) fun n n' h_n => ?_
  refine bnd_rl (HL.add (HL.add (HL.num 2 0) h_m) h_n) fun M M' h_M => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 h_j.x2) (HL.mul h_n h_j.L))) fun z2 z2' h_z2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.smul 2 h_j.x3) (HL.mul h_m h_j.L))) fun z3 z3' h_z3 => ?_
  refine bnd_rl (HL.mul h_n h_n) fun nn nn' h_nn => ?_
  exact ⟨h_io, h_go, h_m, h_n, h_M, h_z2, h_z3, h_nn⟩

structure SPrR.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPrR α) (y_ : SPrR α') : Prop where
  c0 : R_ x_.c0 y_.c0
  h : R_ x_.h y_.h
  ir : R_ x_.ir y_.ir
  rho : R_ x_.rho y_.rho
  y2 : R_ x_.y2 y_.y2
  t2 : R_ x_.t2 y_.t2
  hq : R_ x_.hq y_.hq
  iq0 : R_ x_.iq0 y_.iq0
  R : R_ x_.R y_.R
  J : R_ x_.J y_.J

theorem prR_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') :
    SPrR.Rl rN (prR O j a) (prR O' j' a') := by
  unfold prR
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.m h_j.x2) (HL.mul h_a.n h_j.x3))) fun c0 c0' h_c0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_c0 h_c0) (HL.mul h_a.M h_a.M))) fun h h' h_h => ?_
  refine bnd_rl (HL.root 2 h_h) fun ir ir' h_ir => ?_
  refine bnd_rl (HL.mul h_h h_ir) fun rho rho' h_rho => ?_
  refine bnd_rl (HL.root 2 h_a.z2) fun y2 y2' h_y2 => ?_
  refine bnd_rl (HL.mul h_a.m h_y2) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.nrm (HL.add h_rho h_c0))) fun hq hq' h_hq => ?_
  refine bnd_rl (HL.root 2 h_hq) fun iq0 iq0' h_iq0 => ?_
  refine bnd_rl (HL.mul (HL.mul h_a.M h_iq0) h_ir) fun R R' h_R => ?_
  refine bnd_rl (HL.smul 2 (HL.mul (HL.mul h_hq h_iq0) h_ir)) fun J J' h_J => ?_
  exact ⟨h_c0, h_h, h_ir, h_rho, h_y2, h_t2, h_hq, h_iq0, h_R, h_J⟩

structure SG1.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SG1 α) (y_ : SG1 α') : Prop where
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem g1_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') :
    SG1.Rl rN (g1 O a r) (g1 O' a' r') := by
  unfold g1
  refine bnd_rl (HL.nrm (HL.add h_r.R h_r.t2)) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_a.nn (HL.mul h_a.z3 (HL.mul h_t3 h_t3)))) fun G G' h_G => ?_
  exact ⟨h_t3, h_G⟩

structure SG2.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SG2 α) (y_ : SG2 α') : Prop where
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem g2_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') :
    SG2.Rl rN (g2 O a r) (g2 O' a' r') := by
  unfold g2
  refine bnd_rl (HL.nrm (HL.sub h_r.R h_r.t2)) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_a.nn (HL.mul h_a.z3 (HL.mul h_t3 h_t3)))) fun G G' h_G => ?_
  exact ⟨h_t3, h_G⟩

structure SG3.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SG3 α) (y_ : SG3 α') : Prop where
  G : R_ x_.G y_.G

theorem g3_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} (h_a : SPrM.Rl rN a a') :
    SG3.Rl rN (g3 O a) (g3 O' a') := by
  unfold g3
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_a.nn h_a.z2) (HL.mul (HL.mul h_a.m h_a.m) h_a.z3))) fun G G' h_G => ?_
  exact ⟨h_G⟩

structure SG4.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SG4 α) (y_ : SG4 α') : Prop where
  s2 : R_ x_.s2 y_.s2
  G : R_ x_.G y_.G

theorem g4_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') :
    SG4.Rl rN (g4 O a r) (g4 O' a' r') := by
  unfold g4
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_r.t2 h_r.t2) (HL.mul h_r.J h_r.J))) fun s2 s2' h_s2 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_a.nn (HL.mul h_a.z3 h_s2))) fun G G' h_G => ?_
  exact ⟨h_s2, h_G⟩

structure SG5.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SG5 α) (y_ : SG5 α') : Prop where
  s2 : R_ x_.s2 y_.s2
  G : R_ x_.G y_.G

theorem g5_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') :
    SG5.Rl rN (g5 O a r) (g5 O' a' r') := by
  unfold g5
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_r.t2 h_r.t2) (HL.mul h_r.J h_r.J))) fun s2 s2' h_s2 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_a.nn (HL.mul h_a.z3 h_s2))) fun G G' h_G => ?_
  exact ⟨h_s2, h_G⟩

structure SG7.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SG7 α) (y_ : SG7 α') : Prop where
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem g7_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') :
    SG7.Rl rN (g7 O a r) (g7 O' a' r') := by
  unfold g7
  refine bnd_rl (HL.nrm (HL.add h_r.J h_r.t2)) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_a.nn (HL.mul h_a.z3 (HL.mul h_t3 h_t3)))) fun G G' h_G => ?_
  exact ⟨h_t3, h_G⟩

structure SG8.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SG8 α) (y_ : SG8 α') : Prop where
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem g8_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') :
    SG8.Rl rN (g8 O a r) (g8 O' a' r') := by
  unfold g8
  refine bnd_rl (HL.nrm (HL.sub h_r.J h_r.t2)) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_a.nn (HL.mul h_a.z3 (HL.mul h_t3 h_t3)))) fun G G' h_G => ?_
  exact ⟨h_t3, h_G⟩

structure SG9.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SG9 α) (y_ : SG9 α') : Prop where
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem g9_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') :
    SG9.Rl rN (g9 O a r) (g9 O' a' r') := by
  unfold g9
  refine bnd_rl (HL.add (HL.add h_r.R h_r.J) h_r.t2) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_a.nn (HL.mul h_a.z3 (HL.mul h_t3 h_t3)))) fun G G' h_G => ?_
  exact ⟨h_t3, h_G⟩

structure SHol.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SHol α) (y_ : SHol α') : Prop where
  c : R_ x_.c y_.c
  Hc : R_ x_.Hc y_.Hc

theorem hol_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} {a : SPrM α} {a' : SPrM α'} (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') (h_a : SPrM.Rl rN a a') :
    SHol.Rl rN (hol O k f a) (hol O' k' f' a') := by
  unfold hol
  refine bnd_rl (HL.mul h_f.nu h_k.d) fun c c' h_c => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_c (HL.nrm (HL.add (HL.add (HL.add (HL.num 1 0) (HL.mul (HL.num 1 1) h_f.iq)) (HL.smul 2 (HL.mul h_a.m (HL.nrm (HL.sub (HL.num 1 0) h_k.a2))))) (HL.smul 2 (HL.mul h_a.n (HL.nrm (HL.sub (HL.num 1 0) h_k.a3))))))) (HL.mul (HL.mul h_a.m h_a.n) (HL.nrm (HL.sub (HL.num 1 0) h_c))))) fun Hc Hc' h_Hc => ?_
  exact ⟨h_c, h_Hc⟩

structure SPrW.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPrW α) (y_ : SPrW α') : Prop where
  ed : R_ x_.ed y_.ed
  w : R_ x_.w y_.w
  mw : R_ x_.mw y_.mw
  m : R_ x_.m y_.m
  z3 : R_ x_.z3 y_.z3
  z2 : R_ x_.z2 y_.z2
  w3 : R_ x_.w3 y_.w3

theorem prW_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') (h_j : SPrK.Rl rN j j') :
    SPrW.Rl rN (prW O k f j) (prW O' k' f' j') := by
  unfold prW
  refine bnd_rl (HL.mul h_k.E h_k.d) fun ed ed' h_ed => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.num 1 1) (HL.mul (HL.mul h_k.v h_ed) (HL.root 1 (HL.mul h_f.t0 h_k.B2))))) fun w w' h_w => ?_
  refine bnd_rl (HL.neg (HL.mul h_j.vB (HL.root 1 (HL.mul h_k.u h_k.B2)))) fun mw mw' h_mw => ?_
  refine bnd_rl (HL.smul 2 (HL.mul (HL.mul h_f.t0 h_k.B3) (HL.root 1 (HL.mul h_k.u h_ed)))) fun m m' h_m => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.smul 2 h_j.x3) (HL.mul h_m h_j.L))) fun z3 z3' h_z3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 (HL.mul h_w h_j.x2)) h_j.L)) fun z2 z2' h_z2 => ?_
  refine bnd_rl (HL.mul h_w (HL.mul h_w h_w)) fun w3 w3' h_w3 => ?_
  exact ⟨h_ed, h_w, h_mw, h_m, h_z3, h_z2, h_w3⟩

structure SW1.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SW1 α) (y_ : SW1 α') : Prop where
  M : R_ x_.M y_.M
  c0 : R_ x_.c0 y_.c0
  h : R_ x_.h y_.h
  ir : R_ x_.ir y_.ir
  rho : R_ x_.rho y_.rho
  y2 : R_ x_.y2 y_.y2
  t2 : R_ x_.t2 y_.t2
  hq : R_ x_.hq y_.hq
  iq0 : R_ x_.iq0 y_.iq0
  y0 : R_ x_.y0 y_.y0
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem w1_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {a : SPrW α} {a' : SPrW α'} (h_j : SPrK.Rl rN j j') (h_a : SPrW.Rl rN a a') :
    SW1.Rl rN (w1 O j a) (w1 O' j' a') := by
  unfold w1
  refine bnd_rl (HL.add (HL.add (HL.num 1 0) (HL.smul 2 h_a.w)) h_a.mw) fun M M' h_M => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.mw h_j.x2) h_j.x3)) fun c0 c0' h_c0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_c0 h_c0) (HL.mul h_M h_M))) fun h h' h_h => ?_
  refine bnd_rl (HL.root 2 h_h) fun ir ir' h_ir => ?_
  refine bnd_rl (HL.mul h_h h_ir) fun rho rho' h_rho => ?_
  refine bnd_rl (HL.root 2 h_a.z2) fun y2 y2' h_y2 => ?_
  refine bnd_rl (HL.mul h_a.m h_y2) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.nrm (HL.add h_rho h_c0))) fun hq hq' h_hq => ?_
  refine bnd_rl (HL.root 2 h_hq) fun iq0 iq0' h_iq0 => ?_
  refine bnd_rl (HL.mul (HL.mul h_M h_iq0) h_ir) fun y0 y0' h_y0 => ?_
  refine bnd_rl (HL.nrm (HL.add h_y0 h_t2)) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_a.w3 (HL.mul h_a.z3 (HL.mul h_t3 h_t3))))) fun G G' h_G => ?_
  exact ⟨h_M, h_c0, h_h, h_ir, h_rho, h_y2, h_t2, h_hq, h_iq0, h_y0, h_t3, h_G⟩

structure SW2.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SW2 α) (y_ : SW2 α') : Prop where
  M : R_ x_.M y_.M
  c0 : R_ x_.c0 y_.c0
  h : R_ x_.h y_.h
  ir : R_ x_.ir y_.ir
  rho : R_ x_.rho y_.rho
  y2 : R_ x_.y2 y_.y2
  t2 : R_ x_.t2 y_.t2
  hq : R_ x_.hq y_.hq
  iq0 : R_ x_.iq0 y_.iq0
  y0 : R_ x_.y0 y_.y0
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem w2_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {a : SPrW α} {a' : SPrW α'} (h_j : SPrK.Rl rN j j') (h_a : SPrW.Rl rN a a') :
    SW2.Rl rN (w2 O j a) (w2 O' j' a') := by
  unfold w2
  refine bnd_rl (HL.add (HL.add (HL.num 1 0) (HL.smul 2 h_a.w)) h_a.mw) fun M M' h_M => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.mw h_j.x2) h_j.x3)) fun c0 c0' h_c0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_c0 h_c0) (HL.mul h_M h_M))) fun h h' h_h => ?_
  refine bnd_rl (HL.root 2 h_h) fun ir ir' h_ir => ?_
  refine bnd_rl (HL.mul h_h h_ir) fun rho rho' h_rho => ?_
  refine bnd_rl (HL.root 2 h_a.z2) fun y2 y2' h_y2 => ?_
  refine bnd_rl (HL.mul h_a.m h_y2) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.nrm (HL.add h_rho h_c0))) fun hq hq' h_hq => ?_
  refine bnd_rl (HL.root 2 h_hq) fun iq0 iq0' h_iq0 => ?_
  refine bnd_rl (HL.mul (HL.mul h_M h_iq0) h_ir) fun y0 y0' h_y0 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_y0 h_t2)) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_a.w3 (HL.mul h_a.z3 (HL.mul h_t3 h_t3))))) fun G G' h_G => ?_
  exact ⟨h_M, h_c0, h_h, h_ir, h_rho, h_y2, h_t2, h_hq, h_iq0, h_y0, h_t3, h_G⟩

structure SW3.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SW3 α) (y_ : SW3 α') : Prop where
  G : R_ x_.G y_.G

theorem w3_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {a : SPrW α} {a' : SPrW α'} (h_j : SPrK.Rl rN j j') (h_a : SPrW.Rl rN a a') :
    SW3.Rl rN (w3 O j a) (w3 O' j' a') := by
  unfold w3
  refine bnd_rl (HL.nrm (HL.sub h_a.z2 (HL.mul h_a.w3 (HL.mul (HL.mul h_a.m h_a.m) h_a.z3)))) fun G G' h_G => ?_
  exact ⟨h_G⟩

structure SW4.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SW4 α) (y_ : SW4 α') : Prop where
  M : R_ x_.M y_.M
  c0 : R_ x_.c0 y_.c0
  h : R_ x_.h y_.h
  ir : R_ x_.ir y_.ir
  rho : R_ x_.rho y_.rho
  y2 : R_ x_.y2 y_.y2
  t2 : R_ x_.t2 y_.t2
  hq : R_ x_.hq y_.hq
  s2 : R_ x_.s2 y_.s2
  G : R_ x_.G y_.G

theorem w4_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {a : SPrW α} {a' : SPrW α'} (h_j : SPrK.Rl rN j j') (h_a : SPrW.Rl rN a a') :
    SW4.Rl rN (w4 O j a) (w4 O' j' a') := by
  unfold w4
  refine bnd_rl (HL.add (HL.add (HL.num 1 0) (HL.smul 2 h_a.w)) h_a.mw) fun M M' h_M => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.mw h_j.x2) h_j.x3)) fun c0 c0' h_c0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_c0 h_c0) (HL.mul h_M h_M))) fun h h' h_h => ?_
  refine bnd_rl (HL.root 2 h_h) fun ir ir' h_ir => ?_
  refine bnd_rl (HL.mul h_h h_ir) fun rho rho' h_rho => ?_
  refine bnd_rl (HL.root 2 h_a.z2) fun y2 y2' h_y2 => ?_
  refine bnd_rl (HL.mul h_a.m h_y2) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.nrm (HL.add h_rho h_c0))) fun hq hq' h_hq => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_t2 h_t2) (HL.smul 4 (HL.mul h_hq (HL.mul h_ir h_ir))))) fun s2 s2' h_s2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_a.w3 (HL.mul h_a.z3 h_s2)))) fun G G' h_G => ?_
  exact ⟨h_M, h_c0, h_h, h_ir, h_rho, h_y2, h_t2, h_hq, h_s2, h_G⟩

structure SW5.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SW5 α) (y_ : SW5 α') : Prop where
  M : R_ x_.M y_.M
  c0 : R_ x_.c0 y_.c0
  h : R_ x_.h y_.h
  ir : R_ x_.ir y_.ir
  rho : R_ x_.rho y_.rho
  y2 : R_ x_.y2 y_.y2
  t2 : R_ x_.t2 y_.t2
  hq : R_ x_.hq y_.hq
  s2 : R_ x_.s2 y_.s2
  G : R_ x_.G y_.G

theorem w5_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {a : SPrW α} {a' : SPrW α'} (h_j : SPrK.Rl rN j j') (h_a : SPrW.Rl rN a a') :
    SW5.Rl rN (w5 O j a) (w5 O' j' a') := by
  unfold w5
  refine bnd_rl (HL.add (HL.add (HL.num 1 0) (HL.smul 2 h_a.w)) h_a.mw) fun M M' h_M => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.mw h_j.x2) h_j.x3)) fun c0 c0' h_c0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_c0 h_c0) (HL.mul h_M h_M))) fun h h' h_h => ?_
  refine bnd_rl (HL.root 2 h_h) fun ir ir' h_ir => ?_
  refine bnd_rl (HL.mul h_h h_ir) fun rho rho' h_rho => ?_
  refine bnd_rl (HL.root 2 h_a.z2) fun y2 y2' h_y2 => ?_
  refine bnd_rl (HL.mul h_a.m h_y2) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.nrm (HL.add h_rho h_c0))) fun hq hq' h_hq => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_t2 h_t2) (HL.smul (-4) (HL.mul h_hq (HL.mul h_ir h_ir))))) fun s2 s2' h_s2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_a.w3 (HL.mul h_a.z3 h_s2)))) fun G G' h_G => ?_
  exact ⟨h_M, h_c0, h_h, h_ir, h_rho, h_y2, h_t2, h_hq, h_s2, h_G⟩

structure SW7.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SW7 α) (y_ : SW7 α') : Prop where
  M : R_ x_.M y_.M
  c0 : R_ x_.c0 y_.c0
  h : R_ x_.h y_.h
  ir : R_ x_.ir y_.ir
  rho : R_ x_.rho y_.rho
  y2 : R_ x_.y2 y_.y2
  t2 : R_ x_.t2 y_.t2
  hq : R_ x_.hq y_.hq
  iq0 : R_ x_.iq0 y_.iq0
  y0 : R_ x_.y0 y_.y0
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem w7_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {a : SPrW α} {a' : SPrW α'} (h_j : SPrK.Rl rN j j') (h_a : SPrW.Rl rN a a') :
    SW7.Rl rN (w7 O j a) (w7 O' j' a') := by
  unfold w7
  refine bnd_rl (HL.add (HL.add (HL.num 1 0) (HL.smul 2 h_a.w)) h_a.mw) fun M M' h_M => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.mw h_j.x2) h_j.x3)) fun c0 c0' h_c0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_c0 h_c0) (HL.mul h_M h_M))) fun h h' h_h => ?_
  refine bnd_rl (HL.root 2 h_h) fun ir ir' h_ir => ?_
  refine bnd_rl (HL.mul h_h h_ir) fun rho rho' h_rho => ?_
  refine bnd_rl (HL.root 2 h_a.z2) fun y2 y2' h_y2 => ?_
  refine bnd_rl (HL.mul h_a.m h_y2) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.nrm (HL.add h_rho h_c0))) fun hq hq' h_hq => ?_
  refine bnd_rl (HL.root 2 h_hq) fun iq0 iq0' h_iq0 => ?_
  refine bnd_rl (HL.smul 2 (HL.mul (HL.mul h_hq h_iq0) h_ir)) fun y0 y0' h_y0 => ?_
  refine bnd_rl (HL.nrm (HL.add h_y0 h_t2)) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_a.w3 (HL.mul h_a.z3 (HL.mul h_t3 h_t3))))) fun G G' h_G => ?_
  exact ⟨h_M, h_c0, h_h, h_ir, h_rho, h_y2, h_t2, h_hq, h_iq0, h_y0, h_t3, h_G⟩

structure SW8.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SW8 α) (y_ : SW8 α') : Prop where
  M : R_ x_.M y_.M
  c0 : R_ x_.c0 y_.c0
  h : R_ x_.h y_.h
  ir : R_ x_.ir y_.ir
  rho : R_ x_.rho y_.rho
  y2 : R_ x_.y2 y_.y2
  t2 : R_ x_.t2 y_.t2
  hq : R_ x_.hq y_.hq
  iq0 : R_ x_.iq0 y_.iq0
  y0 : R_ x_.y0 y_.y0
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem w8_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {a : SPrW α} {a' : SPrW α'} (h_j : SPrK.Rl rN j j') (h_a : SPrW.Rl rN a a') :
    SW8.Rl rN (w8 O j a) (w8 O' j' a') := by
  unfold w8
  refine bnd_rl (HL.add (HL.add (HL.num 1 0) (HL.smul 2 h_a.w)) h_a.mw) fun M M' h_M => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.mw h_j.x2) h_j.x3)) fun c0 c0' h_c0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_c0 h_c0) (HL.mul h_M h_M))) fun h h' h_h => ?_
  refine bnd_rl (HL.root 2 h_h) fun ir ir' h_ir => ?_
  refine bnd_rl (HL.mul h_h h_ir) fun rho rho' h_rho => ?_
  refine bnd_rl (HL.root 2 h_a.z2) fun y2 y2' h_y2 => ?_
  refine bnd_rl (HL.mul h_a.m h_y2) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.nrm (HL.add h_rho h_c0))) fun hq hq' h_hq => ?_
  refine bnd_rl (HL.root 2 h_hq) fun iq0 iq0' h_iq0 => ?_
  refine bnd_rl (HL.smul 2 (HL.mul (HL.mul h_hq h_iq0) h_ir)) fun y0 y0' h_y0 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_y0 h_t2)) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_a.w3 (HL.mul h_a.z3 (HL.mul h_t3 h_t3))))) fun G G' h_G => ?_
  exact ⟨h_M, h_c0, h_h, h_ir, h_rho, h_y2, h_t2, h_hq, h_iq0, h_y0, h_t3, h_G⟩

structure SW9.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SW9 α) (y_ : SW9 α') : Prop where
  M : R_ x_.M y_.M
  c0 : R_ x_.c0 y_.c0
  h : R_ x_.h y_.h
  ir : R_ x_.ir y_.ir
  rho : R_ x_.rho y_.rho
  y2 : R_ x_.y2 y_.y2
  t2 : R_ x_.t2 y_.t2
  hq : R_ x_.hq y_.hq
  iq0 : R_ x_.iq0 y_.iq0
  t3 : R_ x_.t3 y_.t3
  G : R_ x_.G y_.G

theorem w9_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {a : SPrW α} {a' : SPrW α'} (h_j : SPrK.Rl rN j j') (h_a : SPrW.Rl rN a a') :
    SW9.Rl rN (w9 O j a) (w9 O' j' a') := by
  unfold w9
  refine bnd_rl (HL.add (HL.add (HL.num 1 0) (HL.smul 2 h_a.w)) h_a.mw) fun M M' h_M => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.mw h_j.x2) h_j.x3)) fun c0 c0' h_c0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_c0 h_c0) (HL.mul h_M h_M))) fun h h' h_h => ?_
  refine bnd_rl (HL.root 2 h_h) fun ir ir' h_ir => ?_
  refine bnd_rl (HL.mul h_h h_ir) fun rho rho' h_rho => ?_
  refine bnd_rl (HL.root 2 h_a.z2) fun y2 y2' h_y2 => ?_
  refine bnd_rl (HL.mul h_a.m h_y2) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.nrm (HL.add h_rho h_c0))) fun hq hq' h_hq => ?_
  refine bnd_rl (HL.root 2 h_hq) fun iq0 iq0' h_iq0 => ?_
  refine bnd_rl (HL.add (HL.add (HL.mul (HL.mul h_M h_iq0) h_ir) (HL.smul 2 (HL.mul (HL.mul h_hq h_iq0) h_ir))) h_t2) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_a.w3 (HL.mul h_a.z3 (HL.mul h_t3 h_t3))))) fun G G' h_G => ?_
  exact ⟨h_M, h_c0, h_h, h_ir, h_rho, h_y2, h_t2, h_hq, h_iq0, h_t3, h_G⟩

structure SBodyE.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SBodyE α) (y_ : SBodyE α') : Prop where
  zz : R_ x_.zz y_.zz
  e5 : R_ x_.e5 y_.e5
  R : R_ x_.R y_.R
  L : R_ x_.L y_.L
  et : R_ x_.et y_.et

theorem bodyE_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {b : SBody α} {b' : SBody α'} {t : α} {t' : α'} (h_b : SBody.Rl rN b b') (h_t : rN t t') :
    SBodyE.Rl rN (bodyE O b t) (bodyE O' b' t') := by
  unfold bodyE
  refine bnd_rl (HL.mul h_b.z h_b.z) fun zz zz' h_zz => ?_
  refine bnd_rl (HL.mul (HL.mul h_b.ee h_b.ee) h_b.e) fun e5 e5' h_e5 => ?_
  refine bnd_rl (HL.mul h_e5 (HL.nrm (HL.add (HL.add (HL.num 1 0) (HL.smul (-10) h_b.z)) (HL.smul 5 h_zz)))) fun R R' h_R => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.mul h_t h_e5) (HL.nrm (HL.add (HL.add (HL.num 5 0) (HL.smul (-10) h_b.z)) h_zz)))) fun L L' h_L => ?_
  refine bnd_rl (HL.smul (-8) (HL.mul (HL.mul (HL.mul h_t h_t) h_t) (HL.mul (HL.mul h_b.ee (HL.nrm (HL.add (HL.add (HL.num 5 0) (HL.smul (-2) h_b.z)) h_zz))) (HL.mul (HL.mul h_b.iD h_b.iD) h_b.iD)))) fun et et' h_et => ?_
  exact ⟨h_zz, h_e5, h_R, h_L, h_et⟩

structure SForm.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SForm α) (y_ : SForm α') : Prop where
  t0 : R_ x_.t0 y_.t0
  k1 : R_ x_.k1 y_.k1
  id : R_ x_.id y_.id
  iE : R_ x_.iE y_.iE
  w : R_ x_.w y_.w
  P2 : R_ x_.P2 y_.P2
  P3 : R_ x_.P3 y_.P3
  us : R_ x_.us y_.us
  tk : R_ x_.tk y_.tk
  uE : R_ x_.uE y_.uE
  Bs : R_ x_.Bs y_.Bs
  BB : R_ x_.BB y_.BB
  x : R_ x_.x y_.x
  sL2 : R_ x_.sL2 y_.sL2
  sL3 : R_ x_.sL3 y_.sL3
  P2b : R_ x_.P2b y_.P2b
  P3b : R_ x_.P3b y_.P3b
  ee : R_ x_.ee y_.ee
  ew : R_ x_.ew y_.ew
  ea : R_ x_.ea y_.ea
  ww : R_ x_.ww y_.ww
  wa : R_ x_.wa y_.wa
  aa : R_ x_.aa y_.aa
  c11 : R_ x_.c11 y_.c11
  c12 : R_ x_.c12 y_.c12
  c13 : R_ x_.c13 y_.c13
  c22 : R_ x_.c22 y_.c22
  c23 : R_ x_.c23 y_.c23
  c33 : R_ x_.c33 y_.c33
  Dh : R_ x_.Dh y_.Dh

theorem form_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {l : SKitE α} {l' : SKitE α'} {f : SPrF α} {f' : SPrF α'} {a : SPrM α} {a' : SPrM α'} (h_k : SKit.Rl rN k k') (h_l : SKitE.Rl rN l l') (h_f : SPrF.Rl rN f f') (h_a : SPrM.Rl rN a a') :
    SForm.Rl rN (form O k l f a) (form O' k' l' f' a') := by
  unfold form
  refine bnd_rl (HL.mul (HL.mul h_k.u h_k.v) (HL.mul h_k.E (HL.mul h_f.g3 h_a.io))) fun t0 t0' h_t0 => ?_
  refine bnd_rl (HL.smul 32 (HL.mul (HL.mul (HL.mul h_k.ka h_k.ka) h_k.ka) h_f.iq)) fun k1 k1' h_k1 => ?_
  refine bnd_rl (HL.root 1 h_k.d) fun id id' h_id => ?_
  refine bnd_rl (HL.root 1 h_k.E) fun iE iE' h_iE => ?_
  refine bnd_rl (HL.smul 4 (HL.mul h_iE h_id)) fun w w' h_w => ?_
  refine bnd_rl (HL.mul h_w (HL.mul h_k.u h_k.B3)) fun P2 P2' h_P2 => ?_
  refine bnd_rl (HL.mul h_w (HL.mul h_k.v h_k.B2)) fun P3 P3' h_P3 => ?_
  refine bnd_rl (HL.sub (HL.num 1 0) h_k.s) fun us us' h_us => ?_
  refine bnd_rl (HL.mul h_t0 h_k1) fun tk tk' h_tk => ?_
  refine bnd_rl (HL.mul h_us h_iE) fun uE uE' h_uE => ?_
  refine bnd_rl (HL.nrm (HL.add h_k.B2 h_k.B3)) fun Bs Bs' h_Bs => ?_
  refine bnd_rl (HL.mul h_k.B2 h_k.B3) fun BB BB' h_BB => ?_
  refine bnd_rl (HL.mul h_k.B3 h_f.iB2) fun x x' h_x => ?_
  refine bnd_rl (HL.mul h_k.s h_l.L2) fun sL2 sL2' h_sL2 => ?_
  refine bnd_rl (HL.mul h_k.s h_l.L3) fun sL3 sL3' h_sL3 => ?_
  refine bnd_rl (HL.mul h_P2 h_k.B3) fun P2b P2b' h_P2b => ?_
  refine bnd_rl (HL.mul h_P3 h_k.B2) fun P3b P3b' h_P3b => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.sub (HL.add (HL.mul h_tk (HL.mul h_uE h_uE)) (HL.mul h_P2 h_l.R2)) (HL.mul h_P3 h_l.R3)) (HL.smul (-4) (HL.mul (HL.mul h_f.om (HL.mul h_k.S22 h_x)) h_iE))) (HL.smul (-12) (HL.mul (HL.mul h_k.s h_k.ka) h_iE)))) fun ee ee' h_ee => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.sub (HL.add (HL.mul h_tk (HL.mul h_uE h_Bs)) (HL.mul h_P2b (HL.nrm (HL.sub h_l.R2 h_sL2)))) (HL.mul h_P3b (HL.nrm (HL.sub h_l.R3 h_sL3)))) (HL.smul 6 (HL.mul (HL.mul h_k.s h_BB) h_iE)))) fun ew ew' h_ew => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.sub (HL.smul 2 (HL.mul h_tk (HL.mul h_uE h_iE))) (HL.mul h_P2 h_l.L2)) (HL.mul h_P3 h_l.L3)) (HL.smul 12 (HL.mul h_k.ka h_iE)))) fun ea ea' h_ea => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.sub (HL.add (HL.mul h_tk (HL.mul h_Bs h_Bs)) (HL.mul (HL.mul h_P2b h_k.B3) (HL.nrm (HL.add (HL.mul h_us h_l.R2) (HL.smul (-2) h_sL2))))) (HL.mul (HL.mul h_P3b h_k.B2) (HL.nrm (HL.add (HL.mul h_us h_l.R3) (HL.smul (-2) h_sL3))))) (HL.smul 12 (HL.mul (HL.mul h_k.S22 (HL.mul h_k.B3 h_k.B3)) h_iE)))) fun ww ww' h_ww => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.sub (HL.smul 2 (HL.mul h_tk (HL.mul h_Bs h_iE))) (HL.mul h_P2b (HL.nrm (HL.add h_l.R2 h_l.L2)))) (HL.mul h_P3b (HL.nrm (HL.add h_l.R3 h_l.L3)))) (HL.smul (-6) (HL.mul h_BB h_iE)))) fun wa wa' h_wa => ?_
  refine bnd_rl (HL.smul 4 (HL.mul h_iE (HL.nrm (HL.sub (HL.mul h_tk h_iE) (HL.mul (HL.nrm (HL.sub (HL.mul h_k.B3 h_l.et2) (HL.mul h_k.B2 h_l.et3))) h_id))))) fun aa aa' h_aa => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_ww h_aa) (HL.mul h_wa h_wa))) fun c11 c11' h_c11 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_wa h_ea) (HL.mul h_ew h_aa))) fun c12 c12' h_c12 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_ew h_wa) (HL.mul h_ww h_ea))) fun c13 c13' h_c13 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_ee h_aa) (HL.mul h_ea h_ea))) fun c22 c22' h_c22 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_ew h_ea) (HL.mul h_ee h_wa))) fun c23 c23' h_c23 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_ee h_ww) (HL.mul h_ew h_ew))) fun c33 c33' h_c33 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_ee h_c11) (HL.mul h_ew h_c12)) (HL.mul h_ea h_c13))) fun Dh Dh' h_Dh => ?_
  exact ⟨h_t0, h_k1, h_id, h_iE, h_w, h_P2, h_P3, h_us, h_tk, h_uE, h_Bs, h_BB, h_x, h_sL2, h_sL3, h_P2b, h_P3b, h_ee, h_ew, h_ea, h_ww, h_wa, h_aa, h_c11, h_c12, h_c13, h_c22, h_c23, h_c33, h_Dh⟩

structure SCol.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SCol α) (y_ : SCol α') : Prop where
  iv : R_ x_.iv y_.iv
  TK : R_ x_.TK y_.TK
  SB : R_ x_.SB y_.SB
  cc : R_ x_.cc y_.cc
  TL : R_ x_.TL y_.TL
  h : R_ x_.h y_.h
  gg : R_ x_.gg y_.gg
  f2 : R_ x_.f2 y_.f2
  f3 : R_ x_.f3 y_.f3
  r3 : R_ x_.r3 y_.r3
  j3 : R_ x_.j3 y_.j3
  om : R_ x_.om y_.om
  al : R_ x_.al y_.al
  mu : R_ x_.mu y_.mu
  mB : R_ x_.mB y_.mB
  tuE : R_ x_.tuE y_.tuE
  tB : R_ x_.tB y_.tB
  tT : R_ x_.tT y_.tT
  ao : R_ x_.ao y_.ao
  a0 : R_ x_.a0 y_.a0
  a1 : R_ x_.a1 y_.a1
  a2 : R_ x_.a2 y_.a2
  b0 : R_ x_.b0 y_.b0
  b1 : R_ x_.b1 y_.b1
  b2 : R_ x_.b2 y_.b2
  q22 : R_ x_.q22 y_.q22
  q23 : R_ x_.q23 y_.q23
  q33 : R_ x_.q33 y_.q33
  d0 : R_ x_.d0 y_.d0
  d1 : R_ x_.d1 y_.d1
  d2 : R_ x_.d2 y_.d2
  e0 : R_ x_.e0 y_.e0
  e1 : R_ x_.e1 y_.e1
  e2 : R_ x_.e2 y_.e2
  wD : R_ x_.wD y_.wD
  n22 : R_ x_.n22 y_.n22
  n23 : R_ x_.n23 y_.n23
  n33 : R_ x_.n33 y_.n33

theorem col_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {l : SKitE α} {l' : SKitE α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {g : SForm α} {g' : SForm α'} (h_k : SKit.Rl rN k k') (h_l : SKitE.Rl rN l l') (h_f : SPrF.Rl rN f f') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_g : SForm.Rl rN g g') :
    SCol.Rl rN (col O k l f j a g) (col O' k' l' f' j' a' g') := by
  unfold col
  refine bnd_rl (HL.root 1 h_k.v) fun iv iv' h_iv => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.mul (HL.mul h_k.T h_f.K) h_g.BB)) fun TK TK' h_TK => ?_
  refine bnd_rl (HL.mul h_f.K (HL.mul h_k.S22 (HL.mul h_k.B3 h_k.B3))) fun SB SB' h_SB => ?_
  refine bnd_rl (HL.smul 12 (HL.mul (HL.mul h_g.t0 h_k.ka) h_g.iE)) fun cc cc' h_cc => ?_
  refine bnd_rl (HL.mul h_k.T h_l.L2) fun TL TL' h_TL => ?_
  refine bnd_rl (HL.nrm (HL.sub h_j.X3 (HL.mul h_g.x h_k.T))) fun h h' h_h => ?_
  refine bnd_rl (HL.mul h_k.u h_iv) fun gg gg' h_gg => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.num 1 1) (HL.mul h_a.m (HL.add (HL.num 1 0) (HL.mul h_j.x2 h_j.x2))))) fun f2 f2' h_f2 => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.num 1 1) (HL.mul h_a.n (HL.add (HL.mul h_h h_h) (HL.mul h_g.x h_g.x))))) fun f3 f3' h_f3 => ?_
  refine bnd_rl (HL.neg (HL.mul h_gg h_g.x)) fun r3 r3' h_r3 => ?_
  refine bnd_rl (HL.mul h_gg h_h) fun j3 j3' h_j3 => ?_
  refine bnd_rl (HL.neg (HL.mul h_iv h_f.iB2)) fun om om' h_om => ?_
  refine bnd_rl (HL.mul h_j.X3 h_iv) fun al al' h_al => ?_
  refine bnd_rl (HL.smul 2 (HL.mul h_a.m h_k.u)) fun mu mu' h_mu => ?_
  refine bnd_rl (HL.mul h_mu h_k.B3) fun mB mB' h_mB => ?_
  refine bnd_rl (HL.mul (HL.mul h_g.tk h_g.us) h_g.iE) fun tuE tuE' h_tuE => ?_
  refine bnd_rl (HL.mul h_g.tk h_g.Bs) fun tB tB' h_tB => ?_
  refine bnd_rl (HL.smul 2 (HL.mul (HL.mul h_g.tk h_k.T) h_g.iE)) fun tT tT' h_tT => ?_
  refine bnd_rl (HL.nrm (HL.add h_al (HL.mul h_TK h_om))) fun ao ao' h_ao => ?_
  refine bnd_rl (HL.mul h_k.T (HL.nrm (HL.add (HL.mul h_tuE h_f2) (HL.mul h_mu (HL.nrm (HL.add h_l.R2 (HL.mul h_j.x2 h_TL))))))) fun a0 a0' h_a0 => ?_
  refine bnd_rl (HL.mul h_k.T (HL.nrm (HL.add (HL.mul h_tB h_f2) (HL.mul h_mB (HL.nrm (HL.add (HL.mul (HL.add (HL.num 1 0) (HL.mul h_k.T h_j.x2)) h_l.R2) (HL.mul (HL.sub h_j.x2 h_k.T) h_TL))))))) fun a1 a1' h_a1 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_tT h_f2) (HL.mul h_mu (HL.nrm (HL.sub (HL.mul h_j.x2 h_l.R2) h_TL))))) fun a2 a2' h_a2 => ?_
  refine bnd_rl (HL.mul h_k.T (HL.nrm (HL.add (HL.add (HL.mul h_tuE h_f3) (HL.mul h_mu (HL.nrm (HL.sub (HL.mul h_r3 h_l.R2) (HL.mul h_j3 h_TL))))) (HL.mul h_cc (HL.mul h_k.T h_ao))))) fun b0 b0' h_b0 => ?_
  refine bnd_rl (HL.mul h_k.T (HL.nrm (HL.sub (HL.add (HL.mul h_tB h_f3) (HL.mul h_mB (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.sub h_r3 (HL.mul h_k.T h_j3))) h_l.R2) (HL.mul (HL.nrm (HL.add h_j3 (HL.mul h_k.T h_r3))) h_TL))))) (HL.mul h_cc (HL.nrm (HL.sub (HL.mul h_TK h_al) (HL.mul h_SB h_om))))))) fun b1 b1' h_b1 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.mul h_tT h_f3) (HL.mul h_mu (HL.nrm (HL.add (HL.mul h_j3 h_l.R2) (HL.mul h_r3 h_TL))))) (HL.mul h_cc h_ao))) fun b2 b2' h_b2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul (HL.mul h_f2 h_f2) h_g.k1) (HL.smul 2 (HL.mul h_a.m (HL.nrm (HL.add (HL.mul (HL.sub (HL.num 1 0) (HL.mul h_j.x2 h_j.x2)) h_l.R2) (HL.smul 2 (HL.mul h_j.x2 h_TL)))))))) fun q22 q22' h_q22 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul (HL.mul h_f2 h_f3) h_g.k1) (HL.smul 2 (HL.mul h_a.m (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add h_r3 (HL.mul h_j.x2 h_j3))) h_l.R2) (HL.mul (HL.nrm (HL.sub h_j3 (HL.mul h_j.x2 h_r3))) h_TL))))))) fun q23 q23' h_q23 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.mul (HL.mul h_f3 h_f3) h_g.k1) (HL.smul 2 (HL.mul h_a.m (HL.nrm (HL.add (HL.mul (HL.nrm (HL.sub (HL.mul h_r3 h_r3) (HL.mul h_j3 h_j3))) h_l.R2) (HL.smul (-2) (HL.mul (HL.mul h_r3 h_j3) h_TL))))))) (HL.mul h_cc (HL.nrm (HL.sub (HL.add (HL.mul h_al h_al) (HL.smul 2 (HL.mul h_TK (HL.mul h_al h_om)))) (HL.mul h_SB (HL.mul h_om h_om))))))) fun q33 q33' h_q33 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_g.c11 h_a0) (HL.mul h_g.c12 h_a1)) (HL.mul h_g.c13 h_a2))) fun d0 d0' h_d0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_g.c12 h_a0) (HL.mul h_g.c22 h_a1)) (HL.mul h_g.c23 h_a2))) fun d1 d1' h_d1 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_g.c13 h_a0) (HL.mul h_g.c23 h_a1)) (HL.mul h_g.c33 h_a2))) fun d2 d2' h_d2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_g.c11 h_b0) (HL.mul h_g.c12 h_b1)) (HL.mul h_g.c13 h_b2))) fun e0 e0' h_e0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_g.c12 h_b0) (HL.mul h_g.c22 h_b1)) (HL.mul h_g.c23 h_b2))) fun e1 e1' h_e1 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_g.c13 h_b0) (HL.mul h_g.c23 h_b1)) (HL.mul h_g.c33 h_b2))) fun e2 e2' h_e2 => ?_
  refine bnd_rl (HL.mul (HL.mul h_g.t0 h_k.s) h_g.Dh) fun wD wD' h_wD => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.sub (HL.mul h_wD h_q22) (HL.mul h_a0 h_d0)) (HL.mul h_a1 h_d1)) (HL.mul h_a2 h_d2))) fun n22 n22' h_n22 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.sub (HL.mul h_wD h_q23) (HL.mul h_b0 h_d0)) (HL.mul h_b1 h_d1)) (HL.mul h_b2 h_d2))) fun n23 n23' h_n23 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.sub (HL.mul h_wD h_q33) (HL.mul h_b0 h_e0)) (HL.mul h_b1 h_e1)) (HL.mul h_b2 h_e2))) fun n33 n33' h_n33 => ?_
  exact ⟨h_iv, h_TK, h_SB, h_cc, h_TL, h_h, h_gg, h_f2, h_f3, h_r3, h_j3, h_om, h_al, h_mu, h_mB, h_tuE, h_tB, h_tT, h_ao, h_a0, h_a1, h_a2, h_b0, h_b1, h_b2, h_q22, h_q23, h_q33, h_d0, h_d1, h_d2, h_e0, h_e1, h_e2, h_wD, h_n22, h_n23, h_n33⟩

structure SPw.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPw α) (y_ : SPw α') : Prop where
  ny : R_ x_.ny y_.ny
  c2 : R_ x_.c2 y_.c2
  c3 : R_ x_.c3 y_.c3
  p : R_ x_.p y_.p
  q : R_ x_.q y_.q
  pp : R_ x_.pp y_.pp
  qq : R_ x_.qq y_.qq
  n3 : R_ x_.n3 y_.n3
  cr : R_ x_.cr y_.cr
  ci : R_ x_.ci y_.ci

theorem pw_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} {t3 : α} {t3' : α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') (h_t3 : rN t3 t3') :
    SPw.Rl rN (pw O a r t3) (pw O' a' r' t3') := by
  unfold pw
  refine bnd_rl (HL.mul h_a.n h_r.y2) fun ny ny' h_ny => ?_
  refine bnd_rl (HL.mul h_ny (HL.mul h_ny h_ny)) fun c2 c2' h_c2 => ?_
  refine bnd_rl (HL.mul h_t3 (HL.mul h_t3 h_t3)) fun c3 c3' h_c3 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) h_r.R) fun p p' h_p => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.num 1 1) h_r.J)) fun q q' h_q => ?_
  refine bnd_rl (HL.mul h_p h_p) fun pp pp' h_pp => ?_
  refine bnd_rl (HL.mul h_q h_q) fun qq qq' h_qq => ?_
  refine bnd_rl (HL.mul h_a.nn h_a.n) fun n3 n3' h_n3 => ?_
  refine bnd_rl (HL.mul h_n3 (HL.mul h_p (HL.nrm (HL.add h_pp (HL.smul (-3) h_qq))))) fun cr cr' h_cr => ?_
  refine bnd_rl (HL.mul h_n3 (HL.mul h_q (HL.nrm (HL.sub (HL.smul 3 h_pp) h_qq)))) fun ci ci' h_ci => ?_
  exact ⟨h_ny, h_c2, h_c3, h_p, h_q, h_pp, h_qq, h_n3, h_cr, h_ci⟩

structure SPw3.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPw3 α) (y_ : SPw3 α') : Prop where
  t3 : R_ x_.t3 y_.t3
  y3 : R_ x_.y3 y_.y3
  c2 : R_ x_.c2 y_.c2
  c3 : R_ x_.c3 y_.c3
  p : R_ x_.p y_.p
  q : R_ x_.q y_.q
  pp : R_ x_.pp y_.pp
  qq : R_ x_.qq y_.qq
  cr : R_ x_.cr y_.cr
  ci : R_ x_.ci y_.ci

theorem pw3_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') :
    SPw3.Rl rN (pw3 O a r) (pw3 O' a' r') := by
  unfold pw3
  refine bnd_rl (HL.nrm h_r.t2) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.mul h_r.t2 (HL.root 1 h_a.n)) fun y3 y3' h_y3 => ?_
  refine bnd_rl (HL.mul h_r.y2 (HL.mul h_r.y2 h_r.y2)) fun c2 c2' h_c2 => ?_
  refine bnd_rl (HL.mul h_y3 (HL.mul h_y3 h_y3)) fun c3 c3' h_c3 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) h_r.R) fun p p' h_p => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.num 1 1) h_r.J)) fun q q' h_q => ?_
  refine bnd_rl (HL.mul h_p h_p) fun pp pp' h_pp => ?_
  refine bnd_rl (HL.mul h_q h_q) fun qq qq' h_qq => ?_
  refine bnd_rl (HL.mul h_p (HL.nrm (HL.add h_pp (HL.smul (-3) h_qq)))) fun cr cr' h_cr => ?_
  refine bnd_rl (HL.mul h_q (HL.nrm (HL.sub (HL.smul 3 h_pp) h_qq))) fun ci ci' h_ci => ?_
  exact ⟨h_t3, h_y3, h_c2, h_c3, h_p, h_q, h_pp, h_qq, h_cr, h_ci⟩

structure SPw4.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPw4 α) (y_ : SPw4 α') : Prop where
  h : R_ x_.h y_.h
  t3 : R_ x_.t3 y_.t3
  ny : R_ x_.ny y_.ny
  c2 : R_ x_.c2 y_.c2
  c3 : R_ x_.c3 y_.c3
  p : R_ x_.p y_.p
  q : R_ x_.q y_.q
  pp : R_ x_.pp y_.pp
  qq : R_ x_.qq y_.qq
  n3 : R_ x_.n3 y_.n3
  cr : R_ x_.cr y_.cr
  ci : R_ x_.ci y_.ci

theorem pw4_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') :
    SPw4.Rl rN (pw4 O a r) (pw4 O' a' r') := by
  unfold pw4
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_r.t2 h_r.t2) (HL.mul h_r.J h_r.J))) fun h h' h_h => ?_
  refine bnd_rl (HL.mul h_h (HL.root 2 h_h)) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.mul h_a.n h_r.y2) fun ny ny' h_ny => ?_
  refine bnd_rl (HL.mul h_ny (HL.mul h_ny h_ny)) fun c2 c2' h_c2 => ?_
  refine bnd_rl (HL.mul h_t3 (HL.mul h_t3 h_t3)) fun c3 c3' h_c3 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) h_r.R) fun p p' h_p => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.num 1 1) h_r.J)) fun q q' h_q => ?_
  refine bnd_rl (HL.mul h_p h_p) fun pp pp' h_pp => ?_
  refine bnd_rl (HL.mul h_q h_q) fun qq qq' h_qq => ?_
  refine bnd_rl (HL.mul h_a.nn h_a.n) fun n3 n3' h_n3 => ?_
  refine bnd_rl (HL.mul h_n3 (HL.mul h_p (HL.nrm (HL.add h_pp (HL.smul (-3) h_qq))))) fun cr cr' h_cr => ?_
  refine bnd_rl (HL.mul h_n3 (HL.mul h_q (HL.nrm (HL.sub (HL.smul 3 h_pp) h_qq)))) fun ci ci' h_ci => ?_
  exact ⟨h_h, h_t3, h_ny, h_c2, h_c3, h_p, h_q, h_pp, h_qq, h_n3, h_cr, h_ci⟩

structure SAbr1.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SAbr1 α) (y_ : SAbr1 α') : Prop where
  et : R_ x_.et y_.et
  W2 : R_ x_.W2 y_.W2
  W3 : R_ x_.W3 y_.W3
  dW : R_ x_.dW y_.dW
  w2 : R_ x_.w2 y_.w2
  w3 : R_ x_.w3 y_.w3
  w0 : R_ x_.w0 y_.w0
  Ab : R_ x_.Ab y_.Ab

theorem abr1_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} {t3 : α} {t3' : α'} (h_k : SKit.Rl rN k k') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') (h_t3 : rN t3 t3') :
    SAbr1.Rl rN (abr1 O k j a r t3) (abr1 O' k' j' a' r' t3') := by
  unfold abr1
  refine bnd_rl (HL.nrm (HL.sub h_j.A h_j.xi)) fun et et' h_et => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_et h_k.B2) h_k.T)) fun W2 W2' h_W2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_et h_k.B3) h_k.T)) fun W3 W3' h_W3 => ?_
  refine bnd_rl (HL.mul h_et h_k.d) fun dW dW' h_dW => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 h_W2) (HL.mul h_a.n h_dW))) fun w2 w2' h_w2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.smul 2 h_W3) (HL.mul h_a.m h_dW))) fun w3 w3' h_w3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.m h_W2) (HL.mul h_a.n h_W3))) fun w0 w0' h_w0 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.sub (HL.mul h_a.M h_r.J) (HL.mul h_w0 h_r.R)) (HL.mul h_w2 h_r.t2)) (HL.mul h_w3 h_t3))) fun Ab Ab' h_Ab => ?_
  exact ⟨h_et, h_W2, h_W3, h_dW, h_w2, h_w3, h_w0, h_Ab⟩

structure SAbr2.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SAbr2 α) (y_ : SAbr2 α') : Prop where
  et : R_ x_.et y_.et
  W2 : R_ x_.W2 y_.W2
  W3 : R_ x_.W3 y_.W3
  dW : R_ x_.dW y_.dW
  w2 : R_ x_.w2 y_.w2
  w3 : R_ x_.w3 y_.w3
  w0 : R_ x_.w0 y_.w0
  Ab : R_ x_.Ab y_.Ab

theorem abr2_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} {t3 : α} {t3' : α'} (h_k : SKit.Rl rN k k') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') (h_t3 : rN t3 t3') :
    SAbr2.Rl rN (abr2 O k j a r t3) (abr2 O' k' j' a' r' t3') := by
  unfold abr2
  refine bnd_rl (HL.nrm (HL.sub h_j.A h_j.xi)) fun et et' h_et => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_et h_k.B2) h_k.T)) fun W2 W2' h_W2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_et h_k.B3) h_k.T)) fun W3 W3' h_W3 => ?_
  refine bnd_rl (HL.mul h_et h_k.d) fun dW dW' h_dW => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 h_W2) (HL.mul h_a.n h_dW))) fun w2 w2' h_w2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.smul 2 h_W3) (HL.mul h_a.m h_dW))) fun w3 w3' h_w3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.m h_W2) (HL.mul h_a.n h_W3))) fun w0 w0' h_w0 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.sub (HL.mul h_a.M h_r.J) (HL.mul h_w0 h_r.R)) (HL.mul h_w2 h_r.t2)) (HL.mul h_w3 h_t3))) fun Ab Ab' h_Ab => ?_
  exact ⟨h_et, h_W2, h_W3, h_dW, h_w2, h_w3, h_w0, h_Ab⟩

structure SPhi.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPhi α) (y_ : SPhi α') : Prop where
  S : R_ x_.S y_.S
  a_ : R_ x_.a_ y_.a_
  b_ : R_ x_.b_ y_.b_

theorem phi_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {a : SPrM α} {a' : SPrM α'} {c0 : α} {c0' : α'} {c2 : α} {c2' : α'} {c3 : α} {c3' : α'} (h_k : SKit.Rl rN k k') (h_a : SPrM.Rl rN a a') (h_c0 : rN c0 c0') (h_c2 : rN c2 c2') (h_c3 : rN c3 c3') :
    SPhi.Rl rN (phi O k a c0 c2 c3) (phi O' k' a' c0' c2' c3') := by
  unfold phi
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.smul 2 h_c0) (HL.mul h_a.m h_c2)) (HL.mul h_a.n h_c3))) fun S S' h_S => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub (HL.mul h_a.M h_c2) h_S)) h_k.B3) fun a_ a_' h_a_ => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub (HL.mul h_a.M h_c3) h_S)) h_k.B2) fun b_ b_' h_b_ => ?_
  exact ⟨h_S, h_a_, h_b_⟩

structure SPhj.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SPhj α) (y_ : SPhj α') : Prop where
  S : R_ x_.S y_.S
  a_ : R_ x_.a_ y_.a_
  b_ : R_ x_.b_ y_.b_

theorem phj_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {a : SPrM α} {a' : SPrM α'} {c2 : α} {c2' : α'} {c3 : α} {c3' : α'} (h_k : SKit.Rl rN k k') (h_a : SPrM.Rl rN a a') (h_c2 : rN c2 c2') (h_c3 : rN c3 c3') :
    SPhj.Rl rN (phj O k a c2 c3) (phj O' k' a' c2' c3') := by
  unfold phj
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.m h_c2) (HL.mul h_a.n h_c3))) fun S S' h_S => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub (HL.mul h_a.M h_c2) h_S)) h_k.B3) fun a_ a_' h_a_ => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub (HL.mul h_a.M h_c3) h_S)) h_k.B2) fun b_ b_' h_b_ => ?_
  exact ⟨h_S, h_a_, h_b_⟩

structure SHh.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SHh α) (y_ : SHh α') : Prop where
  H : R_ x_.H y_.H

theorem hh_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {c : SCol α} {c' : SCol α'} {x : SPhi α} {x' : SPhi α'} {y : SPhi α} {y' : SPhi α'} (h_c : SCol.Rl rN c c') (h_x : SPhi.Rl rN x x') (h_y : SPhi.Rl rN y y') :
    SHh.Rl rN (hh O c x y) (hh O' c' x' y') := by
  unfold hh
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_c.n22 (HL.mul h_x.a_ h_y.a_)) (HL.mul h_c.n23 (HL.nrm (HL.add (HL.mul h_x.a_ h_y.b_) (HL.mul h_x.b_ h_y.a_))))) (HL.mul h_c.n33 (HL.mul h_x.b_ h_y.b_)))) fun H H' h_H => ?_
  exact ⟨h_H⟩

structure SFor3pp.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SFor3pp α) (y_ : SFor3pp α') : Prop where
  Pr : R_ x_.Pr y_.Pr
  b0 : R_ x_.b0 y_.b0
  b2 : R_ x_.b2 y_.b2
  b3 : R_ x_.b3 y_.b3
  d2 : R_ x_.d2 y_.d2
  d3 : R_ x_.d3 y_.d3

theorem for3pp_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {r : SPrR α} {r' : SPrR α'} {w : SPw3 α} {w' : SPw3 α'} (h_r : SPrR.Rl rN r r') (h_w : SPw3.Rl rN w w') :
    SFor3pp.Rl rN (for3pp O r w) (for3pp O' r' w') := by
  unfold for3pp
  refine bnd_rl (HL.nrm (HL.add (HL.add h_r.R h_r.t2) h_w.t3)) fun Pr Pr' h_Pr => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_r.J h_w.cr)) (HL.mul h_Pr h_w.ci))) fun b0 b0' h_b0 => ?_
  refine bnd_rl (HL.neg (HL.mul h_r.J h_w.c2)) fun b2 b2' h_b2 => ?_
  refine bnd_rl (HL.neg (HL.mul h_r.J h_w.c3)) fun b3 b3' h_b3 => ?_
  refine bnd_rl (HL.mul h_Pr h_w.c2) fun d2 d2' h_d2 => ?_
  refine bnd_rl (HL.neg (HL.mul h_Pr h_w.c3)) fun d3 d3' h_d3 => ?_
  exact ⟨h_Pr, h_b0, h_b2, h_b3, h_d2, h_d3⟩

structure SFor3pm.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SFor3pm α) (y_ : SFor3pm α') : Prop where
  Pr : R_ x_.Pr y_.Pr
  b0 : R_ x_.b0 y_.b0
  b2 : R_ x_.b2 y_.b2
  b3 : R_ x_.b3 y_.b3
  d2 : R_ x_.d2 y_.d2
  d3 : R_ x_.d3 y_.d3

theorem for3pm_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {r : SPrR α} {r' : SPrR α'} {w : SPw3 α} {w' : SPw3 α'} (h_r : SPrR.Rl rN r r') (h_w : SPw3.Rl rN w w') :
    SFor3pm.Rl rN (for3pm O r w) (for3pm O' r' w') := by
  unfold for3pm
  refine bnd_rl (HL.nrm (HL.sub (HL.add h_r.R h_r.t2) h_w.t3)) fun Pr Pr' h_Pr => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_r.J h_w.cr)) (HL.mul h_Pr h_w.ci))) fun b0 b0' h_b0 => ?_
  refine bnd_rl (HL.neg (HL.mul h_r.J h_w.c2)) fun b2 b2' h_b2 => ?_
  refine bnd_rl (HL.mul h_r.J h_w.c3) fun b3 b3' h_b3 => ?_
  refine bnd_rl (HL.mul h_Pr h_w.c2) fun d2 d2' h_d2 => ?_
  refine bnd_rl (HL.neg (HL.mul h_Pr h_w.c3)) fun d3 d3' h_d3 => ?_
  exact ⟨h_Pr, h_b0, h_b2, h_b3, h_d2, h_d3⟩

structure SFor3mp.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SFor3mp α) (y_ : SFor3mp α') : Prop where
  Pr : R_ x_.Pr y_.Pr
  b0 : R_ x_.b0 y_.b0
  b2 : R_ x_.b2 y_.b2
  b3 : R_ x_.b3 y_.b3
  d2 : R_ x_.d2 y_.d2
  d3 : R_ x_.d3 y_.d3

theorem for3mp_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {r : SPrR α} {r' : SPrR α'} {w : SPw3 α} {w' : SPw3 α'} (h_r : SPrR.Rl rN r r') (h_w : SPw3.Rl rN w w') :
    SFor3mp.Rl rN (for3mp O r w) (for3mp O' r' w') := by
  unfold for3mp
  refine bnd_rl (HL.nrm (HL.add (HL.sub h_r.R h_r.t2) h_w.t3)) fun Pr Pr' h_Pr => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_r.J h_w.cr)) (HL.mul h_Pr h_w.ci))) fun b0 b0' h_b0 => ?_
  refine bnd_rl (HL.mul h_r.J h_w.c2) fun b2 b2' h_b2 => ?_
  refine bnd_rl (HL.neg (HL.mul h_r.J h_w.c3)) fun b3 b3' h_b3 => ?_
  refine bnd_rl (HL.mul h_Pr h_w.c2) fun d2 d2' h_d2 => ?_
  refine bnd_rl (HL.neg (HL.mul h_Pr h_w.c3)) fun d3 d3' h_d3 => ?_
  exact ⟨h_Pr, h_b0, h_b2, h_b3, h_d2, h_d3⟩

structure SFor3mm.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SFor3mm α) (y_ : SFor3mm α') : Prop where
  Pr : R_ x_.Pr y_.Pr
  b0 : R_ x_.b0 y_.b0
  b2 : R_ x_.b2 y_.b2
  b3 : R_ x_.b3 y_.b3
  d2 : R_ x_.d2 y_.d2
  d3 : R_ x_.d3 y_.d3

theorem for3mm_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {r : SPrR α} {r' : SPrR α'} {w : SPw3 α} {w' : SPw3 α'} (h_r : SPrR.Rl rN r r') (h_w : SPw3.Rl rN w w') :
    SFor3mm.Rl rN (for3mm O r w) (for3mm O' r' w') := by
  unfold for3mm
  refine bnd_rl (HL.nrm (HL.sub (HL.sub h_r.R h_r.t2) h_w.t3)) fun Pr Pr' h_Pr => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_r.J h_w.cr)) (HL.mul h_Pr h_w.ci))) fun b0 b0' h_b0 => ?_
  refine bnd_rl (HL.mul h_r.J h_w.c2) fun b2 b2' h_b2 => ?_
  refine bnd_rl (HL.mul h_r.J h_w.c3) fun b3 b3' h_b3 => ?_
  refine bnd_rl (HL.mul h_Pr h_w.c2) fun d2 d2' h_d2 => ?_
  refine bnd_rl (HL.neg (HL.mul h_Pr h_w.c3)) fun d3 d3' h_d3 => ?_
  exact ⟨h_Pr, h_b0, h_b2, h_b3, h_d2, h_d3⟩

structure SFor4pp.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SFor4pp α) (y_ : SFor4pp α') : Prop where
  Sa : R_ x_.Sa y_.Sa
  b0 : R_ x_.b0 y_.b0
  b2 : R_ x_.b2 y_.b2
  b3 : R_ x_.b3 y_.b3
  d0 : R_ x_.d0 y_.d0
  d2 : R_ x_.d2 y_.d2
  d3 : R_ x_.d3 y_.d3

theorem for4pp_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {r : SPrR α} {r' : SPrR α'} {w : SPw4 α} {w' : SPw4 α'} (h_r : SPrR.Rl rN r r') (h_w : SPw4.Rl rN w w') :
    SFor4pp.Rl rN (for4pp O r w) (for4pp O' r' w') := by
  unfold for4pp
  refine bnd_rl (HL.nrm (HL.add h_r.t2 h_w.t3)) fun Sa Sa' h_Sa => ?_
  refine bnd_rl (HL.neg (HL.mul h_r.J h_w.ci)) fun b0 b0' h_b0 => ?_
  refine bnd_rl (HL.mul h_Sa h_w.c2) fun b2 b2' h_b2 => ?_
  refine bnd_rl (HL.neg (HL.mul h_Sa h_w.c3)) fun b3 b3' h_b3 => ?_
  refine bnd_rl (HL.mul h_Sa h_w.ci) fun d0 d0' h_d0 => ?_
  refine bnd_rl (HL.mul h_r.J h_w.c2) fun d2 d2' h_d2 => ?_
  refine bnd_rl (HL.mul h_r.J h_w.c3) fun d3 d3' h_d3 => ?_
  exact ⟨h_Sa, h_b0, h_b2, h_b3, h_d0, h_d2, h_d3⟩

structure SFor4pm.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SFor4pm α) (y_ : SFor4pm α') : Prop where
  Sa : R_ x_.Sa y_.Sa
  b0 : R_ x_.b0 y_.b0
  b2 : R_ x_.b2 y_.b2
  b3 : R_ x_.b3 y_.b3
  d0 : R_ x_.d0 y_.d0
  d2 : R_ x_.d2 y_.d2
  d3 : R_ x_.d3 y_.d3

theorem for4pm_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {r : SPrR α} {r' : SPrR α'} {w : SPw4 α} {w' : SPw4 α'} (h_r : SPrR.Rl rN r r') (h_w : SPw4.Rl rN w w') :
    SFor4pm.Rl rN (for4pm O r w) (for4pm O' r' w') := by
  unfold for4pm
  refine bnd_rl (HL.nrm (HL.sub h_r.t2 h_w.t3)) fun Sa Sa' h_Sa => ?_
  refine bnd_rl (HL.neg (HL.mul h_r.J h_w.ci)) fun b0 b0' h_b0 => ?_
  refine bnd_rl (HL.mul h_Sa h_w.c2) fun b2 b2' h_b2 => ?_
  refine bnd_rl (HL.mul h_Sa h_w.c3) fun b3 b3' h_b3 => ?_
  refine bnd_rl (HL.mul h_Sa h_w.ci) fun d0 d0' h_d0 => ?_
  refine bnd_rl (HL.mul h_r.J h_w.c2) fun d2 d2' h_d2 => ?_
  refine bnd_rl (HL.neg (HL.mul h_r.J h_w.c3)) fun d3 d3' h_d3 => ?_
  exact ⟨h_Sa, h_b0, h_b2, h_b3, h_d0, h_d2, h_d3⟩

structure SChZ.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SChZ α) (y_ : SChZ α') : Prop where
  r33 : R_ x_.r33 y_.r33
  wr : R_ x_.wr y_.wr
  rs : R_ x_.rs y_.rs
  rr2 : R_ x_.rr2 y_.rr2
  kap : R_ x_.kap y_.kap
  p2 : R_ x_.p2 y_.p2
  p3 : R_ x_.p3 y_.p3
  c2 : R_ x_.c2 y_.c2
  d2 : R_ x_.d2 y_.d2

theorem chZ_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {p : α} {p' : α'} {dk : α} {dk' : α'} {b : α} {b' : α'} (h_p : rN p p') (h_dk : rN dk dk') (h_b : rN b b') :
    SChZ.Rl rN (chZ O p dk b) (chZ O' p' dk' b') := by
  unfold chZ
  refine bnd_rl (HL.nrm (HL.add (HL.num 1 0) (HL.smul (-3) h_b))) fun r33 r33' h_r33 => ?_
  refine bnd_rl (HL.root 3 h_r33) fun wr wr' h_wr => ?_
  refine bnd_rl (HL.mul h_r33 (HL.mul h_wr h_wr)) fun rs rs' h_rs => ?_
  refine bnd_rl (HL.mul h_rs h_rs) fun rr2 rr2' h_rr2 => ?_
  refine bnd_rl (HL.nrm (HL.add h_rr2 h_dk)) fun kap kap' h_kap => ?_
  refine bnd_rl (HL.mul h_p h_p) fun p2 p2' h_p2 => ?_
  refine bnd_rl (HL.mul h_p2 h_p) fun p3 p3' h_p3 => ?_
  refine bnd_rl (HL.mul h_p2 h_kap) fun c2 c2' h_c2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_c2 h_c2))) fun d2 d2' h_d2 => ?_
  exact ⟨h_r33, h_wr, h_rs, h_rr2, h_kap, h_p2, h_p3, h_c2, h_d2⟩

structure SChC.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SChC α) (y_ : SChC α') : Prop where
  ch : R_ x_.ch y_.ch
  ic : R_ x_.ic y_.ic
  co : R_ x_.co y_.co
  si : R_ x_.si y_.si
  c3 : R_ x_.c3 y_.c3
  t21 : R_ x_.t21 y_.t21
  s3 : R_ x_.s3 y_.s3
  uh : R_ x_.uh y_.uh
  iu : R_ x_.iu y_.iu
  Th : R_ x_.Th y_.Th
  T : R_ x_.T y_.T
  s : R_ x_.s y_.s
  E : R_ x_.E y_.E
  u : R_ x_.u y_.u
  i2h : R_ x_.i2h y_.i2h
  ip : R_ x_.ip y_.ip
  ip2 : R_ x_.ip2 y_.ip2
  ip5 : R_ x_.ip5 y_.ip5
  i2 : R_ x_.i2 y_.i2
  pch : R_ x_.pch y_.pch
  J2 : R_ x_.J2 y_.J2
  ii : R_ x_.ii y_.ii
  ij : R_ x_.ij y_.ij

theorem chC_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {z : SChZ α} {z' : SChZ α'} {p : α} {p' : α'} {s2 : α} {s2' : α'} (h_z : SChZ.Rl rN z z') (h_p : rN p p') (h_s2 : rN s2 s2') :
    SChC.Rl rN (chC O z p s2) (chC O' z' p' s2') := by
  unfold chC
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.add (HL.num 1 0) h_z.c2)) fun ch ch' h_ch => ?_
  refine bnd_rl (HL.root 2 h_ch) fun ic ic' h_ic => ?_
  refine bnd_rl (HL.mul h_ch h_ic) fun co co' h_co => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.mul h_s2 h_ic)) fun si si' h_si => ?_
  refine bnd_rl (HL.mul h_co (HL.nrm (HL.add (HL.smul 2 h_z.c2) (HL.num (-1) 0)))) fun c3 c3' h_c3 => ?_
  refine bnd_rl (HL.add (HL.smul 2 h_z.c2) (HL.num 1 0)) fun t21 t21' h_t21 => ?_
  refine bnd_rl (HL.mul h_si h_t21) fun s3 s3' h_s3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_z.p3 h_c3))) fun uh uh' h_uh => ?_
  refine bnd_rl (HL.root 1 h_uh) fun iu iu' h_iu => ?_
  refine bnd_rl (HL.neg (HL.mul h_s3 h_iu)) fun Th Th' h_Th => ?_
  refine bnd_rl (HL.mul h_z.p3 h_Th) fun T T' h_T => ?_
  refine bnd_rl (HL.mul h_T h_T) fun s s' h_s => ?_
  refine bnd_rl (HL.add (HL.num 1 0) h_s) fun E E' h_E => ?_
  refine bnd_rl (HL.neg h_uh) fun u u' h_u => ?_
  refine bnd_rl (HL.smul 2 (HL.mul h_co (HL.mul h_uh (HL.root 1 h_t21)))) fun i2h i2h' h_i2h => ?_
  refine bnd_rl (HL.root 1 h_p) fun ip ip' h_ip => ?_
  refine bnd_rl (HL.mul h_ip h_ip) fun ip2 ip2' h_ip2 => ?_
  refine bnd_rl (HL.mul (HL.mul h_ip2 h_ip2) h_ip) fun ip5 ip5' h_ip5 => ?_
  refine bnd_rl (HL.mul h_ip5 h_i2h) fun i2 i2' h_i2 => ?_
  refine bnd_rl (HL.mul h_p (HL.neg (HL.mul h_Th h_s2))) fun pch pch' h_pch => ?_
  refine bnd_rl (HL.nrm (HL.sub h_z.kap h_pch)) fun J2 J2' h_J2 => ?_
  refine bnd_rl (HL.mul (HL.mul h_z.p2 h_z.p3) (HL.mul h_iu (HL.mul (HL.mul (HL.num 1 1) h_t21) h_ic))) fun ii ii' h_ii => ?_
  refine bnd_rl (HL.mul h_ii h_ii) fun ij ij' h_ij => ?_
  exact ⟨h_ch, h_ic, h_co, h_si, h_c3, h_t21, h_s3, h_uh, h_iu, h_Th, h_T, h_s, h_E, h_u, h_i2h, h_ip, h_ip2, h_ip5, h_i2, h_pch, h_J2, h_ii, h_ij⟩

structure SChD.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SChD α) (y_ : SChD α') : Prop where
  bb : R_ x_.bb y_.bb
  ig : R_ x_.ig y_.ig
  g : R_ x_.g y_.g
  de : R_ x_.de y_.de
  ie : R_ x_.ie y_.ie
  C1 : R_ x_.C1 y_.C1
  C0 : R_ x_.C0 y_.C0
  C2 : R_ x_.C2 y_.C2
  di : R_ x_.di y_.di
  rt : R_ x_.rt y_.rt
  ka : R_ x_.ka y_.ka
  B2 : R_ x_.B2 y_.B2
  B3 : R_ x_.B3 y_.B3
  d : R_ x_.d y_.d
  x : R_ x_.x y_.x
  S22 : R_ x_.S22 y_.S22

theorem chD_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {z : SChZ α} {z' : SChZ α'} {c : SChC α} {c' : SChC α'} {dk : α} {dk' : α'} {b : α} {b' : α'} {e : SBody α} {e' : SBody α'} (h_z : SChZ.Rl rN z z') (h_c : SChC.Rl rN c c') (h_dk : rN dk dk') (h_b : rN b b') (h_e : SBody.Rl rN e e') :
    SChD.Rl rN (chD O z c dk b e) (chD O' z' c' dk' b' e') := by
  unfold chD
  refine bnd_rl (HL.mul h_b h_b) fun bb bb' h_bb => ?_
  refine bnd_rl (HL.root 1 (HL.add (HL.add (HL.mul h_e.rr h_e.rr) (HL.mul h_e.rr h_z.rs)) h_z.rr2)) fun ig ig' h_ig => ?_
  refine bnd_rl (HL.mul (HL.mul h_bb (HL.nrm (HL.add h_b (HL.num (-3) 0)))) (HL.mul (HL.add h_e.rr h_z.rs) h_ig)) fun g g' h_g => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.add (HL.mul h_g h_e.La) (HL.mul h_z.rr2 (HL.nrm (HL.sub (HL.add (HL.smul 2 h_b) (HL.smul (-3) h_bb)) (HL.mul h_e.z h_bb)))))) (HL.mul h_e.iD h_e.iD)) fun de de' h_de => ?_
  refine bnd_rl (HL.mul h_e.i h_e.i) fun ie ie' h_ie => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add h_c.E (HL.smul (-4) (HL.mul h_e.J h_c.ii))) (HL.mul h_c.ij (HL.nrm (HL.sub (HL.smul 4 (HL.mul h_c.J2 h_e.i)) (HL.mul h_c.E h_ie)))))) fun C1 C1' h_C1 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_e.J (HL.mul h_c.ij (HL.mul h_c.J2 h_ie)))) fun C0 C0' h_C0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 4 (HL.mul h_c.E h_c.ii)) (HL.smul 4 (HL.mul h_c.ij (HL.nrm (HL.sub (HL.sub h_c.J2 h_e.J) (HL.mul h_c.E h_e.i))))))) fun C2 C2' h_C2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_C1 h_C1) (HL.smul 4 (HL.mul h_C2 h_C0)))) fun di di' h_di => ?_
  refine bnd_rl (HL.mul h_di (HL.root 2 h_di)) fun rt rt' h_rt => ?_
  refine bnd_rl (HL.smul 2 (HL.mul h_C0 (HL.root 1 (HL.nrm (HL.add h_C1 h_rt))))) fun ka ka' h_ka => ?_
  refine bnd_rl (HL.nrm (HL.add h_c.i2 (HL.smul 2 h_ka))) fun B2 B2' h_B2 => ?_
  refine bnd_rl (HL.nrm (HL.add h_e.i (HL.smul 2 h_ka))) fun B3 B3' h_B3 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_c.i2 h_e.i)) fun d d' h_d => ?_
  refine bnd_rl (HL.mul h_B3 (HL.root 1 h_B2)) fun x x' h_x => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub (HL.sub h_dk h_c.pch) (HL.mul h_c.s h_de))) (HL.root 1 (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_x h_x))))) fun S22 S22' h_S22 => ?_
  exact ⟨h_bb, h_ig, h_g, h_de, h_ie, h_C1, h_C0, h_C2, h_di, h_rt, h_ka, h_B2, h_B3, h_d, h_x, h_S22⟩

structure SChE.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SChE α) (y_ : SChE α') : Prop where
  cc : R_ x_.cc y_.cc
  c5 : R_ x_.c5 y_.c5
  s5 : R_ x_.s5 y_.s5
  R2 : R_ x_.R2 y_.R2
  iT : R_ x_.iT y_.iT
  p8 : R_ x_.p8 y_.p8
  L2 : R_ x_.L2 y_.L2
  et2 : R_ x_.et2 y_.et2

theorem chE_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {z : SChZ α} {z' : SChZ α'} {c : SChC α} {c' : SChC α'} (h_z : SChZ.Rl rN z z') (h_c : SChC.Rl rN c c') :
    SChE.Rl rN (chE O z c) (chE O' z' c') := by
  unfold chE
  refine bnd_rl (HL.smul 4 (HL.mul h_z.c2 h_z.c2)) fun cc cc' h_cc => ?_
  refine bnd_rl (HL.mul h_c.co (HL.nrm (HL.add (HL.add h_cc (HL.smul (-2) h_z.c2)) (HL.num (-1) 0)))) fun c5 c5' h_c5 => ?_
  refine bnd_rl (HL.mul h_c.si (HL.nrm (HL.add (HL.add h_cc (HL.smul 2 h_z.c2)) (HL.num (-1) 0)))) fun s5 s5' h_s5 => ?_
  refine bnd_rl (HL.mul h_c.ip5 h_c5) fun R2 R2' h_R2 => ?_
  refine bnd_rl (HL.root 1 h_c.Th) fun iT iT' h_iT => ?_
  refine bnd_rl (HL.mul h_c.ip5 (HL.mul h_c.ip2 h_c.ip)) fun p8 p8' h_p8 => ?_
  refine bnd_rl (HL.neg (HL.mul h_p8 (HL.mul h_s5 h_iT))) fun L2 L2' h_L2 => ?_
  refine bnd_rl (HL.mul (HL.mul h_p8 (HL.mul h_c.ip2 h_c.ip)) (HL.mul (HL.nrm (HL.sub (HL.mul (HL.num 3 1) h_c.i2h) (HL.mul h_c.uh h_c5))) (HL.mul h_iT h_iT))) fun et2 et2' h_et2 => ?_
  exact ⟨h_cc, h_c5, h_s5, h_R2, h_iT, h_p8, h_L2, h_et2⟩

end KS

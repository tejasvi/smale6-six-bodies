import KP2
import KPRel

set_option autoImplicit false

/-!
# KP2Rel.lean (written by a program): these programs respect every relation that their operations respect
-/

namespace KS

structure SFr.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SFr α) (y_ : SFr α') : Prop where
  th : R_ x_.th y_.th
  ip : R_ x_.ip y_.ip
  ip2 : R_ x_.ip2 y_.ip2
  ip4 : R_ x_.ip4 y_.ip4
  ip5 : R_ x_.ip5 y_.ip5
  ip8 : R_ x_.ip8 y_.ip8
  ga : R_ x_.ga y_.ga
  ga2 : R_ x_.ga2 y_.ga2
  ga4 : R_ x_.ga4 y_.ga4
  ga8 : R_ x_.ga8 y_.ga8
  t3 : R_ x_.t3 y_.t3
  eta : R_ x_.eta y_.eta
  W2 : R_ x_.W2 y_.W2
  W3 : R_ x_.W3 y_.W3
  i2 : R_ x_.i2 y_.i2
  i3 : R_ x_.i3 y_.i3
  iz2 : R_ x_.iz2 y_.iz2
  aa2 : R_ x_.aa2 y_.aa2
  aa3 : R_ x_.aa3 y_.aa3
  p2r : R_ x_.p2r y_.p2r
  p2i : R_ x_.p2i y_.p2i
  p3r : R_ x_.p3r y_.p3r
  p3i : R_ x_.p3i y_.p3i
  K23 : R_ x_.K23 y_.K23
  iE : R_ x_.iE y_.iE
  t2 : R_ x_.t2 y_.t2
  t3_ : R_ x_.t3_ y_.t3_

theorem fr_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {ta : α} {ta' : α'} {tb : α} {tb' : α'} (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_ta : rN ta ta') (h_tb : rN tb tb') :
    SFr.Rl rN (fr O k f j a ta tb) (fr O' k' f' j' a' ta' tb') := by
  unfold fr
  refine bnd_rl (HL.root 1 (HL.num 3 0)) fun th th' h_th => ?_
  refine bnd_rl (HL.smul 2 (HL.mul h_k.ka h_f.iq)) fun ip ip' h_ip => ?_
  refine bnd_rl (HL.mul h_ip h_ip) fun ip2 ip2' h_ip2 => ?_
  refine bnd_rl (HL.mul h_ip2 h_ip2) fun ip4 ip4' h_ip4 => ?_
  refine bnd_rl (HL.mul h_ip4 h_ip) fun ip5 ip5' h_ip5 => ?_
  refine bnd_rl (HL.mul h_ip4 h_ip4) fun ip8 ip8' h_ip8 => ?_
  refine bnd_rl (HL.mul h_f.nu h_k.d) fun ga ga' h_ga => ?_
  refine bnd_rl (HL.mul h_ga h_ga) fun ga2 ga2' h_ga2 => ?_
  refine bnd_rl (HL.mul h_ga2 h_ga2) fun ga4 ga4' h_ga4 => ?_
  refine bnd_rl (HL.mul h_ga4 h_ga4) fun ga8 ga8' h_ga8 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.root 1 h_f.g3) (HL.num (-1) 0))) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_j.A h_j.xi)) fun eta eta' h_eta => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_eta h_k.B2) h_k.T)) fun W2 W2' h_W2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_eta h_k.B3) h_k.T)) fun W3 W3' h_W3 => ?_
  refine bnd_rl (HL.root 1 (HL.mul h_j.rt h_k.B2)) fun i2 i2' h_i2 => ?_
  refine bnd_rl (HL.root 1 (HL.mul h_j.rt h_k.B3)) fun i3 i3' h_i3 => ?_
  refine bnd_rl (HL.root 1 h_a.z2) fun iz2 iz2' h_iz2 => ?_
  refine bnd_rl (HL.mul h_k.a2 h_k.a2) fun aa2 aa2' h_aa2 => ?_
  refine bnd_rl (HL.mul h_k.a3 h_k.a3) fun aa3 aa3' h_aa3 => ?_
  refine bnd_rl (HL.mul h_aa2 (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_k.s (HL.mul h_ta h_ta))))) fun p2r p2r' h_p2r => ?_
  refine bnd_rl (HL.smul 2 (HL.mul h_aa2 (HL.mul h_k.T h_ta))) fun p2i p2i' h_p2i => ?_
  refine bnd_rl (HL.mul h_aa3 (HL.nrm (HL.sub (HL.num 1 0) (HL.mul h_k.s (HL.mul h_tb h_tb))))) fun p3r p3r' h_p3r => ?_
  refine bnd_rl (HL.smul 2 (HL.mul h_aa3 (HL.mul h_k.T h_tb))) fun p3i p3i' h_p3i => ?_
  refine bnd_rl (HL.smul 2 (HL.mul h_f.K h_th)) fun K23 K23' h_K23 => ?_
  refine bnd_rl (HL.root 1 h_k.E) fun iE iE' h_iE => ?_
  refine bnd_rl (HL.nrm h_ta) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.nrm h_tb) fun t3_ t3_' h_t3_ => ?_
  exact ⟨h_th, h_ip, h_ip2, h_ip4, h_ip5, h_ip8, h_ga, h_ga2, h_ga4, h_ga8, h_t3, h_eta, h_W2, h_W3, h_i2, h_i3, h_iz2, h_aa2, h_aa3, h_p2r, h_p2i, h_p3r, h_p3i, h_K23, h_iE, h_t2, h_t3_⟩

structure SSo.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SSo α) (y_ : SSo α') : Prop where
  A : R_ x_.A y_.A
  B : R_ x_.B y_.B
  c4 : R_ x_.c4 y_.c4
  c5 : R_ x_.c5 y_.c5
  C0 : R_ x_.C0 y_.C0
  C1 : R_ x_.C1 y_.C1
  C2 : R_ x_.C2 y_.C2
  tE : R_ x_.tE y_.tE
  e01 : R_ x_.e01 y_.e01
  uB : R_ x_.uB y_.uB
  vB : R_ x_.vB y_.vB
  r2 : R_ x_.r2 y_.r2
  j2 : R_ x_.j2 y_.j2
  r3 : R_ x_.r3 y_.r3
  j3 : R_ x_.j3 y_.j3
  e23 : R_ x_.e23 y_.e23
  la : R_ x_.la y_.la

theorem so_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {sc : α} {sc' : α'} {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} {c : SCol α} {c' : SCol α'} {x : SPhi α} {x' : SPhi α'} {n : SFr α} {n' : SFr α'} (h_sc : rN sc sc') (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') (h_j : SPrK.Rl rN j j') (h_c : SCol.Rl rN c c') (h_x : SPhi.Rl rN x x') (h_n : SFr.Rl rN n n') :
    SSo.Rl rN (so O sc k f j c x n) (so O' sc' k' f' j' c' x' n') := by
  unfold so
  refine bnd_rl (HL.mul h_sc h_x.a_) fun A A' h_A => ?_
  refine bnd_rl (HL.mul h_sc h_x.b_) fun B B' h_B => ?_
  refine bnd_rl (HL.mul h_A h_c.wD) fun c4 c4' h_c4 => ?_
  refine bnd_rl (HL.mul h_B h_c.wD) fun c5 c5' h_c5 => ?_
  refine bnd_rl (HL.neg (HL.mul h_k.T (HL.nrm (HL.add (HL.mul h_A h_c.d0) (HL.mul h_B h_c.e0))))) fun C0 C0' h_C0 => ?_
  refine bnd_rl (HL.neg (HL.mul h_k.T (HL.nrm (HL.add (HL.mul h_A h_c.d1) (HL.mul h_B h_c.e1))))) fun C1 C1' h_C1 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_A h_c.d2)) (HL.mul h_B h_c.e2))) fun C2 C2' h_C2 => ?_
  refine bnd_rl (HL.mul h_f.t0 h_n.iE) fun tE tE' h_tE => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.add (HL.add (HL.mul h_C0 (HL.mul h_tE (HL.nrm (HL.sub (HL.num 1 0) h_k.s)))) (HL.mul h_C1 (HL.mul h_f.t0 (HL.nrm (HL.add h_k.B2 h_k.B3))))) (HL.smul 2 (HL.mul h_C2 (HL.mul h_tE h_k.T)))) (HL.mul h_c4 h_c.f2)) (HL.mul h_c5 h_c.f3))) fun e01 e01' h_e01 => ?_
  refine bnd_rl (HL.mul h_k.u h_k.B3) fun uB uB' h_uB => ?_
  refine bnd_rl (HL.mul h_k.v h_k.B2) fun vB vB' h_vB => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.add (HL.mul h_C0 h_k.u) (HL.mul h_C1 h_uB)) h_c4) (HL.mul h_c5 h_c.r3))) fun r2 r2' h_r2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.sub (HL.add (HL.mul h_C1 (HL.mul h_uB h_k.T)) (HL.mul h_C2 h_k.u)) (HL.mul h_c4 h_j.x2)) (HL.mul h_c5 h_c.j3))) fun j2 j2' h_j2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_C0 h_k.v) (HL.mul h_C1 h_vB))) fun r3 r3' h_r3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_C1 (HL.mul h_vB h_k.T)) (HL.mul h_C2 h_k.v))) fun j3 j3' h_j3 => ?_
  refine bnd_rl (HL.mul h_C0 h_n.t3) fun e23 e23' h_e23 => ?_
  refine bnd_rl (HL.smul 2 (HL.mul (HL.mul (HL.mul h_sc h_j.rt) (HL.mul h_k.B2 h_k.B3)) h_c.wD)) fun la la' h_la => ?_
  exact ⟨h_A, h_B, h_c4, h_c5, h_C0, h_C1, h_C2, h_tE, h_e01, h_uB, h_vB, h_r2, h_j2, h_r3, h_j3, h_e23, h_la⟩

structure SDi.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SDi α) (y_ : SDi α') : Prop where
  s01 : R_ x_.s01 y_.s01
  TL2 : R_ x_.TL2 y_.TL2
  TL3 : R_ x_.TL3 y_.TL3
  S2 : R_ x_.S2 y_.S2
  U2 : R_ x_.U2 y_.U2
  S3 : R_ x_.S3 y_.S3
  U3 : R_ x_.U3 y_.U3
  aT : R_ x_.aT y_.aT
  bT : R_ x_.bT y_.bT
  q : R_ x_.q y_.q
  a_ : R_ x_.a_ y_.a_
  b_ : R_ x_.b_ y_.b_
  q1 : R_ x_.q1 y_.q1
  a1 : R_ x_.a1 y_.a1
  b1 : R_ x_.b1 y_.b1

theorem di_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {e01 : α} {e01' : α'} {r2 : α} {r2' : α'} {j2 : α} {j2' : α'} {r3 : α} {r3' : α'} {j3 : α} {j3' : α'} {k : SKit α} {k' : SKit α'} {l : SKitE α} {l' : SKitE α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {n : SFr α} {n' : SFr α'} (h_e01 : rN e01 e01') (h_r2 : rN r2 r2') (h_j2 : rN j2 j2') (h_r3 : rN r3 r3') (h_j3 : rN j3 j3') (h_k : SKit.Rl rN k k') (h_l : SKitE.Rl rN l l') (h_f : SPrF.Rl rN f f') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_n : SFr.Rl rN n n') :
    SDi.Rl rN (di O e01 r2 j2 r3 j3 k l f j a n) (di O' e01' r2' j2' r3' j3' k' l' f' j' a' n') := by
  unfold di
  refine bnd_rl (HL.neg (HL.mul (HL.mul (HL.mul h_f.K h_e01) h_n.ip5) (HL.mul (HL.num 1 1) h_n.th))) fun s01 s01' h_s01 => ?_
  refine bnd_rl (HL.mul h_k.T h_l.L2) fun TL2 TL2' h_TL2 => ?_
  refine bnd_rl (HL.mul h_k.T h_l.L3) fun TL3 TL3' h_TL3 => ?_
  refine bnd_rl (HL.mul h_n.K23 (HL.nrm (HL.sub (HL.mul h_r2 h_l.R2) (HL.mul h_j2 h_TL2)))) fun S2 S2' h_S2 => ?_
  refine bnd_rl (HL.mul h_n.K23 (HL.nrm (HL.add (HL.mul h_r2 h_TL2) (HL.mul h_j2 h_l.R2)))) fun U2 U2' h_U2 => ?_
  refine bnd_rl (HL.mul h_n.K23 (HL.nrm (HL.sub (HL.mul h_r3 h_l.R3) (HL.mul h_j3 h_TL3)))) fun S3 S3' h_S3 => ?_
  refine bnd_rl (HL.mul h_n.K23 (HL.nrm (HL.add (HL.mul h_r3 h_TL3) (HL.mul h_j3 h_l.R3)))) fun U3 U3' h_U3 => ?_
  refine bnd_rl (HL.mul h_n.i2 (HL.nrm (HL.add (HL.add (HL.mul h_j.x2 h_U2) h_S2) (HL.mul h_s01 (HL.add (HL.num 1 0) (HL.mul h_j.x2 h_j.x2)))))) fun aT aT' h_aT => ?_
  refine bnd_rl (HL.mul h_n.i3 (HL.nrm (HL.add (HL.add (HL.mul h_j.x3 h_U3) h_S3) (HL.mul h_s01 (HL.add (HL.num 1 0) (HL.mul h_j.x3 h_j.x3)))))) fun bT bT' h_bT => ?_
  refine bnd_rl (HL.mul h_n.iz2 (HL.nrm (HL.sub (HL.mul (HL.add (HL.num 2 0) h_a.n) h_aT) (HL.mul h_a.n h_bT)))) fun q q' h_q => ?_
  refine bnd_rl (HL.nrm (HL.sub h_aT (HL.mul h_j.x2 h_q))) fun a_ a_' h_a_ => ?_
  refine bnd_rl (HL.nrm (HL.sub h_bT (HL.mul h_j.x3 h_q))) fun b_ b_' h_b_ => ?_
  refine bnd_rl (HL.nrm (HL.sub h_s01 h_q)) fun q1 q1' h_q1 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.sub (HL.add h_U2 (HL.mul h_j.x2 h_s01)) h_aT) (HL.mul h_n.W2 h_q))) fun a1 a1' h_a1 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.sub (HL.add h_U3 (HL.mul h_j.x3 h_s01)) h_bT) (HL.mul h_n.W3 h_q))) fun b1 b1' h_b1 => ?_
  exact ⟨h_s01, h_TL2, h_TL3, h_S2, h_U2, h_S3, h_U3, h_aT, h_bT, h_q, h_a_, h_b_, h_q1, h_a1, h_b1⟩

structure SCu.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SCu α) (y_ : SCu α') : Prop where
  g2r : R_ x_.g2r y_.g2r
  g2i : R_ x_.g2i y_.g2i
  g3r : R_ x_.g3r y_.g3r
  g3i : R_ x_.g3i y_.g3i
  h2r : R_ x_.h2r y_.h2r
  h2i : R_ x_.h2i y_.h2i
  h3r : R_ x_.h3r y_.h3r
  h3i : R_ x_.h3i y_.h3i
  c01 : R_ x_.c01 y_.c01
  c23 : R_ x_.c23 y_.c23
  A : R_ x_.A y_.A
  w2r : R_ x_.w2r y_.w2r
  w2i : R_ x_.w2i y_.w2i
  w3r : R_ x_.w3r y_.w3r
  w3i : R_ x_.w3i y_.w3i
  B : R_ x_.B y_.B
  yr : R_ x_.yr y_.yr
  yi : R_ x_.yi y_.yi
  zr : R_ x_.zr y_.zr
  zi : R_ x_.zi y_.zi
  dd : R_ x_.dd y_.dd
  L : R_ x_.L y_.L
  Th : R_ x_.Th y_.Th

theorem cu_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {cr : α} {cr' : α'} {ci : α} {ci' : α'} {c2 : α} {c2' : α'} {c3 : α} {c3' : α'} {k : SKit α} {k' : SKit α'} {l : SKitE α} {l' : SKitE α'} {f : SPrF α} {f' : SPrF α'} {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} {n : SFr α} {n' : SFr α'} {e : SSo α} {e' : SSo α'} {d : SDi α} {d' : SDi α'} (h_cr : rN cr cr') (h_ci : rN ci ci') (h_c2 : rN c2 c2') (h_c3 : rN c3 c3') (h_k : SKit.Rl rN k k') (h_l : SKitE.Rl rN l l') (h_f : SPrF.Rl rN f f') (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') (h_n : SFr.Rl rN n n') (h_e : SSo.Rl rN e e') (h_d : SDi.Rl rN d d') :
    SCu.Rl rN (cu O cr ci c2 c3 k l f a r n e d) (cu O' cr' ci' c2' c3' k' l' f' a' r' n' e' d') := by
  unfold cu
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_e.r2 h_l.R2) (HL.mul h_e.j2 h_d.TL2))) fun g2r g2r' h_g2r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_e.r2 h_d.TL2) (HL.mul h_e.j2 h_l.R2))) fun g2i g2i' h_g2i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_e.r3 h_l.R3) (HL.mul h_e.j3 h_d.TL3))) fun g3r g3r' h_g3r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_e.r3 h_d.TL3) (HL.mul h_e.j3 h_l.R3))) fun g3i g3i' h_g3i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.sub (HL.mul h_g2r h_g2r) (HL.mul h_g2i h_g2i))) (HL.nrm (HL.sub (HL.mul h_e.r2 h_n.p2r) (HL.mul h_e.j2 h_n.p2i)))) (HL.mul (HL.nrm (HL.add (HL.mul h_g2r h_g2i) (HL.mul h_g2i h_g2r))) (HL.nrm (HL.add (HL.mul h_e.r2 h_n.p2i) (HL.mul h_e.j2 h_n.p2r)))))) fun h2r h2r' h_h2r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul (HL.nrm (HL.sub (HL.mul h_g2r h_g2r) (HL.mul h_g2i h_g2i))) (HL.nrm (HL.add (HL.mul h_e.r2 h_n.p2i) (HL.mul h_e.j2 h_n.p2r)))) (HL.mul (HL.nrm (HL.add (HL.mul h_g2r h_g2i) (HL.mul h_g2i h_g2r))) (HL.nrm (HL.sub (HL.mul h_e.r2 h_n.p2r) (HL.mul h_e.j2 h_n.p2i)))))) fun h2i h2i' h_h2i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.sub (HL.mul h_g3r h_g3r) (HL.mul h_g3i h_g3i))) (HL.nrm (HL.sub (HL.mul h_e.r3 h_n.p3r) (HL.mul h_e.j3 h_n.p3i)))) (HL.mul (HL.nrm (HL.add (HL.mul h_g3r h_g3i) (HL.mul h_g3i h_g3r))) (HL.nrm (HL.add (HL.mul h_e.r3 h_n.p3i) (HL.mul h_e.j3 h_n.p3r)))))) fun h3r h3r' h_h3r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul (HL.nrm (HL.sub (HL.mul h_g3r h_g3r) (HL.mul h_g3i h_g3i))) (HL.nrm (HL.add (HL.mul h_e.r3 h_n.p3i) (HL.mul h_e.j3 h_n.p3r)))) (HL.mul (HL.nrm (HL.add (HL.mul h_g3r h_g3i) (HL.mul h_g3i h_g3r))) (HL.nrm (HL.sub (HL.mul h_e.r3 h_n.p3r) (HL.mul h_e.j3 h_n.p3i)))))) fun h3i h3i' h_h3i => ?_
  refine bnd_rl (HL.mul (HL.mul h_e.e01 h_e.e01) (HL.mul h_e.e01 h_n.ip8)) fun c01 c01' h_c01 => ?_
  refine bnd_rl (HL.mul (HL.mul h_e.e23 h_e.e23) (HL.mul h_e.e23 h_n.ga8)) fun c23 c23' h_c23 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.add h_c01 (HL.smul 2 (HL.mul h_a.m h_h2r))) (HL.smul 2 (HL.mul h_a.n h_h3r))) (HL.mul (HL.mul h_a.m h_a.n) h_c23))) fun A A' h_A => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_d.a_ h_d.a1) (HL.mul h_d.q h_d.q1))) fun w2r w2r' h_w2r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_d.a_ h_d.q1) (HL.mul h_d.q h_d.a1))) fun w2i w2i' h_w2i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_d.b_ h_d.b1) (HL.mul h_d.q h_d.q1))) fun w3r w3r' h_w3r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_d.b_ h_d.q1) (HL.mul h_d.q h_d.b1))) fun w3i w3i' h_w3i => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.add (HL.smul (-4) (HL.mul h_e.e01 (HL.mul h_d.q h_d.q1))) (HL.smul 2 (HL.mul h_a.m (HL.nrm (HL.sub (HL.mul h_e.r2 h_w2r) (HL.mul h_e.j2 h_w2i)))))) (HL.smul 2 (HL.mul h_a.n (HL.nrm (HL.sub (HL.mul h_e.r3 h_w3r) (HL.mul h_e.j3 h_w3i)))))) (HL.mul (HL.mul h_a.m h_a.n) (HL.mul h_e.e23 (HL.mul (HL.nrm (HL.sub h_d.b_ h_d.a_)) (HL.nrm (HL.sub h_d.b1 h_d.a1))))))) fun B B' h_B => ?_
  refine bnd_rl (HL.mul (HL.num 1 2) (HL.nrm (HL.sub (HL.mul h_r.R h_r.R) (HL.mul h_r.J h_r.J)))) fun yr yr' h_yr => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.num 1 1) (HL.mul h_r.R h_r.J))) fun yi yi' h_yi => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_yr (HL.nrm (HL.sub (HL.mul h_d.a_ h_d.a_) (HL.mul h_d.q h_d.q)))) (HL.mul h_yi (HL.nrm (HL.add (HL.mul h_d.a_ h_d.q) (HL.mul h_d.q h_d.a_)))))) fun zr zr' h_zr => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_yr (HL.nrm (HL.add (HL.mul h_d.a_ h_d.q) (HL.mul h_d.q h_d.a_)))) (HL.mul h_yi (HL.nrm (HL.sub (HL.mul h_d.a_ h_d.a_) (HL.mul h_d.q h_d.q)))))) fun zi zi' h_zi => ?_
  refine bnd_rl (HL.nrm (HL.sub h_d.a_ h_d.b_)) fun dd dd' h_dd => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_cr h_zr) (HL.mul h_ci h_zi)))) (HL.mul (HL.mul h_a.n h_c3) (HL.mul (HL.mul h_dd h_dd) (HL.root 1 h_a.z3))))) fun L L' h_L => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.smul (-10) (HL.mul h_f.K h_A)) (HL.smul (-54) h_B)) (HL.smul 81 (HL.mul (HL.num 1 1) (HL.mul (HL.mul h_a.M h_a.M) (HL.mul h_e.la h_L)))))) fun Th Th' h_Th => ?_
  exact ⟨h_g2r, h_g2i, h_g3r, h_g3i, h_h2r, h_h2i, h_h3r, h_h3i, h_c01, h_c23, h_A, h_w2r, h_w2i, h_w3r, h_w3i, h_B, h_yr, h_yi, h_zr, h_zi, h_dd, h_L, h_Th⟩

structure SRa.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SRa α) (y_ : SRa α') : Prop where
  nx2 : R_ x_.nx2 y_.nx2
  nx3 : R_ x_.nx3 y_.nx3
  nW2 : R_ x_.nW2 y_.nW2
  nW3 : R_ x_.nW3 y_.nW3
  r2r : R_ x_.r2r y_.r2r
  r2i : R_ x_.r2i y_.r2i
  s2r : R_ x_.s2r y_.s2r
  s2i : R_ x_.s2i y_.s2i
  r3r : R_ x_.r3r y_.r3r
  r3i : R_ x_.r3i y_.r3i
  s3r : R_ x_.s3r y_.s3r
  s3i : R_ x_.s3i y_.s3i
  r1 : R_ x_.r1 y_.r1
  s1 : R_ x_.s1 y_.s1
  r4 : R_ x_.r4 y_.r4
  s4 : R_ x_.s4 y_.s4

theorem ra_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {j : SPrK α} {j' : SPrK α'} {n : SFr α} {n' : SFr α'} {d : SDi α} {d' : SDi α'} (h_j : SPrK.Rl rN j j') (h_n : SFr.Rl rN n n') (h_d : SDi.Rl rN d d') :
    SRa.Rl rN (ra O j n d) (ra O' j' n' d') := by
  unfold ra
  refine bnd_rl (HL.root 1 (HL.add (HL.num 1 0) (HL.mul h_j.x2 h_j.x2))) fun nx2 nx2' h_nx2 => ?_
  refine bnd_rl (HL.root 1 (HL.add (HL.num 1 0) (HL.mul h_j.x3 h_j.x3))) fun nx3 nx3' h_nx3 => ?_
  refine bnd_rl (HL.root 1 (HL.add (HL.num 1 0) (HL.mul h_n.W2 h_n.W2))) fun nW2 nW2' h_nW2 => ?_
  refine bnd_rl (HL.root 1 (HL.add (HL.num 1 0) (HL.mul h_n.W3 h_n.W3))) fun nW3 nW3' h_nW3 => ?_
  refine bnd_rl (HL.mul h_nx2 (HL.nrm (HL.sub h_d.q (HL.mul h_j.x2 h_d.a_)))) fun r2r r2r' h_r2r => ?_
  refine bnd_rl (HL.neg (HL.mul h_nx2 (HL.add h_d.a_ (HL.mul h_j.x2 h_d.q)))) fun r2i r2i' h_r2i => ?_
  refine bnd_rl (HL.mul h_nW2 (HL.nrm (HL.sub h_d.q1 (HL.mul h_n.W2 h_d.a1)))) fun s2r s2r' h_s2r => ?_
  refine bnd_rl (HL.neg (HL.mul h_nW2 (HL.add h_d.a1 (HL.mul h_n.W2 h_d.q1)))) fun s2i s2i' h_s2i => ?_
  refine bnd_rl (HL.mul h_nx3 (HL.nrm (HL.sub h_d.q (HL.mul h_j.x3 h_d.b_)))) fun r3r r3r' h_r3r => ?_
  refine bnd_rl (HL.neg (HL.mul h_nx3 (HL.add h_d.b_ (HL.mul h_j.x3 h_d.q)))) fun r3i r3i' h_r3i => ?_
  refine bnd_rl (HL.mul h_nW3 (HL.nrm (HL.sub h_d.q1 (HL.mul h_n.W3 h_d.b1)))) fun s3r s3r' h_s3r => ?_
  refine bnd_rl (HL.neg (HL.mul h_nW3 (HL.add h_d.b1 (HL.mul h_n.W3 h_d.q1)))) fun s3i s3i' h_s3i => ?_
  refine bnd_rl h_d.q fun r1 r1' h_r1 => ?_
  refine bnd_rl h_d.q1 fun s1 s1' h_s1 => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub h_d.b_ h_d.a_)) (HL.root 1 (HL.nrm (HL.sub h_j.x2 h_j.x3)))) fun r4 r4' h_r4 => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub h_d.b1 h_d.a1)) (HL.root 1 (HL.nrm (HL.sub h_n.W2 h_n.W3)))) fun s4 s4' h_s4 => ?_
  exact ⟨h_nx2, h_nx3, h_nW2, h_nW3, h_r2r, h_r2i, h_s2r, h_s2i, h_r3r, h_r3i, h_s3r, h_s3i, h_r1, h_s1, h_r4, h_s4⟩

structure SSe.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SSe α) (y_ : SSe α') : Prop where
  u2r : R_ x_.u2r y_.u2r
  u2i : R_ x_.u2i y_.u2i
  u3r : R_ x_.u3r y_.u3r
  u3i : R_ x_.u3i y_.u3i
  G2r : R_ x_.G2r y_.G2r
  G2i : R_ x_.G2i y_.G2i
  G3r : R_ x_.G3r y_.G3r
  G3i : R_ x_.G3i y_.G3i
  H2r : R_ x_.H2r y_.H2r
  H2i : R_ x_.H2i y_.H2i
  H3r : R_ x_.H3r y_.H3r
  H3i : R_ x_.H3i y_.H3i
  g33 : R_ x_.g33 y_.g33
  G4 : R_ x_.G4 y_.G4
  H4 : R_ x_.H4 y_.H4
  p3 : R_ x_.p3 y_.p3
  H1 : R_ x_.H1 y_.H1
  g2 : R_ x_.g2 y_.g2
  g3 : R_ x_.g3 y_.g3
  b0r : R_ x_.b0r y_.b0r
  b0i : R_ x_.b0i y_.b0i
  LM : R_ x_.LM y_.LM
  b3 : R_ x_.b3 y_.b3
  sb : R_ x_.sb y_.sb
  LM12 : R_ x_.LM12 y_.LM12
  Sf : R_ x_.Sf y_.Sf
  f2 : R_ x_.f2 y_.f2
  f3 : R_ x_.f3 y_.f3
  f0 : R_ x_.f0 y_.f0

theorem se_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {cr : α} {cr' : α'} {ci : α} {ci' : α'} {c2 : α} {c2' : α'} {c3 : α} {c3' : α'} {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {n : SFr α} {n' : SFr α'} {e : SSo α} {e' : SSo α'} {d : SDi α} {d' : SDi α'} {t : SRa α} {t' : SRa α'} {z : SCu α} {z' : SCu α'} (h_cr : rN cr cr') (h_ci : rN ci ci') (h_c2 : rN c2 c2') (h_c3 : rN c3 c3') (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_n : SFr.Rl rN n n') (h_e : SSo.Rl rN e e') (h_d : SDi.Rl rN d d') (h_t : SRa.Rl rN t t') (h_z : SCu.Rl rN z z') :
    SSe.Rl rN (se O cr ci c2 c3 k f j a n e d t z) (se O' cr' ci' c2' c3' k' f' j' a' n' e' d' t' z') := by
  unfold se
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_n.p2r h_k.a2) (HL.mul h_n.p2i (HL.mul h_k.a2 (HL.mul h_k.T h_n.t2))))) fun u2r u2r' h_u2r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_n.p2r (HL.mul h_k.a2 (HL.mul h_k.T h_n.t2))) (HL.mul h_n.p2i h_k.a2))) fun u2i u2i' h_u2i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_n.p3r h_k.a3) (HL.mul h_n.p3i (HL.mul h_k.a3 (HL.mul h_k.T h_n.t3_))))) fun u3r u3r' h_u3r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_n.p3r (HL.mul h_k.a3 (HL.mul h_k.T h_n.t3_))) (HL.mul h_n.p3i h_k.a3))) fun u3i u3i' h_u3i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_u2r (HL.nrm (HL.sub (HL.mul (HL.neg h_j.x2) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))))))) (HL.mul h_u2i (HL.nrm (HL.add (HL.mul (HL.neg h_j.x2) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))))))))) fun G2r G2r' h_G2r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_u2r (HL.nrm (HL.add (HL.mul (HL.neg h_j.x2) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))))))) (HL.mul h_u2i (HL.nrm (HL.sub (HL.mul (HL.neg h_j.x2) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))))))))) fun G2i G2i' h_G2i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_u3r (HL.nrm (HL.sub (HL.mul (HL.neg h_j.x3) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))))))) (HL.mul h_u3i (HL.nrm (HL.add (HL.mul (HL.neg h_j.x3) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))))))))) fun G3r G3r' h_G3r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_u3r (HL.nrm (HL.add (HL.mul (HL.neg h_j.x3) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))))))) (HL.mul h_u3i (HL.nrm (HL.sub (HL.mul (HL.neg h_j.x3) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))))))))) fun G3i G3i' h_G3i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_u2r (HL.nrm (HL.sub (HL.mul (HL.neg h_n.W2) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))))))) (HL.mul h_u2i (HL.nrm (HL.add (HL.mul (HL.neg h_n.W2) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))))))))) fun H2r H2r' h_H2r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_u2r (HL.nrm (HL.add (HL.mul (HL.neg h_n.W2) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))))))) (HL.mul h_u2i (HL.nrm (HL.sub (HL.mul (HL.neg h_n.W2) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))))))))) fun H2i H2i' h_H2i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_u3r (HL.nrm (HL.sub (HL.mul (HL.neg h_n.W3) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))))))) (HL.mul h_u3i (HL.nrm (HL.add (HL.mul (HL.neg h_n.W3) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))))))))) fun H3r H3r' h_H3r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_u3r (HL.nrm (HL.add (HL.mul (HL.neg h_n.W3) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))))))) (HL.mul h_u3i (HL.nrm (HL.sub (HL.mul (HL.neg h_n.W3) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 6 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 3 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))))) (HL.mul (HL.num 1 0) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 6 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 3 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))))))))) fun H3i H3i' h_H3i => ?_
  refine bnd_rl (HL.nrm (HL.add h_n.t3 (HL.num 1 0))) fun g33 g33' h_g33 => ?_
  refine bnd_rl (HL.mul h_g33 (HL.mul (HL.nrm (HL.sub h_j.x2 h_j.x3)) (HL.nrm (HL.add (HL.add (HL.smul 3 (HL.mul h_t.r4 h_t.r4)) (HL.smul 6 (HL.mul h_t.r4 h_t.s4))) (HL.smul 15 (HL.mul h_t.s4 h_t.s4)))))) fun G4 G4' h_G4 => ?_
  refine bnd_rl (HL.mul h_g33 (HL.mul (HL.nrm (HL.sub h_n.W2 h_n.W3)) (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.mul h_t.r4 h_t.r4)) (HL.smul 6 (HL.mul h_t.r4 h_t.s4))) (HL.smul 3 (HL.mul h_t.s4 h_t.s4)))))) fun H4 H4' h_H4 => ?_
  refine bnd_rl (HL.nrm (HL.add h_f.t0 (HL.num 1 0))) fun p3 p3' h_p3 => ?_
  refine bnd_rl (HL.smul 2 (HL.mul h_p3 (HL.nrm (HL.add (HL.add (HL.smul 15 (HL.mul h_t.r1 h_t.r1)) (HL.smul 6 (HL.mul h_t.r1 h_t.s1))) (HL.smul 3 (HL.mul h_t.s1 h_t.s1)))))) fun H1 H1' h_H1 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul (-2) h_G2r) (HL.mul h_a.n h_G4))) fun g2 g2' h_g2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.smul (-2) h_G3r) (HL.mul h_a.m h_G4))) fun g3 g3' h_g3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_cr (HL.nrm (HL.sub (HL.mul h_d.a_ h_z.yr) (HL.mul h_d.q h_z.yi)))) (HL.mul h_ci (HL.nrm (HL.add (HL.mul h_d.a_ h_z.yi) (HL.mul h_d.q h_z.yr)))))) fun b0r b0r' h_b0r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_cr (HL.nrm (HL.add (HL.mul h_d.a_ h_z.yi) (HL.mul h_d.q h_z.yr)))) (HL.mul h_ci (HL.nrm (HL.sub (HL.mul h_d.a_ h_z.yr) (HL.mul h_d.q h_z.yi)))))) fun b0i b0i' h_b0i => ?_
  refine bnd_rl (HL.mul h_e.la h_a.M) fun LM LM' h_LM => ?_
  refine bnd_rl (HL.mul (HL.mul h_c3 h_z.dd) (HL.root 1 h_a.z3)) fun b3 b3' h_b3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 h_b0r) (HL.mul h_a.n h_b3))) fun sb sb' h_sb => ?_
  refine bnd_rl (HL.smul 12 h_LM) fun LM12 LM12' h_LM12 => ?_
  refine bnd_rl (HL.neg (HL.mul h_LM12 h_sb)) fun Sf Sf' h_Sf => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.smul (-2) h_H2r) (HL.mul h_a.n h_H4)) h_Sf)) fun f2 f2' h_f2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.sub (HL.smul (-2) h_H3r) (HL.mul h_a.m h_H4)) (HL.mul (HL.mul h_a.M h_LM12) h_b3)) h_Sf)) fun f3 f3' h_f3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.add h_H1 (HL.mul h_a.m h_H2i)) (HL.mul h_a.n h_H3i)) (HL.mul (HL.mul h_a.M h_LM12) h_b0i))) fun f0 f0' h_f0 => ?_
  exact ⟨h_u2r, h_u2i, h_u3r, h_u3i, h_G2r, h_G2i, h_G3r, h_G3i, h_H2r, h_H2i, h_H3r, h_H3i, h_g33, h_G4, h_H4, h_p3, h_H1, h_g2, h_g3, h_b0r, h_b0i, h_LM, h_b3, h_sb, h_LM12, h_Sf, h_f2, h_f3, h_f0⟩

structure SLi.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SLi α) (y_ : SLi α') : Prop where
  c4 : R_ x_.c4 y_.c4
  c5 : R_ x_.c5 y_.c5
  c6 : R_ x_.c6 y_.c6
  c7 : R_ x_.c7 y_.c7
  u0 : R_ x_.u0 y_.u0
  y1 : R_ x_.y1 y_.y1
  y2 : R_ x_.y2 y_.y2
  z2 : R_ x_.z2 y_.z2
  y3 : R_ x_.y3 y_.y3
  z3 : R_ x_.z3 y_.z3
  S2 : R_ x_.S2 y_.S2
  U2 : R_ x_.U2 y_.U2
  S3 : R_ x_.S3 y_.S3
  U3 : R_ x_.U3 y_.U3
  A1 : R_ x_.A1 y_.A1
  tE : R_ x_.tE y_.tE
  q0 : R_ x_.q0 y_.q0
  q1 : R_ x_.q1 y_.q1
  q2 : R_ x_.q2 y_.q2
  iD : R_ x_.iD y_.iD
  C0 : R_ x_.C0 y_.C0
  C1 : R_ x_.C1 y_.C1
  C2 : R_ x_.C2 y_.C2
  e01 : R_ x_.e01 y_.e01
  uB : R_ x_.uB y_.uB
  vB : R_ x_.vB y_.vB
  r2 : R_ x_.r2 y_.r2
  j2 : R_ x_.j2 y_.j2
  r3 : R_ x_.r3 y_.r3
  j3 : R_ x_.j3 y_.j3

theorem li_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {f2 : α} {f2' : α'} {f3 : α} {f3' : α'} {f0 : α} {f0' : α'} {g2 : α} {g2' : α'} {g3 : α} {g3' : α'} {k : SKit α} {k' : SKit α'} {l : SKitE α} {l' : SKitE α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {g : SForm α} {g' : SForm α'} {n : SFr α} {n' : SFr α'} {d : SDi α} {d' : SDi α'} (h_f2 : rN f2 f2') (h_f3 : rN f3 f3') (h_f0 : rN f0 f0') (h_g2 : rN g2 g2') (h_g3 : rN g3 g3') (h_k : SKit.Rl rN k k') (h_l : SKitE.Rl rN l l') (h_f : SPrF.Rl rN f f') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_g : SForm.Rl rN g g') (h_n : SFr.Rl rN n n') (h_d : SDi.Rl rN d d') :
    SLi.Rl rN (li O f2 f3 f0 g2 g3 k l f j a g n d) (li O' f2' f3' f0' g2' g3' k' l' f' j' a' g' n' d') := by
  unfold li
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.mul h_f2 h_n.i2)) fun c4 c4' h_c4 => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) (HL.mul h_f3 h_n.i3)) fun c5 c5' h_c5 => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.num 1 1) (HL.mul h_g2 h_n.i2))) fun c6 c6' h_c6 => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.num 1 1) (HL.mul h_g3 h_n.i3))) fun c7 c7' h_c7 => ?_
  refine bnd_rl (HL.mul (HL.num 1 2) (HL.nrm (HL.add (HL.add (HL.mul h_a.m (HL.mul h_j.x2 h_f2)) (HL.mul h_a.n (HL.mul h_j.x3 h_f3))) (HL.smul (-2) h_f0)))) fun u0 u0' h_u0 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub h_u0 (HL.mul (HL.num 1 1) (HL.mul h_a.m (HL.nrm (HL.add (HL.mul (HL.add (HL.num 1 0) (HL.mul h_j.x2 h_j.x2)) h_c4) (HL.mul (HL.add (HL.num 1 0) (HL.mul h_n.W2 h_n.W2)) h_c6)))))) (HL.mul (HL.num 1 1) (HL.mul h_a.n (HL.nrm (HL.add (HL.mul (HL.add (HL.num 1 0) (HL.mul h_j.x3 h_j.x3)) h_c5) (HL.mul (HL.add (HL.num 1 0) (HL.mul h_n.W3 h_n.W3)) h_c7))))))) fun y1 y1' h_y1 => ?_
  refine bnd_rl (HL.nrm (HL.add h_c4 h_c6)) fun y2 y2' h_y2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_j.x2 h_c4)) (HL.mul h_n.W2 h_c6))) fun z2 z2' h_z2 => ?_
  refine bnd_rl (HL.nrm (HL.add h_c5 h_c7)) fun y3 y3' h_y3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_j.x3 h_c5)) (HL.mul h_n.W3 h_c7))) fun z3 z3' h_z3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_y2 h_l.R2) (HL.mul h_z2 h_d.TL2))) fun S2 S2' h_S2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_y2 h_d.TL2) (HL.mul h_z2 h_l.R2))) fun U2 U2' h_U2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_y3 h_l.R3) (HL.mul h_z3 h_d.TL3))) fun S3 S3' h_S3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_y3 h_d.TL3) (HL.mul h_z3 h_l.R3))) fun U3 U3' h_U3 => ?_
  refine bnd_rl (HL.mul h_n.ip5 h_y1) fun A1 A1' h_A1 => ?_
  refine bnd_rl (HL.mul h_f.t0 h_n.iE) fun tE tE' h_tE => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_A1 (HL.mul h_tE (HL.nrm (HL.sub (HL.num 1 0) h_k.s)))) (HL.smul 2 (HL.mul (HL.mul h_a.m h_k.u) h_S2))) (HL.smul 2 (HL.mul (HL.mul h_a.n h_k.v) h_S3)))) fun q0 q0' h_q0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_A1 (HL.mul h_f.t0 (HL.nrm (HL.add h_k.B2 h_k.B3)))) (HL.smul 2 (HL.mul (HL.mul (HL.mul h_a.m h_k.u) h_k.B3) (HL.nrm (HL.sub h_S2 (HL.mul h_k.T h_U2)))))) (HL.smul 2 (HL.mul (HL.mul (HL.mul h_a.n h_k.v) h_k.B2) (HL.nrm (HL.sub h_S3 (HL.mul h_k.T h_U3))))))) fun q1 q1' h_q1 => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 2 (HL.mul h_A1 (HL.mul h_tE h_k.T))) (HL.smul (-2) (HL.mul (HL.mul h_a.m h_k.u) h_U2))) (HL.smul (-2) (HL.mul (HL.mul h_a.n h_k.v) h_U3)))) (HL.root 1 h_k.T)) fun q2 q2' h_q2 => ?_
  refine bnd_rl (HL.root 1 (HL.mul h_f.t0 h_g.Dh)) fun iD iD' h_iD => ?_
  refine bnd_rl (HL.neg (HL.mul h_iD (HL.nrm (HL.add (HL.add (HL.mul h_g.c11 h_q0) (HL.mul h_g.c12 h_q1)) (HL.mul h_g.c13 h_q2))))) fun C0 C0' h_C0 => ?_
  refine bnd_rl (HL.neg (HL.mul h_iD (HL.nrm (HL.add (HL.add (HL.mul h_g.c12 h_q0) (HL.mul h_g.c22 h_q1)) (HL.mul h_g.c23 h_q2))))) fun C1 C1' h_C1 => ?_
  refine bnd_rl (HL.neg (HL.mul (HL.mul h_iD (HL.nrm (HL.add (HL.add (HL.mul h_g.c13 h_q0) (HL.mul h_g.c23 h_q1)) (HL.mul h_g.c33 h_q2)))) (HL.root 1 h_k.T))) fun C2 C2' h_C2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.add h_y1 (HL.mul h_C0 (HL.mul h_tE (HL.nrm (HL.sub (HL.num 1 0) h_k.s))))) (HL.mul h_C1 (HL.mul h_f.t0 (HL.nrm (HL.add h_k.B2 h_k.B3))))) (HL.smul 2 (HL.mul h_C2 (HL.mul h_tE h_k.T))))) fun e01 e01' h_e01 => ?_
  refine bnd_rl (HL.mul h_k.u h_k.B3) fun uB uB' h_uB => ?_
  refine bnd_rl (HL.mul h_k.v h_k.B2) fun vB vB' h_vB => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add h_y2 (HL.mul h_C0 h_k.u)) (HL.mul h_C1 h_uB))) fun r2 r2' h_r2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add h_z2 (HL.mul h_C1 (HL.mul h_uB h_k.T))) (HL.mul h_C2 h_k.u))) fun j2 j2' h_j2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add h_y3 (HL.mul h_C0 h_k.v)) (HL.mul h_C1 h_vB))) fun r3 r3' h_r3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add h_z3 (HL.mul h_C1 (HL.mul h_vB h_k.T))) (HL.mul h_C2 h_k.v))) fun j3 j3' h_j3 => ?_
  exact ⟨h_c4, h_c5, h_c6, h_c7, h_u0, h_y1, h_y2, h_z2, h_y3, h_z3, h_S2, h_U2, h_S3, h_U3, h_A1, h_tE, h_q0, h_q1, h_q2, h_iD, h_C0, h_C1, h_C2, h_e01, h_uB, h_vB, h_r2, h_j2, h_r3, h_j3⟩

structure ST4.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : ST4 α) (y_ : ST4 α') : Prop where
  Sm : R_ x_.Sm y_.Sm
  z0 : R_ x_.z0 y_.z0
  w0 : R_ x_.w0 y_.w0
  w2 : R_ x_.w2 y_.w2
  w3 : R_ x_.w3 y_.w3
  t1 : R_ x_.t1 y_.t1
  e0 : R_ x_.e0 y_.e0
  A0r : R_ x_.A0r y_.A0r
  A0i : R_ x_.A0i y_.A0i
  dw2 : R_ x_.dw2 y_.dw2
  dw3 : R_ x_.dw3 y_.dw3
  t2 : R_ x_.t2 y_.t2
  t3 : R_ x_.t3 y_.t3
  D0r : R_ x_.D0r y_.D0r
  D0i : R_ x_.D0i y_.D0i
  U0r : R_ x_.U0r y_.U0r
  U0i : R_ x_.U0i y_.U0i
  hd : R_ x_.hd y_.hd
  i3 : R_ x_.i3 y_.i3
  s1 : R_ x_.s1 y_.s1
  s2 : R_ x_.s2 y_.s2
  X2r : R_ x_.X2r y_.X2r
  X2i : R_ x_.X2i y_.X2i
  X3r : R_ x_.X3r y_.X3r
  X3i : R_ x_.X3i y_.X3i
  X1 : R_ x_.X1 y_.X1
  X4 : R_ x_.X4 y_.X4
  gi : R_ x_.gi y_.gi
  pi : R_ x_.pi y_.pi
  g4 : R_ x_.g4 y_.g4
  LK : R_ x_.LK y_.LK
  t4 : R_ x_.t4 y_.t4

theorem t4_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {cr : α} {cr' : α'} {ci : α} {ci' : α'} {c2 : α} {c2' : α'} {c3 : α} {c3' : α'} {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {n : SFr α} {n' : SFr α'} {e : SSo α} {e' : SSo α'} {z : SCu α} {z' : SCu α'} {d : SDi α} {d' : SDi α'} {t : SRa α} {t' : SRa α'} {b : SSe α} {b' : SSe α'} {h : SDi α} {h' : SDi α'} {y : SRa α} {y' : SRa α'} (h_cr : rN cr cr') (h_ci : rN ci ci') (h_c2 : rN c2 c2') (h_c3 : rN c3 c3') (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_n : SFr.Rl rN n n') (h_e : SSo.Rl rN e e') (h_z : SCu.Rl rN z z') (h_d : SDi.Rl rN d d') (h_t : SRa.Rl rN t t') (h_b : SSe.Rl rN b b') (h_h : SDi.Rl rN h h') (h_y : SRa.Rl rN y y') :
    ST4.Rl rN (t4 O cr ci c2 c3 k f j a n e z d t b h y) (t4 O' cr' ci' c2' c3' k' f' j' a' n' e' z' d' t' b' h' y') := by
  unfold t4
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.smul 2 h_cr) (HL.mul h_a.m h_c2)) (HL.mul h_a.n h_c3))) fun Sm Sm' h_Sm => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_a.m h_j.x2)) (HL.mul h_a.n h_j.x3))) fun z0 z0' h_z0 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.neg (HL.mul h_a.m h_n.W2)) (HL.mul h_a.n h_n.W3))) fun w0 w0' h_w0 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.M h_n.W2) h_w0)) fun w2 w2' h_w2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.M h_n.W3) h_w0)) fun w3 w3' h_w3 => ?_
  refine bnd_rl (HL.mul (HL.nrm (HL.sub (HL.mul h_cr h_z0) (HL.mul h_ci h_a.M))) h_Sm) fun t1 t1' h_t1 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.mul h_e.la h_Sm) (HL.mul h_a.m h_d.a1)) (HL.mul h_a.n h_d.b1))) fun e0 e0' h_e0 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_cr (HL.nrm (HL.sub (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_z0 h_e0) (HL.mul h_a.M (HL.mul h_a.M h_d.q1))))) (HL.mul (HL.nrm (HL.sub (HL.mul h_w0 h_d.a_) (HL.mul h_a.M h_d.q))) h_a.M)))) (HL.mul h_ci (HL.nrm (HL.sub (HL.smul 2 (HL.nrm (HL.add (HL.mul h_z0 (HL.mul h_a.M h_d.q1)) (HL.mul h_a.M h_e0)))) (HL.mul (HL.nrm (HL.add (HL.mul h_w0 h_d.q) (HL.mul h_a.M h_d.a_))) h_a.M)))))) fun A0r A0r' h_A0r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_cr (HL.nrm (HL.sub (HL.smul 2 (HL.nrm (HL.add (HL.mul h_z0 (HL.mul h_a.M h_d.q1)) (HL.mul h_a.M h_e0)))) (HL.mul (HL.nrm (HL.add (HL.mul h_w0 h_d.q) (HL.mul h_a.M h_d.a_))) h_a.M)))) (HL.mul h_ci (HL.nrm (HL.sub (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_z0 h_e0) (HL.mul h_a.M (HL.mul h_a.M h_d.q1))))) (HL.mul (HL.nrm (HL.sub (HL.mul h_w0 h_d.a_) (HL.mul h_a.M h_d.q))) h_a.M)))))) fun A0i A0i' h_A0i => ?_
  refine bnd_rl (HL.nrm (HL.sub h_e0 (HL.mul h_a.M h_d.a1))) fun dw2 dw2' h_dw2 => ?_
  refine bnd_rl (HL.nrm (HL.sub h_e0 (HL.mul h_a.M h_d.b1))) fun dw3 dw3' h_dw3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.smul (-2) h_A0r) (HL.smul 2 (HL.mul (HL.mul h_a.m h_c2) (HL.mul h_a.z2 h_dw2)))) (HL.mul (HL.mul h_a.n h_c3) (HL.nrm (HL.sub (HL.smul 2 (HL.mul h_a.z3 h_dw3)) (HL.mul h_a.M (HL.mul h_w3 h_z.dd))))))) fun t2 t2' h_t2 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul (-2) h_b.b0r) (HL.mul h_a.n h_b.b3))) fun t3 t3' h_t3 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_b.b0r h_h.a_) (HL.mul h_b.b0i h_h.q))) fun D0r D0r' h_D0r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_b.b0r h_h.q) (HL.mul h_b.b0i h_h.a_))) fun D0i D0i' h_D0i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_b.b0r (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.sub (HL.mul h_d.a_ h_d.a_) (HL.mul h_d.q h_d.q))) h_z.yr) (HL.mul (HL.nrm (HL.add (HL.mul h_d.a_ h_d.q) (HL.mul h_d.q h_d.a_))) h_z.yi)))) (HL.mul h_b.b0i (HL.nrm (HL.add (HL.mul (HL.nrm (HL.sub (HL.mul h_d.a_ h_d.a_) (HL.mul h_d.q h_d.q))) h_z.yi) (HL.mul (HL.nrm (HL.add (HL.mul h_d.a_ h_d.q) (HL.mul h_d.q h_d.a_))) h_z.yr)))))) fun U0r U0r' h_U0r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_b.b0r (HL.nrm (HL.add (HL.mul (HL.nrm (HL.sub (HL.mul h_d.a_ h_d.a_) (HL.mul h_d.q h_d.q))) h_z.yi) (HL.mul (HL.nrm (HL.add (HL.mul h_d.a_ h_d.q) (HL.mul h_d.q h_d.a_))) h_z.yr)))) (HL.mul h_b.b0i (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.sub (HL.mul h_d.a_ h_d.a_) (HL.mul h_d.q h_d.q))) h_z.yr) (HL.mul (HL.nrm (HL.add (HL.mul h_d.a_ h_d.q) (HL.mul h_d.q h_d.a_))) h_z.yi)))))) fun U0i U0i' h_U0i => ?_
  refine bnd_rl (HL.nrm (HL.sub h_h.a_ h_h.b_)) fun hd hd' h_hd => ?_
  refine bnd_rl (HL.mul h_z.dd (HL.root 1 h_a.z3)) fun i3 i3' h_i3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 h_D0r) (HL.mul h_a.n (HL.mul h_b.b3 h_hd)))) fun s1 s1' h_s1 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 h_U0r) (HL.mul h_a.n (HL.mul h_b.b3 (HL.mul h_z.dd h_i3))))) fun s2 s2' h_s2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_k.a2 (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))) h_y.r2r) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))) h_y.r2i))) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) h_y.s2r) (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) h_y.s2i))) (HL.num 1 1)))) (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 18 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 18 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r))))))) (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i)))) (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r)))) (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))))))) (HL.mul (HL.mul h_k.a2 (HL.mul h_k.T h_n.t2)) (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))) h_y.r2i) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))) h_y.r2r))) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) h_y.s2i) (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) h_y.s2r))) (HL.num 1 1)))) (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 18 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 18 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i))))))) (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i)))) (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r)))) (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))))))))) fun X2r X2r' h_X2r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_k.a2 (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))) h_y.r2i) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))) h_y.r2r))) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) h_y.s2i) (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) h_y.s2r))) (HL.num 1 1)))) (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 18 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 18 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i))))))) (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i)))) (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r)))) (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))))))) (HL.mul (HL.mul h_k.a2 (HL.mul h_k.T h_n.t2)) (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i))))) h_y.r2r) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))) h_y.r2i))) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) h_y.s2r) (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) h_y.s2i))) (HL.num 1 1)))) (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i))))) (HL.smul 18 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.r2r) (HL.mul h_t.r2i h_t.r2i)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r)))) (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r))))) (HL.smul 18 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) (HL.nrm (HL.add (HL.mul h_t.r2r h_t.r2i) (HL.mul h_t.r2i h_t.r2r))))))) (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r2r h_t.s2r) (HL.mul h_t.r2i h_t.s2i)))) (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))))) (HL.nrm (HL.sub (HL.mul h_t.s2r h_t.s2r) (HL.mul h_t.s2i h_t.s2i)))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r2r h_t.s2i) (HL.mul h_t.r2i h_t.s2r)))) (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r)))))) (HL.nrm (HL.add (HL.mul h_t.s2r h_t.s2i) (HL.mul h_t.s2i h_t.s2r))))))))))) fun X2i X2i' h_X2i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.mul h_k.a3 (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))) h_y.r3r) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))) h_y.r3i))) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) h_y.s3r) (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) h_y.s3i))) (HL.num 1 1)))) (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 18 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 18 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r))))))) (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i)))) (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r)))) (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))))))) (HL.mul (HL.mul h_k.a3 (HL.mul h_k.T h_n.t3_)) (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))) h_y.r3i) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))) h_y.r3r))) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) h_y.s3i) (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) h_y.s3r))) (HL.num 1 1)))) (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 18 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 18 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i))))))) (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i)))) (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r)))) (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))))))))) fun X3r X3r' h_X3r => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_k.a3 (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))) h_y.r3i) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))) h_y.r3r))) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) h_y.s3i) (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) h_y.s3r))) (HL.num 1 1)))) (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 18 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 18 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i))))))) (HL.nrm (HL.add (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i)))) (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r)))) (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))))))) (HL.mul (HL.mul h_k.a3 (HL.mul h_k.T h_n.t3_)) (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i))))) h_y.r3r) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))) h_y.r3i))) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i))) (HL.smul 2 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 5 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) h_y.s3r) (HL.mul (HL.nrm (HL.add (HL.add (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r))) (HL.smul 2 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 5 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) h_y.s3i))) (HL.num 1 1)))) (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i))))) (HL.smul 18 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.r3r) (HL.mul h_t.r3i h_t.r3i)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r)))) (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r))))) (HL.smul 18 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) (HL.nrm (HL.add (HL.mul h_t.r3r h_t.r3i) (HL.mul h_t.r3i h_t.r3r))))))) (HL.nrm (HL.sub (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.sub (HL.mul h_t.r3r h_t.s3r) (HL.mul h_t.r3i h_t.s3i)))) (HL.smul 35 (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))))) (HL.nrm (HL.sub (HL.mul h_t.s3r h_t.s3r) (HL.mul h_t.s3i h_t.s3i)))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.nrm (HL.add (HL.mul h_t.r3r h_t.s3i) (HL.mul h_t.r3i h_t.s3r)))) (HL.smul 35 (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r)))))) (HL.nrm (HL.add (HL.mul h_t.s3r h_t.s3i) (HL.mul h_t.s3i h_t.s3r))))))))))) fun X3i X3i' h_X3i => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.mul h_t.r1 h_t.r1)) (HL.smul 2 (HL.mul h_t.r1 h_t.s1))) (HL.mul h_t.s1 h_t.s1))) h_y.r1) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.mul (HL.nrm (HL.add (HL.add (HL.mul h_t.r1 h_t.r1) (HL.smul 2 (HL.mul h_t.r1 h_t.s1))) (HL.smul 5 (HL.mul h_t.s1 h_t.s1)))) h_y.s1) (HL.num 1 1)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.mul h_t.r1 h_t.r1)) (HL.smul 20 (HL.mul h_t.r1 h_t.s1))) (HL.smul 18 (HL.mul h_t.s1 h_t.s1)))) (HL.mul h_t.r1 h_t.r1))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.mul h_t.r1 h_t.s1)) (HL.smul 35 (HL.mul h_t.s1 h_t.s1)))) (HL.mul h_t.s1 h_t.s1)))) fun X1 X1' h_X1 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.add (HL.smul 3 (HL.mul (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 5 (HL.mul h_t.r4 h_t.r4)) (HL.smul 2 (HL.mul h_t.r4 h_t.s4))) (HL.mul h_t.s4 h_t.s4))) h_y.r4) (HL.num 1 1))) (HL.smul 3 (HL.mul (HL.mul (HL.nrm (HL.add (HL.add (HL.mul h_t.r4 h_t.r4) (HL.smul 2 (HL.mul h_t.r4 h_t.s4))) (HL.smul 5 (HL.mul h_t.s4 h_t.s4)))) h_y.s4) (HL.num 1 1)))) (HL.mul (HL.nrm (HL.add (HL.add (HL.smul 35 (HL.mul h_t.r4 h_t.r4)) (HL.smul 20 (HL.mul h_t.r4 h_t.s4))) (HL.smul 18 (HL.mul h_t.s4 h_t.s4)))) (HL.mul h_t.r4 h_t.r4))) (HL.mul (HL.nrm (HL.add (HL.smul 20 (HL.mul h_t.r4 h_t.s4)) (HL.smul 35 (HL.mul h_t.s4 h_t.s4)))) (HL.mul h_t.s4 h_t.s4)))) fun X4 X4' h_X4 => ?_
  refine bnd_rl (HL.root 1 h_n.ga) fun gi gi' h_gi => ?_
  refine bnd_rl (HL.mul (HL.num 1 1) h_f.iq) fun pi pi' h_pi => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.add (HL.mul h_pi h_X1) (HL.smul 2 (HL.mul h_a.m h_X2r))) (HL.smul 2 (HL.mul h_a.n h_X3r))) (HL.mul (HL.mul h_a.m h_a.n) (HL.mul h_gi h_X4)))) fun g4 g4' h_g4 => ?_
  refine bnd_rl (HL.mul (HL.mul h_b.LM h_a.M) h_k.ka) fun LK LK' h_LK => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.smul (-3) (HL.mul h_LK h_s1)) (HL.smul 20 (HL.mul (HL.mul h_LK h_a.M) h_s2))) (HL.mul (HL.num 1 1) h_g4))) fun t4 t4' h_t4 => ?_
  exact ⟨h_Sm, h_z0, h_w0, h_w2, h_w3, h_t1, h_e0, h_A0r, h_A0i, h_dw2, h_dw3, h_t2, h_t3, h_D0r, h_D0i, h_U0r, h_U0i, h_hd, h_i3, h_s1, h_s2, h_X2r, h_X2i, h_X3r, h_X3i, h_X1, h_X4, h_gi, h_pi, h_g4, h_LK, h_t4⟩

structure SAc7.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SAc7 α) (y_ : SAc7 α') : Prop where
  dW : R_ x_.dW y_.dW
  w2 : R_ x_.w2 y_.w2
  w3 : R_ x_.w3 y_.w3
  w0 : R_ x_.w0 y_.w0
  At : R_ x_.At y_.At
  Ct : R_ x_.Ct y_.Ct

theorem ac7_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} {n : SFr α} {n' : SFr α'} {w : SPw α} {w' : SPw α'} {t3 : α} {t3' : α'} (h_k : SKit.Rl rN k k') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') (h_n : SFr.Rl rN n n') (h_w : SPw.Rl rN w w') (h_t3 : rN t3 t3') :
    SAc7.Rl rN (ac7 O k j a r n w t3) (ac7 O' k' j' a' r' n' w' t3') := by
  unfold ac7
  refine bnd_rl (HL.mul h_n.eta h_k.d) fun dW dW' h_dW => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 h_n.W2) (HL.mul h_a.n h_dW))) fun w2 w2' h_w2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.smul 2 h_n.W3) (HL.mul h_a.m h_dW))) fun w3 w3' h_w3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.m h_n.W2) (HL.mul h_a.n h_n.W3))) fun w0 w0' h_w0 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.add (HL.mul h_a.M h_r.R) (HL.mul h_w0 h_r.J)) (HL.mul h_w2 h_r.t2)) (HL.mul h_w3 h_t3))) fun At At' h_At => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.add (HL.smul 2 h_w.ci) (HL.mul h_a.m h_w.c2)) (HL.mul h_a.n h_w.c3))) fun Ct Ct' h_Ct => ?_
  exact ⟨h_dW, h_w2, h_w3, h_w0, h_At, h_Ct⟩


theorem ac8_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} {n : SFr α} {n' : SFr α'} {w : SPw α} {w' : SPw α'} {t3 : α} {t3' : α'} (h_k : SKit.Rl rN k k') (h_j : SPrK.Rl rN j j') (h_a : SPrM.Rl rN a a') (h_r : SPrR.Rl rN r r') (h_n : SFr.Rl rN n n') (h_w : SPw.Rl rN w w') (h_t3 : rN t3 t3') :
    SAc7.Rl rN (ac8 O k j a r n w t3) (ac8 O' k' j' a' r' n' w' t3') := by
  unfold ac8
  refine bnd_rl (HL.mul h_n.eta h_k.d) fun dW dW' h_dW => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 2 h_n.W2) (HL.mul h_a.n h_dW))) fun w2 w2' h_w2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.smul 2 h_n.W3) (HL.mul h_a.m h_dW))) fun w3 w3' h_w3 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul h_a.m h_n.W2) (HL.mul h_a.n h_n.W3))) fun w0 w0' h_w0 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.add (HL.mul h_a.M h_r.R) (HL.mul h_w0 h_r.J)) (HL.mul h_w2 h_r.t2)) (HL.mul h_w3 h_t3))) fun At At' h_At => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.sub (HL.smul 2 h_w.ci) (HL.mul h_a.m h_w.c2)) (HL.mul h_a.n h_w.c3))) fun Ct Ct' h_Ct => ?_
  exact ⟨h_dW, h_w2, h_w3, h_w0, h_At, h_Ct⟩

structure SA4.Rl {α α' : Type} (R_ : α → α' → Prop) (x_ : SA4 α) (y_ : SA4 α') : Prop where
  s4 : R_ x_.s4 y_.s4
  H : R_ x_.H y_.H
  is4 : R_ x_.is4 y_.is4
  cr : R_ x_.cr y_.cr
  Pc : R_ x_.Pc y_.Pc
  Qc : R_ x_.Qc y_.Qc
  cm : R_ x_.cm y_.cm
  n3 : R_ x_.n3 y_.n3
  P2 : R_ x_.P2 y_.P2
  Q2 : R_ x_.Q2 y_.Q2
  C1 : R_ x_.C1 y_.C1
  MM : R_ x_.MM y_.MM
  KM : R_ x_.KM y_.KM
  C3 : R_ x_.C3 y_.C3
  A2 : R_ x_.A2 y_.A2
  E1 : R_ x_.E1 y_.E1
  il : R_ x_.il y_.il
  kt : R_ x_.kt y_.kt
  sm : R_ x_.sm y_.sm
  F : R_ x_.F y_.F
  G : R_ x_.G y_.G
  E2 : R_ x_.E2 y_.E2

theorem a4_rl {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)
    {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} {a : SPrM α} {a' : SPrM α'} {n : SFr α} {n' : SFr α'} {e : SSo α} {e' : SSo α'} {z : SCu α} {z' : SCu α'} {c : SAc7 α} {c' : SAc7 α'} (h_k : SKit.Rl rN k k') (h_f : SPrF.Rl rN f f') (h_a : SPrM.Rl rN a a') (h_n : SFr.Rl rN n n') (h_e : SSo.Rl rN e e') (h_z : SCu.Rl rN z z') (h_c : SAc7.Rl rN c c') :
    SA4.Rl rN (a4 O k f a n e z c) (a4 O' k' f' a' n' e' z' c') := by
  unfold a4
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.num 1 0) (HL.smul 2 (HL.add h_a.m h_a.n))) (HL.mul h_a.m h_a.n))) fun s4 s4' h_s4 => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.add (HL.add (HL.mul (HL.num 1 1) h_f.iq) (HL.smul 2 (HL.mul h_a.m h_k.a2))) (HL.smul 2 (HL.mul h_a.n h_k.a3))) (HL.mul (HL.mul h_a.m h_a.n) (HL.root 1 h_n.ga)))) fun H H' h_H => ?_
  refine bnd_rl (HL.root 1 h_s4) fun is4 is4' h_is4 => ?_
  refine bnd_rl (HL.mul h_H h_is4) fun cr cr' h_cr => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.num 22 0) (HL.smul (-3) h_cr))) fun Pc Pc' h_Pc => ?_
  refine bnd_rl (HL.smul 9 (HL.nrm (HL.add h_cr (HL.num (-1) 0)))) fun Qc Qc' h_Qc => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.smul 31 (HL.num 1 0)) (HL.smul (-12) h_cr))) fun cm cm' h_cm => ?_
  refine bnd_rl (HL.mul (HL.mul h_a.n h_a.n) h_a.n) fun n3 n3' h_n3 => ?_
  refine bnd_rl (HL.mul h_Pc h_Pc) fun P2 P2' h_P2 => ?_
  refine bnd_rl (HL.mul h_Qc h_Qc) fun Q2 Q2' h_Q2 => ?_
  refine bnd_rl (HL.neg (HL.mul h_c.Ct (HL.root 1 h_n3))) fun C1 C1' h_C1 => ?_
  refine bnd_rl (HL.mul h_a.M h_a.M) fun MM MM' h_MM => ?_
  refine bnd_rl (HL.mul h_f.K h_MM) fun KM KM' h_KM => ?_
  refine bnd_rl (HL.mul (HL.mul (HL.mul h_C1 h_KM) (HL.mul h_C1 h_KM)) (HL.mul h_C1 h_KM)) fun C3 C3' h_C3 => ?_
  refine bnd_rl (HL.mul h_c.At h_c.At) fun A2 A2' h_A2 => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.smul (-64) (HL.mul h_P2 (HL.mul h_A2 h_c.At))) (HL.mul h_Q2 h_C3))) fun E1 E1' h_E1 => ?_
  refine bnd_rl (HL.mul h_f.K (HL.root 1 (HL.mul h_e.la h_n3))) fun il il' h_il => ?_
  refine bnd_rl (HL.mul (HL.mul (HL.mul h_il h_il) h_il) (HL.mul h_z.Th h_MM)) fun kt kt' h_kt => ?_
  refine bnd_rl (HL.num 1 12) fun sm sm' h_sm => ?_
  refine bnd_rl (HL.nrm (HL.sub (HL.smul (-108) (HL.mul h_sm (HL.mul h_c.At h_P2))) (HL.mul (HL.mul h_sm (HL.mul h_Q2 h_MM)) h_kt))) fun F F' h_F => ?_
  refine bnd_rl (HL.mul (HL.mul h_sm (HL.mul h_Q2 h_C3)) (HL.mul h_sm (HL.mul h_P2 h_P2))) fun G G' h_G => ?_
  refine bnd_rl (HL.nrm (HL.add (HL.mul (HL.mul h_F h_F) h_F) (HL.smul (-19683) (HL.mul h_sm h_G)))) fun E2 E2' h_E2 => ?_
  exact ⟨h_s4, h_H, h_is4, h_cr, h_Pc, h_Qc, h_cm, h_n3, h_P2, h_Q2, h_C1, h_MM, h_KM, h_C3, h_A2, h_E1, h_il, h_kt, h_sm, h_F, h_G, h_E2⟩

end KS

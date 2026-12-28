import KT2
import KTRel
import KP2Rel

set_option autoImplicit false

/-!
# KTRel2.lean: the tests of KT2.lean respect every relation that the operations respect
-/

namespace KS

variable {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)

section
omit HL
theorem f0r_rl (rel : Nat) {w : SPw α} {w' : SPw α'} (hw : SPw.Rl rN w w') : rN (f0r rel w) (f0r rel w') := cond_rl (Q := rN) _ (fun _ => hw.cr) fun _ => hw.ci
end

include HL

theorem f0i_rl (rel : Nat) {w : SPw α} {w' : SPw α'} (hw : SPw.Rl rN w w') : rN (f0i O rel w) (f0i O' rel w') := cond_rl (Q := rN) _ (fun _ => hw.ci) fun _ => HL.neg hw.cr
theorem f2_rl (rel : Nat) {w : SPw α} {w' : SPw α'} (hw : SPw.Rl rN w w') : rN (f2 O rel w) (f2 O' rel w') := cond_rl (Q := rN) _ (fun _ => hw.c2) fun _ => HL.neg hw.c2
theorem f3_rl (rel : Nat) {w : SPw α} {w' : SPw α'} (hw : SPw.Rl rN w w') : rN (f3 O rel w) (f3 O' rel w') := cond_rl (Q := rN) _ (fun _ => hw.c3) fun _ => HL.neg hw.c3

theorem alt4_rl {k : SKit α} {k' : SKit α'} {f : SPrF α} {f' : SPrF α'} {a : SPrM α} {a' : SPrM α'} {n : SFr α} {n' : SFr α'} {e : SSo α} {e' : SSo α'} {q : SCu α} {q' : SCu α'}
    {c : SAc7 α} {c' : SAc7 α'} (hk : SKit.Rl rN k k') (hf : SPrF.Rl rN f f') (ha : SPrM.Rl rN a a') (hn : SFr.Rl rN n n') (he : SSo.Rl rN e e') (hq : SCu.Rl rN q q') (hc : SAc7.Rl rN c c') :
    qN (alt4 O k f a n e q c) (alt4 O' k' f' a' n' e' q' c') :=
  bnd_rl (a4_rl HL hk hf ha hn he hq hc) fun _ _ hy => HL.band (HL.ng hq.Th) (HL.band (HL.pos hy.cm) (HL.band (HL.pos hy.E1) (HL.band (HL.pos hy.F) (HL.pos hy.E2))))

theorem four_rl {cr ci c2 c3 : α} {cr' ci' c2' c3' : α'} {k : SKit α} {k' : SKit α'} {l : SKitE α} {l' : SKitE α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'} {a : SPrM α} {a' : SPrM α'}
    {g : SForm α} {g' : SForm α'} {n : SFr α} {n' : SFr α'} {e : SSo α} {e' : SSo α'} {d : SDi α} {d' : SDi α'} {q : SCu α} {q' : SCu α'} (h1 : rN cr cr') (h2 : rN ci ci') (h3 : rN c2 c2') (h4 : rN c3 c3')
    (hk : SKit.Rl rN k k') (hl : SKitE.Rl rN l l') (hf : SPrF.Rl rN f f') (hj : SPrK.Rl rN j j') (ha : SPrM.Rl rN a a') (hg : SForm.Rl rN g g') (hn : SFr.Rl rN n n') (he : SSo.Rl rN e e') (hd : SDi.Rl rN d d')
    (hq : SCu.Rl rN q q') : qN (four O cr ci c2 c3 k l f j a g n e d q) (four O' cr' ci' c2' c3' k' l' f' j' a' g' n' e' d' q') :=
  bnd_rl (ra_rl HL hj hn hd) fun _ _ ht => bnd_rl (se_rl HL h1 h2 h3 h4 hk hf hj ha hn he hd ht hq) fun _ _ hb => bnd_rl (li_rl HL hb.f2 hb.f3 hb.f0 hb.g2 hb.g3 hk hl hf hj ha hg hn hd) fun _ _ hy =>
  bnd_rl (di_rl HL hy.e01 hy.r2 hy.j2 hy.r3 hy.j3 hk hl hf hj ha hn) fun _ _ hh => bnd_rl (ra_rl HL hj hn hh) fun _ _ hr => bnd_rl (t4_rl HL h1 h2 h3 h4 hk hf hj ha hn he hq hd ht hb hh hr) fun _ _ ho =>
  HL.band (HL.ng ho.t1) (HL.band (HL.ng ho.t2) (HL.band (HL.ng ho.t3) (HL.pos ho.t4)))

theorem spot_rl (rel : Nat) {sc ta tb : α} {sc' ta' tb' : α'} {k : SKit α} {k' : SKit α'} {l : SKitE α} {l' : SKitE α'} (hs : rN sc sc') (hk : SKit.Rl rN k k') (hl : SKitE.Rl rN l l') (hta : rN ta ta')
    (htb : rN tb tb') : qN (spot O rel sc k l ta tb) (spot O' rel sc' k' l' ta' tb') :=
  bnd_rl (prF_rl HL hk) fun _ _ hf => bnd_rl (prK_rl HL hk hf) fun _ _ hj => bnd_rl (prM_rl HL hk hf hj) fun _ _ ha => bnd_rl (prR_rl HL hj ha) fun _ _ hr => bnd_rl (form_rl HL hk hl hf ha) fun _ _ hg =>
  bnd_rl (col_rl HL hk hl hf hj ha hg) fun _ _ hc => bnd_rl (relT_rl HL rel ha hr) fun _ _ ht => bnd_rl (pw_rl HL ha hr ht) fun _ _ hw => bnd_rl (forc_rl HL rel hk ha hw) fun _ _ hx => bnd_rl (fr_rl HL hk hf hj ha hta htb) fun _ _ hn =>
  bnd_rl (so_rl HL hs hk hf hj hc hx hn) fun _ _ he => bnd_rl (di_rl HL he.e01 he.r2 he.j2 he.r3 he.j3 hk hl hf hj ha hn) fun _ _ hd =>
  bnd_rl (cu_rl HL (f0r_rl rel hw) (f0i_rl HL rel hw) (f2_rl HL rel hw) (f3_rl HL rel hw) hk hl hf ha hr hn he hd) fun _ _ hq =>
  HL.band (HL.ng he.la) (cond_rl (Q := qN) _ (fun _ => HL.pos hq.Th) fun _ => cond_rl (Q := qN) _
    (fun _ => bnd_rl (ac8_rl HL hk hj ha hr hn hw ht) fun _ _ hv => HL.band (HL.ng hq.Th) (HL.band (HL.pos hv.At) (HL.ng hv.Ct)))
    fun _ => bnd_rl (ac7_rl HL hk hj ha hr hn hw ht) fun _ _ hv => HL.band (HL.ng hv.At) (HL.band (HL.ng hv.Ct)
      (HL.bor (alt4_rl HL hk hf ha hn he hq hv) (four_rl HL (f0r_rl rel hw) (f0i_rl HL rel hw) (f2_rl HL rel hw) (f3_rl HL rel hw) hk hl hf hj ha hg hn he hd hq))))

end KS

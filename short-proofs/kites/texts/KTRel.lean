import KT
import KPRel

set_option autoImplicit false

/-!
# KTRel.lean: the tests of KT.lean respect every relation that the operations respect
-/

namespace KS

variable {α β α' β' : Type} {O : Num α β} {O' : Num α' β'} {rN : α → α' → Prop} {qN : β → β' → Prop} (HL : Num.Rl O O' rN qN)

theorem cond_rl {γ γ' : Sort _} {Q : γ → γ' → Prop} (c : Bool) {x y : γ} {x' y' : γ'} (h1 : c = true → Q x x') (h2 : c = false → Q y y') :
    Q (cond c x y) (cond c x' y') := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

include HL

section
variable {k : SKit α} {k' : SKit α'} {l : SKitE α} {l' : SKitE α'} {f : SPrF α} {f' : SPrF α'} {j : SPrK α} {j' : SPrK α'}
  {a : SPrM α} {a' : SPrM α'} {r : SPrR α} {r' : SPrR α'} {g : SForm α} {g' : SForm α'} {c : SCol α} {c' : SCol α'}
  (hk : SKit.Rl rN k k') (hl : SKitE.Rl rN l l') (hf : SPrF.Rl rN f f') (hj : SPrK.Rl rN j j') (ha : SPrM.Rl rN a a') (hr : SPrR.Rl rN r r')
  (hg : SForm.Rl rN g g') (hc : SCol.Rl rN c c')

theorem relG_rl (rel : Nat) (hj : SPrK.Rl rN j j') (ha : SPrM.Rl rN a a') : rN (relG O rel j a) (relG O' rel j' a') :=
  cond_rl (Q := rN) _ (fun _ => (g3_rl HL ha).G) fun _ => bnd_rl (prR_rl HL hj ha) fun _ _ hr =>
    cond_rl (Q := rN) _ (fun _ => (g4_rl HL ha hr).G) fun _ => cond_rl (Q := rN) _ (fun _ => (g5_rl HL ha hr).G) fun _ =>
      cond_rl (Q := rN) _ (fun _ => (g1_rl HL ha hr).G) fun _ => cond_rl (Q := rN) _ (fun _ => (g2_rl HL ha hr).G) fun _ =>
        cond_rl (Q := rN) _ (fun _ => (g7_rl HL ha hr).G) fun _ => (g8_rl HL ha hr).G

theorem relT_rl (rel : Nat) (ha : SPrM.Rl rN a a') (hr : SPrR.Rl rN r r') : rN (relT O rel a r) (relT O' rel a' r') :=
  cond_rl (Q := rN) _ (fun _ => (g1_rl HL ha hr).t3) fun _ => cond_rl (Q := rN) _ (fun _ => (g2_rl HL ha hr).t3) fun _ =>
    cond_rl (Q := rN) _ (fun _ => (g7_rl HL ha hr).t3) fun _ => (g8_rl HL ha hr).t3

theorem relW_rl (rel : Nat) {a : SPrW α} {a' : SPrW α'} (hj : SPrK.Rl rN j j') (ha : SPrW.Rl rN a a') : rN (relW O rel j a) (relW O' rel j' a') :=
  cond_rl (Q := rN) _ (fun _ => (w3_rl HL hj ha).G) fun _ => cond_rl (Q := rN) _ (fun _ => (w4_rl HL hj ha).G) fun _ =>
    cond_rl (Q := rN) _ (fun _ => (w5_rl HL hj ha).G) fun _ => cond_rl (Q := rN) _ (fun _ => (w1_rl HL hj ha).G) fun _ =>
      cond_rl (Q := rN) _ (fun _ => (w2_rl HL hj ha).G) fun _ => cond_rl (Q := rN) _ (fun _ => (w7_rl HL hj ha).G) fun _ => (w8_rl HL hj ha).G

theorem forc_rl (rel : Nat) {w : SPw α} {w' : SPw α'} (hk : SKit.Rl rN k k') (ha : SPrM.Rl rN a a') (hw : SPw.Rl rN w w') :
    SPhi.Rl rN (forc O rel k a w) (forc O' rel k' a' w') :=
  cond_rl (Q := SPhi.Rl rN) _ (fun _ => phi_rl HL hk ha hw.cr hw.c2 (HL.neg hw.c3)) fun _ =>
    cond_rl (Q := SPhi.Rl rN) _ (fun _ => phi_rl HL hk ha hw.cr (HL.neg hw.c2) (HL.neg hw.c3)) fun _ =>
      cond_rl (Q := SPhi.Rl rN) _ (fun _ => phi_rl HL hk ha hw.ci (HL.neg hw.c2) hw.c3) fun _ => phi_rl HL hk ha hw.ci hw.c2 hw.c3

theorem endE_rl (rel : Nat) (hz : Bool) (hk : SKit.Rl rN k k') (hj : SPrK.Rl rN j j') (ha : SPrM.Rl rN a a') (hr : SPrR.Rl rN r r')
    (hg : SForm.Rl rN g g') (hc : SCol.Rl rN c c') : qN (endE O rel hz k j a r g c) (endE O' rel hz k' j' a' r' g' c') :=
  bnd_rl (relT_rl HL rel ha hr) fun _ _ ht => HL.band (HL.pos ht) (HL.band
    (cond_rl (Q := qN) _ (fun _ => HL.pos (abr1_rl HL hk hj ha hr ht).Ab) fun _ => cond_rl (Q := qN) _ (fun _ => HL.pos (abr2_rl HL hk hj ha hr ht).Ab) fun _ => HL.pos hg.Dh)
    (cond_rl (Q := qN) _ (fun _ => bnd_rl (forc_rl HL rel hk ha (pw_rl HL ha hr ht)) fun _ _ hx => HL.nz (hh_rl HL hc hx hx).H) fun _ => HL.pos hg.Dh))

theorem pat_rl {b d : SPhi α} {b' d' : SPhi α'} (hc : SCol.Rl rN c c') (hb : SPhi.Rl rN b b') (hd : SPhi.Rl rN d d') : qN (pat O c b d) (pat O' c' b' d') :=
  HL.bor (HL.nz (HL.nrm (HL.sub (hh_rl HL hc hb hb).H (hh_rl HL hc hd hd).H))) (HL.nz (hh_rl HL hc hb hd).H)

omit HL in
theorem ph0_rl {x : SPhj α} {x' : SPhj α'} (hx : SPhj.Rl rN x x') : SPhi.Rl rN (ph0 x) (ph0 x') := ⟨hx.S, hx.a_, hx.b_⟩

theorem endM_rl (hk : SKit.Rl rN k k') (ha : SPrM.Rl rN a a') (hr : SPrR.Rl rN r r') (hc : SCol.Rl rN c c') : qN (endM O k a r c) (endM O' k' a' r' c') :=
  bnd_rl (pw3_rl HL ha hr) fun _ _ hw => bnd_rl (for3pp_rl HL hr hw) fun _ _ hp => bnd_rl (for3pm_rl HL hr hw) fun _ _ hq =>
    bnd_rl (for3mp_rl HL hr hw) fun _ _ hs => bnd_rl (for3mm_rl HL hr hw) fun _ _ ht =>
      HL.band (pat_rl HL hc (phi_rl HL hk ha hp.b0 hp.b2 hp.b3) (ph0_rl (phj_rl HL hk ha hp.d2 hp.d3)))
        (HL.band (pat_rl HL hc (phi_rl HL hk ha hq.b0 hq.b2 hq.b3) (ph0_rl (phj_rl HL hk ha hq.d2 hq.d3)))
          (HL.band (pat_rl HL hc (phi_rl HL hk ha hs.b0 hs.b2 hs.b3) (ph0_rl (phj_rl HL hk ha hs.d2 hs.d3)))
            (pat_rl HL hc (phi_rl HL hk ha ht.b0 ht.b2 ht.b3) (ph0_rl (phj_rl HL hk ha ht.d2 ht.d3)))))

theorem endO_rl (hk : SKit.Rl rN k k') (ha : SPrM.Rl rN a a') (hr : SPrR.Rl rN r r') (hc : SCol.Rl rN c c') : qN (endO O k a r c) (endO O' k' a' r' c') :=
  bnd_rl (pw4_rl HL ha hr) fun _ _ hw => bnd_rl (for4pp_rl HL hr hw) fun _ _ hp => bnd_rl (for4pm_rl HL hr hw) fun _ _ hq =>
    HL.band (pat_rl HL hc (phi_rl HL hk ha hp.b0 hp.b2 hp.b3) (phi_rl HL hk ha hp.d0 hp.d2 hp.d3))
      (pat_rl HL hc (phi_rl HL hk ha hq.b0 hq.b2 hq.b3) (phi_rl HL hk ha hq.d0 hq.d2 hq.d3))

theorem endP_rl (rel : Nat) (hz : Bool) (hk : SKit.Rl rN k k') (hl : SKitE.Rl rN l l') (hf : SPrF.Rl rN f f') (hj : SPrK.Rl rN j j') (ha : SPrM.Rl rN a a')
    (hr : SPrR.Rl rN r r') : qN (endP O rel hz k l f j a r) (endP O' rel hz k' l' f' j' a' r') :=
  bnd_rl (form_rl HL hk hl hf ha) fun _ _ hg => bnd_rl (col_rl HL hk hl hf hj ha hg) fun _ _ hc => HL.band (HL.pos hg.Dh)
    (cond_rl (Q := qN) _ (fun _ => endM_rl HL hk ha hr hc) fun _ => cond_rl (Q := qN) _ (fun _ => endO_rl HL hk ha hr hc) fun _ => endE_rl HL rel hz hk hj ha hr hg hc)

theorem noG_rl (rel : Nat) (hk : SKit.Rl rN k k') (hf : SPrF.Rl rN f f') (hj : SPrK.Rl rN j j') (ha : SPrM.Rl rN a a') :
    qN (noG O rel k f j a) (noG O' rel k' f' j' a') :=
  cond_rl (Q := qN) _ (fun _ => HL.bor (HL.pos (hol_rl HL hk hf ha).Hc) (bnd_rl (prR_rl HL hj ha) fun _ _ hr => HL.pos (g9_rl HL ha hr).G))
    fun _ => HL.nz (relG_rl HL rel hj ha)

theorem noW_rl (rel : Nat) {a : SPrW α} {a' : SPrW α'} (hj : SPrK.Rl rN j j') (ha : SPrW.Rl rN a a') : qN (noW O rel j a) (noW O' rel j' a') :=
  cond_rl (Q := qN) _ (fun _ => HL.pos (w9_rl HL hj ha).G) fun _ => HL.nz (relW_rl HL rel hj ha)

theorem rest_rl (rel md : Nat) (ng : Bool) (hk : SKit.Rl rN k k') (hl : SKitE.Rl rN l l') : qN (rest O rel md ng k l) (rest O' rel md ng k' l') :=
  cond_rl (Q := qN) _ (fun _ => HL.bor (HL.ng (HL.nrm (HL.sub hk.ka (HL.num 1 2)))) (HL.bor (HL.ng hk.S22) (HL.ng hk.B3))) fun _ =>
  bnd_rl (cond_rl (Q := SPrF.Rl rN) _ (fun _ => prFn_rl HL hk) fun _ => prF_rl HL hk) fun _ _ hf =>
  cond_rl (Q := qN) _ (fun _ => HL.nz hf.F) fun _ =>
  bnd_rl (cond_rl (Q := SPrK.Rl rN) _ (fun _ => prKn_rl HL hk hf) fun _ => prK_rl HL hk hf) fun _ _ hj =>
  cond_rl (Q := qN) _ (fun _ => bnd_rl (prW_rl HL hk hf hj) fun _ _ ha => HL.bor (HL.ng ha.z3) (noW_rl HL rel hj ha)) fun _ =>
  bnd_rl (prM_rl HL hk hf hj) fun _ _ ha =>
  HL.band (HL.pos hf.om) (cond_rl (Q := qN) _ (fun _ => HL.bor (HL.ng hj.kz) (noG_rl HL rel hk hf hj ha)) fun _ =>
    cond_rl (Q := qN) _ (fun _ => HL.pos (HL.num 0 0)) fun _ => bnd_rl (prR_rl HL hj ha) fun _ _ hr => endP_rl HL rel (Nat.beq md 5) hk hl hf hj ha hr)

end

/-! ## The charts -/

theorem test0_rl {s a b : α} {s' a' b' : α'} (hs : rN s s') (ha : rN a a') (hb : rN b b') : qN (test0 O s a b) (test0 O' s' a' b') :=
  bnd_rl (poly_rl HL hs ha) fun _ _ hp => bnd_rl (poly_rl HL hs hb) fun _ _ hq =>
    HL.bor (HL.ng hp.q) (HL.bor (HL.pos (corn_rl HL hp).c) (HL.bor (HL.ng hq.q) (HL.bor (HL.pos hq.pj) (HL.pos hp.pj))))

theorem kit1_rl {T s : α} {x y : SBody α} {c : SChA α} {T' s' : α'} {x' y' : SBody α'} {c' : SChA α'} (hT : rN T T') (hs : rN s s') (hx : SBody.Rl rN x x')
    (hy : SBody.Rl rN y y') (hc : SChA.Rl rN c c') : SKit.Rl rN (kit1 O T s x y c) (kit1 O' T' s' x' y' c') :=
  ⟨hT, hs, hc.E, hx.u, hy.u, hc.ka, hc.B2, hc.B3, hc.d, hc.S22, HL.sqrt hc.S22, hc.S22, hx.w, hy.w⟩

theorem kitE1_rl {a b : α} {x y : SBody α} {a' b' : α'} {x' y' : SBody α'} (hx : SBody.Rl rN x x') (hy : SBody.Rl rN y y') (ha : rN a a') (hb : rN b b') :
    SKitE.Rl rN (kitE1 O x y a b) (kitE1 O' x' y' a' b') :=
  bnd_rl (bodyE_rl HL hx ha) fun _ _ hu => bnd_rl (bodyE_rl HL hy hb) fun _ _ hv => ⟨hu.R, hu.L, hv.R, hv.L, hu.et, hv.et⟩

theorem kitC_rl {p : α} {c : SChC α} {y : SBody α} {d : SChD α} {p' : α'} {c' : SChC α'} {y' : SBody α'} {d' : SChD α'} (hp : rN p p') (hc : SChC.Rl rN c c')
    (hy : SBody.Rl rN y y') (hd : SChD.Rl rN d d') : SKit.Rl rN (kitC O p c y d) (kitC O' p' c' y' d') :=
  ⟨hc.T, hc.s, hc.E, hc.u, hy.u, hd.ka, hd.B2, hd.B3, hd.d, hd.S22, HL.sqrt hd.S22, hd.S22, HL.mul hp hc.co, hy.w⟩

theorem kitEC_rl {z : SChZ α} {c : SChC α} {y : SBody α} {b : α} {z' : SChZ α'} {c' : SChC α'} {y' : SBody α'} {b' : α'} (hz : SChZ.Rl rN z z') (hc : SChC.Rl rN c c')
    (hy : SBody.Rl rN y y') (hb : rN b b') : SKitE.Rl rN (kitEC O z c y b) (kitEC O' z' c' y' b') :=
  bnd_rl (chE_rl HL hz hc) fun _ _ hu => bnd_rl (bodyE_rl HL hy hb) fun _ _ hv => ⟨hu.R2, hu.L2, hv.R, hv.L, hu.et2, hv.et⟩

end KS

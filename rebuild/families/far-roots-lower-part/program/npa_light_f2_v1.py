"""Prepares the certificates for the light form: cubic centre, choice of the expression that excludes the solution, rectangle, packing."""
import json
import os
import sys
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
MENU13 = MENU8 + ['TXKp', 'TXKm', 'T3Xrep', 'T3Xrem', 'T3Xab']


def menu_of(kills):
    return MENU13 if all(m in kills for m in MENU13) else MENU8 + ['TKm'] * 5
SC = 2 ** 80
HDL = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
W, OW = 192, 1 << 191


def tup(e):
    return (e[0], int(e[1]), int(e[2])) if e[0] == 'cst' else (e[0], int(e[1])) if e[0] == 'var' else (e[0],) + tuple(tup(x) for x in e[1:])


def le(t):
    op = t[0]
    if op == 'cst':
        return '(.cst (%d) (%d))' % (t[1], t[2])
    if op == 'var':
        return '(.var %d)' % t[1]
    return '(.%s %s)' % (op, ' '.join(le(x) for x in t[1:]))


def pk(xs, signed=True):
    r = 0
    for i, x in enumerate(xs):
        x = int(x)
        y = x + OW if signed else x
        assert 0 <= y < (1 << W), x
        r |= y << (W * i)
    return r


def num(x):
    return 'nat_lit 0x%x' % x


def cubic(r, rows):
    import w_convert_v3 as WC
    D = r['D']
    F0 = [WC.KO.tup(t) for t in rows]
    D3 = {'k': 3, 'n': 7, 'F': F0, 'pc': list(D['pc'][:3]), 'h': list(D['h'][:3]), 'cR': D['cR'], 'cI': D['cI'], 'V': [list(x[:3]) for x in D['V']], 'rR': D['rR'], 'rI': D['rI'], 'Y': D['Y'], 'Y1': D['Y1'][:3]}
    return WC.to_W({'num': 't', 'D': D3, 'Q': {j: WC.KO.tup(q) for j, q in enumerate(r['Q'])}, 'F0': F0})


def light_kill(DC, kills, first, extra):
    import w_convert_v3 as WC
    import kt4fast_guard_v2 as FG
    env = lambda t: WC.envX4W(DC, t)
    for e in extra:
        if not FG.fast_ok(WC.KO.tup(e), env, DC['h'], 384):
            return None, 'disc test'
    menu = menu_of(kills)
    for m in [first] + [x for x in dict.fromkeys(menu) if x != first]:
        if m not in kills:
            continue
        E = WC.KO.tup(kills[m])
        v = WC.killval(DC, E, WC.envX4W)
        if v[1] > 0 and v[0] < 0.998 * v[1] and FG.fast_ok(E, env, DC['h'], 384):
            return menu.index(m), None
    return None, 'kill'


def slots_ok(DC, rect):
    out = []
    for c in range(7):
        o = []
        for a in (c, 7 + c):
            cen = (DC['cR'] + DC['cI'])[a]
            dv = tdev(DC, a)
            o.append((cen, dv))
        rl, rh, il, ih = rect[c]
        (c0, d0), (c1, d1) = o
        out.append([min(rl, c0 - d0 - 8), max(rh, c0 + d0 + 8), min(il, c1 - d1 - 8), max(ih, c1 + d1 + 8)])
    return out


def tdev(DC, a):
    h = DC['h']
    up = lambda x: -((-x) // SC)
    s = sum(up(abs(DC['V'][a][t]) * h[t]) for t in range(3))
    s += sum(up(up(abs(v) * h[p[0]]) * h[p[1]]) for p, v in DC['W'][a].items())
    s += sum(up(up(up(abs(v) * h[p[0]]) * h[p[1]]) * h[p[2]]) for p, v in DC['C3'][a].items())
    return s + (list(DC['rR']) + list(DC['rI']))[a] + 24


def prepare(recs, tags, TR, ph, phix):
    import light_rec_v3 as LR
    PHD = dict(ph)
    for i, r in enumerate(recs):
        kd = TR['kinds'][r['key']]
        DC = cubic(r, kd['rows'])
        kc, why = light_kill(DC, kd['kills'], r['kill'] if r.get('kill') in kd['kills'] else menu_of(kd['kills'])[r['kc']], [PHD[phix[tags[i]]]])
        if kc is None:
            return 'light %s:%s:%s' % (r['key'], r['idx'], why)
        r['_kc'] = kc
        r['rect'] = slots_ok(DC, r['rect'])
        r['_pack'] = LR.pack_crec(DC, r['rect'])
    return None


def write_pm_u4(mod, outdir, recs, tags, SK, ph, phix, box, kaps, LNG, LDG, batch=24):
    from fractions import Fraction as Fr
    lm, hm, kf, m = 'NPRLF2L.KeyPMF2', 'NPRLF2.KeyPMF2LV1', 'NPRLF2.KF6EK.kfF10e', 10
    K = len(recs)
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    kcs, packs, PH = [], [], {}
    for i, r in enumerate(recs):
        kcs.append(r['_kc'])
        p = r['_pack']
        packs.append(p)
        PH.setdefault((p[0], p[1]), len(PH))
    U = ['import KT4L.Defs', '', HDL, '/-! # %s.LU (npaRLF2 npa_light_f2_v1): parameter boxes and phase test expressions of the piece -/' % mod, '', 'namespace %s' % mod, 'open KT4L', '']
    for (P, h), j in PH.items():
        U += ['noncomputable def bP%d : Nat := %s' % (j, num(P)), 'noncomputable def bh%d : Nat := %s' % (j, num(h))]
    U += ['noncomputable def %s : LE := %s' % (n, le(tup(e))) for n, e in ph] + ['', 'end %s' % mod, '']
    files = {'LU': '\n'.join(U)}
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import KT4X.CokL', 'import %s' % lm, 'import %s.LU' % mod, '', HDL, '/-! # %s.L%d (npaRLF2 npa_light_f2_v1): light records -/' % (mod, b), '', 'namespace %s' % mod, 'open KT4L', '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            p, a = packs[i], tags[i]
            j = PH[(p[0], p[1])]
            L += ['/-- %s %s -/' % (recs[i]['key'], recs[i]['idx']), 'noncomputable def r%03d : KT4X.CRec := ⟨bP%d, bh%d, %s⟩' % (i, j, j, num(p[2])),
                  'theorem ok%03d : KT4X.cA2 %s.k%d r%03d [KT4X.kill %s.k%d %d, %s] = true := by decide +kernel' % (i, lm, a, i, lm, a, kcs[i], phix[a]), '']
        files['L%d' % b] = '\n'.join(L + ['end %s' % mod, ''])

    def ql(x):
        x = Fr(x)
        return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator
    w0, w1, q0, q1, s0, s1 = box
    W6 = ' '.join(ql(x) for x in box)
    ilist = lambda xs: '[%s]' % ', '.join('(%d)' % int(x) for x in xs)
    phlean = 'NPAL1.FUV.ePhGM NPRLF2.PF6XGU4.eMF4S NPRLF2.PF6XGU4.eWF4S (NPRLF2.PF6XGU4.eCWF4S D4.toKDataA cs (NPRLF1.PF6ST.mF10 %s)) aU'
    P = ['import %s' % hm, 'import NPRLF2.PieceF6XGU4V1', 'import %s.UD' % mod] + ['import %s.L%d' % (mod, b) for b in range(nb)] + ['', 'set_option linter.all false', HDL,
         '/-! # %s.Piece (npaRLF2 npa_light_f2_v1): the PM F piece (ORDER-4 router tube) from light records (kt4Fast1, cA2) over w [%s, %s], q [%s, %s], s [%s, %s] (T = s^6), kR = 3 -/' % ((mod,) + tuple(box)), '',
         'namespace %s' % mod, '', 'open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', 'open KT4B (toCE toD)', 'open NPASUB NPASUB.SC', '', 'noncomputable section', '',
         'def RcL : List KT4X.CRec := [%s]' % ', '.join('r%03d' % i for i in range(K)),
         'def tagL : List (Fin %d) := [%s]' % (m, ', '.join(map(str, tags))), 'def kcL : List Nat := [%s]' % ', '.join(map(str, kcs)),
         'def onL : List (List Bool) := [%s]' % ', '.join('[%s]' % ', '.join('true' if c in SK.get(a, ()) else 'false' for c in range(7)) for a in range(m)),
         'def rec (i : Fin %d) : KT4L.Rec := KT4X.ofC (RcL.getD i.val r000)' % K, 'def rcF (i : Fin %d) : Nat := KT4X.rcC (RcL.getD i.val r000)' % K,
         'def tag (i : Fin %d) : Fin %d := tagL.getD i.val 0' % (K, m), 'def kcN (i : Fin %d) : Nat := kcL.getD i.val 0' % K,
         'def phL (a : Fin %d) : KT4L.LE := match a with' % m] + ['  | ⟨%d, _⟩ => %s' % (a, phix[a]) for a in range(m)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % m,
         'def es (i : Fin %d) : List KT4L.LE := [KT4X.kill (%s.KL (tag i)) (kcN i), phL (tag i)]' % (K, hm), 'def on (a : Fin %d) : Nat → Bool := fun c => (onL.getD a.val []).getD c false' % m,
         'def T (i : Fin %d) : KDataT := twin (toD (%s.KL (tag i)) (rec i))' % (K, hm), 'def Qs (i : Fin %d) : Nat → CE := QsC (toD (%s.KL (tag i)) (rec i))' % (K, hm),
         'def cenT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).pc' % (K, hm), 'def widT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).h' % (K, hm),
         'def kc (i : Fin %d) : NPRL1.CUT.KTree := NPRL1.CUT.KTree.leaf (kcN i)' % K, 'def R (i : Fin %d) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)' % K, '',
         'theorem facts : ∀ i : Fin %d, KT4Y.FactsA (%s.KL (tag i)) (rec i) (es i) (rcF i) := fun i => match i with' % (K, hm)] + [
         '  | ⟨%d, _⟩ => KT4Y.cA2_facts %s.ok%d ok%03d' % (i, lm, tags[i], i) for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         'theorem kcLt : ∀ i : Fin %d, kcN i < %d := by decide +kernel' % (K, len(MENU13)), '']
    for a in range(m):
        P += ['theorem phEq%d : toCE (phL ⟨%d, by decide⟩) = %s :=' % (a, a, phlean % ('⟨%d, by decide⟩' % a)), '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)']
    P += ['', 'theorem phEq : ∀ a : Fin %d, toCE (phL a) = %s := fun a => match a with' % (m, phlean % 'a')] + ['  | ⟨%d, _⟩ => phEq%d' % (a, a) for a in range(m)] + [
          '  | ⟨n + %d, h⟩ => absurd h (by omega)' % m, '',
          'theorem okAllT : ∀ i : Fin %d, NPRL1.CUT.RecOK4NGT certAny (%s (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i =>' % (K, kf),
          '  NPRL1.LGT.recOK (%s (tag i)) (%s.keyAll (tag i)) (facts i) (kcN i) _ (List.mem_cons_self) (%s.killAll (tag i) (kcN i) (kcLt i))' % (kf, hm, hm), '',
          'theorem okAll : ∀ i : Fin %d, NPAMMW1.PR4.RecOK4NG certAny (%s (tag i)) 3 (Qs i) (cenT i) (widT i) (kcN i) (T i) := fun i =>' % (K, kf),
          '  ⟨(okAllT i).cok, (okAllT i).ckR, (okAllT i).cTs, (okAllT i).cTn, (okAllT i).cTF, (okAllT i).cnz, (okAllT i).cKT⟩', '',
          'theorem cPhAll : ∀ i : Fin %d, certAny.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i)) (%s)) = true := fun i =>' % (K, phlean % '(tag i)'),
          '  NPRL1.LGT.posOf (facts i) (phL (tag i)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag i))', '',
          'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK certAny (T i) (NPTL1.PT2.shF (%s (tag i)).k (%s (tag i)).kd.n 3 (Qs i)) (%s (tag i)).k (%s (tag i)).kd.n (R i) = true := fun i =>' % ((K,) + (kf,) * 4),
          '  NPRL1.LGT.rectOKK (%s (tag i)) (%s.keyAll (tag i)) (facts i) (on (tag i))' % (kf, hm), '',
          'theorem hqTAll : ∀ i : Fin %d, NPRLF1.KF6E.qchkN 3 (cenT i) (widT i) (NPRLF2.KF6EK.LKFe %s %s %s (tag i)) (NPRLF2.KF6EK.HKFe %s %s %s (tag i)) = true := by decide +kernel' % (
              K, ql(w0), ql(q0), ql(s0), ql(w1), ql(q1), ql(s1)), '',
          'def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (KT4X.rcC (RcL.getD i r000))', '',
          'def LNg : Nat → Int := fun g => (%s : List Int).getD g 0' % ilist(LNG), 'def LDg : Nat → Int := fun g => (%s : List Int).getD g 0' % ilist(LDG), '',
          'def check (i j : Nat) : Bool :=', '  NPAMMW1.PR4.pairM (Rj i) (Rj j) (decide (tagL.getD i 0 = tagL.getD j 0))',
          '    (NPRLF1.TF6.commF10 (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (%s (tagL.getD j 0)).kd.n' % kf,
          '    (NPRLF1.TF6.tieF10g LNg LDg (tagL.getD i 0) (tagL.getD j 0)) (NPRLF1.TF6.tieAF10 %d %d %d %d (tagL.getD i 0) (tagL.getD j 0))' % tuple(kaps), '',
          'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '',
          '/-- **the KT4 PM F piece** from light records (kt4Fast1, cA2): sixth-root base, ten keys with PFe k = 3 (kfF10e), kR = 3, ORDER-4 router tube -/',
          'def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=',
          '  NPRLF2.PF6XGU4.pieceF6XGU4 certAny %s (by decide +kernel) (by norm_num) (by norm_num)' % W6,
          '    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)',
          '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) LNg LDg (by decide) (by decide +kernel)',
          '    %d %d %d %d (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)' % tuple(kaps),
          '    %d tag kcN T Qs cenT widT hqTAll okAll cPhAll R cRAll' % K,
          '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '', 'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    files['Piece'] = '\n'.join(P).replace('\ndef ', '\nnoncomputable def ')
    for n, t in files.items():
        with open(os.path.join(base, n + '.lean'), 'w') as f:
            f.write(t)
    return {'light': 'OK', 'modules': ['%s.LU' % mod, '%s.UD' % mod] + ['%s.L%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod], 'kills': kcs}

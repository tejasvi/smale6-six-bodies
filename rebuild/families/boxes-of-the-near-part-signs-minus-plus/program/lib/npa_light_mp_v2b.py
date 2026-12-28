#!/usr/bin/env python3
"""npa_light_mp_v2 with write_ext: the light piece from K0 records of its own and E outside records (each a module with a record r / b, facts factsP<j> / factsM<j> and the encoding exs<j>), numbered K0 .. K0 + E - 1; the test expressions ph0 .. ph8 stand in the module PH"""
import os
from npa_light_mp_v2 import *  # noqa: F401,F403
from npa_light_mp_v2 import HDL, num, write as _write_plain  # noqa: F401


def write_ext(mod, outdir, recs, tags, SK, ph, CF, tie, box, batch, ext, xmods):
    """recs / tags: the K0 records of its own (prepared: _kc, _pack, rect); ext: list of {'tag', 'kc', 'rmod', 'hs', 'facts'} (tags of all K records = tags + [e['tag']]);
    xmods: the X modules to import. ph is not written here (MOD.PH holds it)."""
    lm, hm = CF['lightkeys'], CF['heavykeys']
    K0, E = len(recs), len(ext)
    K, m = K0 + E, CF['m']
    tagsA = list(tags) + [e['tag'] for e in ext]
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    kcs, packs, PH = [], [], {}
    for i, r in enumerate(recs):
        kcs.append(r['_kc'])
        p = r['_pack']
        packs.append(p)
        PH.setdefault((p[0], p[1]), len(PH))
    kcsA = kcs + [e['kc'] for e in ext]
    U = ['import KT4L.Defs', 'import %s.PH' % mod, '', HDL, '/-! # %s.LU (npaMMC2 npa_light_mp_v2b): parameter boxes of the light records of the piece (the disc test expressions are in %s.PH) -/' % (mod, mod), '',
         'namespace %s' % mod, 'open KT4L', '']
    for (P, h), j in PH.items():
        U += ['noncomputable def bP%d : Nat := %s' % (j, num(P)), 'noncomputable def bh%d : Nat := %s' % (j, num(h))]
    U += ['', 'end %s' % mod, '']
    files = {'LU': '\n'.join(U)}
    nb = (K0 + batch - 1) // batch
    for b in range(nb):
        L = ['import KT4X.CokL', 'import %s' % lm, 'import %s.LU' % mod, '', HDL, '/-! # %s.L%d (npaMMC2 npa_light_mp_v2b): light records -/' % (mod, b), '', 'namespace %s' % mod, 'open KT4L', '']
        for i in range(b * batch, min(K0, (b + 1) * batch)):
            p, a = packs[i], tags[i]
            j = PH[(p[0], p[1])]
            L += ['/-- %s %s -/' % (recs[i]['key'], recs[i]['idx']), 'noncomputable def r%03d : KT4X.CRec := ⟨bP%d, bh%d, %s⟩' % (i, j, j, num(p[2])),
                  'theorem ok%03d : KT4X.cA2 %s.k%d r%03d [KT4X.kill %s.k%d %d, %s] = true := by decide +kernel' % (i, lm, a, i, lm, a, kcs[i], CF['phix'][a]), '']
        files['L%d' % b] = '\n'.join(L + ['end %s' % mod, ''])
    ql = CF['qlean']
    W6, W5 = ' '.join(ql(x) for x in box), ' '.join(ql(x) for x in box[1:])
    F = lambda i: '⟨%d, by decide⟩' % i
    P = (['import %s' % hm, 'import %s' % CF['ctor_mod'], 'import NPMPP1.FarRecMPV1', 'import %s.UD' % mod] + ['import %s.L%d' % (mod, b) for b in range(nb)] +
         ['import %s' % x for x in xmods] + ['', 'set_option linter.all false', HDL,
         '/-! # %s.Piece (npaMMC2 npa_light_mp_v2b): the %s piece from %d light records of mine and %d records of npaMMPair1\'s pair kit (NPMPP1.FarRecMPV1) over w [%s, %s], q [%s, %s], t [%s, %s] -/' % ((mod, CF['label'], K0, E) + tuple(box)),
         '', 'namespace %s' % mod, '', CF['open'], 'open KT4B (toCE toD)', 'open NPASUB NPASUB.SC', '', 'noncomputable section', '',
         'def RcL : List KT4X.CRec := [%s]' % ', '.join('r%03d' % i for i in range(K0)),
         'def extR : List KT4L.Rec := [%s]' % ', '.join('%s.r' % e['rmod'] for e in ext),
         'def extB : List Nat := [%s]' % ', '.join('%s.b' % e['rmod'] for e in ext),
         'def tagL : List (Fin %d) := [%s]' % (m, ', '.join(map(str, tagsA))), 'def kcL : List Nat := [%s]' % ', '.join(map(str, kcsA)),
         'def onL : List (List Bool) := [%s]' % ', '.join('[%s]' % ', '.join('true' if c in SK.get(a, ()) else 'false' for c in range(7)) for a in range(m)),
         'def rec (i : Fin %d) : KT4L.Rec := if i.val < %d then KT4X.ofC (RcL.getD i.val r000) else extR.getD (i.val - %d) (KT4X.ofC r000)' % (K, K0, K0),
         'def rcF (i : Fin %d) : Nat := if i.val < %d then KT4X.rcC (RcL.getD i.val r000) else extB.getD (i.val - %d) 0' % (K, K0, K0),
         'def tag (i : Fin %d) : Fin %d := tagL.getD i.val 0' % (K, m), 'def kcN (i : Fin %d) : Nat := kcL.getD i.val 0' % K,
         'def phL (a : Fin %d) : KT4L.LE := match a with' % m] + ['  | ⟨%d, _⟩ => %s' % (a, CF['phix'][a]) for a in range(m)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % m,
         'def es (i : Fin %d) : List KT4L.LE := [KT4X.kill (%s.KL (tag i)) (kcN i), phL (tag i)]' % (K, hm), 'def on (a : Fin %d) : Nat → Bool := fun c => (onL.getD a.val []).getD c false' % m,
         'def T (i : Fin %d) : KDataT := twin (toD (%s.KL (tag i)) (rec i))' % (K, hm), 'def Qs (i : Fin %d) : Nat → CE := QsC (toD (%s.KL (tag i)) (rec i))' % (K, hm),
         'def cenT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).pc' % (K, hm), 'def widT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).h' % (K, hm),
         'def kc (i : Fin %d) : NPRL1.CUT.KTree := NPRL1.CUT.KTree.leaf (kcN i)' % K, 'def R (i : Fin %d) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)' % K, '',
         'theorem factsO (j : Fin %d) : KT4Y.FactsA (%s.KL (tag ⟨j.val, by omega⟩)) (rec ⟨j.val, by omega⟩) (es ⟨j.val, by omega⟩) (rcF ⟨j.val, by omega⟩) := match j with' % (K0, hm)] + [
         '  | ⟨%d, _⟩ => KT4Y.cA2_facts %s.ok%d ok%03d' % (i, lm, tags[i], i) for i in range(K0)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K0, '',
         'theorem kcLt : ∀ i : Fin %d, kcN i < %s := by decide +kernel' % (K, ('%s.nk (tag i)' % hm) if CF.get('nk') else len(MENU8)), '',  # noqa: F405
         ] + [x for a in range(m) for x in ('theorem phEq%d : toCE (phL ⟨%d, by decide⟩) = %s :=' % (a, a, CF['phlean'].replace(' a)', ' ⟨%d, by decide⟩)' % a)), '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)')] + ['',
         'theorem phEq : ∀ a : Fin %d, toCE (phL a) = %s := fun a => match a with' % (m, CF['phlean'])] + ['  | ⟨%d, _⟩ => phEq%d' % (a, a) for a in range(m)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % m, ''])
    kf = CF['kf']
    ok, cph, cr = [], [], []
    for i in range(K):
        a = 'tag %s' % F(i)
        if i < K0:
            fo = '(factsO %s)' % F(i)
            ok.append('  | ⟨%d, _⟩ => NPRL1.LGT.recOK (%s (%s)) (%s.keyAll (%s)) %s (kcN %s) _ (List.mem_cons_self) (%s.killAll (%s) (kcN %s) (kcLt %s))' % (i, kf, a, hm, a, fo, F(i), hm, a, F(i), F(i)))
            cph.append('  | ⟨%d, _⟩ => NPRL1.LGT.posOf %s (phL (%s)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (%s))' % (i, fo, a, a))
            cr.append('  | ⟨%d, _⟩ => NPRL1.LGT.rectOKK (%s (%s)) (%s.keyAll (%s)) %s (on (%s))' % (i, kf, a, hm, a, fo, a))
        else:
            e = ext[i - K0]
            ok.append('  | ⟨%d, _⟩ => NPMPP1.FAR.recOK_X (%s (%s)) (%s.keyAll (%s)) %s %s (kcN %s) (KT4X.kill (%s.KL (%s)) (kcN %s)) (List.mem_cons_self) (%s.killAll (%s) (kcN %s) (kcLt %s))' % (
                i, kf, a, hm, a, e['hs'], e['facts'], F(i), hm, a, F(i), hm, a, F(i), F(i)))
            cph.append('  | ⟨%d, _⟩ => NPMPP1.FAR.posOf_X %s (phL (%s)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (%s))' % (i, e['facts'], a, a))
            cr.append('  | ⟨%d, _⟩ => NPMPP1.FAR.rectOKK_X (%s (%s)) (%s.keyAll (%s)) %s (on (%s))' % (i, kf, a, hm, a, e['facts'], a))
    P += ['theorem okAll : ∀ i : Fin %d, NPRL1.CUT.RecOK4NGT certAny (%s (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i => match i with' % (K, kf)] + ok + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cPhAll : ∀ i : Fin %d, certAny.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i)) (%s)) = true := fun i => match i with' % (K, CF['phlean'].replace(' a)', ' (tag i))'))] + cph + [
          '  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK certAny (T i) (NPTL1.PT2.shF (%s (tag i)).k (%s (tag i)).kd.n 3 (Qs i)) (%s (tag i)).k (%s (tag i)).kd.n (R i) = true := fun i => match i with' % ((K,) + (kf,) * 4)] + cr + [
          '  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i) (%s (tag i)) (%s (tag i)) = true := by decide +kernel' % (K, CF.get('LKtext') or CF['LK'] + ' ' + W6, CF.get('HKtext') or CF['HK'] + ' ' + W5), '',
          'def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (if i < %d then KT4X.rcC (RcL.getD i r000) else extB.getD (i - %d) 0)' % (K0, K0)] + tie['text'] + ['',
          'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, ''] + CF['piece'](K, W6, tie) + ['', 'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    files['Piece'] = '\n'.join(P).replace('\ndef ', '\nnoncomputable def ')
    for n, t in files.items():
        with open(os.path.join(base, n + '.lean'), 'w') as f:
            f.write(t)
    return {'light': 'OK', 'modules': ['%s.PH' % mod, '%s.LU' % mod, '%s.UD' % mod] + ['%s.L%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod], 'kills': kcsA, 'ext': E}

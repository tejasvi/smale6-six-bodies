#!/usr/bin/env python3
"""light form of the record modules: repair of the enclosures, packing, the texts LU and L<n>"""
import json
import os
import sys
A = os.path.dirname(os.path.abspath(__file__))
for _p in [A]:
    if _p not in sys.path:
        sys.path.append(_p)
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
MENUS = {}   # key -> list of kill names in the order of the Lean kind's .kill (default MENU8); set by the caller or by env LIGHT_MENUS (json)
if os.environ.get('LIGHT_MENUS'):
    MENUS.update(json.loads(os.environ['LIGHT_MENUS']))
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


def keys(a):
    gen, kl, lm, hm, kf, out = a[:6]
    imps = a[6].split(',') if len(a) > 6 else []
    TR = json.load(open(gen))['kinds']
    KS = kl.split(',')
    nk = max(len([x for x in TR[k]['kills']]) for k in KS)
    L = ['import KT4L.Defs', '', HDL, '/-! # %s (npa_light_v3): light keys %s of %s -/' % (lm, kl, os.path.basename(gen)), '', 'namespace %s' % lm, 'open KT4L', '', 'noncomputable section', '']
    for i, k in enumerate(KS):
        s = TR[k]
        L += ['/-- %s -/' % k, 'noncomputable def k%d : Key where' % i, '  F := [%s]' % ',\n    '.join(le(tup(r)) for r in s['rows']), '  ex := %s' % le(tup(s['ex'])), '  ey := %s' % le(tup(s['ey'])),
              '  eL := (.cst (%d) (0))' % SC, '  K := [%s]' % ',\n    '.join(le(tup(s['kills'][m])) if m in s['kills'] else '(.cst (0) (0))' for m in MENUS.get(k, MENU8)), '',
              'theorem ok%d : keyOK k%d = true := by decide +kernel' % (i, i), '']
    L += ['end', '', 'end %s' % lm, '']
    H = ['import NPRL1.LightV1', 'import KT4Y.CokL2', 'import NPTL1.CEEqV1', 'import %s' % lm] + ['import %s' % x for x in imps] + ['', 'set_option linter.all false', HDL,
         '/-! # %s (npa_light_v3): the light keys of %s belong to the kinds %s. Standard axioms only. -/' % (hm, lm, kf), '', 'namespace %s' % hm, 'open HA1.GK', 'open KT4B (toCE)', '', 'noncomputable section', '',
         'def KL (a : Fin %d) : KT4L.Key := match a with' % len(KS)] + ['  | ⟨%d, _⟩ => %s.k%d' % (i, lm, i) for i in range(len(KS))] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % len(KS), '',
         'theorem okKL : ∀ a : Fin %d, KT4L.keyOK (KL a) = true := fun a => match a with' % len(KS)] + ['  | ⟨%d, _⟩ => %s.ok%d' % (i, lm, i) for i in range(len(KS))] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % len(KS), '']
    for i in range(len(KS)):
        H += ['theorem key%d : NPRL1.LGT.KeyNG (%s ⟨%d, by decide⟩) %s.k%d where' % (i, kf, i, lm, i), '  k3 := rfl', '  n7 := rfl',
              '  hF := NPTL1.CEQ.rows_eq_of_all 7 (fun r => toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.k%d.F r)) (fun r => (%s ⟨%d, by decide⟩).F r) (by decide +kernel)' % (lm, i, kf, i),
              '  hx := NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '  hy := NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '',
              'theorem kill%d : ∀ c < %d, toCE (KT4X.kill %s.k%d c) = (%s ⟨%d, by decide⟩).kill c :=' % (i, len(MENUS.get(KS[i], MENU8)), lm, i, kf, i),
              '  NPTL1.CEQ.rows_eq_of_all %d (fun c => toCE (KT4X.kill %s.k%d c)) (fun c => (%s ⟨%d, by decide⟩).kill c) (by decide +kernel)' % (len(MENUS.get(KS[i], MENU8)), lm, i, kf, i), '']
    ln = [len(MENUS.get(k, MENU8)) for k in KS]
    H += ['/-- number of kills of a key -/', 'def nk (a : Fin %d) : Nat := match a with' % len(KS)] + ['  | ⟨%d, _⟩ => %d' % (i, x) for i, x in enumerate(ln)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % len(KS), '']
    H += ['theorem keyAll : ∀ a : Fin %d, NPRL1.LGT.KeyNG (%s a) (KL a) := fun a => match a with' % (len(KS), kf)] + ['  | ⟨%d, _⟩ => key%d' % (i, i) for i in range(len(KS))] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % len(KS), '',
          'theorem killAll : ∀ a : Fin %d, ∀ c < nk a, toCE (KT4X.kill (KL a) c) = (%s a).kill c := fun a => match a with' % (len(KS), kf)] + ['  | ⟨%d, _⟩ => kill%d' % (i, i) for i in range(len(KS))] + [
          '  | ⟨n + %d, h⟩ => absurd h (by omega)' % len(KS), '', 'end', '', 'end %s' % hm, '', '#print axioms %s.keyAll' % hm, '#print axioms %s.killAll' % hm, '#print axioms %s.okKL' % hm, '']
    for m, t in ((lm, L), (hm, H)):
        p = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w').write('\n'.join(t))
        print('WROTE', p, os.path.getsize(p))


# ------------------------------------------------------------------ pieces
def cubic(r, rows):
    """the cubic record of a shifted one: dict of w_convert_v3.to_W"""
    import w_convert_v3 as WC
    D = r['D']
    F0 = [WC.KO.tup(t) for t in rows]
    D3 = {'k': 3, 'n': 7, 'F': F0, 'pc': list(D['pc'][:3]), 'h': list(D['h'][:3]), 'cR': D['cR'], 'cI': D['cI'], 'V': [list(x[:3]) for x in D['V']], 'rR': D['rR'], 'rI': D['rI'], 'Y': D['Y'], 'Y1': D['Y1'][:3]}
    return WC.to_W({'num': 't', 'D': D3, 'Q': {j: WC.KO.tup(q) for j, q in enumerate(r['Q'])}, 'F0': F0})


def light_kill(DC, kills, first, extra, key=None):
    """(kill index, None) of a kill that the light check accepts with 384 bits, or (None, reason); extra = expressions that must pass too"""
    import w_convert_v3 as WC
    import kt4fast_guard_v2 as FG
    env = lambda t: WC.envX4W(DC, t)
    for e in extra:
        if not FG.fast_ok(WC.KO.tup(e), env, DC['h'], 384):
            return None, 'disc test'
    menu = MENUS.get(key, MENU8)
    for m in [first] + [x for x in menu if x != first]:
        if m not in kills:
            continue
        E = WC.KO.tup(kills[m])
        v = WC.killval(DC, E, WC.envX4W)
        if v[1] > 0 and v[0] < 0.998 * v[1] and FG.fast_ok(E, env, DC['h'], 384):
            return menu.index(m), None
    return None, 'kill'


def ell_ratio(DC):
    """row bounds ell (units 2^-80) of the enclosure test in the cubic form and max ell / radius"""
    import w_convert_v3 as WC
    q = WC.rowq_once(DC, WC.mm_of_C(DC), WC.envC4W)
    e = [WC.KO.cdiv(x, SC) for x in q]
    r = list(DC['rR']) + list(DC['rI'])
    return e, max(e[a] / r[a] for a in range(14))


def fix_radii(DC, lim=.99, target=.985):
    """None if the enclosure passes (perhaps with new radii, written into DC), else the best ratio found"""
    e, m = ell_ratio(DC)
    if m < lim:
        return None
    r0 = (list(DC['rR']), list(DC['rI']))
    e0, best = e, m
    for f in (1.03, 1.02, 1.012):
        DC['rR'], DC['rI'] = list(r0[0]), list(r0[1])
        e = e0
        for _ in range(12):
            rn = [int(f * x) + 1 for x in e]
            DC['rR'], DC['rI'] = rn[:7], rn[7:]
            e, m = ell_ratio(DC)
            best = min(best, m)
            if m < target or (f < 1.02 and m < lim):
                return None
            if m > 1.03:
                break
    DC['rR'], DC['rI'] = list(r0[0]), list(r0[1])
    return best


def slots_ok(DC, rect):
    """the seven slots of the packed rectangle contain the cubic tube strictly (exact sums, as KT4X.rectN); returns the rectangle, widened by one unit where it was only an equality"""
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
    """upper bound of the deviation of a real part over the box: linear, quadratic and cubic part, radius (every product rounded up)"""
    h = DC['h']
    up = lambda x: -((-x) // SC)
    s = sum(up(abs(DC['V'][a][t]) * h[t]) for t in range(3))
    s += sum(up(up(abs(v) * h[p[0]]) * h[p[1]]) for p, v in DC['W'][a].items())
    s += sum(up(up(up(abs(v) * h[p[0]]) * h[p[1]]) * h[p[2]]) for p, v in DC['C3'][a].items())
    return s + (list(DC['rR']) + list(DC['rI']))[a] + 24


def prepare(recs, tags, TR, ph, phix):
    """cubic form, kill and rectangle of every record (before the pair checks): sets r['_pack'], r['_kc'], r['rect']; returns None or the reason why a record does not pass"""
    import light_rec_v3 as LR
    PHD = dict(ph)
    for i, r in enumerate(recs):
        kd = TR['kinds'][r['key']]
        DC = cubic(r, kd['rows'])
        bad = fix_radii(DC)
        if bad is not None:
            return 'light %s:%s:enclosure %.4f' % (r['key'], r['idx'], bad)
        kc, why = light_kill(DC, kd['kills'], r['kill'] if r.get('kill') in kd['kills'] else MENUS.get(r['key'], MENU8)[r['kc']], [PHD[phix[tags[i]]]], r['key'])
        if kc is None:
            return 'light %s:%s:%s' % (r['key'], r['idx'], why)
        r['_kc'] = kc
        r['rect'] = slots_ok(DC, r['rect'])
        r['_pack'] = LR.pack_crec(DC, r['rect'])
    return None


def write(mod, outdir, recs, tags, SK, ph, CF, tie, box, batch=24):
    """ph: list of (name, tuple tree) of the disc test expressions; CF: names of the label (phix: key index -> name of its expression); tie: dict of the pair data"""
    lm, hm = CF['lightkeys'], CF['heavykeys']
    K, m = len(recs), CF['m']
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    kcs, packs = [], []
    PH = {}
    for i, r in enumerate(recs):
        kcs.append(r['_kc'])
        p = r['_pack']
        packs.append(p)
        PH.setdefault((p[0], p[1]), len(PH))
    U = ['import KT4L.Defs', '', HDL, '/-! # %s.LU (npaRL1 npa_light_v3): parameter boxes and disc test expressions of the piece -/' % mod, '', 'namespace %s' % mod, 'open KT4L', '']
    for (P, h), j in PH.items():
        U += ['noncomputable def bP%d : Nat := %s' % (j, num(P)), 'noncomputable def bh%d : Nat := %s' % (j, num(h))]
    U += ['noncomputable def %s : LE := %s' % (n, le(tup(e))) for n, e in ph] + ['', 'end %s' % mod, '']
    files = {'LU': '\n'.join(U)}
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import KT4X.CokL', 'import %s' % lm, 'import %s.LU' % mod, '', HDL, '/-! # %s.L%d (npaRL1 npa_light_v3): light records -/' % (mod, b), '', 'namespace %s' % mod, 'open KT4L', '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            p, a = packs[i], tags[i]
            j = PH[(p[0], p[1])]
            L += ['/-- %s %s -/' % (recs[i]['key'], recs[i]['idx']), 'noncomputable def r%03d : KT4X.CRec := ⟨bP%d, bh%d, %s⟩' % (i, j, j, num(p[2])),
                  'theorem ok%03d : KT4X.cA2 %s.k%d r%03d [KT4X.kill %s.k%d %d, %s] = true := by decide +kernel' % (i, lm, a, i, lm, a, kcs[i], CF['phix'][a]), '']
        files['L%d' % b] = '\n'.join(L + ['end %s' % mod, ''])
    ql = CF['qlean']
    W6, W5 = ' '.join(ql(x) for x in box), ' '.join(ql(x) for x in box[1:])
    P = ['import %s' % hm, 'import %s' % CF['ctor_mod'], 'import %s.UD' % mod] + ['import %s.L%d' % (mod, b) for b in range(nb)] + ['', 'set_option linter.all false', HDL,
         '/-! # %s.Piece (npaRL1 npa_light_v3): the %s piece from light records over w [%s, %s], q [%s, %s], t [%s, %s] -/' % ((mod, CF['label']) + tuple(box)), '', 'namespace %s' % mod, '', CF['open'], 'open KT4B (toCE toD)',
         'open NPASUB NPASUB.SC', '', 'noncomputable section', '',
         'def RcL : List KT4X.CRec := [%s]' % ', '.join('r%03d' % i for i in range(K)),
         'def tagL : List (Fin %d) := [%s]' % (m, ', '.join(map(str, tags))), 'def kcL : List Nat := [%s]' % ', '.join(map(str, kcs)),
         'def onL : List (List Bool) := [%s]' % ', '.join('[%s]' % ', '.join('true' if c in SK.get(a, ()) else 'false' for c in range(7)) for a in range(m)),
         'def rec (i : Fin %d) : KT4L.Rec := KT4X.ofC (RcL.getD i.val r000)' % K, 'def rcF (i : Fin %d) : Nat := KT4X.rcC (RcL.getD i.val r000)' % K, 'def tag (i : Fin %d) : Fin %d := tagL.getD i.val 0' % (K, m), 'def kcN (i : Fin %d) : Nat := kcL.getD i.val 0' % K,
         'def phL (a : Fin %d) : KT4L.LE := match a with' % m] + ['  | ⟨%d, _⟩ => %s' % (a, CF['phix'][a]) for a in range(m)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % m,
         'def es (i : Fin %d) : List KT4L.LE := [KT4X.kill (%s.KL (tag i)) (kcN i), phL (tag i)]' % (K, hm), 'def on (a : Fin %d) : Nat → Bool := fun c => (onL.getD a.val []).getD c false' % m,
         'def T (i : Fin %d) : KDataT := twin (toD (%s.KL (tag i)) (rec i))' % (K, hm), 'def Qs (i : Fin %d) : Nat → CE := QsC (toD (%s.KL (tag i)) (rec i))' % (K, hm),
         'def cenT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).pc' % (K, hm), 'def widT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).h' % (K, hm),
         'def kc (i : Fin %d) : NPRL1.CUT.KTree := NPRL1.CUT.KTree.leaf (kcN i)' % K, 'def R (i : Fin %d) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)' % K, '',
         'theorem facts : ∀ i : Fin %d, KT4Y.FactsA (%s.KL (tag i)) (rec i) (es i) (rcF i) := fun i => match i with' % (K, hm)] + [
         '  | ⟨%d, _⟩ => KT4Y.cA2_facts %s.ok%d ok%03d' % (i, lm, tags[i], i) for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         'theorem kcLt : ∀ i : Fin %d, kcN i < %s := by decide +kernel' % (K, ('%s.nk (tag i)' % hm) if CF.get('nk') else len(MENU8)), '',
         ] + [x for a in range(m) for x in ('theorem phEq%d : toCE (phL ⟨%d, by decide⟩) = %s :=' % (a, a, CF['phlean'].replace(' a)', ' ⟨%d, by decide⟩)' % a)), '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)')] + ['',
         'theorem phEq : ∀ a : Fin %d, toCE (phL a) = %s := fun a => match a with' % (m, CF['phlean'])] + ['  | ⟨%d, _⟩ => phEq%d' % (a, a) for a in range(m)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % m, '',
         'theorem okAll : ∀ i : Fin %d, NPRL1.CUT.RecOK4NGT certAny (%s (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i =>' % (K, CF['kf']),
         '  NPRL1.LGT.recOK (%s (tag i)) (%s.keyAll (tag i)) (facts i) (kcN i) _ (List.mem_cons_self) (%s.killAll (tag i) (kcN i) (kcLt i))' % (CF['kf'], hm, hm), '',
         'theorem cPhAll : ∀ i : Fin %d, certAny.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i)) (%s)) = true := fun i =>' % (K, CF['phlean'].replace(' a)', ' (tag i))')),
         '  NPRL1.LGT.posOf (facts i) (phL (tag i)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag i))', '',
         'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK certAny (T i) (NPTL1.PT2.shF (%s (tag i)).k (%s (tag i)).kd.n 3 (Qs i)) (%s (tag i)).k (%s (tag i)).kd.n (R i) = true := fun i =>' % ((K,) + (CF['kf'],) * 4),
         '  NPRL1.LGT.rectOKK (%s (tag i)) (%s.keyAll (tag i)) (facts i) (on (tag i))' % (CF['kf'], hm), '',
         'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i) (%s (tag i)) (%s (tag i)) = true := by decide +kernel' % (K, CF.get('LKtext') or CF['LK'] + ' ' + W6, CF.get('HKtext') or CF['HK'] + ' ' + W5), '',
         'def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (KT4X.rcC (RcL.getD i r000))'] + tie['text'] + ['',
         'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, ''] + CF['piece'](K, W6, tie) + ['', 'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    files['Piece'] = '\n'.join(P).replace('\ndef ', '\nnoncomputable def ')
    for n, t in files.items():
        with open(os.path.join(base, n + '.lean'), 'w') as f:
            f.write(t)
    return {'light': 'OK', 'modules': ['%s.LU' % mod, '%s.UD' % mod] + ['%s.L%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod], 'kills': kcs}


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    {'keys': keys}[sys.argv[1]](sys.argv[2:])

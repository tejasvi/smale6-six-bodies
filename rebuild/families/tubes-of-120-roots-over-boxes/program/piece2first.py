"""The first form of the texts with second order records: the common tube U does not move with t, and three kinds have six tests in place of eight."""
import os
from fractions import Fraction as F
import affine as GA
import terms as C
import tube as G
import router as UTB
from pack import EXQ, HDR, KEYS, MENU8, SC, addPair, aff, li, li2, magPair, p1, p2, p3, pairOK, qlean, tieQ, zbound
from length import size
MENU6 = MENU8[:6]
ET3 = ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))
ESI = ('cst', 0, SC)

def ePh3(cR, cI, a):
    d = ('sub', ('mul', ('var', 3), ('add', ET3, ESI)), ('mul', ('cst', cR, cI), ('sub', ET3, ESI)))
    return ('sub', ('mul', ('cst', a, 0), ('add', ('mul', ET3, ET3), ('cst', SC, 0))), ('mul', d, ('conj', d)))

def write_piece(TR, recs, box, outdir, mod, rmin):
    w0, w1, q0, q1, t0, t1 = box
    nper, rfac = (30, 1.5)
    H = {}
    kills = {key: {kid: C.load(t, H) for kid, t in TR['kinds'][key]['kills'].items()} for key in KEYS}
    exs = {key: C.load(TR['kinds'][key]['ex'], H) for key in KEYS}
    eys = {key: C.load(TR['kinds'][key]['ey'], H) for key in KEYS}
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    cnt = {key: sum((1 for r in recs if r['key'] == key)) for key in KEYS}
    rep = {'mod': mod, 'box': [str(x) for x in (w1, q0, q1, t0, t1)], 'counts': cnt, 'n': len(recs)}
    assert len(recs) == 120, rep
    fam = {}
    for r in recs:
        key = r['key']
        pk = (tuple(r['pc']), tuple(r['h']))
        fam.setdefault(key, pk)
        assert fam[key] == pk, ('record box differs within key', key)
        menu = MENU8 if key in ('PNa', 'PNb') else MENU6
        kc, mg = (None, None)
        if r.get('kill') in menu:
            ok, m = G.posT(r, kills[key][r['kill']])
            if ok:
                kc, mg = (menu.index(r['kill']), m)
        if kc is None:
            best = None
            for i, kid in enumerate(menu):
                ok, m = G.posT(r, kills[key][kid])
                if ok and (best is None or m > best[1]):
                    best = (i, m)
            assert best is not None, ('no kill in the Lean menu', key, r['idx'])
            kc, mg = best
        r['_kc'], r['_kmg'] = (kc, mg)
        r['_nz'] = (G.nzE(r, exs[key]), G.nzE(r, eys[key]))
        assert r['_nz'][0] and r['_nz'][1], ('nz', key, r['idx'])
    lo = [F(0), 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc = [(a + b) * SC // 2 for a, b in zip(lo, hi)]
    h = []
    for t in range(3):
        c = F(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-(-wdt.numerator * SC // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    r0 = next((r for r in recs if r['key'] == 'PNb'))
    tc = r0['pc'][2] / SC
    Tc = tc ** 3
    ph = complex(Tc, 1) / complex(Tc, -1)
    W = complex(r0['cR'][0], r0['cI'][0]) / SC * ph
    for _ in range(80):
        f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
        dW = -f / df
        W += dW
        if size(dW) < 1e-18 * max(1, size(W)):
            break
    f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
    g = 1 / df
    cRU, cIU = (int(round(W.real * SC)), int(round(W.imag * SC)))
    spread = 0.0
    for r in recs:
        z0 = complex(r['cR'][0], r['cI'][0]) / SC
        tcr = r['pc'][2] / SC
        phr = complex(tcr ** 3, 1) / complex(tcr ** 3, -1)
        rad = (GA.arad(aff(r, 0, False), r['h']) + GA.arad(aff(r, 0, True), r['h'])) / SC
        spread = max(spread, size(z0 * phr - W) + rad)
    R = max(spread * rfac, 1e-12)
    U = None
    for it in range(40):
        Rr = int(R * SC)
        aU = Rr * Rr // SC
        D = dict(k=3, n=1, F=[UTB.rowN2(True, False)], pc=pc, h=h, cR=[cRU], cI=[cIU], V=[[0, 0, 0], [0, 0, 0]], rR=[Rr], rI=[Rr], Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
        allph = all((G.posT(r, ePh3(cRU, cIU, aU))[0] for r in recs))
        if allph:
            okU, worstU, _ = GA.kcheckA(D)
            rep.setdefault('utry', []).append([R, bool(okU), worstU])
            if okU:
                U = D
                break
            raise SystemExit('U kcheckA fails at the radius every phase test needs: R %g worst %g' % (R, worstU))
        R *= 1.25
    assert U is not None, 'phase tests never all pass'
    rep['U'] = {'W': [W.real, W.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h}
    LN = 1
    LD = int(F(1) / w1 ** 6)
    assert all((zbound(F(0), w1, e1) * zbound(q0, q1, e2) * zbound(t0, t1, 0) * LD <= LN for e1, e2 in EXQ))
    KAP = 2 * SC * w1.denominator ** 12 // w1.numerator ** 12
    assert F(KAP) * w1 ** 12 <= 2 * SC
    tags = [KEYS.index(r['key']) for r in recs]
    bad = []
    nmag = 0
    nadd = 0
    for i in range(120):
        for j in range(i + 1, 120):
            a, b = (tags[i], tags[j])
            ok = pairOK(recs[i], recs[j], a == b, a, b)
            if not ok:
                ok = magPair(tieQ(a, b), recs[i], recs[j], LN, LD)
                nmag += ok
            if not ok:
                ok = addPair(a, b, recs[i], recs[j], KAP)
                nadd += ok
            if not ok:
                bad.append([i, j, recs[i]['key'], recs[j]['key']])
    rep['pairs'] = {'bad': len(bad), 'mag': nmag, 'add': nadd, 'sample': bad[:10]}
    if bad:
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(bad), bad[:5]))
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    pcT = [list(fam[key][0]) for key in KEYS]
    hT = [list(fam[key][1]) for key in KEYS]
    L = ['import NPAL1.PieceNR3V1', '', HDR, '/-! # %s.UD (npaLean1 npa_emit_piece_v1): the U tube and parameter boxes of the piece -/' % mod, '', 'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '', 'def U : KDataA where', '  k := 3', '  n := 1', '  F := fun _ => NPAL1.FNR.FUQ', '  pc := fun t => (%s).getD t 0' % li(pc), '  h := fun t => (%s).getD t 0' % li(h), '  cR := fun j => (%s).getD j 0' % li([cRU]), '  cI := fun j => (%s).getD j 0' % li([cIU]), '  V := fun a t => ((%s).getD a []).getD t 0' % li2([[0, 0, 0], [0, 0, 0]]), '  rR := fun j => (%s).getD j 0' % li([U['rR'][0]]), '  rI := fun j => (%s).getD j 0' % li([U['rI'][0]]), '  Y := fun a c => ((%s).getD a []).getD c 0' % li2(U['Y']), '', 'theorem U_ok : U.kcheckA = true := by decide +kernel', '', 'def aU : Int := %d' % aU, '', 'def cenK : Fin 5 → Nat → Int := fun a t => ((%s : List (List Int)).getD a.val []).getD t 0' % li2(pcT), 'def widK : Fin 5 → Nat → Int := fun a t => ((%s : List (List Int)).getD a.val []).getD t 0' % li2(hT), '', 'end %s' % mod, '']
    open(os.path.join(base, 'UD.lean'), 'w').write('\n'.join(L))
    nmod = (120 + nper - 1) // nper
    for m in range(nmod):
        L = ['import %s.UD' % mod, 'import NPAL1.FastKrawTV2', 'import NPAL1.PackV1', '', HDR, '/-! # %s.R%d (npaLean1 npa_emit_piece_v1): tube records %d .. %d -/' % (mod, m, m * nper, min(120, (m + 1) * nper) - 1), '', 'namespace %s' % mod, '', 'noncomputable section', '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2', '']
        for i in range(m * nper, min(120, (m + 1) * nper)):
            r = recs[i]
            k = r['k']
            L += ['/-- record %d: key %s, seed %d, kill %s (index %d, margin %.3g) -/' % (i, r['key'], r['idx'], (MENU8 if r['key'] in ('PNa', 'PNb') else MENU6)[r['_kc']], r['_kc'], r['_kmg']), 'def T%d : KDataT where' % i, '  k := %d' % k, '  n := %d' % r['n'], '  F := NPAL1.FNR.F%s' % r['key'], '  pc := fun t => %s' % p1(r['pc'], 't'), '  h := fun t => %s' % p1(r['h'], 't'), '  cR := fun j => %s' % p1(r['cR'], 'j'), '  cI := fun j => %s' % p1(r['cI'], 'j'), '  V := fun a t => %s' % p2([row[:k] for row in r['V']], 'a', 't'), '  rR := fun j => %s' % p1(r['rR'], 'j'), '  rI := fun j => %s' % p1(r['rI'], 'j'), '  Y := fun a c => %s' % p2(r['Y'], 'a', 'c'), '  Y1 := fun t a c => %s' % p3(r['Y1'], 't', 'a', 'c'), '', 'theorem ok%d : NPAL1.FNR.RecOKNR U aU cenK widK %d %d T%d :=' % (i, tags[i], r['_kc'], i), '  ⟨NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel), by decide +kernel, rfl, fun _ _ => rfl,', '   ⟨by decide +kernel, by decide +kernel⟩, NPAL1.FK2.posT_of_TF2 _ _ (by decide +kernel),', '   NPAL1.FK2.posT_of_TF2 _ _ (by decide +kernel)⟩', '']
        L += ['end', '', 'end %s' % mod, '']
        open(os.path.join(base, 'R%d.lean' % m), 'w').write('\n'.join(L))
    L = ['\n'.join(('import %s.R%d' % (mod, m) for m in range(nmod))), '', HDR, '/-! # %s.Piece (npaLean1 npa_emit_piece_v1): the PM NR piece over w (0, %s], q [%s, %s], t [%s, %s] -/' % (mod, w1, q0, q1, t0, t1), '', 'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', '', 'def TL : List KDataT := [%s]' % ', '.join(('T%d' % i for i in range(120))), 'def tagL : List (Fin 5) := [%s]' % ', '.join((str(t) for t in tags)), 'def kcL : List Nat := [%s]' % ', '.join((str(r['_kc']) for r in recs)), 'def T : Fin 120 → KDataT := fun i => TL.getD i.val T0', 'def tag : Fin 120 → Fin 5 := fun i => tagL.getD i.val 0', 'def kc : Fin 120 → Nat := fun i => kcL.getD i.val 0', '', 'theorem okAll : ∀ i : Fin 120, RecOKNR U aU cenK widK (tag i) (kc i) (T i) := fun i =>', '  match i with']
    L += ['  | ⟨%d, _⟩ => ok%d' % (i, i) for i in range(120)]
    L += ['  | ⟨n + 120, h⟩ => absurd h (by omega)', '', 'def check (i j : Nat) : Bool :=', '  pairOK (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA (decide (tagL.getD i 0 = tagL.getD j 0))', '      (commQ (tagL.getD i 0) (tagL.getD j 0)) 7 GBC146C1.NPAK.sgC ||', '    magPair (tieQ %d %d (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA ||' % (LN, LD), '    addPair (tieAQ %d (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA' % KAP, '', 'theorem pairsOK : pairsB 120 check = true := by decide +kernel', '', '/-- **the piece** -/', 'noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=', '  pieceNR3k %s %s %s %s %s (by decide +kernel) cenK widK (by decide +kernel) (by decide +kernel)' % tuple((qlean(x) for x in (w1, q0, q1, t0, t1))), '    U U.pc U.h (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) (by decide +kernel)', '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) %d %d (by decide)' % (LN, LD), '    (by decide +kernel) %d (by decide +kernel) 120 tag kc T okAll (pairs_of_pairsB 120 check pairsOK) (by norm_num)' % KAP, '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    open(os.path.join(base, 'Piece.lean'), 'w').write('\n'.join(L))

"""The texts of a piece with 120 tube records (second order): UD (the common tube U), R0 to R3 (30 records each) and Piece."""
import os
from fractions import Fraction as F
import pack as E3
from length import size
G, C, GA, UTB = (E3.G, E3.C, E3.GA, E3.UTB)
SC, KEYS, MENU8, EXQ, HDR = (E3.SC, E3.KEYS, E3.MENU8, E3.EXQ, E3.HDR)
p1, p2, p3, li, li2, qlean = (E3.p1, E3.p2, E3.p3, E3.li, E3.li2, E3.qlean)
ET3 = ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))
ESIT = ('cst', 0, SC)

def ePh3TN(cR, cI, vR, vI, pT, a):
    cen = ('add', ('cst', cR, cI), ('mul', ('cst', vR, vI), ('sub', ET3, ('cst', pT, 0))))
    d = ('sub', ('mul', ('var', 3), ('add', ET3, ESIT)), ('mul', cen, ('sub', ET3, ESIT)))
    return ('sub', ('mul', ('cst', a, 0), ('add', ('mul', ET3, ET3), ('cst', SC, 0))), ('mul', d, ('conj', d)))

def phT(T):
    return complex(T, 1) / complex(T, -1)

def write_piece(TR, recs, box, outdir, mod, rmin):
    w0, w1, q0, q1, t0, t1 = box
    nper, rfac = (30, 1.5)
    H = {}
    kills = {key: {kid: C.load(t, H) for kid, t in TR['kinds'][key]['kills'].items()} for key in KEYS}
    exs = {key: C.load(TR['kinds'][key]['ex'], H) for key in KEYS}
    eys = {key: C.load(TR['kinds'][key]['ey'], H) for key in KEYS}
    for key in KEYS:
        assert all((k in kills[key] for k in MENU8)), ('generator json lacks the KillK menu', key, sorted(kills[key]))
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    cnt = {key: sum((1 for r in recs if r['key'] == key)) for key in KEYS}
    rep = {'mod': mod, 'box': [str(x) for x in (w0, w1, q0, q1, t0, t1)], 'counts': cnt, 'n': len(recs), 'version': 5}
    assert len(recs) == 120, rep
    fam = {}
    for r in recs:
        key = r['key']
        pk = (tuple(r['pc']), tuple(r['h']))
        fam.setdefault(key, pk)
        assert fam[key] == pk, ('record box differs within key', key)
        kc, mg = (None, None)
        if r.get('kill') in MENU8:
            ok, m = G.posT(r, kills[key][r['kill']])
            if ok:
                kc, mg = (MENU8.index(r['kill']), m)
        if kc is None:
            best = None
            for i, kid in enumerate(MENU8):
                ok, m = G.posT(r, kills[key][kid])
                if ok and (best is None or m > best[1]):
                    best = (i, m)
            assert best is not None, ('no kill in the 8-way menu', key, r['idx'])
            kc, mg = best
        r['_kc'], r['_kmg'] = (kc, mg)
        assert G.nzE(r, exs[key]) and G.nzE(r, eys[key]), ('nz', key, r['idx'])
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc = [(a + b) * SC // 2 for a, b in zip(lo, hi)]
    h = []
    for t in range(3):
        c = F(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-(-wdt.numerator * SC // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    r0 = next((r for r in recs if r['key'] == 'PNb'))
    W = complex(r0['cR'][0], r0['cI'][0]) / SC * phT((r0['pc'][2] / SC) ** 3)
    for _ in range(80):
        f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
        dW = -f / df
        W += dW
        if size(dW) < 1e-18 * max(1, size(W)):
            break
    f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
    g = 1 / df
    cRU, cIU = (int(round(W.real * SC)), int(round(W.imag * SC)))
    dT = 1e-06
    fp, _ = UTB.poly_val(True, sm, rm, Tm + dT, W, 1, -1)
    fm, _ = UTB.poly_val(True, sm, rm, Tm - dT, W, 1, -1)
    vW = -((fp - fm) / (2 * dT)) / df
    vRU, vIU = (int(round(vW.real * SC)), int(round(vW.imag * SC)))
    spread = 0.0
    for r in recs:
        z0 = complex(r['cR'][0], r['cI'][0]) / SC
        tcr = r['pc'][2] / SC
        rad = (GA.arad(E3.aff(r, 0, False), r['h']) + GA.arad(E3.aff(r, 0, True), r['h'])) / SC
        spread = max(spread, size(z0 * phT(tcr ** 3) - (W + vW * (tcr ** 3 - Tm))) + rad)
    R = max(spread * rfac, rmin, 1e-12)
    U = None
    for it in range(40):
        Rr = int(R * SC)
        aU = Rr * Rr // SC
        D = dict(k=3, n=1, F=[UTB.rowN2(True, False)], pc=pc, h=h, cR=[cRU], cI=[cIU], V=[[0, 0, vRU], [0, 0, vIU]], rR=[Rr], rI=[Rr], Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
        if all((G.posT(r, ePh3TN(cRU, cIU, vRU, vIU, pc[2], aU))[0] for r in recs)):
            okU, worstU, _ = GA.kcheckA(D)
            rep.setdefault('utry', []).append([R, bool(okU), worstU])
            if okU:
                U = D
                break
        R *= 1.25
    assert U is not None, ('no radius passes the T-affine phase tests + U kcheckA', rep.get('utry'))
    rep['U'] = {'W': [W.real, W.imag], 'dWdT': [vW.real, vW.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h, 'spread': spread}
    LN, LD = (1, int(F(1) / w1 ** 6))
    assert all((E3.zbound(F(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0) * LD <= LN for e1, e2 in EXQ))
    KAP = 2 * SC * w1.denominator ** 12 // w1.numerator ** 12
    assert F(KAP) * w1 ** 12 <= 2 * SC
    tags = [KEYS.index(r['key']) for r in recs]
    bad, nmag = ([], 0)
    for i in range(120):
        for j in range(i + 1, 120):
            a, b = (tags[i], tags[j])
            ok = E3.pairOK(recs[i], recs[j], a == b, a, b)
            if not ok:
                ok = E3.magPair(E3.tieQ(a, b), recs[i], recs[j], LN, LD)
                nmag += ok
            if not ok:
                ok = E3.addPair(a, b, recs[i], recs[j], KAP)
            if not ok:
                bad.append([i, j, recs[i]['key'], recs[j]['key']])
    if bad:
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(bad), bad[:5]))
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    pcT = [list(fam[key][0]) for key in KEYS]
    hT = [list(fam[key][1]) for key in KEYS]
    L = ['import NPAL1.PieceNR5V1', '', HDR, '/-! # %s.UD (npaLean1 npa_emit_piece_v5): the T-affine U tube and parameter boxes of the piece -/' % mod, '', 'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '', 'noncomputable def U : KDataA where', '  k := 3', '  n := 1', '  F := fun _ => NPAL1.FNR.FUQ', '  pc := fun t => (%s).getD t 0' % li(pc), '  h := fun t => (%s).getD t 0' % li(h), '  cR := fun j => (%s).getD j 0' % li([cRU]), '  cI := fun j => (%s).getD j 0' % li([cIU]), '  V := fun a t => ((%s).getD a []).getD t 0' % li2([[0, 0, vRU], [0, 0, vIU]]), '  rR := fun j => (%s).getD j 0' % li([U['rR'][0]]), '  rI := fun j => (%s).getD j 0' % li([U['rI'][0]]), '  Y := fun a c => ((%s).getD a []).getD c 0' % li2(U['Y']), '', 'theorem U_ok : U.kcheckA = true := by decide +kernel', '', 'noncomputable def aU : Int := %d' % aU, '', 'noncomputable def cenK : Fin 5 → Nat → Int := fun a t => ((%s : List (List Int)).getD a.val []).getD t 0' % li2(pcT), 'noncomputable def widK : Fin 5 → Nat → Int := fun a t => ((%s : List (List Int)).getD a.val []).getD t 0' % li2(hT), '', 'end %s' % mod, '']
    open(os.path.join(base, 'UD.lean'), 'w').write('\n'.join(L))
    nmod = (120 + nper - 1) // nper
    for m in range(nmod):
        L = ['import %s.UD' % mod, 'import NPAL1.FastKrawTV2', 'import NPAL1.PackV1', '', HDR, '/-! # %s.R%d (npaLean1 npa_emit_piece_v5): tube records %d .. %d -/' % (mod, m, m * nper, min(120, (m + 1) * nper) - 1), '', 'namespace %s' % mod, '', 'noncomputable section', '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2', '']
        for i in range(m * nper, min(120, (m + 1) * nper)):
            r = recs[i]
            k = r['k']
            L += ['/-- record %d: key %s, seed %d, kill %s (index %d, margin %.3g) -/' % (i, r['key'], r['idx'], MENU8[r['_kc']], r['_kc'], r['_kmg']), 'noncomputable def T%d : KDataT where' % i, '  k := %d' % k, '  n := %d' % r['n'], '  F := NPAL1.FNR.F%s' % r['key'], '  pc := fun t => %s' % p1(r['pc'], 't'), '  h := fun t => %s' % p1(r['h'], 't'), '  cR := fun j => %s' % p1(r['cR'], 'j'), '  cI := fun j => %s' % p1(r['cI'], 'j'), '  V := fun a t => %s' % p2([row[:k] for row in r['V']], 'a', 't'), '  rR := fun j => %s' % p1(r['rR'], 'j'), '  rI := fun j => %s' % p1(r['rI'], 'j'), '  Y := fun a c => %s' % p2(r['Y'], 'a', 'c'), '  Y1 := fun t a c => %s' % p3(r['Y1'], 't', 'a', 'c'), '', 'theorem ok%d : NPAL1.FNR.RecOKNR4 U aU cenK widK %d %d T%d :=' % (i, tags[i], r['_kc'], i), '  ⟨NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel), by decide +kernel, rfl, fun _ _ => rfl,', '   ⟨by decide +kernel, by decide +kernel⟩, NPAL1.FK2.posT_of_TF2 _ _ (by decide +kernel),', '   NPAL1.FK2.posT_of_TF2 _ _ (by decide +kernel)⟩', '']
        L += ['end', '', 'end %s' % mod, '']
        open(os.path.join(base, 'R%d.lean' % m), 'w').write('\n'.join(L))
    L = ['\n'.join(('import %s.R%d' % (mod, m) for m in range(nmod))), '', HDR, '/-! # %s.Piece (npaLean1 npa_emit_piece_v5): the PM NR piece (v5: KillK all keys, T-affine U, lower w bound) over w [%s, %s], q [%s, %s], t [%s, %s] -/' % (mod, w0, w1, q0, q1, t0, t1), '', 'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', '', 'noncomputable def TL : List KDataT := [%s]' % ', '.join(('T%d' % i for i in range(120))), 'noncomputable def tagL : List (Fin 5) := [%s]' % ', '.join((str(t) for t in tags)), 'noncomputable def kcL : List Nat := [%s]' % ', '.join((str(r['_kc']) for r in recs)), 'noncomputable def T : Fin 120 → KDataT := fun i => TL.getD i.val T0', 'noncomputable def tag : Fin 120 → Fin 5 := fun i => tagL.getD i.val 0', 'noncomputable def kc : Fin 120 → Nat := fun i => kcL.getD i.val 0', '', 'theorem okAll : ∀ i : Fin 120, RecOKNR4 U aU cenK widK (tag i) (kc i) (T i) := fun i =>', '  match i with']
    L += ['  | ⟨%d, _⟩ => ok%d' % (i, i) for i in range(120)]
    L += ['  | ⟨n + 120, h⟩ => absurd h (by omega)', '', 'noncomputable def check (i j : Nat) : Bool :=', '  pairOK (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA (decide (tagL.getD i 0 = tagL.getD j 0))', '      (commQ (tagL.getD i 0) (tagL.getD j 0)) 7 GBC146C1.NPAK.sgC ||', '    magPair (tieQ %d %d (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA ||' % (LN, LD), '    addPair (tieAQ %d (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA' % KAP, '', 'theorem pairsOK : pairsB 120 check = true := by decide +kernel', '', '/-- **the piece** -/', 'noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=', '  pieceNR5kT %s %s %s %s %s %s (by decide +kernel) cenK widK (by decide +kernel) (by decide +kernel)' % tuple((qlean(x) for x in (w0, w1, q0, q1, t0, t1))), '    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)', '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) %d %d (by decide)' % (LN, LD), '    (by decide +kernel) %d (by decide +kernel) 120 tag kc T okAll (pairs_of_pairsB 120 check pairsOK) (by norm_num)' % KAP, '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    open(os.path.join(base, 'Piece.lean'), 'w').write('\n'.join(L))

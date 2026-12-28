"""Writer of the light form (form L): each certificate is three whole numbers, checked by one evaluation in the kernel."""
from same_sum import csum
import os
import sys
import json
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
import npa_kt4_emit_pmf_v1 as E
import npa_tm2_gen_v1 as G
import npa_tp_taylor_v1 as TT
import kt43c_twin_v2 as TW
import npa_frtie_emit_v1 as FTE

SC = E.SC
UTB = E.UTB
KEYS = E.KEYS
FAMB = E.FAMB
EXF = E.EXF
MENU8 = E.MENU8
HDR = E.HDR + 'set_option linter.all false\n'
ilist, ilist2, ilist3, qlean = E.ilist, E.ilist2, E.ilist3, E.qlean
to_tuple, ce_lean, ce_lean_sh3 = E.to_tuple, E.ce_lean, E.ce_lean_sh3

E.CANONREP[0:0] = [('import NPPF2.PieceFRU4V1\n', 'import NPPF2.PieceFRU4V1\nimport NPTL1.CertO43EV1\nimport HKD.P43C.KTE\n'),
                   ('NPPF2.FU4.pieceFR5kU43 ', 'NPPF2.FU4.pieceFR5kU43C NPTL1.CO43E.certO43E ')]
E.CANONBAD = E.re.compile(r"NPTL1\.CO43\.|certO43(?!E)|HKD\.P43\.ellOK4_of_ellOK4PP|pieceFR5kT43 |pieceFR5kST43 |pieceFR5kU43 ")

V0, V1, V2, V3 = ('var', 0), ('var', 1), ('var', 2), ('var', 3)
EWQ = ('mul', V1, V1)
ERWQ = ('cst', SC, 0)
ETWQ = ('mul', ('mul', V2, ('mul', V2, V2)), ('mul', V1, V1))
ET3 = ('mul', V2, ('mul', V2, V2))
ETP1 = ('add', ('mul', ET3, ET3), ('cst', SC, 0))


def eSWq(fa):
    b4 = ('mul', ('mul', V1, V1), ('mul', V1, V1))
    return ('mul', b4, V0) if fa else ('mul', b4, ('mul', V0, ('mul', V0, V0)))


def cpw(e, k):
    r = ('cst', SC, 0)
    for _ in range(k):
        r = ('mul', e, r)
    return r


def devW0(pc, fa):
    return ('sub', eSWq(fa), ('mul', ('cst', pc[0], 0), EWQ))


def devW1(pc):
    return ('sub', ERWQ, ('mul', ('cst', pc[1], 0), EWQ))


def devW2(pc):
    return ('sub', ETWQ, ('mul', ('cst', pc[2], 0), EWQ))


def ePcW2(pc, fa, cs):
    r = ('cst', 0, 0)
    for (cr, ci, a, b, c) in reversed(cs):
        term = ('mul', ('cst', cr, ci), ('mul', cpw(EWQ, 3 - (a + b + c)),
                ('mul', cpw(devW0(pc, fa), a), ('mul', cpw(devW1(pc), b), cpw(devW2(pc), c)))))
        r = ('add', term, r)
    return r


def eCWq(cR, cI, V, pc, fa):
    return ('add', ('mul', ('cst', cR, cI), EWQ),
            ('add', ('add', ('mul', ('cst', V[0][0], V[1][0]), devW0(pc, fa)), ('mul', ('cst', V[0][1], V[1][1]), devW1(pc))),
             ('mul', ('cst', V[0][2], V[1][2]), devW2(pc))))


def eCW3(cR, cI, V, pc, fa, cs):
    return ('add', ('mul', cpw(EWQ, 2), eCWq(cR, cI, V, pc, fa)), ePcW2(pc, fa, cs))


EMF4 = ('mul', cpw(EWQ, 3), ('mul', ('sub', ET3, ('cst', 0, SC)), ('sub', ET3, ('cst', 0, SC))))
EWF4 = ('mul', cpw(EWQ, 3), ETP1)


def eCWF4(cR, cI, V, pc, fa, cs):
    return ('mul', ETP1, eCW3(cR, cI, V, pc, fa, cs))


def ePhGM(eM, eW, eCW, a):
    d = ('sub', ('mul', eM, V3), eCW)
    return ('sub', ('mul', ('cst', a, 0), ('mul', eW, eW)), ('mul', d, ('conj', d)))


def qPolyT(pc, cs):
    def dvT(s):
        return ('sub', ('var', s), ('cst', pc[s], 0))
    r = ('cst', 0, 0)
    for (cr, ci, a, b, c) in reversed(cs):
        r = ('add', ('mul', ('cst', cr, ci), ('mul', cpw(dvT(0), a), ('mul', cpw(dvT(1), b), cpw(dvT(2), c)))), r)
    return r


def u4_build(lo, hi, W0, rmin, need, rep):
    pcU = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
    hU = []
    for t in range(3):
        c = Fr(pcU[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        hU.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pcU[t] / SC for t in range(3)]
    W = W0
    for _ in range(80):
        f, df = UTB.poly_val(False, sm, rm, Tm, W, 1, -1)
        dW = -f / df
        W += dW
        if abs(dW) < 1e-18 * max(1, abs(W)):
            break
    H = {}
    pcF = np.array([pcU[t] / SC for t in range(3)])
    hF = np.array([hU[t] / SC for t in range(3)])
    KdU = G.Kind({'rows': [UTB.rowF2(True, False)], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 3]}, 3, 1, H)
    z0v, conv = KdU.newton(pcF, np.array([W]), 40)
    assert conv, 'U4 centre Newton failed'
    assert abs(complex(z0v[0]) - W) < 1e-9, ('U4 Newton moved to another root', complex(z0v[0]), W)
    D3U, condU = G.make_record(KdU, pcF, hF, z0v, 1e-6)
    _, Jz0, _ = KdU.jac(pcF, z0v)
    rowT = TW.tup(UTB.rowF2(True, False))
    zt, tmonos, _ = TT.taylor([rowT], 3, 1, pcF, z0v, 3, Jz0)
    coef = zt.T
    cs = []
    for i, m in enumerate(tmonos):
        m = tuple(int(x) for x in m)
        if sum(m) in (2, 3):
            cc = complex(coef[i][0])
            cr, ci = int(round(cc.real * SC)), int(round(cc.imag * SC))
            if cr or ci:
                cs.append((cr, ci) + m)
    assert all(m[2] + m[3] + m[4] <= 3 for m in cs)
    D4b = {'k': 3, 'n': 1, 'F': [TW.sh3q(rowT, [qPolyT(pcU, cs)])], 'pc': list(pcU), 'h': list(hU),
           'cR': list(D3U['cR']), 'cI': list(D3U['cI']), 'V': [list(row[:3]) for row in D3U['V']], 'Y': D3U['Y'], 'Y1': D3U['Y1'][:3]}
    sl = [[TW.GA.slope3(D4b['F'][0], 3, 4)]]

    def kt4_u(Rr):
        Du = dict(D4b, rR=[Rr], rI=[Rr])
        _, Mm = TW.T2.parts(Du, sl)
        rq = TW.rowq(Du, Mm, True, rows_canon=False)
        ell = [TW.cdiv(x, SC) for x in rq]
        return all(ell[a] < Rr for a in range(2)), ell
    Qh = [hU[t] / SC for t in range(3)]
    BR = csum(abs(m[0]) / SC * Qh[0] ** m[2] * Qh[1] ** m[3] * Qh[2] ** m[4] for m in cs)
    BI = csum(abs(m[1]) / SC * Qh[0] ** m[2] * Qh[1] ** m[3] * Qh[2] ** m[4] for m in cs)
    rep['U4'] = {'W': [W.real, W.imag], 'pc': pcU, 'h': hU, 'ncs': len(cs), 'BR': BR, 'BI': BI, 'condU': float(condU) if condU is not None else None}
    return D4b, cs, BR, BI, kt4_u


LIGHT = False
LKEY, HKEY = 'NPPF2.LKeyPMFV1', 'NPPF2.HKeyPMFV1'
LIGHT_PH, LIGHT_PHIX = [], {}


def write_light_far(mod, base, recs, tags, SK, LE, DE, KAC, KAD, box, batch=24):
    import npa_light_pmf_v1 as LT
    w0, w1, q0, q1, t0, t1 = box
    K = len(recs)
    m = len(KEYS)
    kcs = [r['_kc'] for r in recs]
    packs = [r['_pack'] for r in recs]
    PHB = {}
    for p in packs:
        PHB.setdefault((p[0], p[1]), len(PHB))
    U = ['import KT4L.Defs', '', LT.HDL, '/-! # %s.LU (npaPMF2 npa_kt4_emit_pmf_u4_v5): parameter boxes and phase test expressions of the light PM far piece -/' % mod,
         '', 'namespace %s' % mod, 'open KT4L', '']
    for (Pb, hb), j in PHB.items():
        U += ['noncomputable def bP%d : Nat := %s' % (j, LT.num(Pb)), 'noncomputable def bh%d : Nat := %s' % (j, LT.num(hb))]
    U += ['noncomputable def %s : LE := %s' % (n, LT.le(LT.tup(e))) for n, e in LIGHT_PH] + ['', 'end %s' % mod, '']
    E.wr(os.path.join(base, 'LU.lean'), '\n'.join(U))
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import KT4X.CokL', 'import %s' % LKEY, 'import %s.LU' % mod, '', LT.HDL,
             '/-! # %s.L%d (npaPMF2 npa_kt4_emit_pmf_u4_v5): light records %d .. %d -/' % (mod, b, b * batch, min(K, (b + 1) * batch) - 1), '',
             'namespace %s' % mod, 'open KT4L', '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            p, a_ = packs[i], tags[i]
            j = PHB[(p[0], p[1])]
            L += ['/-- %s %s -/' % (recs[i]['key'], recs[i]['idx']),
                  'noncomputable def r%03d : KT4X.CRec := ⟨bP%d, bh%d, %s⟩' % (i, j, j, LT.num(p[2])),
                  'theorem ok%03d : KT4X.cA2 %s.k%d r%03d [KT4X.kill %s.k%d %d, %s] = true := by decide +kernel' % (
                      i, LKEY, a_, i, LKEY, a_, kcs[i], LIGHT_PHIX[a_]), '']
        E.wr(os.path.join(base, 'L%d.lean' % b), '\n'.join(L + ['end %s' % mod, '']))
    W6 = tuple(qlean(x) for x in (w0, w1, q0, q1, t0, t1))
    W5 = tuple(qlean(x) for x in (w1, q0, q1, t0, t1))
    PHLEAN = '(NPAL1.FUV.ePhGM NPPF2.FU4.eMF4 NPPF2.FU4.eWF4 (NPPF2.FU4.eCWF4 D4.toKDataA cs (NPFR.famA %s)) aU)'
    P = ['import %s' % HKEY, 'import NPPF2.LightFV1', 'import NPPF2.PieceFRU4V1', 'import NPAMMF2.FarTieEV1', 'import KT4Y.CokL2',
         'import %s.UD' % mod] + ['import %s.L%d' % (mod, b) for b in range(nb)] + [
         '', 'set_option linter.all false', LT.HDL,
         '/-! # %s.Piece (npaPMF2 npa_kt4_emit_pmf_u4_v5): the LIGHT PM far piece (order-4 far U) over w [%s, %s], q [%s, %s], t [%s, %s] -/' % (
             mod, w0, w1, q0, q1, t0, t1), '',
         'namespace %s' % mod, '', 'open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG', 'open KT4B (toCE toD)', 'open NPASUB NPASUB.SC', '',
         'noncomputable section', '',
         'def RcL : List KT4X.CRec := [%s]' % ', '.join('r%03d' % i for i in range(K)),
         'def tagL : List (Fin %d) := [%s]' % (m, ', '.join(map(str, tags))),
         'def kcL : List Nat := [%s]' % ', '.join(map(str, kcs)),
         'def onL : List (List Bool) := [%s]' % ', '.join('[%s]' % ', '.join('true' if c in SK.get(a, ()) else 'false' for c in range(7)) for a in range(m)),
         'def rec (i : Fin %d) : KT4L.Rec := KT4X.ofC (RcL.getD i.val r000)' % K,
         'def rcF (i : Fin %d) : Nat := KT4X.rcC (RcL.getD i.val r000)' % K,
         'def tag (i : Fin %d) : Fin %d := tagL.getD i.val 0' % (K, m),
         'def kc (i : Fin %d) : Nat := kcL.getD i.val 0' % K,
         'def phL (a : Fin %d) : KT4L.LE := match a with' % m] + ['  | ⟨%d, _⟩ => %s' % (a, LIGHT_PHIX[a]) for a in range(m)] + [
         '  | ⟨n + %d, h⟩ => absurd h (by omega)' % m,
         'def es (i : Fin %d) : List KT4L.LE := [KT4X.kill (%s.KL (tag i)) (kc i), phL (tag i)]' % (K, HKEY),
         'def on (a : Fin %d) : Nat → Bool := fun c => (onL.getD a.val []).getD c false' % m,
         'def T (i : Fin %d) : KDataT := twin (toD (%s.KL (tag i)) (rec i))' % (K, HKEY),
         'def Qs (i : Fin %d) : Nat → CE := QsC (toD (%s.KL (tag i)) (rec i))' % (K, HKEY),
         'def cenT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).pc' % (K, HKEY),
         'def widT (i : Fin %d) : Nat → Int := (toD (%s.KL (tag i)) (rec i)).h' % (K, HKEY),
         'def R (i : Fin %d) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)' % K, '',
         'theorem facts : ∀ i : Fin %d, KT4Y.FactsA (%s.KL (tag i)) (rec i) (es i) (rcF i) := fun i => match i with' % (K, HKEY)] + [
         '  | ⟨%d, _⟩ => KT4Y.cA2_facts %s.ok%d ok%03d' % (i, LKEY, tags[i], i) for i in range(K)] + [
         '  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         'theorem kcLt : ∀ i : Fin %d, kc i < 8 := by decide +kernel' % K, '']
    for a in range(m):
        P += ['theorem phEq%d : toCE (phL ⟨%d, by decide⟩) = %s :=' % (a, a, PHLEAN % ('⟨%d, by decide⟩' % a)),
              '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)']
    P += ['', 'theorem phEq : ∀ a : Fin %d, toCE (phL a) = %s := fun a => match a with' % (m, PHLEAN % 'a')] + [
          '  | ⟨%d, _⟩ => phEq%d' % (a, a) for a in range(m)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % m, '',
          'theorem okAll : ∀ i : Fin %d, NPAMMW1.PR4.RecOK4NG certAny (NPFR.kfF (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i =>' % K,
          '  NPPF2.LGTF.recOKF (NPFR.kfF (tag i)) (%s.keyAll (tag i)) (facts i) (kc i) _ (List.mem_cons_self) (%s.killAll (tag i) (kc i) (kcLt i))' % (
              HKEY, HKEY), '',
          'theorem cPhAll : ∀ i : Fin %d, certAny.pos (T i) (csubst (NPTL1.PT2.shF 3 7 3 (Qs i)) %s) = true := fun i =>' % (K, PHLEAN % '(tag i)'),
          '  NPRL1.LGT.posOf (facts i) (phL (tag i)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag i))', '',
          'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK certAny (T i)' % K,
          '    (NPTL1.PT2.shF (NPFR.kfF (tag i)).k (NPFR.kfF (tag i)).kd.n 3 (Qs i)) (NPFR.kfF (tag i)).k (NPFR.kfF (tag i)).kd.n (R i) = true := fun i =>',
          '  NPRL1.LGT.rectOKK (NPFR.kfF (tag i)) (%s.keyAll (tag i)) (facts i) (on (tag i))' % HKEY, '',
          'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i)' % K,
          '    (NPPF2.FRK4.LKF %s %s %s %s %s %s (tag i))' % W6,
          '    (NPPF2.FRK4.HKF %s %s %s %s %s (tag i)) = true := by decide +kernel' % W5, '',
          'def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (KT4X.rcC (RcL.getD i r000))', ''] + FTE.lean_defs(LE, DE) + ['',
          'def check (i j : Nat) : Bool :=',
          '  NPAMMW1.PR4.pairM (Rj i) (Rj j) (decide (tagL.getD i 0 = tagL.getD j 0))',
          '    (NPFR.commF (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (NPFR.kfF (tagL.getD j 0)).kd.n',
          '    (NPAMMF2.FTE.tieFE LE DE (tagL.getD i 0) (tagL.getD j 0)) (NPFR.tieAF %d %d (tagL.getD i 0) (tagL.getD j 0))' % (KAC, KAD), '',
          'theorem pairsOK : NPAL1.FNR.pairsB %d check = true := by decide +kernel' % K, '',
          '/-- **the LIGHT PM far piece with the ORDER-4 far U** (kt4Fast1 light records, layer certAny, npaTailH01 twins, npaMMF2 per-exponent ties) -/',
          'def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=',
          '  NPAMMF2.FTE.pieceFR5kU43CE NPASUB.certAny %s %s %s %s %s %s (by decide +kernel)' % W6,
          '    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)',
          '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) LE DE (by decide +kernel)',
          '    (by decide +kernel) %d %d (by decide +kernel) (by decide +kernel) %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % (KAC, KAD, K),
          '    (fun i j h => NPAL1.FNR.pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '',
          'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    E.wr(os.path.join(base, 'Piece.lean'), '\n'.join(P).replace('\ndef ', '\nnoncomputable def '))
    return ['%s.UD' % mod, '%s.LU' % mod] + ['%s.L%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]


def mode_emit_u4(a):
    sys.set_int_max_str_digits(0)
    gen = a[0]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[1:7]]
    outdir, mod, rmin, batch = a[7], a[8], float(a[9]), int(a[10])
    recfiles = a[11:]
    assert mod.startswith(('NPPF1.', 'NPPF2.'))
    TR = json.load(open(gen))
    recs = []
    for f in recfiles:
        for l in open(f):
            if l.strip():
                recs.append(json.loads(l))
    bad = [(r['key'], r['idx']) for r in recs if not r['good']]
    if bad:
        raise SystemExit('NOT GOOD records: %s' % bad[:10])
    if E.CANON:
        assert all(r.get('canon') for r in recs), 'emitCU4 needs canonical records (mode recsC)'
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    K = len(recs)
    tags = [KEYS.index(r['key']) for r in recs]
    rep = {'mod': mod, 'box': [str(x) for x in (w0, w1, q0, q1, t0, t1)], 'K': K,
           'counts': {k: sum(1 for r in recs if r['key'] == k) for k in KEYS}, 'version': 'kt4pmfU4v4' + ('C' if E.CANON else '')}
    assert K >= 120, rep
    LA = [w0 ** 6, q0 ** 3, t0]
    HA = [w1 ** 6, q1 ** 3, t1]
    LB = [w0 ** 2, q0 ** 3, t0]
    HB = [w1 ** 2, q1 ** 3, t1]
    for r in recs:
        D = r['D']
        a_ = KEYS.index(r['key'])
        L_, H_ = (LB, HB) if a_ in FAMB else (LA, HA)
        assert all(Fr(D['pc'][t] - D['h'][t]) <= L_[t] * SC and H_[t] * SC <= Fr(D['pc'][t] + D['h'][t]) for t in range(3)), \
            ('qchk', r['key'], r['idx'])
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    r0 = recs[0]
    W0 = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC * E.phF((r0['D']['pc'][2] / SC) ** 3)
    D4b, cs, BR, BI, kt4_u = u4_build(lo, hi, W0, rmin, None, rep)
    pcU = D4b['pc']
    cRU, cIU, VU = D4b['cR'][0], D4b['cI'][0], D4b['V']
    need = float(os.environ['U4NEED']) if os.environ.get('U4NEED') else 0.0
    if need > 0:
        R0 = max(rmin, (need + max(BR, BI)) * 1.05, 1e-6)
        cands = [R0 * (1.05 ** k) for k in range(60)]
    else:
        rhi = float(os.environ.get('U4RHI', '0.03'))
        cands = [x for x in (rhi * (0.95 ** k) for k in range(80)) if x >= rmin]
    Qt = [[to_tuple(q) for q in r['Q']] for r in recs]
    U4, ELL4, aU, Rok = None, None, None, None
    rep['utry'] = []
    for k, R in enumerate(cands):
        Rr = int(R * SC)
        okU, ell = kt4_u(Rr)
        aU_ = (Rr * Rr) // SC
        okph, nfail = False, None
        if okU:
            trees = {fa: ePhGM(EMF4, EWF4, eCWF4(cRU, cIU, VU, pcU, fa, cs), aU_) for fa in (True, False)}
            nfail = 0
            for i, r in enumerate(recs):
                if not E.posT4(r['D4'], E.sh4(trees[tags[i] not in FAMB], Qt[i]))[0]:
                    nfail += 1
            okph = nfail == 0
        rep['utry'].append([round(R, 6), bool(okU), [round(ell[0] / Rr, 4), round(ell[1] / Rr, 4)], nfail])
        if okU and okph:
            U4 = dict(D4b, rR=[Rr], rI=[Rr])
            ELL4, aU, Rok = ell, aU_, R
            break
        if need > 0 and not okU and k > 0 and rep['utry'][-2][1] is False and max(ell) > 1.5 * Rr:
            break
    if U4 is None:
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod), 'w'), indent=1)
        raise SystemExit('U4 FAIL: no radius passes ellOK4PPE + the record phase disc tests %s' % rep['utry'][:8])
    rep['U4'].update({'R': Rok, 'aU': aU, 'ell_over_R': [ELL4[0] / U4['rR'][0], ELL4[1] / U4['rR'][0]], 'need': need})
    if LIGHT:
        import npa_light_pmf_v1 as LT
        LIGHT_PH[:] = [('phT', trees[True]), ('phF', trees[False])]
        LIGHT_PHIX.clear()
        LIGHT_PHIX.update({a_: ('phF' if a_ in FAMB else 'phT') for a_ in range(len(KEYS))})
        why = LT.prepare(recs, tags, TR, LIGHT_PH, LIGHT_PHIX)
        rep['light'] = why or 'OK'
        if why:
            json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod), 'w'), indent=1)
            raise SystemExit('LIGHT FAIL %s' % why)
    LN = 1
    LD = int(Fr(1) / max(w1 ** e1 * q1 ** e2 for e1, e2 in EXF))
    assert LD > 0 and all(w1 ** e1 * q1 ** e2 * LD <= LN for e1, e2 in EXF)
    KAC = int(2 * SC / (q1 ** 12 * w1 ** 12))
    KAD = int(2 * SC / (q1 ** 12 * w1 ** 28))
    assert Fr(KAC) * (q1 ** 12 * w1 ** 12) <= 2 * SC and Fr(KAD) * (q1 ** 12 * w1 ** 28) <= 2 * SC
    rep['LN_LD_KAC_KAD'] = [LN, LD, KAC, KAD]
    LE, DE = FTE.bounds(w1, q1)
    if LIGHT:
        rep['LE_DE'] = [LE, DE]
        pairM = lambda RA, RB, a, b, KAC_, KAD_, SA=FTE.ALL7, SB=FTE.ALL7: FTE.pairM(RA, RB, a, b, LE, DE, KAC_, KAD_, SA, SB)
        E.pair_alts = lambda RA, RB, a, b, ln, ld, KAC_, KAD_: FTE.pair_alts(RA, RB, a, b, LE, DE, KAC_, KAD_)
    else:
        pairM = lambda RA, RB, a, b, KAC_, KAD_, SA=E.ALL7, SB=E.ALL7: E.pairM(RA, RB, a, b, LN, LD, KAC_, KAD_, SA, SB)
    badp, how = [], {}
    for i in range(K):
        for j in range(i + 1, K):
            m = pairM(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], KAC, KAD)
            if m is None:
                badp.append([i, j, recs[i]['key'], recs[j]['key']])
            else:
                how[m] = how.get(m, 0) + 1
    rep['pairs'] = how
    if badp:
        rep['pairs_bad'] = len(badp)
        rep['pairs_bad_sample'] = badp[:20]
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod), 'w'), indent=1)
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:5]))
    SK = E.min_kmask(recs, tags, LN, LD, KAC, KAD)
    how = {}
    for i in range(K):
        for j in range(i + 1, K):
            m = pairM(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], KAC, KAD, SK[tags[i]], SK[tags[j]])
            assert m is not None, ('kmask fails pair', i, j)
            how[m] = how.get(m, 0) + 1
    rep['pairs_mask'] = how
    rep['mask'] = {KEYS[a]: sorted(SK[a]) for a in sorted(SK)}
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    L = ['import NPPF2.PieceFRU4V1', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', 'import O3P1.TM4.U4ProvV1', 'import KT4F.PosV1', 'import KT4F.CokV1', '', HDR,
         '/-! # %s.UD (npaPMF2 npa_kt4_emit_pmf_u4_v1): the ORDER-4 far U (deviation form, cubic centre) of the KT4 PM far piece -/' % mod, '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
         'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join('⟨%d, %d, %d, %d, %d⟩' % m for m in cs),
         'def cs : List NPAMMF1.CU4.Mono := csL', '',
         'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '',
         'def u4pcL : List Int := %s' % ilist(U4['pc']), 'def u4hL : List Int := %s' % ilist(U4['h']),
         'def u4VL : List (List Int) := %s' % ilist2(U4['V']), 'def u4YL : List (List Int) := %s' % ilist2(U4['Y']),
         'def u4Y1L : List (List (List Int)) := %s' % ilist3(U4['Y1']), '',
         'def D4 : HA1.GK.TM2.KDataT :=',
         '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shQ (NPAMMF1.CU4.qPoly (fun t => u4pcL.getD t 0) cs)) NPFR.FUF,',
         '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,',
         '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (ilist(U4['cR']), ilist(U4['cI'])),
         '    V := fun a t => (u4VL.getD a []).getD t 0,',
         '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (ilist(U4['rR']), ilist(U4['rI'])),
         '    Y := fun a c => (u4YL.getD a []).getD c 0,',
         '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '',
         'def ellL : List Int := %s' % ilist(ELL4), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
         'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '',
         'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,',
         '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal2 cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal2 cs q) →',
         '    NPFR.FUF.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →',
         '    NPFR.FUF.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=',
         '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl NPFR.FUF (NPAMMF1.CU4.PcVal2 cs)',
         '    (NPAMMF1.CU4.hsub2_U4 D4 cs NPFR.FUF rfl rfl rfl)', '',
         'noncomputable def aU : Int := %d' % aU, '', 'end %s' % mod, '', '#print axioms %s.hUq' % mod, '']
    E.wr(os.path.join(base, 'UD.lean'), '\n'.join(L).replace('\ndef ', '\nnoncomputable def '))
    if LIGHT:
        rep['modules'] = write_light_far(mod, base, recs, tags, SK, LE, DE, KAC, KAD, (w0, w1, q0, q1, t0, t1))
        rep['kills_light'] = [r['_kc'] for r in recs]
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod), 'w'), indent=1)
        print('EMITTED LIGHT %s: K %d U4 R %.4g (ell/R %.3f %.3f) BR %.4g BI %.4g ncs %d aU %d pairs %s modules %d' % (
            mod, K, Rok, ELL4[0] / U4['rR'][0], ELL4[1] / U4['rR'][0], BR, BI, len(cs), aU, how, len(rep['modules'])))
        return
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import %s.UD' % mod, 'import KT4F.PosV1', 'import KT4F.CokV1', '', HDR,
             '/-! # %s.B%d (npaPMF2 npa_kt4_emit_pmf_u4_v1): KT4 records %d .. %d (PM far, native k = 3, certO43) -/' % (
                 mod, b, b * batch, min(K, (b + 1) * batch) - 1), '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            r = recs[i]
            D = r['D']
            a_ = tags[i]
            kc = r['kc']
            rows = TR['kinds'][r['key']]['rows']
            kill = TR['kinds'][r['key']]['kills'][MENU8[kc]]
            rr = r['rect']
            L += ['namespace %s.R%03d' % (mod, i), '', 'open HA1.GK CHTail.GK %s' % mod, '', 'noncomputable section', '',
                  'abbrev kfR := NPFR.kfF ⟨%d, by decide⟩' % a_, '']
            for j, q in enumerate(r['Q']):
                L.append('def Q%d : CE := %s' % (j, ce_lean(to_tuple(q))))
            L += ['def QL : List CE := [Q0, Q1, Q2, Q3, Q4, Q5, Q6]', 'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)', '',
                  'def pcL : List Int := %s' % ilist(D['pc']), 'def hL : List Int := %s' % ilist(D['h']),
                  'def cRL : List Int := %s' % ilist(D['cR']), 'def cIL : List Int := %s' % ilist(D['cI']),
                  'def VL : List (List Int) := %s' % ilist2(D['V']), 'def rRL : List Int := %s' % ilist(D['rR']),
                  'def rIL : List Int := %s' % ilist(D['rI']), 'def YL : List (List Int) := %s' % ilist2(D['Y']),
                  'def Y1L : List (List (List Int)) := %s' % ilist3(D['Y1']), '',
                  'def D : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 7, F := fun r => csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.F r),',
                  '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,',
                  '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,', '    V := fun a t => (VL.getD a []).getD t 0,',
                  '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,', '    Y := fun a c => (YL.getD a []).getD c 0,',
                  '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0 }', '',
                  'def ellL : List Int := %s' % ilist(r['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
                  'def rlL : List Int := %s' % ilist([x[0] for x in rr]), 'def rhL : List Int := %s' % ilist([x[1] for x in rr]),
                  'def ilL : List Int := %s' % ilist([x[2] for x in rr]), 'def ihL : List Int := %s' % ilist([x[3] for x in rr]),
                  'def onL : List Bool := [%s]' % ', '.join('true' if c in SK[a_] else 'false' for c in range(7)),
                  'def R : NPTL1.PT2.RectZ :=', '  ⟨fun c => onL.getD c false, fun c => rlL.getD c 0, fun c => rhL.getD c 0, fun c => ilL.getD c 0,',
                  '   fun c => ihL.getD c 0⟩', '', 'def KILL : CE := csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.kill %d)' % kc, '',
                  'theorem kfR_k : kfR.k = 3 := rfl', 'theorem kfR_n : kfR.kd.n = 7 := rfl', '',
                  'theorem cok : ∃ e : Nat → Int, NPTL1.CO43.certO43.ok D e = true := by',
                  '  first',
                  '  | exact KT4F.cokS_of_fast D (by decide +kernel)',
                  '  | (refine ⟨ell, ?_⟩; rw [NPTL1.CO43.certO43_ok]; exact HKD.P43.ellOK4_of_ellOK4PP D ell (by decide +kernel))', '',
                  'theorem ckR : kfR.k ≤ 3 := le_of_eq kfR_k', '',
                  'theorem cTs : HRA1.RA.shapeOK D.toKDataA 3 D.pc D.h = true := by', '  decide +kernel', '',
                  'theorem cTn : D.n = kfR.kd.n := by', '  rw [kfR_n]', '  rfl', '',
                  'theorem cTF : ∀ r < D.n, D.F r = csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.F r) :=',
                  '  fun _ _ => rfl', '',
                  'theorem cnz : NPTL1.CO43.certO43.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ex) = true ∧',
                  '    NPTL1.CO43.certO43.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ey) = true :=',
                  '  ⟨by first | (rw [NPTL1.CO43.certO43_nz]; exact KT4F.nzT43_of_fast _ _ (by decide +kernel)) | decide +kernel,',
                  '   by first | (rw [NPTL1.CO43.certO43_nz]; exact KT4F.nzT43_of_fast _ _ (by decide +kernel)) | decide +kernel⟩', '',
                  'theorem killEq : csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.kill %d) = KILL := rfl' % kc, '',
                  'theorem kpos : HKD.T43K.posT43 D KILL = true := by',
                  '  first | exact KT4F.posT43_of_fast D KILL (by decide +kernel) | decide +kernel', '',
                  'theorem cP : NPTL1.CO43.certO43.pos D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.kill %d)) = true := by' % kc,
                  '  rw [NPTL1.CO43.certO43_pos, kfR_k, kfR_n, killEq]', '  exact kpos', '',
                  'theorem ok : NPAMMW1.PR4.RecOK4NG NPTL1.CO43.certO43 kfR 3 Qs D.pc D.h %d D :=' % kc,
                  '  ⟨cok, ckR, cTs, cTn, cTF, cnz, cP⟩', '',
                  'theorem cPh : NPTL1.CO43.certO43.pos D (csubst (NPTL1.PT2.shF 3 7 3 Qs)',
                  '    (NPAL1.FUV.ePhGM NPPF2.FU4.eMF4 NPPF2.FU4.eWF4 (NPPF2.FU4.eCWF4 D4.toKDataA cs (NPFR.famA ⟨%d, by decide⟩)) aU)) = true := by' % a_,
                  '  first | (rw [NPTL1.CO43.certO43_pos]; exact KT4F.posT43_of_fast _ _ (by decide +kernel)) | decide +kernel', '',
                  'theorem rect : NPTL1.PT2.rectOK NPTL1.CO43.certO43 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true := by',
                  '  decide +kernel', '',
                  'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (NPPF2.FRK4.LKF %s %s %s %s %s %s ⟨%d, by decide⟩)' % (
                      qlean(w0), qlean(w1), qlean(q0), qlean(q1), qlean(t0), qlean(t1), a_),
                  '    (NPPF2.FRK4.HKF %s %s %s %s %s ⟨%d, by decide⟩) = true := by' % (
                      qlean(w1), qlean(q0), qlean(q1), qlean(t0), qlean(t1), a_),
                  '  decide +kernel', '', 'end', '', 'end %s.R%03d' % (mod, i), '']
        txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
        E.wr(os.path.join(base, 'B%d.lean' % b), txt)
    W6 = tuple(qlean(x) for x in (w0, w1, q0, q1, t0, t1))
    W5 = tuple(qlean(x) for x in (w1, q0, q1, t0, t1))
    L = ['\n'.join('import %s.B%d' % (mod, b) for b in range(nb)), '', HDR,
         '/-! # %s.Piece (npaPMF2 npa_kt4_emit_pmf_u4_v1): the PM far piece (order-4 records, ORDER-4 far U) over w [%s, %s], q [%s, %s],' % (
             mod, w0, w1, q0, q1) + ' t [%s, %s] -/' % (t0, t1), '',
         'namespace %s' % mod, '', 'open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG', '', 'noncomputable section', '',
         'def TL : List KDataT := [%s]' % ', '.join('R%03d.D' % i for i in range(K)),
         'def QsL : List (Nat → CE) := [%s]' % ', '.join('R%03d.Qs' % i for i in range(K)),
         'def RL : List NPTL1.PT2.RectZ := [%s]' % ', '.join('R%03d.R' % i for i in range(K)),
         'def tagL : List (Fin 6) := [%s]' % ', '.join(str(t) for t in tags),
         'def kcL : List Nat := [%s]' % ', '.join(str(r['kc']) for r in recs),
         'def T : Fin %d → KDataT := fun i => TL.getD i.val R000.D' % K,
         'def Qs : Fin %d → Nat → CE := fun i => QsL.getD i.val R000.Qs' % K,
         'def R : Fin %d → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R' % K,
         'def tag : Fin %d → Fin 6 := fun i => tagL.getD i.val 0' % K,
         'def kc : Fin %d → Nat := fun i => kcL.getD i.val 0' % K,
         'def cenT : Fin %d → Nat → Int := fun i => (T i).pc' % K,
         'def widT : Fin %d → Nat → Int := fun i => (T i).h' % K, '',
         'theorem okAll : ∀ i : Fin %d, NPAMMW1.PR4.RecOK4NG NPTL1.CO43.certO43 (NPFR.kfF (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) :=' % K,
         '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.ok' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cPhAll : ∀ i : Fin %d, NPTL1.CO43.certO43.pos (T i) (csubst (NPTL1.PT2.shF 3 7 3 (Qs i))' % K,
          '    (NPAL1.FUV.ePhGM NPPF2.FU4.eMF4 NPPF2.FU4.eWF4 (NPPF2.FU4.eCWF4 D4.toKDataA cs (NPFR.famA (tag i))) aU)) = true :=',
          '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.cPh' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK NPTL1.CO43.certO43 (T i)' % K,
          '    (NPTL1.PT2.shF (NPFR.kfF (tag i)).k (NPFR.kfF (tag i)).kd.n 3 (Qs i)) (NPFR.kfF (tag i)).k (NPFR.kfF (tag i)).kd.n (R i) = true :=',
          '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.rect' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i)' % K,
          '    (NPPF2.FRK4.LKF %s %s %s %s %s %s (tag i))' % W6,
          '    (NPPF2.FRK4.HKF %s %s %s %s %s (tag i)) = true :=' % W5,
          '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.qT' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'def check (i j : Nat) : Bool :=',
          '  NPAMMW1.PR4.pairM (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))',
          '    (NPFR.commF (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (NPFR.kfF (tagL.getD j 0)).kd.n',
          '    (NPFR.tieF %d %d (tagL.getD i 0) (tagL.getD j 0)) (NPFR.tieAF %d %d (tagL.getD i 0) (tagL.getD j 0))' % (LN, LD, KAC, KAD), '',
          'theorem pairsOK : NPAL1.FNR.pairsB %d check = true := by decide +kernel' % K, '',
          '/-- **the KT4 PM far piece with the ORDER-4 far U** (native k = 3 order-4 records, SU form) -/',
          'def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=',
          '  NPPF2.FU4.pieceFR5kU43 %s %s %s %s %s %s (by decide +kernel)' % W6,
          '    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)',
          '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) %d %d (by decide)' % (LN, LD),
          '    (by decide +kernel) %d %d (by decide +kernel) (by decide +kernel) %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % (
              KAC, KAD, K),
          '    (fun i j h => NPAL1.FNR.pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '',
          'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
    E.wr(os.path.join(base, 'Piece.lean'), txt)
    rep['modules'] = ['%s.UD' % mod] + ['%s.B%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]
    json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod), 'w'), indent=1)
    print('EMITTED %s: K %d U4 R %.4g (ell/R %.3f %.3f) BR %.4g BI %.4g ncs %d aU %d pairs %s modules %d' % (
        mod, K, Rok, ELL4[0] / U4['rR'][0], ELL4[1] / U4['rR'][0], BR, BI, len(cs), aU, how, len(rep['modules'])))

import json
import os
import re
import sys
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
import npa_kt4_emit_fcone_v4 as EM
if os.environ.get("RECTPAD"):
    _RP = int(os.environ["RECTPAD"]); _RO = EM.rect_of
    EM.rect_of = lambda D, Q, pad=8: _RO(D, Q, pad=max(pad, _RP))
import npa_light_v3 as LG

SC = EM.SC
KN = EM.KN
LAB = os.environ.get('LAB', 'PM')
assert LAB in ('PM', 'MP'), LAB
CFG = EM.CFGS[LAB + 'C0F']
KEYS = list(CFG['keys'])
assert KEYS == ['PFcP', 'PFcM', 'PFf', 'PFcTPM', 'PFcTMP', 'PFdP', 'PFdM', 'PFdTPM', 'PFdTMP', 'PFe'], KEYS
KK = dict(CFG['kk'])
PHN = {6: 'phA', 2: 'phB'}
HDR = "set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
LM, HM = 'NPRLC9L.KeyC0F' + LAB, 'NPRLC9.KeyC0F%sLV1' % LAB
KF, HS = 'NPRLC3.PC0F%s4.kf4' % LAB, 'NPRLC3.PC0F%s4.HS4' % LAB
P45 = 'NPRLC9.PC0F%s45' % LAB
TCN = 'NPRLC.TC0F' if LAB == 'PM' else 'NPRLC.TC0FMP'
ROWB = (True, False) if LAB == 'PM' else (False, True)
ROWL = 'true false' if LAB == 'PM' else 'false true'
B2B3 = (1, -1) if LAB == 'PM' else (-1, 1)
CORE = 'D3ASM1.Core.LeadCoreSU 1' if LAB == 'PM' else 'CHTail.LC.LeadCoreS 1'

def parse_ties(path):
    t = open(path).read()
    ex = {}
    m = re.search(r'def exMM : Nat → ℤ × ℤ × ℤ := fun g => match g with\n((?:  \| .*\n)+)', t)
    for l in m.group(1).splitlines():
        g, a, b, c = re.match(r'  \| (\d+|_) => \((-?\d+), (-?\d+), (-?\d+)\)', l).groups()
        ex[len(ex) if g == '_' else int(g)] = (int(a), int(b), int(c))
    exg = [ex[i] for i in range(len(ex))]
    i0 = t.index('def tieMM (LN LD : Nat → Int)')
    i1 = t.index('| _, _ => none', i0)
    tief = {}
    for s, b, c1, c2, g1, g2, rv in re.findall(r'\| (\d+), (\d+) => some ⟨(\d+), (\d+), LN (\d+), LD (\d+), (true|false)⟩', t[i0:i1]):
        assert g1 == g2
        tief[(int(s), int(b))] = (int(c1), int(c2), int(g1), rv == 'true')
    i0 = t.index('def tieAMM (kC kE kA kD kB : Int)')
    i1 = t.index('| _, _ => none', i0)
    tiea = {}
    for l in t[i0:i1].splitlines():
        mm = re.match(r'  \| (\d+), (\d+) \| (\d+), (\d+) => some ⟨(\d+), (\d+), (k[CEADB])⟩', l)
        if mm:
            a, b, a2, b2, c1, c2, k = mm.groups()
            tiea[(int(a), int(b))] = (int(c1), int(c2), k)
            tiea[(int(a2), int(b2))] = (int(c1), int(c2), k)
    assert len(exg) == 23 and len(tief) == 86 and len(tiea) == 28, (len(exg), len(tief), len(tiea))
    return exg, tief, tiea

def comm_mm(a, b, c):
    p = (a, b)
    if p in ((0, 1), (1, 0)):
        return c < 7 and c != 2
    if p in ((5, 6), (6, 5)):
        return c < 7 and c != 3
    return False

TIEA = {}

def tiea_mm(a, b, kC, kE, kA, kD, kB):
    t = TIEA.get((a, b))
    if t is None:
        return None
    return (t[0], t[1], {'kC': kC, 'kE': kE, 'kA': kA, 'kD': kD, 'kB': kB}[t[2]])

HCK = dict(CFG['hck'])
HSLEAN = {('PFcP', 0): 'NPRLC.KXC0F.CE.PFcP_TXKpD', ('PFcP', 1): 'NPRLC.KXC0F.CE.PFcP_TXKmD', ('PFcM', 0): 'NPRLC.KXC0F.CE.PFcM_TXKpD',
          ('PFcM', 1): 'NPRLC.KXC0F.CE.PFcM_TXKmD', ('PFf', 0): 'GBC146C1.NPAKC0F.CE.PFf_TKpD', ('PFf', 1): 'GBC146C1.NPAKC0F.CE.PFf_TKmD',
          ('PFcTPM', 0): 'NPRLC.KXC0F.CE.PFcTPM_TXKpD', ('PFcTPM', 1): 'NPRLC.KXC0F.CE.PFcTPM_TXKmD',
          ('PFcTMP', 0): 'NPRLC.KXC0F.CE.PFcTMP_TXKpD', ('PFcTMP', 1): 'NPRLC.KXC0F.CE.PFcTMP_TXKmD',
          ('PFe', 0): 'GBC146C1.NPAKC0F.CE.PFe_TKpD', ('PFe', 1): 'GBC146C1.NPAKC0F.CE.PFe_TKmD'}

def light_hs(DC, kills, names, first, extra):
    import w_convert_v3 as WC
    import kt4fast_guard_v2 as FG
    env = lambda t: WC.envX4W(DC, t)
    for e in extra:
        if not FG.fast_ok(WC.KO.tup(e), env, DC['h'], 384):
            return None, 'disc test'
    for sel in [first] + [s for s in range(len(names)) if s != first]:
        E = WC.KO.tup(kills[names[sel]])
        v = WC.killval(DC, E, WC.envX4W)
        if v[1] > 0 and v[0] < 0.998 * v[1] and FG.fast_ok(E, env, DC['h'], 384):
            return sel, None
    return None, 'divided kill'

def prepare_mm(recs, tags, TR, ph, phix):
    import light_rec_v3 as LR
    PHD = dict(ph)
    for i, r in enumerate(recs):
        kd = TR['kinds'][r['key']]
        DC = LG.cubic(r, kd['rows'])
        bad = LG.fix_radii(DC)
        if bad is not None:
            return 'light %s:%s:enclosure %.4f' % (r['key'], r['idx'], bad)
        ext = [PHD[phix[tags[i]]]]
        menu = LG.MENUS[r['key']]
        first = r['kill'] if r.get('hc') is None and r.get('kill') in menu else menu[0]
        kc, why = LG.light_kill(DC, kd['kills'], first, ext, r['key'])
        r['_kc'], r['_hs'] = kc, None
        if kc is None and 'hs' in kd and why == 'kill':
            sel, why = light_hs(DC, kd['kills'], kd['hs'], (r.get('hc') or [0])[0], ext)
            r['_hs'] = sel
        if r['_kc'] is None and r['_hs'] is None:
            return 'light %s:%s:%s' % (r['key'], r['idx'], why)
        r['rect'] = LG.slots_ok(DC, r['rect'])
        r['_pack'] = LR.pack_crec(DC, r['rect'])
    return None

def mm_cfg(gen_path):
    return dict(CFG)

EW6 = ('mul', ('var', 1), ('var', 1))

def ephw1(U, eSr, eT, a):
    V = U['V']
    d0 = ('sub', ('var', 3), ('add', ('add', ('cst', U['cR'][0], U['cI'][0]), ('mul', ('cst', V[0][0], V[1][0]), ('sub', eSr, ('cst', U['pc'][0], 0)))),
                                    ('mul', ('cst', V[0][2], V[1][2]), ('sub', eT, ('cst', U['pc'][2], 0)))))
    dw = ('sub', ('mul', EW6, d0), ('mul', ('cst', V[0][1], V[1][1]), ('sub', ('cst', SC, 0), ('mul', ('cst', U['pc'][1], 0), EW6))))
    return ('sub', ('mul', ('cst', a, 0), ('mul', EW6, EW6)), ('mul', dw, ('conj', dw)))

def router(recs, box, TR, rep):
    UTB = EM.UTB
    TW = EM.twin()
    a0, a1, q0, q1, c0, c1 = box
    b2, b3 = B2B3
    lohi = [((q0 * a0 * c0) ** 6, (q1 * a1 * c1) ** 6), (1 / q1 ** 6, 1 / q0 ** 6), (c0 ** 18, c1 ** 18)]
    pc, h = [], []
    for lo, hi in lohi:
        p = int(round(float((lo + hi) / 2) * SC))
        w = max(p - int(lo * SC), int(hi * SC) - p) + 2
        assert Fr(p - w) <= lo * SC and hi * SC <= Fr(p + w)
        pc.append(p)
        h.append(w)
    sm, rm, Tm = [p / SC for p in pc]
    r0 = recs[0]
    W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC
    for _ in range(80):
        f, df = UTB.poly_val(False, sm, rm, Tm, W, b2, b3)
        W -= f / df
        if abs(f / df) < 1e-17:
            break
    _, df = UTB.poly_val(False, sm, rm, Tm, W, b2, b3)
    gU = 1 / df
    dS, dR, dT = 1e-6 * sm, 1e-6 * rm, 1e-6 * max(Tm, 1e-12)
    vS = -((UTB.poly_val(False, sm + dS, rm, Tm, W, b2, b3)[0] - UTB.poly_val(False, sm - dS, rm, Tm, W, b2, b3)[0]) / (2 * dS)) / df
    vR = -((UTB.poly_val(False, sm, rm + dR, Tm, W, b2, b3)[0] - UTB.poly_val(False, sm, rm - dR, Tm, W, b2, b3)[0]) / (2 * dR)) / df
    vT = -((UTB.poly_val(False, sm, rm, Tm + dT, W, b2, b3)[0] - UTB.poly_val(False, sm, rm, Tm - dT, W, b2, b3)[0]) / (2 * dT)) / df
    def I(x):
        return int(round(x * SC))
    spread = 0.0
    for r in recs:
        D = r['D']
        kw = KK[r['key']]
        p0r, p1r, p2r = D['pc'][0] / SC, D['pc'][1] / SC, D['pc'][2] / SC
        sr_r = (p1r ** 2) * (p0r ** (6 // kw)) * (p2r ** 6)
        rho_r = 1 / (p1r ** 2)
        T_r = p2r ** 18
        lo, hi, il, ih = r['rect'][0]
        zc = complex((lo + hi) / 2, (il + ih) / 2) / SC
        rad = (max(hi - lo, ih - il) / 2) / SC
        spread = max(spread, abs(zc - (W + vS * (sr_r - sm) + vR * (rho_r - rm) + vT * (T_r - Tm))) + rad)
    F = UTB.rowF2(*ROWB)
    FT = TW.tup(F)
    base = dict(k=3, n=1, F=[F], pc=pc, h=h, cR=[I(W.real)], cI=[I(W.imag)], V=[[I(vS.real), I(vR.real), I(vT.real)], [I(vS.imag), I(vR.imag), I(vT.imag)]],
                Y=[[I(gU.real), I(-gU.imag)], [I(gU.imag), I(gU.real)]], Y1=[[[0, 0], [0, 0]] for _ in range(3)])
    sl = [[TW.GA.slope3(FT, 3, 4)]]
    QT = [[EM.to_tuple(q) for q in r['Q']] for r in recs]
    esr = {6: EM.to_tuple(TR['kinds']['PFcP']['eSr']), 2: EM.to_tuple(TR['kinds']['PFdP']['eSr'])}
    assert all(EM.to_tuple(TR['kinds'][k]['eSr']) == esr[KK[k]] for k in KEYS), 'eSr differs within a kw class'
    eT = EM.to_tuple(TR['eT'])
    need, nleaf, wleaf = 0.0, 0, None
    slot = os.environ.get('SLOT', '')
    if slot:
        import leafneed_v2 as LN
        need, wleaf, nleaf = LN.need_radius(slot, 'C0N', box, {'pc': pc, 'cR': base['cR'][0], 'cI': base['cI'][0], 'V': base['V']})
    elif os.environ.get('NONEED', '0') != '1':
        raise SystemExit('SLOT (Fp / Fm) missing: the leaf need of the router tube cannot be checked (NONEED=1 for a test)')
    R = max(spread * 1.5, 1.03 * need, float(os.environ.get('UMIN', '.005')))
    rep['need'] = {'slot': slot, 'need': need, 'leaves': nleaf, 'worst_leaf': wleaf}
    tried = []
    while R < .35:
        Rr = int(R * SC)
        aU = (Rr * Rr) // SC
        Du = dict(base, F=[FT], rR=[Rr], rI=[Rr])
        _, Mm = TW.T2.parts(Du, sl)
        ell = [TW.cdiv(x, SC) for x in TW.rowq(Du, Mm, True, rows_canon=False)]
        ok4 = all(x < Rr for x in ell[:2])
        nf = None
        if ok4:
            U = dict(base, rR=[Rr], rI=[Rr])
            for r, Q in zip(recs, QT):
                e = EM.shK(ephw1(U, esr[KK[r['key']]], eT, aU), Q, KN)
                if not EM.posT4(r['D'], e)[0]:
                    nf = '%s:%s' % (r['key'], r['idx'])
                    break
        tried.append([round(R, 5), ok4, [round(x / Rr, 3) for x in ell[:2]], nf])
        if ok4 and nf is None:
            U = dict(base, rR=[Rr], rI=[Rr], ell=ell)
            rep['U'] = {'W': [W.real, W.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h, 'spread': spread, 'ell_ratio': [x / Rr for x in ell[:2]], 'tries': len(tried)}
            return U, aU, esr, eT
        R *= 1.25
    raise SystemExit('ROUTER FAIL spread %.5f need %.5f tries %s' % (spread, need, tried[-5:]))

def ilist(xs):
    return '[%s]' % ', '.join(str(int(x)) for x in xs)

def ilist2(xss):
    return '[%s]' % ', '.join(ilist(x) for x in xss)

def ilist3(xsss):
    return '[%s]' % ', '.join(ilist2(x) for x in xsss)

def qlean(x):
    x = Fr(x)
    return '(%d : ℚ)' % x.numerator if x.denominator == 1 else '((%d : ℚ) / %d)' % (x.numerator, x.denominator)

def write_lean(mod, outdir, recs, tags, phL, phix, U, aU, box, LNG, LDG, KAP, batch, TR):
    a0, a1, q0, q1, c0, c1 = box
    K = len(recs)
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    files = {}
    files['UD'] = '\n'.join([
        'import NPRLC9.PieceC0F%sK45V1' % LAB, '', HDR,
        '/-! # %s.UD (npaMMF2 npa_kt4_emit_fconepm_v1): the ORDER-4 router tube of the %s C0F piece (slopes in s_r, rho, T; rowF2 %s) -/' % (mod, LAB, ROWL), '',
        'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
        'def u4pcL : List Int := %s' % ilist(U['pc']), 'def u4hL : List Int := %s' % ilist(U['h']),
        'def u4VL : List (List Int) := %s' % ilist2(U['V']), 'def u4YL : List (List Int) := %s' % ilist2(U['Y']),
        'def u4Y1L : List (List (List Int)) := %s' % ilist3(U['Y1']), '',
        'def D4 : HA1.GK.TM2.KDataT :=',
        '  { k := 3, n := 1, F := fun _ => NPAL1.UT.rowF2 %s,' % ROWL,
        '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,',
        '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (ilist(U['cR']), ilist(U['cI'])),
        '    V := fun a t => (u4VL.getD a []).getD t 0,',
        '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (ilist(U['rR']), ilist(U['rI'])),
        '    Y := fun a c => (u4YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '',
        'def ellL : List Int := %s' % ilist(U['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
        'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '',
        'def aU : Int := %d' % aU, '', 'end %s' % mod, '']).replace('\ndef ', '\nnoncomputable def ')
    PH, packs = {}, []
    for r in recs:
        p = r['_pack']
        packs.append(p)
        PH.setdefault((p[0], p[1]), len(PH))
    keybox = {}
    for i, r in enumerate(recs):
        j = PH[(packs[i][0], packs[i][1])]
        assert keybox.setdefault(tags[i], j) == j, ('records of one key with different light boxes', r['key'])
    rep_of = {}
    for i in range(K):
        rep_of.setdefault(tags[i], i)
    assert sorted(rep_of) == list(range(10)), ('a key without records', sorted(rep_of))
    Lu = ['import KT4L.Defs', '', HDR, '/-! # %s.LU (npaMMF2 npa_kt4_emit_fconemm_v2, light form of npaRL1): key boxes and router test expressions -/' % mod, '',
          'namespace %s' % mod, 'open KT4L', '']
    for (P, h), j in PH.items():
        Lu += ['noncomputable def bP%d : Nat := %s' % (j, LG.num(P)), 'noncomputable def bh%d : Nat := %s' % (j, LG.num(h))]
    Lu += ['noncomputable def %s : LE := %s' % (n, LG.le(LG.tup(e) if isinstance(e, list) else e)) for n, e in phL]
    HSU = sorted(set((tags[i], r['_hs']) for i, r in enumerate(recs) if r['_kc'] is None))
    for a, sel in HSU:
        kd = TR['kinds'][KEYS[a]]
        Lu += ['noncomputable def hs%d_%d : LE := %s' % (a, sel, LG.le(LG.tup(kd['kills'][kd['hs'][sel]])))]
    Lu += ['', 'end %s' % mod, '']
    files['LU'] = '\n'.join(Lu)
    def esl(i):
        r, a = recs[i], tags[i]
        if r['_kc'] is not None:
            return '[KT4X.kill %s.k%d %d, %s]' % (LM, a, r['_kc'], phix[a])
        return '[hs%d_%d, %s]' % (a, r['_hs'], phix[a])
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import KT4X.CokL', 'import %s' % LM, 'import %s.LU' % mod, '', HDR, '/-! # %s.L%d (npaMMF2 npa_kt4_emit_fconemm_v2): light records -/' % (mod, b), '',
             'namespace %s' % mod, 'open KT4L', '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            p, a = packs[i], tags[i]
            j = PH[(p[0], p[1])]
            L += ['/-- %s %s kill %s divided %s -/' % (recs[i]['key'], recs[i]['idx'], recs[i]['_kc'], recs[i]['_hs']),
                  'noncomputable def r%03d : KT4X.CRec := ⟨bP%d, bh%d, %s⟩' % (i, j, j, LG.num(p[2])),
                  'theorem ok%03d : KT4X.cA2 %s.k%d r%03d %s = true := by decide +kernel' % (i, LM, a, i, esl(i)), '']
        files['L%d' % b] = '\n'.join(L + ['end %s' % mod, ''])
    W6 = ' '.join(qlean(x) for x in box)
    fa = lambda a: '⟨%d, by decide⟩' % a
    def okr(i):
        r, a = recs[i], tags[i]
        fi = '⟨%d, by decide⟩' % i
        head = ['theorem okR%03d : NPRLC3.EK45.RecOKFE45 certAny %s %s %s.exn4 (%s.ePh4 D4.toKDataA aU) 3 cenK widK' % (i, KF, HS, P45, P45),
                '    (tag %s) (kt %s) (Qs %s) (R %s) (T %s) :=' % (fi, fi, fi, fi, fi)]
        tail = '    (phL (tag %s)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag %s)) (hcen %s) (hwid %s) (on (tag %s))' % (fi, fi, fi, fi, fi)
        if r['_kc'] is not None:
            return head + ['  NPAMMF2.LFE45.recFE45 %s %s %s.exn4 (%s.ePh4 D4.toKDataA aU) (fun _ => rfl) cenK widK (tag %s)' % (KF, HS, P45, P45, fi),
                           '    (%s.keyFAll (tag %s)) (facts %s) %d _ List.mem_cons_self (%s.killAll (tag %s) %d (by decide +kernel))' % (HM, fi, fi, r['_kc'], HM, fi, r['_kc']), tail, '']
        return head + ['  NPAMMF2.LFE45.recFE45hs %s %s %s.exn4 (%s.ePh4 D4.toKDataA aU) (fun _ => rfl) cenK widK (tag %s)' % (KF, HS, P45, P45, fi),
                       '    (%s.keyFAll (tag %s)) (facts %s) (%d, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq%d_%d' % (HM, fi, fi, r['_hs'], a, r['_hs']), tail, '']
    hsl = []
    for a, sel in HSU:
        hsl += ['theorem hsCE%d_%d : toCE hs%d_%d = %s := NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)' % (a, sel, a, sel, HSLEAN[(KEYS[a], sel)]),
                'theorem hsEq%d_%d : %s.HT ⟨%d, by decide⟩ (%d, 0, 0, 0, 0, 0) = [toCE hs%d_%d] := by' % (a, sel, HS, a, sel, a, sel),
                '  rw [hsCE%d_%d]' % (a, sel), '  rfl', '']
    P = ['import %s' % HM, 'import NPRLC9.PieceC0F%sK45V1' % LAB, 'import NPAMMF2.LightFE45HV1', 'import %s.UD' % mod] + ['import %s.L%d' % (mod, b) for b in range(nb)] + ['', 'set_option linter.all false', HDR,
         '/-! # %s.Piece (npaMMF2 npa_kt4_emit_fconepm_v1): the %s C0F order-4 F cone piece from light records over p [%s, %s], q [%s, %s], q_c [%s, %s] -/' % ((mod, LAB) + tuple(str(x) for x in box)), '',
         'namespace %s' % mod, '', 'open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', 'open KT4B (toCE toD)', 'open NPASUB NPASUB.SC', '',
         'noncomputable section', '',
         'def RcL : List KT4X.CRec := [%s]' % ', '.join('r%03d' % i for i in range(K)),
         'def tagL : List (Fin 10) := [%s]' % ', '.join(map(str, tags)), 'def kcL : List Nat := [%s]' % ', '.join(str(r['_kc'] if r['_kc'] is not None else 0) for r in recs),
         'def rec (i : Fin %d) : KT4L.Rec := KT4X.ofC (RcL.getD i.val r000)' % K, 'def rcF (i : Fin %d) : Nat := KT4X.rcC (RcL.getD i.val r000)' % K,
         'def tag (i : Fin %d) : Fin 10 := tagL.getD i.val 0' % K, 'def kcN (i : Fin %d) : Nat := kcL.getD i.val 0' % K,
         'def phL (a : Fin 10) : KT4L.LE := match a with'] + ['  | ⟨%d, _⟩ => %s' % (a, phix[a]) for a in range(10)] + ['  | ⟨n + 10, h⟩ => absurd h (by omega)',
         'def esL : List (List KT4L.LE) := [%s]' % ', '.join(esl(i) for i in range(K)),
         'def es (i : Fin %d) : List KT4L.LE := esL.getD i.val []' % K,
         'def ktL : List NPRLC3.EK43.KT := [%s]' % ', '.join(('.leaf %d' % r['_kc']) if r['_kc'] is not None else ('.hs (%d, 0, 0, 0, 0, 0)' % r['_hs']) for r in recs),
         'def on (_ : Fin 10) : Nat → Bool := fun _ => true',
         'def T (i : Fin %d) : KDataT := twin (toD (%s.KL (tag i)) (rec i))' % (K, HM), 'def Qs (i : Fin %d) : Nat → CE := QsC (toD (%s.KL (tag i)) (rec i))' % (K, HM),
         'def R (i : Fin %d) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)' % K, 'def kt (i : Fin %d) : NPRLC3.EK43.KT := ktL.getD i.val (.leaf 0)' % K,
         'def cenK (a : Fin 10) : Nat → Int := match a with'] + ['  | ⟨%d, _⟩ => (toD (%s.KL %s) (KT4X.ofC r%03d)).pc' % (a, HM, fa(a), rep_of[a]) for a in range(10)] + [
         '  | ⟨n + 10, h⟩ => absurd h (by omega)',
         'def widK (a : Fin 10) : Nat → Int := match a with'] + ['  | ⟨%d, _⟩ => (toD (%s.KL %s) (KT4X.ofC r%03d)).h' % (a, HM, fa(a), rep_of[a]) for a in range(10)] + [
         '  | ⟨n + 10, h⟩ => absurd h (by omega)', '',
         'theorem facts : ∀ i : Fin %d, KT4Y.FactsA (%s.KL (tag i)) (rec i) (es i) (rcF i) := fun i => match i with' % (K, HM)] + [
         '  | ⟨%d, _⟩ => KT4Y.cA2_facts %s.ok%d ok%03d' % (i, LM, tags[i], i) for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         'theorem hcen : ∀ i : Fin %d, (toD (%s.KL (tag i)) (rec i)).pc = cenK (tag i) := fun i => match i with' % (K, HM)] + [
         '  | ⟨%d, _⟩ => rfl' % i for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         'theorem hwid : ∀ i : Fin %d, (toD (%s.KL (tag i)) (rec i)).h = widK (tag i) := fun i => match i with' % (K, HM)] + [
         '  | ⟨%d, _⟩ => rfl' % i for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         ''] + [
         x for a in range(10) for x in ('theorem phEq%d : toCE (phL %s) = %s.ePh4 D4.toKDataA aU %s :=' % (a, fa(a), P45, fa(a)), '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)')] + ['',
         'theorem phEq : ∀ a : Fin 10, toCE (phL a) = %s.ePh4 D4.toKDataA aU a := fun a => match a with' % P45] + ['  | ⟨%d, _⟩ => phEq%d' % (a, a) for a in range(10)] + [
         '  | ⟨n + 10, h⟩ => absurd h (by omega)', ''] + hsl + [x for i in range(K) for x in okr(i)] + [
         'theorem okAll : ∀ i : Fin %d, NPRLC3.EK45.RecOKFE45 certAny %s %s %s.exn4 (%s.ePh4 D4.toKDataA aU) 3 cenK widK' % (K, KF, HS, P45, P45),
         '    (tag i) (kt i) (Qs i) (R i) (T i) := fun i => match i with'] + ['  | ⟨%d, _⟩ => okR%03d' % (i, i) for i in range(K)] + [
         '  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         'def LNL : List Int := %s' % ilist(LNG), 'def LDL : List Int := %s' % ilist(LDG),
         'def LN : Nat → Int := fun g => LNL.getD g 0', 'def LD : Nat → Int := fun g => LDL.getD g 0', '',
         'def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (KT4X.rcC (RcL.getD i r000))', '',
         'def check (i j : Nat) : Bool :=',
         '  NPRLC3.EK4.pairFE4 (Rj i) (Rj j) (decide (tagL.getD i 0 = tagL.getD j 0))',
         '    (%s.commF (tagL.getD i 0) (tagL.getD j 0)) (%s (tagL.getD j 0)).sg (%s (tagL.getD j 0)).kd.n' % (TCN, KF, KF),
         '    (%s.tieFg LN LD (tagL.getD i 0) (tagL.getD j 0)) none (%s.tieAF %s (tagL.getD i 0) (tagL.getD j 0)) none none' % (TCN, TCN, ' '.join(str(k) for k in KAP)), '',
         'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '',
         '/-- **the %s C0F order-4 F cone piece** (light records, router tube with slopes in s_r, rho, T) -/' % LAB,
         'def piece : RGK1.D3G.PieceC (%s) :=' % CORE,
         '  %s.pieceC0F%s45 certAny %s (by decide +kernel)' % (P45, LAB, W6),
         '    cenK widK (by decide +kernel) D4 (by decide +kernel) ell hok rfl rfl rfl aU (by decide) (by decide) (by decide) (by decide)',
         '    LN LD (by decide) (by decide +kernel)',
         '    %s (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)' % ' '.join(str(k) for k in KAP),
         '    %d tag kt Qs R T okAll (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % (K, K), '',
         'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    files['Piece'] = '\n'.join(P).replace('\ndef ', '\nnoncomputable def ')
    for n, t in files.items():
        with open(os.path.join(base, n + '.lean'), 'w') as f:
            f.write(t)
    return ['%s.LU' % mod, '%s.UD' % mod] + ['%s.L%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]

def mode_recs(a):
    EM.mode_recs([LAB + 'C0F'] + a)

def mode_emit(a):
    gen = a[0]
    box = [Fr(x) for x in a[1:7]]
    a0, a1, q0, q1, c0, c1 = box
    outdir, mod, batch = a[7], a[8], int(a[9])
    t0 = time.time()
    TR = json.load(open(gen))
    LG.MENUS.update({k: TR['kinds'][k]['menu'] for k in KEYS})
    C = mm_cfg(gen)
    exg = list(C['exg'])
    assert len(exg) == 13 and all(min(e) >= 0 for e in exg), 'exG of C0F PM / MP: 13 groups, exponents >= 0'
    recs =[json.loads(l) for p in a[10:] for l in open(p) if l.strip()]
    bad = [(r['key'], r['idx']) for r in recs if not r.get('good')]
    if bad:
        raise SystemExit('NOT GOOD records: %d %s' % (len(bad), bad[:10]))
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    K = len(recs)
    cnt = {k: sum(1 for r in recs if r['key'] == k) for k in KEYS}
    rep = {'mod': mod, 'box': [str(x) for x in box], 'K': K, 'counts': cnt, 'version': 'fconepm1L', 'label': LAB}
    assert K == 120, rep
    tags = [KEYS.index(r['key']) for r in recs]
    for r in recs:
        D, kw = r['D'], KK[r['key']]
        Lo, Hi = [a0 ** kw, q0 ** 3, c0], [a1 ** kw, q1 ** 3, c1]
        assert all(Fr(D['pc'][t] - D['h'][t]) <= Lo[t] * SC and Hi[t] * SC <= Fr(D['pc'][t] + D['h'][t]) for t in range(3)), ('qchkN', r['key'], r['idx'])
    import copy
    recs0 = copy.deepcopy(recs)
    for tri in range(7):
        recs = copy.deepcopy(recs0)
        U, aU, esr, eT = router(recs, box, TR, rep)
        phL = [(PHN[k], ephw1(U, esr[k], eT, aU)) for k in (6, 2)]
        phix = {a: PHN[KK[KEYS[a]]] for a in range(10)}
        why = prepare_mm(recs, tags, TR, phL, phix)
        if not (why and why.endswith('disc test')):
            break
        os.environ['UMIN'] = repr(rep['U']['R'] * 1.5)
        rep.setdefault('disc_retries', []).append([rep['U']['R'], why])
    if why:
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1) if os.path.isdir(outdir) else None
        raise SystemExit('LIGHT FAIL ' + why)
    def zb(lo, hi, e):
        return hi ** e if e >= 0 else Fr(1) / (lo ** (-e))
    MG = [zb(a0, a1, x) * zb(q0, q1, y) * zb(c0, c1, z) for (x, y, z) in exg]
    LNG, LDG = [m.numerator for m in MG], [m.denominator for m in MG]
    pq = q1 * a1 * c1
    def kap(den):
        return int(Fr(2 * SC) / den)
    KAP = (kap(q1 ** 12 * a1 ** 12 * c1 ** 12), kap(q1 ** 12 * a1 ** 12 * c1 ** 30), kap(q1 ** 12 * a1 ** 28 * c1 ** 28), kap(q1 ** 12 * a1 ** 28 * c1 ** 46))
    assert pq <= 1
    how, badp = {}, []
    for i in range(K):
        for j in range(i + 1, K):
            m = EM.pairFE4(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], C, LNG, LDG, KAP)
            if m is None:
                badp.append([i, j, recs[i]['key'], recs[j]['key']])
            else:
                how[m] = how.get(m, 0) + 1
    rep['pairs'] = how
    rep['kap'] = list(KAP)
    if badp:
        rep['pairs_bad'] = badp[:40]
        os.makedirs(outdir, exist_ok=True)
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:6]))
    mods = write_lean(mod, outdir, recs, tags, phL, phix, U, aU, box, LNG, LDG, KAP, batch, TR)
    rep['modules'] = mods
    rep['kills'] = {k: sorted(set(('menu%d' % r['_kc']) if r['_kc'] is not None else ('divided%d' % r['_hs']) for r in recs if r['key'] == k)) for k in KEYS}
    rep['secs'] = round(time.time() - t0, 1)
    json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
    print('EMITTED %s K %d U R %.4f tries %d pairs %s secs %.1f' % (mod, K, rep['U']['R'], rep['U']['tries'], how, rep['secs']), flush=True)

if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    {'recs': mode_recs, 'emit': mode_emit}[sys.argv[1]](sys.argv[2:])

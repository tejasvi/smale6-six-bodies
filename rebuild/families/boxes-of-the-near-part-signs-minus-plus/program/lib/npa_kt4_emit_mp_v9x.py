#!/usr/bin/env python3
"""as npa_kt4_emit_mp_v9.py, for a box in which some solutions meet in pairs: those are enclosed by records of another package (EXTJSON), here come the router step (U4ONLY: UD and PH) and the piece of the other records with links to the outside ones"""
import json, math, os, sys, time
from fractions import Fraction as Fr
import importlib.util
_fs = importlib.util.spec_from_file_location('fastlines_v1', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fastlines_v1.py'))
FL = importlib.util.module_from_spec(_fs)
_fs.loader.exec_module(FL)
_ps = importlib.util.spec_from_file_location('npa_pairscale_v1', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'npa_pairscale_v1.py'))
PS = importlib.util.module_from_spec(_ps)
_ps.loader.exec_module(PS)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
_lg = importlib.util.spec_from_file_location('npa_light_mp_v2b', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'npa_light_mp_v2b.py'))
LG = importlib.util.module_from_spec(_lg)
_lg.loader.exec_module(LG)
sys.dont_write_bytecode = True
H = os.path.dirname(os.path.abspath(__file__))
_sp = importlib.util.spec_from_file_location("KE", H + "/npa_kt4_emit_pm_v5.py")
KE = importlib.util.module_from_spec(_sp)
_sp.loader.exec_module(KE)
KE.CANON = True
C4, SC, UTB, GA, E3, SG = KE.C4, KE.SC, KE.UTB, KE.GA, KE.E3, KE.SG
to_tuple, sh3, sh4, posT4, nzT4 = KE.to_tuple, KE.sh3, KE.sh4, KE.posT4, KE.nzT4
sepC, maxabsR, minabsR, magok = KE.sepC, KE.maxabsR, KE.minabsR, KE.magok
ce_lean, ce_lean_sh3, ilist, ilist2, ilist3, qlean, HDR = KE.ce_lean, KE.ce_lean_sh3, KE.ilist, KE.ilist2, KE.ilist3, KE.qlean, KE.HDR

KEYS = ["PNa", "PNb", "PNcPP", "PNcMP", "PNdPP", "PNdMP", "PNeP", "PNeM", "PNf"]
MENU8 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "TKp", "TKm"]
MENU5 = ["T3rep", "T3rem", "T3ab", "TKp", "TKm"]
MENU = {k: (MENU5 if k[:3] in ("PNc", "PNd") else MENU8) for k in KEYS}
MENU["PNcMP"] = MENU5 + ["T2pR", "T2mR"]
KWQ = {"PNa": (6, 6), "PNb": (6, 6), "PNeP": (6, 6), "PNeM": (6, 6), "PNcPP": (3, 6), "PNcMP": (3, 6), "PNdPP": (1, 2), "PNdMP": (1, 2), "PNf": (2, 2)}
EXMP = [(48, 24), (33, 24), (19, 16), (42, 24), (28, 16), (15, 0), (29, 8), (6, 0), (20, 8), (14, 8), (9, 0), (23, 8)]
# (small key, big key, slot, monomial index): the T1 .. T33 lines of htieMPg in PieceNRM5T6V1.lean
TROWS = [("PNa", "PNb", 6, 0), ("PNa", "PNcPP", 6, 1), ("PNa", "PNcMP", 6, 1), ("PNa", "PNdPP", 6, 2), ("PNa", "PNdMP", 6, 2), ("PNa", "PNeP", 6, 3), ("PNa", "PNeM", 6, 3),
         ("PNa", "PNf", 6, 4), ("PNcPP", "PNb", 4, 5), ("PNcMP", "PNb", 4, 5), ("PNdPP", "PNb", 6, 6), ("PNdMP", "PNb", 6, 6), ("PNeP", "PNb", 4, 7), ("PNeM", "PNb", 4, 7),
         ("PNf", "PNb", 6, 8), ("PNdPP", "PNcPP", 6, 9), ("PNdMP", "PNcPP", 6, 9), ("PNcPP", "PNeP", 4, 10), ("PNcPP", "PNeM", 4, 10), ("PNcPP", "PNf", 4, 5),
         ("PNdPP", "PNcMP", 6, 9), ("PNdMP", "PNcMP", 6, 9), ("PNcMP", "PNeP", 4, 10), ("PNcMP", "PNeM", 4, 10), ("PNcMP", "PNf", 4, 5), ("PNdPP", "PNeP", 6, 11),
         ("PNdPP", "PNeM", 6, 11), ("PNdPP", "PNf", 4, 10), ("PNdMP", "PNeP", 6, 11), ("PNdMP", "PNeM", 6, 11), ("PNdMP", "PNf", 4, 10), ("PNf", "PNeP", 6, 9), ("PNf", "PNeM", 6, 9)]
TIE = {}
for _s, _b, _c, _g in TROWS:
    TIE[(KEYS.index(_s), KEYS.index(_b))] = (_c, _g, True)
    TIE[(KEYS.index(_b), KEYS.index(_s))] = (_c, _g, False)
TWINS = {(2, 3), (3, 2), (4, 5), (5, 4), (6, 7), (7, 6)}
D2 = 2 ** 20
KMARG = KE.KMARG
import numpy as np
for _d in ("",):
    if H + _d not in sys.path:
        sys.path.append(H + _d)
import npa_tm2_gen_v1 as G2
import npa_tp_taylor_v1 as TT
import kt43c_twin_v2 as TW

# ---- exact mirrors of the NPRLMP1.FU4 trees (lean/src/NPRLMP1/PieceNRM5U4V1.lean); a = key index
V0, V1, V2, V3 = ('var', 0), ('var', 1), ('var', 2), ('var', 3)
UET3 = ('mul', V2, ('mul', V2, V2))
UTP1 = ('add', ('mul', UET3, UET3), ('cst', SC, 0))


def eWqM(a):
    return V1 if KWQ[KEYS[a]][1] == 6 else ('mul', V1, ('mul', V1, V1))


def eW6M(a):
    c = ('mul', V0, ('mul', V0, V0))
    return {6: V0, 3: ('mul', V0, V0), 2: c, 1: ('mul', c, c)}[KWQ[KEYS[a]][0]]


def cpw(e, k):
    r = ('cst', SC, 0)
    for _ in range(k):
        r = ('mul', e, r)
    return r


def devM(pc, a):
    W = eWqM(a)
    return [('sub', ('mul', ('mul', W, W), eW6M(a)), ('mul', ('cst', pc[0], 0), W)), ('sub', ('cst', SC, 0), ('mul', ('cst', pc[1], 0), W)),
            ('sub', ('mul', UET3, W), ('mul', ('cst', pc[2], 0), W))]


def ePcM(pc, a, cs):
    r, d, W = ('cst', 0, 0), devM(pc, a), eWqM(a)
    for (cr, ci, x, y, z) in reversed(cs):
        r = ('add', ('mul', ('cst', cr, ci), ('mul', cpw(W, 3 - (x + y + z)), ('mul', cpw(d[0], x), ('mul', cpw(d[1], y), cpw(d[2], z))))), r)
    return r


def eCWM4(cR, cI, V, pc, a, cs):
    d, W = devM(pc, a), eWqM(a)
    c = ('add', ('mul', ('cst', cR, cI), W), ('add', ('add', ('mul', ('cst', V[0][0], V[1][0]), d[0]), ('mul', ('cst', V[0][1], V[1][1]), d[1])), ('mul', ('cst', V[0][2], V[1][2]), d[2])))
    return ('mul', UTP1, ('add', ('mul', cpw(W, 2), c), ePcM(pc, a, cs)))


def ePhGM(a, cR, cI, V, pc, cs, aU):
    W = eWqM(a)
    eM = ('mul', cpw(W, 3), ('mul', ('sub', UET3, ('cst', 0, SC)), ('sub', UET3, ('cst', 0, SC))))
    eW = ('mul', cpw(W, 3), UTP1)
    d = ('sub', ('mul', eM, V3), eCWM4(cR, cI, V, pc, a, cs))
    return ('sub', ('mul', ('cst', aU, 0), ('mul', eW, eW)), ('mul', d, ('conj', d)))


def qPolyT(pc, cs):
    """exact mirror of NPAMMF1.CU4.qPoly / qTerm"""
    dv = lambda t: ('sub', ('var', t), ('cst', pc[t], 0))
    r = ('cst', 0, 0)
    for (cr, ci, x, y, z) in reversed(cs):
        r = ('add', ('mul', ('cst', cr, ci), ('mul', cpw(dv(0), x), ('mul', cpw(dv(1), y), cpw(dv(2), z)))), r)
    return r


def u4_build(pc, h, W):
    """the order-4 router record of the box pc +- h around the root W of the MP near row; returns (D4 without radii, cs, BR, BI, check)"""
    row = UTB.rowN2(False, True)
    pcF, hF = np.array([x / SC for x in pc]), np.array([x / SC for x in h])
    KdU = G2.Kind({'rows': [row], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 3]}, 3, 1, {})
    z0, conv = KdU.newton(pcF, np.array([W]), 40)
    assert conv and abs(complex(z0[0]) - W) < 1e-9, ('U4 centre Newton', complex(z0[0]), W)
    D3U, cond = G2.make_record(KdU, pcF, hF, z0, 1e-6)
    _, Jz0, _ = KdU.jac(pcF, z0)
    rowT = TW.tup(row)
    zt, mon, _ = TT.taylor([rowT], 3, 1, pcF, z0, 3, Jz0)
    cs = []
    for i, m in enumerate(mon):
        m = tuple(int(x) for x in m)
        if sum(m) in (2, 3):
            cc = complex(zt.T[i][0])
            cr, ci = int(round(cc.real * SC)), int(round(cc.imag * SC))
            if cr or ci:
                cs.append((cr, ci) + m)
    D4 = {'k': 3, 'n': 1, 'F': [TW.sh3q(rowT, [qPolyT(pc, cs)])], 'pc': list(pc), 'h': list(h), 'cR': list(D3U['cR']), 'cI': list(D3U['cI']), 'V': [list(x[:3]) for x in D3U['V']],
          'Y': D3U['Y'], 'Y1': D3U['Y1'][:3]}
    sl = [[TW.GA.slope3(D4['F'][0], 3, 4)]]

    def check(Rr):
        Du = dict(D4, rR=[Rr], rI=[Rr])
        _, Mm = TW.T2.parts(Du, sl)
        ell = [TW.cdiv(x, SC) for x in TW.rowq(Du, Mm, True, rows_canon=False)]
        return all(x < Rr for x in ell[:2]), ell
    BR = sum(abs(m[0]) / SC * hF[0] ** m[2] * hF[1] ** m[3] * hF[2] ** m[4] for m in cs)
    BI = sum(abs(m[1]) / SC * hF[0] ** m[2] * hF[1] ** m[3] * hF[2] ** m[4] for m in cs)
    return D4, cs, BR, BI, check


def commMP(a, b, c):
    return (a, b) in TWINS and 3 <= c <= 6


def ePh3TF(cR, cI, vR, vI, pT, a):
    """NPAL1.FNR.ePh3T false cR cI vR vI pT a"""
    ET3, ESIF = E3.ET3, ('cst', 0, -SC)
    cen = ('add', ('cst', cR, cI), ('mul', ('cst', vR, vI), ('sub', ET3, ('cst', pT, 0))))
    d = ('sub', ('mul', ('var', 3), ('add', ET3, ESIF)), ('mul', cen, ('sub', ET3, ESIF)))
    return ('sub', ('mul', ('cst', a, 0), ('add', ('mul', ET3, ET3), ('cst', SC, 0))), ('mul', d, ('conj', d)))


def phF(T):
    return complex(T, -1) / complex(T, 1)


def box3(key, w0, w1, q0, q1, t0, t1):
    a, b = KWQ[key]
    fl = lambda x: Fr(math.floor(x * D2), D2)
    ce = lambda x: Fr(math.ceil(x * D2), D2)
    return ','.join('%s:%s' % (fl(lo), ce(hi)) for lo, hi in ((w0 ** a, w1 ** a), (q0 ** b, q1 ** b), (t0, t1)))


def one_record(key, spec, s, b3, HH):
    r = {'key': key, 'idx': s['idx'], 'box3': b3, 'tool': 'npa_kt4_emit_mp_v1'}
    t_0 = time.time()
    try:
        rec = C4.build(spec, key, s['zeta'], b3, HH, want_kills=False)
        r['ok_plain'], r['ell_worst_plain'] = bool(rec['ok_ellOK4']), rec['ell_worst']
        okc, rc_, ellc, wc = KE.canon_radius(rec['D'], rec['Q'], spec['rows'])
        r['ok'], r['ell_worst'] = bool(okc), wc
        if okc:
            n_ = rec['D']['n']
            D4 = rec['D']
            D4['rR'], D4['rI'] = rc_[:n_], rc_[n_:]
            Q = [to_tuple(q) for q in rec['Q']]
            kills = {kid: to_tuple(spec['kills'][kid]) for kid in MENU[key] if kid in spec['kills']}
            cands = sorted((KE.tsize(sh3(kills[kid], Q)), MENU[key].index(kid), kid) for kid in kills)
            best = None
            for sz, _, kid in cands:
                pk, mg = posT4(D4, sh4(kills[kid], Q))
                if pk:
                    if mg >= KMARG:
                        best = (kid, mg, sz)
                        break
                    if best is None or mg > best[1]:
                        best = (kid, mg, sz)
            if best is not None:
                r['kc'] = MENU[key].index(best[0])
                r['kill'], r['kill_margin'], r['kill_size'] = best
            r['nzx'], r['nzy'] = nzT4(D4, sh4(to_tuple(spec['ex']), Q)), nzT4(D4, sh4(to_tuple(spec['ey']), Q))
            rr = KE.rect_of4(D4, Q)
            r['rect_ok'], r['rect'] = KE.rect_ok4(D4, Q, rr), rr
            r['D'], r['D4'], r['Q'], r['ell'] = KE.d3_of(D4), D4, rec['Q'], ellc
    except Exception as ex_:
        r['ok'], r['error'] = False, repr(ex_)[:300]
    r['good'] = bool(r.get('ok') and r.get('kc') is not None and r.get('nzx') and r.get('nzy') and r.get('rect_ok'))
    r['secs'] = round(time.time() - t_0, 1)
    return r


def mode_recs(a):
    gen, seeds = a[0], a[1]
    cell = [Fr(x) for x in a[2:8]]
    key, out = a[8], a[9]
    spec = json.load(open(gen))['kinds'][key]
    b3 = box3(key, *cell)
    have = set()
    if os.path.exists(out):
        keep = []
        for l in open(out):
            if l.endswith('\n'):
                r = json.loads(l)
                if r['box3'] == b3:
                    have.add(r['idx'])
                    keep.append(l)
        open(out, 'w').write(''.join(keep))
    HH, n, ng = {}, 0, 0
    ff = os.environ.get('FAILFAST', '0') == '1'
    pi, pn = (int(x) for x in os.environ.get("PART", "0/1").split("/"))      # PART = i/n: only the seeds at positions i, i + n, .. of the key
    with open(out, 'a') as fo:
        mine = [s for s in json.load(open(seeds))['seeds'] if s.get('key') == key][pi::pn]
        for s in mine:
            if s['idx'] in have:
                continue
            r = one_record(key, spec, s, b3, HH)
            n, ng = n + 1, ng + r['good']
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print('class %s ok %s ell %s kill %s %s nz %s/%s rect %s good %s secs %s %s' % (s['idx'], r.get('ok'), r.get('ell_worst'), r.get('kill'), r.get('kill_margin'), r.get('nzx'),
                  r.get('nzy'), r.get('rect_ok'), r['good'], r['secs'], r.get('error', '')), flush=True)
            if ff and not r['good']:
                print('FAILFAST %s idx %s' % (key, s['idx']))
                sys.exit(3)
    print('DONE %s good %d / %d (kept %d)' % (key, ng, n, len(have)), flush=True)


ALL7 = frozenset(range(7))


def abs2R(R, c):
    """(minabs2R, maxabs2R) of NPAMMW1.PM2"""
    rl, rh, il, ih = R[c]
    return max(rl, -rh, 0) ** 2 + max(il, -ih, 0) ** 2, max(rl * rl, rh * rh) + max(il * il, ih * ih)


def magok2(RA, RB, c, rev, ln, ld):
    """mirror of NPAMMW1.PM2.magR2 (tie slot c on both sides)"""
    if not (0 <= ln and 0 < ld):
        return False
    return ln * ln * abs2R(RB, c)[1] < ld * ld * abs2R(RA, c)[0] if rev else ln * ln * abs2R(RA, c)[1] < ld * ld * abs2R(RB, c)[0]


def pairM(RA, RB, a, b, LN, LD, kap, SA=ALL7, SB=ALL7):
    """mirror of NPAMMW1.PM2.pairM2 with commMP / tieMPg / tieAMP"""
    same = a == b
    sl = [c for c in range(7) if (same or commMP(a, b, c)) and c in SA and c in SB]
    if any(sepC(RA, RB, c, False) for c in sl) and any(sepC(RA, RB, c, SG[c]) for c in sl):
        return 'rect'
    t = TIE.get((a, b))
    if t is not None and t[0] in SA and t[0] in SB and magok2(RA, RB, t[0], t[2], LN[t[1]], LD[t[1]]):
        return 'mag'
    if (a, b) in TWINS and 2 in SA and 2 in SB and maxabsR(RA, 2) + maxabsR(RB, 2) < kap:
        return 'add'
    return None


def pair_alts(RA, RB, a, b, LN, LD, kap):
    same = a == b
    alts = []
    C1 = [c for c in range(7) if (same or commMP(a, b, c)) and sepC(RA, RB, c, False)]
    C2 = [c for c in range(7) if (same or commMP(a, b, c)) and sepC(RA, RB, c, SG[c])]
    for c in C1:
        for c2 in C2:
            alts.append(((1 << c) | (1 << c2),) * 2)
    t = TIE.get((a, b))
    if t is not None and magok2(RA, RB, t[0], t[2], LN[t[1]], LD[t[1]]):
        alts.append((1 << t[0], 1 << t[0]))
    if (a, b) in TWINS and maxabsR(RA, 2) + maxabsR(RB, 2) < kap:
        alts.append((1 << 2, 1 << 2))
    return frozenset(alts)


def min_kmask(recs, tags, LN, LD, kap, tmax=3600, SCL=None):
    """per-key on-sets S_a minimising sum_a (records of key a) |S_a| with which every pair passes (npaLean1's branch and bound; time limit: best set found so far)"""
    K = len(recs)
    keys = sorted(set(tags), key=lambda a: -tags.count(a))
    cnt = {a: tags.count(a) for a in keys}
    cons = {}
    for i in range(K):
        for j in range(i + 1, K):
            a, b = tags[i], tags[j]
            al = pair_alts(recs[i]['rect'], recs[j]['rect'], a, b, LN, LD, kap)
            if SCL is not None and not al:
                al = frozenset(SCL.alts(recs[i]['rect'], recs[j]['rect'], a, b))
            assert al, ('pair fails even with all slots', i, j)
            if a <= b:
                cons.setdefault((a, b), set()).add(al)
            else:
                cons.setdefault((b, a), set()).add(frozenset((mb, ma) for ma, mb in al))

    def ok(a, Sa, b, Sb):
        return all(any((Sa & ma) == ma and (Sb & mb) == mb for ma, mb in al) for al in cons.get((a, b), ()))
    cands = sorted(range(1, 128), key=lambda s: bin(s).count('1'))
    own = {a: [s for s in cands if ok(a, s, a, s)] for a in keys}
    best = [sum(cnt.values()) * 7 + 1, None]
    t0 = time.time()

    def dfs(k, asg, cost):
        if cost >= best[0] or (best[1] is not None and time.time() - t0 > tmax):
            return
        if k == len(keys):
            best[0], best[1] = cost, dict(asg)
            return
        a = keys[k]
        rest = sum(cnt[x] for x in keys[k + 1:])
        for s in own[a]:
            c2 = cost + cnt[a] * bin(s).count('1')
            if c2 + rest >= best[0]:
                break
            if all(ok(min(x, a), asg[x] if x < a else s, max(x, a), s if x < a else asg[x]) for x in keys[:k]):
                asg[a] = s
                dfs(k + 1, asg, c2)
                del asg[a]
    dfs(0, {}, 0)
    if best[1] is None:
        best[1] = {a: 127 for a in keys}
    return {a: frozenset(c for c in range(7) if (best[1][a] >> c) & 1) for a in keys}


def ud_u4(mod, U4, cs, aU):
    """text of MOD.UD for the order-4 router tube"""
    L = ['import NPRLMP1.PieceNRM5T2V1', 'import NPTL1.CertO43EV1', 'import HKD.P43C.KTE', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', 'import O3P1.TM4.U4ProvV1', '', HDR,
         '/-! # %s.UD (npaRLMP1 npa_kt4_emit_mp_v9): the ORDER-4 router tube (deviation form, cubic centre) of the MP order-4 N piece -/' % mod, '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
         'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join('⟨%d, %d, %d, %d, %d⟩' % m for m in cs), 'def cs : List NPAMMF1.CU4.Mono := csL', '',
         'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '',
         'def u4pcL : List Int := %s' % ilist(U4['pc']), 'def u4hL : List Int := %s' % ilist(U4['h']),
         'def u4VL : List (List Int) := %s' % ilist2(U4['V']), 'def u4YL : List (List Int) := %s' % ilist2(U4['Y']),
         'def u4Y1L : List (List (List Int)) := %s' % ilist3(U4['Y1']), '',
         'def D4 : HA1.GK.TM2.KDataT :=',
         '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shQ (NPAMMF1.CU4.qPoly (fun t => u4pcL.getD t 0) cs)) NPRLMP1.FNM.FUQM,',
         '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,',
         '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (ilist(U4['cR']), ilist(U4['cI'])),
         '    V := fun a t => (u4VL.getD a []).getD t 0,',
         '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (ilist(U4['rR']), ilist(U4['rI'])),
         '    Y := fun a c => (u4YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '',
         'def ellL : List Int := %s' % ilist(U4['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
         'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '',
         'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,',
         '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal2 cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal2 cs q) →',
         '    NPRLMP1.FNM.FUQM.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →', '    NPRLMP1.FNM.FUQM.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=',
         '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl NPRLMP1.FNM.FUQM (NPAMMF1.CU4.PcVal2 cs)', '    (NPAMMF1.CU4.hsub2_U4 D4 cs NPRLMP1.FNM.FUQM rfl rfl rfl)', '',
         'noncomputable def aU : Int := %d' % aU, '', 'end %s' % mod, '', '#print axioms %s.hUq' % mod, '']
    return '\n'.join(L).replace('\ndef ', '\nnoncomputable def ').split('\n')


def mode_emit(a):
    sys.set_int_max_str_digits(0)
    gen = a[0]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[1:7]]
    outdir, mod, rmin, batch = a[7], a[8], float(a[9]), int(a[10])
    TR = json.load(open(gen))
    recs = [json.loads(l) for f in a[11:] for l in open(f) if l.strip()]
    DRY = os.environ.get('DRYEMIT', '0') == '1'
    U4ONLY = os.environ.get('U4ONLY', '0') == '1'
    if U4ONLY:
        recs = [r for r in recs if r['good']]
    EXTF = os.environ.get('EXTJSON')
    EXT = json.load(open(EXTF)) if EXTF else []
    cov = {(e['key'], int(e['idx'])) for e in EXT}
    if EXT:
        recs = [r for r in recs if (r['key'], r['idx']) not in cov]
    bad = [(r['key'], r['idx']) for r in recs if not r['good'] and not (DRY and r.get('ok') and r.get('kc') is None and r.get('nzx') and r.get('nzy') and r.get('rect_ok'))]
    if bad and not U4ONLY:
        raise SystemExit('NOT GOOD records: %s' % bad[:10])
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    K = len(recs)
    tags = [KEYS.index(r['key']) for r in recs]
    rep = {'mod': mod, 'box': [str(x) for x in (w0, w1, q0, q1, t0, t1)], 'K': K, 'counts': {k: sum(1 for r in recs if r['key'] == k) for k in KEYS}, 'version': 'kt4mp5T2'}
    if not U4ONLY and (K + len(EXT) != 120 or len({(r['key'], r['idx']) for r in recs} | cov) != 120):
        raise SystemExit('NOT 120 records: %s' % rep['counts'])
    for r in recs:
        assert r['box3'] == box3(r['key'], w0, w1, q0, q1, t0, t1), ('record box differs from the cell', r['key'], r['idx'])
    # ---- T-affine U over the router box (MP near row, labels (-1, 1)), as npa_emit_piece_mp_v4.py; spread from the record rectangles
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
    h = []
    for t in range(3):
        c = Fr(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    r0 = next(r for r in recs if r['key'] == 'PNb')
    W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC * phF((r0['D']['pc'][2] / SC) ** 3)
    for _ in range(80):
        f, df = UTB.poly_val(True, sm, rm, Tm, W, -1, 1)
        dW = -f / df
        W += dW
        if abs(dW) < 1e-18 * max(1, abs(W)):
            break
    f, df = UTB.poly_val(True, sm, rm, Tm, W, -1, 1)
    g = 1 / df
    cRU, cIU = int(round(W.real * SC)), int(round(W.imag * SC))
    dT = 1e-6
    fp, _ = UTB.poly_val(True, sm, rm, Tm + dT, W, -1, 1)
    fm, _ = UTB.poly_val(True, sm, rm, Tm - dT, W, -1, 1)
    vW = -((fp - fm) / (2 * dT)) / df
    vRU, vIU = int(round(vW.real * SC)), int(round(vW.imag * SC))
    spread = 0.0
    for r in recs:
        x = r['rect'][0]
        tcr = r['D']['pc'][2] / SC
        ph, cen = phF(tcr ** 3), W + vW * (tcr ** 3 - Tm)
        for zr in (x[0], x[1]):
            for zi in (x[2], x[3]):
                spread = max(spread, abs(complex(zr, zi) / SC * ph - cen))
    R = max(spread * 1.5, rmin, 1e-12)
    U, aU = None, None
    QT = [[to_tuple(q) for q in r['Q']] for r in recs]
    UMODE = os.environ.get('UMODE', 'auto')
    U4 = None
    for it in range(40 if UMODE != 'u4' else 0):
        Rr = int(R * SC)
        aU = (Rr * Rr) // SC
        Dd = dict(k=3, n=1, F=[UTB.rowN2(False, True)], pc=pc, h=h, cR=[cRU], cI=[cIU], V=[[0, 0, vRU], [0, 0, vIU]], rR=[Rr],
                  rI=[Rr], Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
        e = ePh3TF(cRU, cIU, vRU, vIU, pc[2], aU)
        okU, worstU, _ = GA.kcheckA(Dd)
        rep.setdefault('utry', []).append([R, bool(okU), worstU])
        if okU and all(posT4(r['D4'], sh4(e, q))[0] for r, q in zip(recs, QT)):
            U = Dd
            break
        if UMODE == 'auto' and R > .3:
            break
        R *= 1.25
    if U is None and UMODE != 'aff':
        D4, cs, BR, BI, chk = u4_build(pc, h, W)
        rep['u4try'] = []
        R = float(os.environ.get('U4RHI', '.12'))
        while R >= rmin:
            Rr = int(R * SC)
            okU, ell = chk(Rr)
            aU = (Rr * Rr) // SC
            nf = None
            if okU:
                nf = 0
                tr = {t: ePhGM(t, D4['cR'][0], D4['cI'][0], D4['V'], pc, cs, aU) for t in sorted(set(tags))}
                for r, q, t in zip(recs, QT, tags):
                    if not posT4(r['D4'], sh4(tr[t], q))[0]:
                        nf += 1
                        break
            rep['u4try'].append([round(R, 5), bool(okU), [round(x / Rr, 3) for x in ell], nf])
            if okU and nf == 0:
                U4 = dict(D4, rR=[Rr], rI=[Rr], ell=ell)
                break
            if okU:
                break
            R *= .9
        if U4 is None:
            raise SystemExit('NO U radius passes (order 4): BR %.4f BI %.4f %s' % (BR, BI, rep['u4try'][-6:]))
        rep['U'] = {'kind': 'u4', 'W': [W.real, W.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h, 'spread': spread, 'BR': BR, 'BI': BI, 'ncs': len(cs), 'ell': [x / U4['rR'][0] for x in ell]}
    elif U is None:
        raise SystemExit('NO U radius passes the phase disc tests + kcheckA (spread %.4f): %s' % (spread, rep.get('utry')))
    else:
        rep['U'] = {'kind': 'aff', 'W': [W.real, W.imag], 'dWdT': [vW.real, vW.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h, 'spread': spread}
    if U4ONLY:
        assert U4 is not None, ('U4ONLY: no order-4 router', rep.get('utry'))
        base = os.path.join(outdir, *mod.split('.'))
        os.makedirs(base, exist_ok=True)
        open(os.path.join(base, 'UD.lean'), 'w').write('\n'.join(ud_u4(mod, U4, cs, aU)).replace('import NPRLMP1.PieceNRM5T2V1\n', 'import NPRLMP1.PieceNRM5M3V1\n', 1))
        rep['records_used'] = K; rep['PNb_tag'] = KEYS.index('PNb')
        json.dump(rep, open(os.path.join(base, 'u4only.json'), 'w'), indent=1)
        if os.environ.get('U4PH', '0') == '1':
            phs = [('ph%d' % a_, ePhGM(a_, U4['cR'][0], U4['cI'][0], U4['V'], pc, cs, aU)) for a_ in range(9)]
            P = ['import KT4L.Defs', '', LG.HDL, '/-! # %s.PH (npaMMC2 npa_kt4_emit_mp_v9v): the disc test expressions of the router of %s in light form (KT4L.LE), one per kind a = 0..8 in the order %s; the same expressions as phL of the light piece -/' % (mod, mod, ' '.join(KEYS)), '', 'namespace %s' % mod, 'open KT4L', '']
            P += ['noncomputable def %s : LE := %s' % (n, LG.le(LG.tup(e))) for n, e in phs] + ['', 'end %s' % mod, '']
            open(os.path.join(base, 'PH.lean'), 'w').write('\n'.join(P))
        print('U4ONLY OK %s: records %d R %.5g aU %d PNb tag %d' % (mod, K, R, aU, KEYS.index('PNb')))
        return
    VU = [[0, 0, vRU], [0, 0, vIU]]
    LIGHT = os.environ.get('LIGHT', '0') == '1' and not DRY
    if LIGHT:
        # ---- light form: every record as a cubic record, its kill in that form, a rectangle that contains the cubic tube
        LG.MENUS.update(MENU)
        if U4 is None:
            phL, phix = [('phT', ePh3TF(cRU, cIU, vRU, vIU, pc[2], aU))], {a_: 'phT' for a_ in range(9)}
        else:
            phL, phix = [('ph%d' % a_, ePhGM(a_, U4['cR'][0], U4['cI'][0], U4['V'], pc, cs, aU)) for a_ in range(9)], {a_: 'ph%d' % a_ for a_ in range(9)}
        why = LG.prepare(recs, tags, TR, phL, phix)
        if why:
            raise SystemExit('LIGHT FAIL R %.4f %s' % (R, why))
    # ---- rectangles for rectOK2 (order-2 twin; a failing side is widened), then the pairs
    else:
        rep['rect2_widened_sides'] = sum(KE.rect2_fix(r) for r in recs)
    PR, PT = recs, tags
    # the rectangles of the outside records are not needed: the masks are given (EXTMASK), and Lean tests every pair
    KP = len(PR)
    LN, LD = [2 ** 20] * 12, []
    for e1, e2 in EXMP:
        Mk = E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0)
        Dk = int(Fr(2 ** 20) / Mk)
        assert Dk >= 1 and Mk * Dk <= 2 ** 20
        LD.append(Dk)
    KAP = (2 * SC * w1.denominator ** 12) // (w1.numerator ** 12)
    assert Fr(KAP) * w1 ** 12 <= 2 * SC
    badp = [(i, j, PR[i]['key'], PR[j]['key']) for i in range(KP) for j in range(i + 1, KP)
            if pairM(PR[i]['rect'], PR[j]['rect'], PT[i], PT[j], LN, LD, KAP) is None]
    SCL = None
    if badp or LIGHT:
        SCL = PS.Scale('NP', w0, w1, q0, q1, t0, t1)
        rep['m2_failed'] = len(badp)
        badp = [x for x in badp if not SCL.ok(PR[x[0]]['rect'], PR[x[1]]['rect'], PT[x[0]], PT[x[1]])]
    rep['pair'] = 'M2' if SCL is None else 'M3'
    if badp:
        json.dump(rep, open(os.path.join(os.environ.get('EMITJSON_DIR', outdir), 'emit_%s.json' % mod), 'w'), indent=1)
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:5]))
    if DRY:
        json.dump(rep, open(os.path.join(os.environ.get('EMITJSON_DIR', outdir), 'emit_%s.json' % mod), 'w'), indent=1)
        print('DRY OK %s: U %s R %.3g spread %.3g' % (mod, 'aff' if U4 is None else 'u4 BR %.3g BI %.3g ell %.2f' % (BR, BI, max(rep['U']['ell'])), R, spread))
        return
    SK = {a_: frozenset(c for c in range(7) if v >> c & 1) for a_, v in enumerate(json.loads(os.environ['EXTMASK']))} if EXT else min_kmask(PR, PT, LN, LD, KAP, SCL=SCL)
    how = {}
    for i in range(KP):
        for j in range(i + 1, KP):
            m = pairM(PR[i]['rect'], PR[j]['rect'], PT[i], PT[j], LN, LD, KAP, SK[PT[i]], SK[PT[j]])
            if m is None and SCL is not None and SCL.ok(PR[i]['rect'], PR[j]['rect'], PT[i], PT[j], SK[PT[i]], SK[PT[j]]):
                m = 'scaled'
            assert m is not None, ('kmask fails pair', i, j)
            how[m] = how.get(m, 0) + 1
    rep['pairs_mask'], rep['mask'] = how, {KEYS[a_]: sorted(SK[a_]) for a_ in sorted(SK)}
    # ---- Lean text (canonical certO43E, rectOK2)
    CO = 'NPTL1.CO43E.certO43E'
    B6 = ' '.join(qlean(x) for x in (w0, w1, q0, q1, t0, t1))
    LKt, HKt = 'NPRLMP1.FNM.LK %s %s %s' % (qlean(w0), qlean(q0), qlean(t0)), 'NPRLMP1.FNM.HK %s %s %s' % (qlean(w1), qlean(q1), qlean(t1))
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    L = ['import NPRLMP1.PieceNRM5T2V1', 'import NPTL1.CertO43EV1', 'import HKD.P43C.KTE', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', '', HDR,
         '/-! # %s.UD (npaRLMP1 npa_kt4_emit_mp_v9): the T-affine U tube of the MP order-4 N piece -/' % mod, '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
         'noncomputable def U : HA1.GK.KDataA where', '  k := 3', '  n := 1', '  F := fun _ => NPRLMP1.FNM.FUQM',
         '  pc := fun t => (%s : List Int).getD t 0' % ilist(pc), '  h := fun t => (%s : List Int).getD t 0' % ilist(h),
         '  cR := fun j => (%s : List Int).getD j 0' % ilist([cRU]), '  cI := fun j => (%s : List Int).getD j 0' % ilist([cIU]),
         '  V := fun a t => ((%s : List (List Int)).getD a []).getD t 0' % ilist2(VU),
         '  rR := fun j => (%s : List Int).getD j 0' % ilist([(U or U4)['rR'][0]]), '  rI := fun j => (%s : List Int).getD j 0' % ilist([(U or U4)['rI'][0]]),
         '  Y := fun a c => ((%s : List (List Int)).getD a []).getD c 0' % ilist2((U or U4)['Y']), '',
         'theorem U_ok : U.kcheckA = true := by decide +kernel', '', 'noncomputable def aU : Int := %d' % aU, '', 'end %s' % mod, ''] if U4 is None else ud_u4(mod, U4, cs, aU)
    udt = '\n'.join(L) if SCL is None else '\n'.join(L).replace('import NPRLMP1.PieceNRM5T2V1\n', 'import NPRLMP1.PieceNRM5M3V1\n', 1)
    if EXT and os.path.exists(os.path.join(base, 'UD.lean')) and open(os.path.join(base, 'UD.lean')).read() != udt:
        raise SystemExit('UD DIFFERS from the router module of this box (the X modules were made against it)')
    if not (os.path.exists(os.path.join(base, 'UD.lean')) and open(os.path.join(base, 'UD.lean')).read() == udt):
        open(os.path.join(base, 'UD.lean'), 'w').write(udt)
    if LIGHT:
        CF = {'lightkeys': 'NPRLMPL.KeyMPN3', 'heavykeys': 'NPRLMP1.KeyMPN3LV1', 'ctor_mod': 'NPRLMP1.PieceNRM5M3LV1', 'm': 9, 'phix': phix, 'qlean': qlean, 'label': 'MP N', 'kf': 'NPRLMP1.T2M.kfMPT', 'nk': True,
              'open': 'open HA1.GK CHTail.GK CHTail.LC L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', 'LKtext': LKt, 'HKtext': HKt,
              'phlean': 'NPAL1.FNR.ePh3T false (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU' if U4 is None else
                        'NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 a) (NPRLMP1.FU4.eWM4 a) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs a) aU',
              'piece': lambda K_, W6_, tie_: ['/-- **the MP order-4 N piece** from light records (kt4Fast1), pairM3 -/', 'def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=',
                  '  NPRLMP1.PieceNRM5M3LV1.%s certAny %s (by decide +kernel)' % ('pieceMP5kT43M3L' if U4 is None else 'pieceMP5kU43M3L', W6_),
                  '    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)' if U4 is None else '    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)',
                  '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) LNg LDg (by decide +kernel)',
                  '    (by decide +kernel) %d (by decide +kernel) M0g M1g (by decide +kernel) %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % (KAP, K_),
                  '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K_]}
        tie = {'text': ['def LNL : List Int := %s' % ilist(LN), 'def LDL : List Int := %s' % ilist(LD), 'def LNg : Nat → Int := fun g => LNL.getD g 0', 'def LDg : Nat → Int := fun g => LDL.getD g 0',
               'def M0L : List Int := %s' % ilist(SCL.M0), 'def M1L : List Int := %s' % ilist(SCL.M1), 'def M0g : Nat → Int := fun k => M0L.getD k 0', 'def M1g : Nat → Int := fun k => M1L.getD k 0', '',
               'def check (i j : Nat) : Bool :=', '  NPRL1.PSC.pairM3 (Rj i) (Rj j) (decide (tagL.getD i 0 = tagL.getD j 0))',
               '    (NPRLMP1.FNM.commMP (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (NPRLMP1.T2M.kfMPT (tagL.getD j 0)).kd.n',
               '    (NPRLMP1.FNM.tieMPg LNg LDg (tagL.getD i 0) (tagL.getD j 0)) (NPRLMP1.FNM.tieAMP %d (tagL.getD i 0) (tagL.getD j 0))' % KAP,
               '    (NPRL1.PSC.NPF.tieSF M0g M1g (tagL.getD i 0) (tagL.getD j 0))']}
        if EXT:
            lr = LG.write_ext(mod, outdir, recs, tags, SK, phL, CF, tie, (w0, w1, q0, q1, t0, t1), int(os.environ.get('LBATCH', '12')),
                              [{'tag': KEYS.index(e['key']), 'kc': int(e['kc']), 'rmod': e['rmod'], 'hs': e['hs'], 'facts': e['facts']} for e in EXT], sorted(set(e['xmod'] for e in EXT)))
        else:
            lr = LG.write(mod, outdir, recs, tags, SK, phL, CF, tie, (w0, w1, q0, q1, t0, t1), int(os.environ.get('LBATCH', '12')))
        rep['light'], rep['modules'] = 'yes', lr['modules']
        json.dump(rep, open(os.path.join(os.environ.get('EMITJSON_DIR', outdir), 'emit_%s.json' % mod), 'w'), indent=1)
        print('EMITTED %s: LIGHT K %d U %s R %.3g spread %.3g pairs %s modules %d' % (mod, K, 'aff' if U4 is None else 'u4', R, spread, how, len(rep['modules'])))
        return
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import %s.UD' % mod, '', HDR, '/-! # %s.B%d (npa_kt4_emit_mp_v9): order-4 records %d .. %d (MP label, native k = 3, canonical certO43E) -/' % (
            mod, b, b * batch, min(K, (b + 1) * batch) - 1), '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            r = recs[i]
            D, a_, kc, rr = r['D'], tags[i], r['kc'], r['rect']
            rows = TR['kinds'][r['key']]['rows']
            kill = TR['kinds'][r['key']]['kills'][MENU[r['key']][kc]]
            L += ['/-! record %d: key %s, seed %d, kill %s, margin %.3g -/' % (i, r['key'], r['idx'], MENU[r['key']][kc], r['kill_margin']),
                  'namespace %s.R%03d' % (mod, i), '', 'open HA1.GK CHTail.GK %s' % mod, '', 'noncomputable section', '',
                  'abbrev kfR := NPRLMP1.T2M.kfMPT ⟨%d, by decide⟩' % a_, '']
            for j, q in enumerate(r['Q']):
                L.append('def Q%d : CE := %s' % (j, ce_lean(to_tuple(q))))
            L += ['def QL : List CE := [Q0, Q1, Q2, Q3, Q4, Q5, Q6]', 'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)', '',
                  'def pcL : List Int := %s' % ilist(D['pc']), 'def hL : List Int := %s' % ilist(D['h']),
                  'def cRL : List Int := %s' % ilist(D['cR']), 'def cIL : List Int := %s' % ilist(D['cI']),
                  'def VL : List (List Int) := %s' % ilist2(D['V']), 'def rRL : List Int := %s' % ilist(D['rR']),
                  'def rIL : List Int := %s' % ilist(D['rI']), 'def YL : List (List Int) := %s' % ilist2(D['Y']),
                  'def Y1L : List (List (List Int)) := %s' % ilist3(D['Y1']), '',
                  'def FL : List CE := [%s]' % ',\n  '.join(ce_lean_sh3(to_tuple(t)) for t in rows), '',
                  'def D : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0),',
                  '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,',
                  '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,', '    V := fun a t => (VL.getD a []).getD t 0,',
                  '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,', '    Y := fun a c => (YL.getD a []).getD c 0,',
                  '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0 }', '',
                  'def ellL : List Int := %s' % ilist(r['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
                  'def rlL : List Int := %s' % ilist([x[0] for x in rr]), 'def rhL : List Int := %s' % ilist([x[1] for x in rr]),
                  'def ilL : List Int := %s' % ilist([x[2] for x in rr]), 'def ihL : List Int := %s' % ilist([x[3] for x in rr]),
                  'def onL : List Bool := [%s]' % ', '.join('true' if c in SK[a_] else 'false' for c in range(7)),
                  'def R : NPTL1.PT2.RectZ :=', '  ⟨fun c => onL.getD c false, fun c => rlL.getD c 0, fun c => rhL.getD c 0, fun c => ilL.getD c 0,',
                  '   fun c => ihL.getD c 0⟩', '', 'def KILL : CE := %s' % ce_lean_sh3(to_tuple(kill)), '',
                  'theorem kfR_k : kfR.k = 3 := rfl', 'theorem kfR_n : kfR.kd.n = 7 := rfl', '',
                  'theorem cok : ∃ e : Nat → Int, %s.ok D e = true := by' % CO,
                  '  refine ⟨ell, ?_⟩', '  rw [NPTL1.CO43E.certO43E_ok]', '  exact HKD.P43C.ellOK4E_of_ellOK4PPE D ell (by decide +kernel)', '',
                  'theorem ckR : kfR.k ≤ 3 := le_of_eq kfR_k', '',
                  'theorem cTs : HRA1.RA.shapeOK D.toKDataA 3 D.pc D.h = true := by', '  decide +kernel', '',
                  'theorem cTn : D.n = kfR.kd.n := by', '  rw [kfR_n]', '  rfl', '',
                  'theorem cTF : ∀ r < D.n, D.F r = csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.F r) :=',
                  '  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.F r)) (by decide +kernel)', '',
                  'theorem cnz : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ex) = true ∧' % CO,
                  '    %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ey) = true :=' % CO,
                  '  ⟨by decide +kernel, by decide +kernel⟩', '',
                  'theorem killEq : csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.kill %d) = KILL :=' % kc,
                  '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '',
                  'theorem kpos : HKD.T43K.posT43 D KILL = true := by', '  decide +kernel', '',
                  'theorem cP : %s.pos D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.kill %d)) = true := by' % (CO, kc),
                  '  rw [NPTL1.CO43E.certO43E_pos, kfR_k, kfR_n, killEq]', '  exact kpos', '',
                  'theorem ok : NPAMMW1.PR4.RecOK4NG %s kfR 3 Qs D.pc D.h %d D :=' % (CO, kc), '  ⟨cok, ckR, cTs, cTn, cTF, cnz, cP⟩', '',
                  'theorem cPh : %s.pos D (csubst (NPTL1.PT2.shF 3 7 3 Qs)' % CO,
                  ('    (NPAL1.FNR.ePh3T false (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true := by' if U4 is None else
                   '    (NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨%d, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨%d, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨%d, by decide⟩) aU)) = true := by' % (a_, a_, a_)),
                  '  decide +kernel', '',
                  'theorem rect : HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true := by', '  decide +kernel', '',
                  'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (%s ⟨%d, by decide⟩)' % (LKt, a_), '    (%s ⟨%d, by decide⟩) = true := by' % (HKt, a_),
                  '  decide +kernel', '', 'end', '', 'end %s.R%03d' % (mod, i), '']
        open(os.path.join(base, 'B%d.lean' % b), 'w').write(FL.fasttext('\n'.join(L).replace('\ndef ', '\nnoncomputable def ')))
    alt = lambda nm: ['  | ⟨%d, _⟩ => R%03d.%s' % (i, i, nm) for i in range(K)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '']
    L = ['\n'.join('import %s.B%d' % (mod, b) for b in range(nb)), '', HDR,
         '/-! # %s.Piece (npa_kt4_emit_mp_v9): the MP t-base N piece on native k = 3 order-4 records over w [%s, %s], q [%s, %s], t [%s, %s] -/' % (
             mod, w0, w1, q0, q1, t0, t1), '',
         'namespace %s' % mod, '', 'open HA1.GK CHTail.GK CHTail.LC L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', '', 'noncomputable section', '',
         'def TL : List KDataT := [%s]' % ', '.join('R%03d.D' % i for i in range(K)),
         'def QsL : List (Nat → CE) := [%s]' % ', '.join('R%03d.Qs' % i for i in range(K)),
         'def RL : List NPTL1.PT2.RectZ := [%s]' % ', '.join('R%03d.R' % i for i in range(K)),
         'def tagL : List (Fin 9) := [%s]' % ', '.join(str(t) for t in tags),
         'def kcL : List Nat := [%s]' % ', '.join(str(r['kc']) for r in recs),
         'def T : Fin %d → KDataT := fun i => TL.getD i.val R000.D' % K, 'def Qs : Fin %d → Nat → CE := fun i => QsL.getD i.val R000.Qs' % K,
         'def R : Fin %d → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R' % K, 'def tag : Fin %d → Fin 9 := fun i => tagL.getD i.val 0' % K,
         'def kc : Fin %d → Nat := fun i => kcL.getD i.val 0' % K, 'def cenT : Fin %d → Nat → Int := fun i => (T i).pc' % K,
         'def widT : Fin %d → Nat → Int := fun i => (T i).h' % K, '',
         'theorem okAll : ∀ i : Fin %d, NPAMMW1.PR4.RecOK4NG %s (NPRLMP1.T2M.kfMPT (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) :=' % (K, CO), '  fun i => match i with']
    L += alt('ok') + ['theorem cPhAll : ∀ i : Fin %d, %s.pos (T i) (csubst (NPTL1.PT2.shF 3 7 3 (Qs i))' % (K, CO),
                      ('    (ePh3T false (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true :=' if U4 is None else
                       '    (NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 (tag i)) (NPRLMP1.FU4.eWM4 (tag i)) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs (tag i)) aU)) = true :='), '  fun i => match i with']
    L += alt('cPh') + ['theorem cRAll : ∀ i : Fin %d, HKD.RectP2.rectOK2 (T i)' % K,
                       '    (NPTL1.PT2.shF (NPRLMP1.T2M.kfMPT (tag i)).k (NPRLMP1.T2M.kfMPT (tag i)).kd.n 3 (Qs i)) (NPRLMP1.T2M.kfMPT (tag i)).k (NPRLMP1.T2M.kfMPT (tag i)).kd.n (R i) = true :=',
                       '  fun i => match i with']
    L += alt('rect') + ['theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i) (%s (tag i))' % (K, LKt), '    (%s (tag i)) = true :=' % HKt, '  fun i => match i with']
    L += alt('qT') + ['def LNL : List Int := %s' % ilist(LN), 'def LDL : List Int := %s' % ilist(LD),
                      'def LNg : Nat → Int := fun g => LNL.getD g 0', 'def LDg : Nat → Int := fun g => LDL.getD g 0', '',
                      *([] if SCL is None else ['def M0L : List Int := %s' % ilist(SCL.M0), 'def M1L : List Int := %s' % ilist(SCL.M1), 'def M0g : Nat → Int := fun k => M0L.getD k 0', 'def M1g : Nat → Int := fun k => M1L.getD k 0', '']),
                      'def check (i j : Nat) : Bool :=',
                      '  %s (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))' % ('NPAMMW1.PM2.pairM2' if SCL is None else 'NPRL1.PSC.pairM3'),
                      '    (NPRLMP1.FNM.commMP (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (NPRLMP1.T2M.kfMPT (tagL.getD j 0)).kd.n',
                      '    (NPRLMP1.FNM.tieMPg LNg LDg (tagL.getD i 0) (tagL.getD j 0)) (NPRLMP1.FNM.tieAMP %d (tagL.getD i 0) (tagL.getD j 0))' % KAP + ('' if SCL is None else '\n    (NPRL1.PSC.NPF.tieSF M0g M1g (tagL.getD i 0) (tagL.getD j 0))'), '',
                      'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '',
                      '/-- **the MP order-4 N piece** (native k = 3 records, S form, per-monomial ties) -/',
                      'def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=',
                      '  NPRLMP1.%s %s %s (by decide +kernel)' % (('T2M.pieceMP5kT43T2' if U4 is None else 'T2M.pieceMP5kU43T2') if SCL is None else ('M3.pieceMP5kT43M3' if U4 is None else 'M3.pieceMP5kU43M3'), CO, B6),
                      '    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)' if U4 is None else '    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)',
                      '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) LNg LDg (by decide +kernel)',
                      '    (by decide +kernel) %d (by decide +kernel)%s %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % (KAP, '' if SCL is None else ' M0g M1g (by decide +kernel)', K),
                      '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '',
                      'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    open(os.path.join(base, 'Piece.lean'), 'w').write('\n'.join(L).replace('\ndef ', '\nnoncomputable def '))
    rep['modules'] = ['%s.UD' % mod] + ['%s.B%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]
    json.dump(rep, open(os.path.join(os.environ.get('EMITJSON_DIR', outdir), 'emit_%s.json' % mod), 'w'), indent=1)
    print('EMITTED %s: K %d U %s R %.3g spread %.3g pairs %s mask %s modules %d' % (mod, K, 'aff' if U4 is None else 'u4 BR %.3g BI %.3g ell %.2f' % (BR, BI, max(rep['U']['ell'])), R, spread, how, rep['mask'], len(rep['modules'])))


if __name__ == '__main__':
    {'recs': mode_recs, 'emit': mode_emit}[sys.argv[1]](sys.argv[2:])

#!/usr/bin/env python3
"""npamh_emit_b2_v1.py: records and Lean texts of the cells near the pole of one chart (modes recs, emit).
Twelve of the 120 roots pass near a pole of their coordinates there. For these roots the program uses the chart v = 1 / z4, zeta5 = z5 / z4,
zeta6 = z6 / z4, z2 = a2 + v^2 w2, z3 = a3 + v^2 w3 when the plain coordinates fail; the other 108 are treated as in npamh_emit_v5c.py."""
import sys
import os
import json
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import numpy as np  # noqa: E402
import npa_kt4_core_v1 as C4  # noqa: E402
import npamh_emit_v5c as E5  # noqa: E402

G = C4.G
EM = E5.EM
SC = E5.SC
WALL = {'PNeP': {22, 23, 28, 29, 38, 39}, 'PNf': {48, 49, 50, 51, 52, 53}}
AB = {'PNeP': (0, -1), 'PNf': (1, -1)}
KEYS7 = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf', 'PNeP_B2QR', 'PNf_B2QR']
BASE5 = [0, 1, 2, 3, 4, 2, 4]
MENU8 = E5.MENU8


def vpow(t, k):
    for _ in range(k):
        t = ['mul', t, ['var', 7]]
    return t


def vpowC(t, k):
    for _ in range(k):
        t = ['mul', ['conj', ['var', 7]], t]
    return t


def homS(t, a2, a3):
    """EXACT mirror of NPAMH1.BNR.homS: returns ((d, dc), CE)"""
    op = t[0]
    if op == 'cst':
        return (0, 0), t
    if op == 'var':
        k = int(t[1])
        if k == 5:
            return (0, 0), ['add', ['cst', a2 * SC, 0], ['mul', ['mul', ['var', 7], ['var', 7]], ['var', 5]]]
        if k == 6:
            return (0, 0), ['add', ['cst', a3 * SC, 0], ['mul', ['mul', ['var', 7], ['var', 7]], ['var', 6]]]
        if k == 7:
            return (1, 0), ['cst', SC, 0]
        if k in (8, 9):
            return (1, 0), ['var', k]
        return (0, 0), ['var', k]
    if op == 'neg':
        dd, a = homS(t[1], a2, a3)
        return dd, ['neg', a]
    if op == 'conj':
        (d, dc), a = homS(t[1], a2, a3)
        return (dc, d), ['conj', a]
    if op == 'mul':
        (da, dca), a = homS(t[1], a2, a3)
        (db, dcb), b = homS(t[2], a2, a3)
        return (da + db, dca + dcb), ['mul', a, b]
    if op in ('add', 'sub'):
        (da, dca), a = homS(t[1], a2, a3)
        (db, dcb), b = homS(t[2], a2, a3)
        D, Dc = max(da, db), max(dca, dcb)
        return (D, Dc), [op, vpowC(vpow(a, D - da), Dc - dca), vpowC(vpow(b, D - db), Dc - dcb)]
    raise ValueError(op)


def homKill(t, a2, a3):
    """EXACT mirror of NPAMH1.BNR.homKill"""
    (d, dc), h = homS(t, a2, a3)
    M = max(d, dc)
    return vpowC(vpow(h, M - d), M - dc)


def b2_spec(TR, red_pnep, red_pnf, base_key):
    a2, a3 = AB[base_key]
    rd = red_pnep if base_key == 'PNeP' else red_pnf
    rows = []
    for i, r in enumerate(TR['kinds'][base_key]['rows']):
        rows.append(rd[str(i)]['ce'] if i in (2, 3, 4) else homS(r, a2, a3)[1])
    kills = {kid: homKill(ke, a2, a3) for kid, ke in TR['kinds'][base_key]['kills'].items()}
    return {'rows': rows, 'kills': kills, 'ex': homS(TR['kinds'][base_key]['ex'], a2, a3)[1],
            'ey': homS(TR['kinds'][base_key]['ey'], a2, a3)[1], 'eL': ['var', 7]}


def spec7(TR, IT, rp, rf, key):
    if key == 'PNa':
        return IT['kinds']['PNa']
    if key == 'PNeP_B2QR':
        return b2_spec(TR, rp, rf, 'PNeP')
    if key == 'PNf_B2QR':
        return b2_spec(TR, rp, rf, 'PNf')
    return TR['kinds'][key]


def box3_of(key, w0, w1, q0, q1, t0, t1):
    BA, BB = EM.boxes(w0, w1, q0, q1, t0, t1)
    return BB if key in ('PNf', 'PNf_B2QR') else BA


def par_of(key, w, q, t):
    return np.array([w ** 2, q ** 2, t] if key in ('PNf', 'PNf_B2QR') else [w ** 6, q ** 6, t])


def build_one(sp, key, idx, zeta, w0, w1, q0, q1, t0, t1, is_b2=False):
    t0s = time.time()
    R = C4.build(sp, key, zeta, box3_of(key, w0, w1, q0, q1, t0, t1), {}, want_kills=False)
    ok, ell_worst = bool(R['ok_ellOK4']), R['ell_worst']
    if ok:
        ct = E5.CN.canon_tune(R['D'], sp['rows'], R['Q'])
        ok, ell_worst = bool(ct['ok']), ct['worst']
        R['D']['rR'], R['D']['rI'], R['ell'] = ct['rR'], ct['rI'], ct['ell']
    kc, kmgn, nzx, nzy, nzL, rr, rok = None, None, False, False, False, None, False
    if ok:
        D = R['D']
        Q = [E5.to_tuple(q) for q in R['Q']]
        kord = sorted(MENU8, key=lambda kid: (E5.nodes(E5.to_tuple(sp['kills'][kid])), MENU8.index(kid)))
        for kid in kord:
            pk, mg = E5.posT4(D, E5.sh_tree(E5.to_tuple(sp['kills'][kid]), Q))
            if pk:
                kc, kmgn = MENU8.index(kid), mg
                break
        nzx = bool(E5.nzT4(D, E5.sh_tree(E5.to_tuple(sp['ex']), Q)))
        nzy = bool(E5.nzT4(D, E5.sh_tree(E5.to_tuple(sp['ey']), Q)))
        eL = E5.to_tuple(sp['eL']) if (is_b2 or key == 'PNa') else E5.EONE
        nzL = bool(E5.nzT4(D, E5.sh_tree(eL, Q)))
        rr = EM.rect_of(D, Q)
        if not E5.rect2_ok(D, R['Q'], rr):
            r2 = E5.rect2_of(D, R['Q'])
            rr = [[min(a[0], b[0]), max(a[1], b[1]), min(a[2], b[2]), max(a[3], b[3])] for a, b in zip(rr, r2)]
        rok = bool(E5.rect2_ok(D, R['Q'], rr))
    good = bool(ok and (kc is not None) and nzx and nzy and nzL and rok)
    out = {'key': key, 'idx': idx, 'ok': ok, 'ell_worst': ell_worst, 'kc': kc, 'kill': MENU8[kc] if kc is not None else None,
           'margin': kmgn, 'nz': [nzx, nzy, nzL], 'rect_ok': rok, 'good': good, 'secs': round(time.time() - t0s, 1),
           'D': R['D'], 'Q': R['Q'], 'ell': R['ell'], 'rect': rr, 'box': [str(x) for x in (w0, w1, q0, q1, t0, t1)]}
    return out


QT, WS = int(os.environ.get('QT_STEPS', '150')), int(os.environ.get('W_STEPS', '60'))     # steps in q and t, then in w, from the start point; the first cells were made with 30 and 30

def mode_recs(a):
    E5.set_cross()
    E5.set_canon()
    E5.set_rect2()
    gen, invf, rp_f, rf_f, seedm = a[:5]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[5:11]]
    key, outf = a[11], a[12]
    TR, IT = json.load(open(gen)), json.load(open(invf))
    rp, rf = json.load(open(rp_f)), json.load(open(rf_f))
    SM = json.load(open(seedm))
    sw, sq, st = [float(Fr(x)) for x in SM['target_wqt']]
    wc, qc, tc = [float((x + y) / 2) for x, y in ((w0, w1), (q0, q1), (t0, t1))]
    Kp = G.Kind({'rows': TR['kinds'][key]['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {})
    sp_b2 = b2_spec(TR, rp, rf, key) if key in AB else None
    Kc = G.Kind({'rows': sp_b2['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {}) if sp_b2 else None
    sp_pl = IT['kinds']['PNa'] if key == 'PNa' else TR['kinds'][key]

    recs, ncls, ngood = [], 0, 0
    for sd in SM['seeds']:
        if sd['key'] != key:
            continue
        ncls += 1
        idx = sd['idx']
        z = np.array([complex(float(x), float(y)) for x, y in sd['zeta']])
        ok = True
        for s in range(1, QT + 1):
            z, ok = Kp.newton(par_of(key, sw, sq + (qc - sq) * s / QT, st + (tc - st) * s / QT), z, 60)
            if not ok:
                break
        is_wall = key in WALL and idx in WALL[key]
        if is_wall:
            wjoin = min(wc, 0.885)
            for s in range(1, WS + 1):
                z, ok = Kp.newton(par_of(key, sw + (wjoin - sw) * s / WS, qc, tc), z, 60)
                if not ok:
                    break
            assert ok, ('plain move failed', key, idx)
            a2, a3 = AB[key]
            vv = 1 / z[4]
            y = np.array([z[0], z[1], (z[2] - a2) / vv ** 2, (z[3] - a3) / vv ** 2, vv, z[5] / z[4], z[6] / z[4]])
            y, ok = Kc.newton(par_of(key, wjoin, qc, tc), y, 60)
            nst = max(20, int(abs(wc - wjoin) / 1e-4))
            prev = []
            for s in range(1, nst + 1):
                w = wjoin + (wc - wjoin) * s / nst
                yg = prev[-1][1] + (prev[-1][1] - prev[-2][1]) if len(prev) >= 2 else (prev[-1][1] if prev else y)
                y, ok = Kc.newton(par_of(key, w, qc, tc), yg, 60)
                if not ok:
                    break
                prev.append((w, y))
            assert ok, ('B2QR cont failed', key, idx)
            zeta = [[repr(float(v.real)), repr(float(v.imag))] for v in y]
            rec = build_one(sp_b2, key + '_B2QR', idx, zeta, w0, w1, q0, q1, t0, t1, is_b2=True)
            recs.append(rec)
            if rec['good']:
                ngood += 1
            print('class %d (B2QR) ok %s ell %.3f kill %s nz %s rect %s good %s secs %.1f' % (
                idx, rec['ok'], rec['ell_worst'], rec['kill'], rec['nz'], rec['rect_ok'], rec['good'], rec['secs']))
        else:
            for s in range(1, WS + 1):
                z, ok = Kp.newton(par_of(key, sw + (wc - sw) * s / WS, qc, tc), z, 60)
                if not ok:
                    break
            assert ok, ('plain w move failed', key, idx)
            z_use = np.array([z[0], z[1], 1 / z[2], 1 / z[3], z[4], z[5], z[6]]) if key == 'PNa' else z
            zeta = [[repr(float(v.real)), repr(float(v.imag))] for v in z_use]
            rec = build_one(sp_pl, key, idx, zeta, w0, w1, q0, q1, t0, t1, is_b2=False)
            recs.append(rec)
            if rec['good']:
                ngood += 1
            print('class %d ok %s ell %.3f kill %s nz %s rect %s good %s secs %.1f' % (
                idx, rec['ok'], rec['ell_worst'], rec['kill'], rec['nz'], rec['rect_ok'], rec['good'], rec['secs']))
        sys.stdout.flush()
    with open(outf, 'w') as fp:
        for r in recs:
            fp.write(json.dumps(r) + '\n')
    print('DONE %s good %d / %d (total recs %d)' % (key, ngood, ncls, len(recs)))


def maxNsqR(R, c):
    a = R[c]
    return max(a[0] * a[0], a[1] * a[1]) + max(a[2] * a[2], a[3] * a[3])


def prod4_ok(RA, RB, hn, hd):
    return maxNsqR(RA, 4) * maxNsqR(RB, 4) * (hn * hn) < (hd * hd) * (SC ** 4)


def mode_emit(a):
    gen, invf, rp_f, rf_f = a[:4]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[4:10]]
    outdir, mod, rmin, batch = a[10], a[11], float(a[12]), int(a[13])
    rec_files = a[14:]
    E5.set_cross()
    E5.set_canon()
    E5.set_rect2()
    E5.set_u4()
    E5.set_crossL()
    E5.set_ysign()
    TR, IT = json.load(open(gen)), json.load(open(invf))
    rp, rf = json.load(open(rp_f)), json.load(open(rf_f))
    recs = []
    for f in rec_files:
        for ln in open(f):
            if ln.strip():
                recs.append(json.loads(ln))
    assert all(r['good'] for r in recs), 'some input records are not good'
    recs.sort(key=lambda r: (KEYS7.index(r['key']), r['idx']))
    K = len(recs)
    assert K >= 120, K
    tags = [KEYS7.index(r['key']) for r in recs]
    tags5 = [BASE5[t] for t in tags]

    # ---- Order-4 U tube (uses base5 tags: slots 0,1 unchanged by B2QR!)
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc, h = [], []
    for t in range(3):
        lo_i = (lo[t].numerator * SC) // lo[t].denominator
        hi_i = (hi[t].numerator * SC + hi[t].denominator - 1) // hi[t].denominator
        pc.append((lo_i + hi_i) // 2)
        h.append((hi_i - lo_i + 1) // 2 + 4)
    W = complex(recs[0]['D']['cR'][0], recs[0]['D']['cI'][0]) / SC
    # patch router_of temporarily for _B2QR keys (same family as base key!)
    old_famb = E5.FAMB
    E5.FAMB = {'PNf', 'PNf_B2QR'}
    D4U, CS4, ELL4, aU, info4 = E5.u4_record(lo, hi, pc, h, W, recs, tags5, rmin)
    E5.FAMB = old_famb

    # ---- Tie & pair constants
    LN = 2 ** 20
    E5._TC[0] = [LN] * 6
    E5._TC[1] = [int(Fr(LN) / (E5.E3.zbound(Fr(0), w1, e1) * E5.E3.zbound(q0, q1, e2) * E5.E3.zbound(t0, t1, 0))) for e1, e2 in E5.EXQ6]
    E5._TC2[0] = [LN] * 6
    E5._TC2[1] = [int(Fr(LN) / (E5.E3.zbound(w0, w1, -e1) * E5.E3.zbound(q0, q1, -e2) * E5.E3.zbound(t0, t1, 0))) for e1, e2 in E5.EXQ6]
    KAP = (2 * SC * w1.denominator ** 12) // (w1.numerator ** 12)
    ln56 = LN
    ld56 = int(Fr(LN) / ((w1 ** 20) * (q1 ** 8)))
    assert (w1 ** 20) * (q1 ** 8) * ld56 <= ln56 and ld56 >= 1
    w1_6, w0_6 = w1 ** 6, w0 ** 6
    hn1, hd1 = w1_6.numerator, w1_6.denominator
    hn0, hd0 = w0_6.denominator, w0_6.numerator
    assert w1_6 * hd1 <= hn1 and hd0 <= w0_6 * hn0

    # ---- Slot masks per key (minimal slots needed across all 7 keys)
    used = {k: set() for k in range(7)}

    def check_pair(ra, rb, a, b):
        if a < 5 and b < 5:
            m = E5.pairMv(ra, rb, a, b, KAP)
            if m is None:
                return None
            if m == 'rect':
                for c in range(7):
                    if (a == b or EM.commQ(a, b, c)) and EM.sepC(ra, rb, c, False):
                        used[a].add(c); used[b].add(c); break
                for c in range(7):
                    if (a == b or EM.commQ(a, b, c)) and EM.sepC(ra, rb, c, EM.SG[c]):
                        used[a].add(c); used[b].add(c); break
            elif m in ('mag', 'mag2side'):
                c, c2, _ = E5.E3.tieQ(a, b)
                used[a].add(c); used[b].add(c2)
            elif m == 'cross':
                for cc in (4, 5, 6):
                    if E5.crossR(ra, rb, cc, cc):
                        used[a].add(cc); used[b].add(cc); break
            elif m == 'ysign':
                if a == 1:
                    used[a].update((1, 3)); used[b].add(3)
                else:
                    used[a].add(3); used[b].update((1, 3))
            elif m == 'add':
                used[a].add(2); used[b].add(2)
            return m
        if a == b:
            c1 = next((c for c in range(7) if EM.sepC(ra, rb, c, False)), None)
            c2 = next((c for c in range(7) if EM.sepC(ra, rb, c, c == 4)), None)
            if c1 is not None and c2 is not None:
                used[a].add(c1); used[a].add(c2)
                return 'rect_b2'
            return None
        if {a, b} == {5, 6}:
            r5, r6 = (ra, rb) if a == 5 else (rb, ra)
            if EM.magok(r5, r6, 6, 6, False, ln56, ld56):
                used[5].add(6); used[6].add(6)
                return 'mag56_s6'
            if E5.crossR(r5, r6, 5, 5):
                used[5].add(5); used[6].add(5)
                return 'cross56_s5'
            return None
        rb2, rpl, kb2, kpl = (ra, rb, a, b) if a >= 5 else (rb, ra, b, a)
        hn, hd = ((1, 1) if kpl in (2, 3) else (hn1, hd1)) if kb2 == 5 else ((1, 1) if kpl in (0, 1, 4) else (hn0, hd0))
        if prod4_ok(rb2, rpl, hn, hd):
            used[kb2].add(4); used[kpl].add(4)
            return 'prod4'
        return None

    how, badp = {}, []
    for i in range(K):
        for j in range(i + 1, K):
            m = check_pair(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j])
            if m is None:
                badp.append([i, j, recs[i]['key'], recs[j]['key'], recs[i]['idx'], recs[j]['idx']])
            else:
                how[m] = how.get(m, 0) + 1
    if badp:
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:6]))

    def onl(t):
        return '[' + ', '.join('true' if c in used[t] else 'false' for c in range(7)) + ']'

    ql = EM.qlean
    box6 = tuple(ql(x) for x in (w0, w1, q0, q1, t0, t1))
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    CERT, ELLPP, POS = E5.CERT, E5.ELLPP, E5.POS
    KF = 'NPAMH1.BNR.kfQI2B'

    # ---- UD.lean
    L = ['import NPAMH1.PieceNRB2V1', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', 'import NPTL1.CertO43EV1', 'import O3P1.TM4.U4ProvV1',
         '', EM.HDR, '/-! # %s.UD (npaMMHi1 npamh_emit_b2_v1): order-4 U tube of the route (c) mixed piece -/' % mod, '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
         'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join('⟨%d, %d, %d, %d, %d⟩' % m for m in CS4),
         'def cs : List NPAMMF1.CU4.Mono := csL', '',
         'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '',
         'def u4pcL : List Int := %s' % EM.ilist(D4U['pc']), 'def u4hL : List Int := %s' % EM.ilist(D4U['h']),
         'def u4VL : List (List Int) := %s' % EM.ilist2(D4U['V']), 'def u4YL : List (List Int) := %s' % EM.ilist2(D4U['Y']),
         'def u4Y1L : List (List (List Int)) := %s' % EM.ilist3(D4U['Y1']), '',
         'def D4 : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shU cs) NPAMM1.FNR.FUQ,',
         '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,',
         '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (EM.ilist(D4U['cR']), EM.ilist(D4U['cI'])),
         '    V := fun a t => (u4VL.getD a []).getD t 0,',
         '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (EM.ilist(D4U['rR']), EM.ilist(D4U['rI'])),
         '    Y := fun a c => (u4YL.getD a []).getD c 0,',
         '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '',
         'def ellL : List Int := %s' % EM.ilist(ELL4), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
         'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '',
         'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,',
         '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal D4.pc cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal D4.pc cs q) →',
         '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →',
         '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=',
         '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl NPAMM1.FNR.FUQ (NPAMMF1.CU4.PcVal D4.pc cs)',
         '    (NPAMMF1.CU4.hsub_U4 D4 cs NPAMM1.FNR.FUQ rfl rfl rfl)', '',
         'noncomputable def aU : Int := %d' % aU, '', 'end %s' % mod, '']
    open(os.path.join(base, 'UD.lean'), 'w').write('\n'.join(L).replace('\ndef ', '\nnoncomputable def '))

    # ---- B*.lean
    nb = (K + batch - 1) // batch
    specs_cache = {k: spec7(TR, IT, rp, rf, k) for k in KEYS7}
    for b in range(nb):
        L = ['import %s.UD' % mod, '', EM.HDR, '/-! # %s.B%d (npaMMHi1 npamh_emit_b2_v1): records %d .. %d -/' % (mod, b, b * batch, min(K, (b + 1) * batch) - 1), '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            r = recs[i]
            D = EM.d3_of(r['D'])
            a_ = tags[i]
            a5 = BASE5[a_]
            kc = r['kc']
            sp = specs_cache[r['key']]
            rows, kill, rr = sp['rows'], sp['kills'][MENU8[kc]], r['rect']
            L += ['namespace %s.R%03d' % (mod, i), '', 'open HA1.GK CHTail.GK %s' % mod, '', 'noncomputable section', '',
                  'abbrev kfR := %s ⟨%d, by decide⟩' % (KF, a_), '']
            for j, q in enumerate(r['Q']):
                L.append('def Q%d : CE := %s' % (j, EM.ce_lean(q)))
            L += ['def QL : List CE := [Q0, Q1, Q2, Q3, Q4, Q5, Q6]', 'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)', '',
                  'def pcL : List Int := %s' % EM.ilist(D['pc']), 'def hL : List Int := %s' % EM.ilist(D['h']),
                  'def cRL : List Int := %s' % EM.ilist(D['cR']), 'def cIL : List Int := %s' % EM.ilist(D['cI']),
                  'def VL : List (List Int) := %s' % EM.ilist2(D['V']), 'def rRL : List Int := %s' % EM.ilist(D['rR']),
                  'def rIL : List Int := %s' % EM.ilist(D['rI']), 'def YL : List (List Int) := %s' % EM.ilist2(D['Y']),
                  'def Y1L : List (List (List Int)) := %s' % EM.ilist3(D['Y1']), '',
                  'def FL : List CE := [%s]' % ',\n  '.join(EM.ce_lean_sh(C4.to_tuple(t)) for t in rows), '',
                  'def D : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0),',
                  '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,',
                  '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,', '    V := fun a t => (VL.getD a []).getD t 0,',
                  '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,', '    Y := fun a c => (YL.getD a []).getD c 0,',
                  '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0 }', '',
                  'def ellL : List Int := %s' % EM.ilist(r['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
                  'def rlL : List Int := %s' % EM.ilist([x[0] for x in rr]), 'def rhL : List Int := %s' % EM.ilist([x[1] for x in rr]),
                  'def ilL : List Int := %s' % EM.ilist([x[2] for x in rr]), 'def ihL : List Int := %s' % EM.ilist([x[3] for x in rr]),
                  'def onL : List Bool := %s' % onl(a_),
                  'def R : NPTL1.PT2.RectZ :=', '  ⟨fun c => onL.getD c false, fun c => rlL.getD c 0, fun c => rhL.getD c 0,',
                  '   fun c => ilL.getD c 0, fun c => ihL.getD c 0⟩', '', 'def KILL : CE := %s' % EM.ce_lean_sh(C4.to_tuple(kill)), '',
                  'theorem kfR_k : kfR.k = 3 := rfl', 'theorem kfR_n : kfR.kd.n = 7 := rfl', '',
                  'theorem cok : ∃ e : Nat → Int, %s.ok D e = true := by' % CERT,
                  '  refine ⟨ell, ?_⟩', '  rw [%s_ok]' % CERT, '  exact %s D ell (by decide +kernel)' % ELLPP, '',
                  'theorem ckR : kfR.k ≤ 3 := le_of_eq kfR_k', '',
                  'theorem cTs : HRA1.RA.shapeOK D.toKDataA 3 D.pc D.h = true := by decide +kernel', '',
                  'theorem cTn : D.n = kfR.kd.n := by rw [kfR_n]; rfl', '',
                  'theorem cTF : ∀ r < D.n, D.F r = csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.F r) :=',
                  '  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.F r)) (by decide +kernel)', '',
                  'theorem cnz : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ex) = true ∧' % CERT,
                  '    %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.ey) = true := ⟨by decide +kernel, by decide +kernel⟩' % CERT, '',
                  'theorem cnzL : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.eL) = true := by decide +kernel' % CERT, '',
                  'theorem killEq : csubst (NPTL1.PT2.shF 3 7 3 Qs) (kfR.kill %d) = KILL :=' % kc,
                  '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '',
                  'theorem kpos : %s D KILL = true := by decide +kernel' % POS, '',
                  'theorem cP : %s.pos D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) (kfR.kill %d)) = true := by' % (CERT, kc),
                  '  rw [%s_pos, kfR_k, kfR_n, killEq]; exact kpos' % CERT, '',
                  'theorem ok : NPTL1.PT2.RecOK4 %s kfR 3 Qs D.pc D.h %d D := ⟨cok, ckR, cTs, cTn, cTF, cnz, cnzL, cP⟩' % (CERT, kc), '',
                  'theorem cPh : %s.pos D (csubst (NPTL1.PT2.shF 3 7 3 Qs)' % CERT,
                  '    (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨%d, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨%d, by decide⟩) aU)) = true := by decide +kernel' % (a5, a5), '',
                  'theorem rect : HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true := by decide +kernel', '',
                  'theorem qT : NPTL1.PT.qchkK 3 D.pc D.h (NPAMMW1.FNR4.LKQ %s %s %s %s %s %s ⟨%d, by decide⟩)' % (ql(w0), ql(w1), ql(q0), ql(q1), ql(t0), ql(t1), a5),
                  '    (NPAMMW1.FNR4.HKQ %s %s %s %s %s ⟨%d, by decide⟩) = true := by decide +kernel' % (ql(w1), ql(q0), ql(q1), ql(t0), ql(t1), a5), '',
                  'end', '', 'end %s.R%03d' % (mod, i), '']
        open(os.path.join(base, 'B%d.lean' % b), 'w').write('\n'.join(L).replace('\ndef ', '\nnoncomputable def '))

    # ---- Piece.lean
    IJ = '(tagL.getD i 0) (tagL.getD j 0)'
    L = ['\n'.join('import %s.B%d' % (mod, b) for b in range(nb)), '', EM.HDR,
         '/-! # %s.Piece (npaMMHi1 npamh_emit_b2_v1): route (c) mixed piece over w [%s, %s], q [%s, %s], t [%s, %s] -/' % (mod, w0, w1, q0, q1, t0, t1), '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR NPAMH1.BNR NPAMH1.PBL', '', 'noncomputable section', '',
         'def TL : List KDataT := [%s]' % ', '.join('R%03d.D' % i for i in range(K)),
         'def QsL : List (Nat → CE) := [%s]' % ', '.join('R%03d.Qs' % i for i in range(K)),
         'def RL : List NPTL1.PT2.RectZ := [%s]' % ', '.join('R%03d.R' % i for i in range(K)),
         'def tagL : List (Fin 7) := [%s]' % ', '.join(str(t) for t in tags),
         'def kcL : List Nat := [%s]' % ', '.join(str(r['kc']) for r in recs),
         'def T : Fin %d → KDataT := fun i => TL.getD i.val R000.D' % K,
         'def Qs : Fin %d → Nat → CE := fun i => QsL.getD i.val R000.Qs' % K,
         'def R : Fin %d → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R' % K,
         'def tag : Fin %d → Fin 7 := fun i => tagL.getD i.val 0' % K,
         'def kc : Fin %d → Nat := fun i => kcL.getD i.val 0' % K,
         'def cenT : Fin %d → Nat → Int := fun i => (T i).pc' % K,
         'def widT : Fin %d → Nat → Int := fun i => (T i).h' % K, '',
         'theorem okAll : ∀ i : Fin %d, NPTL1.PT2.RecOK4 %s (%s (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i => match i with' % (K, CERT, KF)]
    L += ['  | ⟨%d, _⟩ => R%03d.ok' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cPhAll : ∀ i : Fin %d, %s.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i))' % (K, CERT),
          '    (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K (base5 (tag i))) (NPAMH1.UFN4.eCW4K D4.toKDataA cs (base5 (tag i))) aU)) = true := fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.cPh' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cRAll : ∀ i : Fin %d, HKD.RectP2.rectOK2 (T i) (NPTL1.PT2.shF (%s (tag i)).k (%s (tag i)).kd.n 3 (Qs i)) (%s (tag i)).k (%s (tag i)).kd.n (R i) = true := fun i => match i with' % (K, KF, KF, KF, KF)]
    L += ['  | ⟨%d, _⟩ => R%03d.rect' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK 3 (cenT i) (widT i) (NPAMMW1.FNR4.LKQ %s %s %s %s %s %s (base5 (tag i))) (NPAMMW1.FNR4.HKQ %s %s %s %s %s (base5 (tag i))) = true := fun i => match i with' % ((K,) + box6 + box6[1:])]
    L += ['  | ⟨%d, _⟩ => R%03d.qT' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'def LNL : List Int := %s' % EM.ilist(E5._TC[0]), 'def LDL : List Int := %s' % EM.ilist(E5._TC[1]),
          'def Lf : Nat → Int := fun k => LNL.getD k 0', 'def Df : Nat → Int := fun k => LDL.getD k 0',
          'def LN2L : List Int := %s' % EM.ilist(E5._TC2[0]), 'def LD2L : List Int := %s' % EM.ilist(E5._TC2[1]),
          'def L2f : Nat → Int := fun k => LN2L.getD k 0', 'def D2f : Nat → Int := fun k => LD2L.getD k 0', '',
          'def check (i j : Nat) : Bool :=',
          '  pairM8 (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))',
          '    (commQB %s) (%s (tagL.getD j 0)).sg (%s (tagL.getD j 0)).kd.n' % (IJ, KF, KF),
          '    (tieQ6B Lf Df %d %d %s) (tieQ6rB L2f D2f %s) (crossQLB %s) (ySignQB %s)' % (ln56, ld56, IJ, IJ, IJ, IJ),
          '    (tieAQB %d %s) (prod4QB %d %d %d %d %s)' % (KAP, IJ, hn1, hd1, hn0, hd0, IJ), '',
          'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '',
          '/-- **the route (c) mixed MM NR piece (108 plain/inv + 12 B2QR records, order-4 U)** -/',
          'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=',
          '  NPAMH1.PI2B2.pieceNR5kT43I2B2 %s %s %s %s %s %s %s (by decide +kernel) (by norm_num)' % ((CERT,) + box6),
          '    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)',
          '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
          '    Lf Df (by decide +kernel) (by decide +kernel)',
          '    %d %d (by decide) (by decide +kernel)' % (ln56, ld56),
          '    L2f D2f (by decide +kernel) (by decide +kernel)',
          '    %d (by decide +kernel)' % KAP,
          '    %d %d %d %d (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)' % (hn1, hd1, hn0, hd0),
          '    %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % K,
          '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '',
          'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    open(os.path.join(base, 'Piece.lean'), 'w').write('\n'.join(L).replace('\ndef ', '\nnoncomputable def '))
    rep = {'mod': mod, 'K': K, 'U4': info4, 'pairs': how, 'mask': {KEYS7[t]: sorted(used[t]) for t in range(7)},
           'modules': ['%s.UD' % mod] + ['%s.B%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]}
    json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.split('.')[-1]), 'w'), indent=1)
    print('EMITTED_B2 %s: K %d U R %.3g aU %d pairs %s mask %s' % (mod, K, info4['R'], aU, how, rep['mask']))


if __name__ == '__main__':
    m = sys.argv[1]
    {'recs': mode_recs, 'emit': mode_emit}[m](sys.argv[2:])

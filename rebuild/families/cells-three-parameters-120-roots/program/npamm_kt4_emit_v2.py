#!/usr/bin/env python3
"""npamm_kt4_emit_v2.py: common part of the emitters (loaded as a module): tables of tests, comparison of pairs of roots, rectangles, Lean text of
numbers and trees. It has modes of its own for another family of cells, which this folder does not use."""
import os
import sys
import json
import math
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import npa_kt4_core_v1 as C4  # noqa: E402
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import kt4_ct4p_v1 as CT  # noqa: E402
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import npa_emit_piece_v3 as E3  # noqa: E402
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import kt43c_twin_v2 as KC  # noqa: E402

SC = 2 ** 80
TM = CT.T2
GA = E3.GA
UTB = E3.UTB
KEYS = ["PNa", "PNb", "PNeP", "PNeM", "PNf"]
MENU8 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "TKp", "TKm"]
# v2: kill SEARCH order per key, cheapest shifted tree first (pilot cell, py/kill_cost_v1.py: mean shifted nodes 32176 -> 17508,
# python posT4 time -35%); the Lean index kc stays the MENU8 index of the chosen kill.
KORDER = {
    'PNa': ["T3rep", "T3rem", "T2p", "T2m", "TKp", "T3ab", "TKm", "S"],
    'PNb': ["T3rep", "T3rem", "TKp", "T3ab", "TKm", "T2p", "T2m", "S"],
    'PNeP': ["T3rep", "T3rem", "TKp", "T3ab", "TKm", "T2p", "T2m", "S"],
    'PNeM': ["T3rep", "T3rem", "TKp", "T3ab", "TKm", "T2p", "T2m", "S"],
    'PNf': ["T3rep", "T3rem", "T2p", "T2m", "T3ab", "TKm", "TKp", "S"],
}
assert all(sorted(v) == sorted(MENU8) for v in KORDER.values())
SG = [False, False, False, False, True, True, True]
ET3 = ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))
D2 = 2 ** 20


def to_tuple(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple(to_tuple(x) for x in e[1:])


LKR = 4   # v2: record parameter count in the LEAN text (4 = padded k = 4 records, 3 = native k = 3 with --k3)


def sh_tree(t, Q):
    """csubst (NPTL1.PT2.shF 3 7 4 Qs) t (Q_j trees read only vars < 3, so csubst (resK 3) Q_j = Q_j).
    v2: python checks always run on the padded D4 records, so this stays at kR = 4."""
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < 3:
            return ('var', v)
        if v < 10:
            return ('add', ('var', 4 + (v - 3)), Q[v - 3])
        return ('cst', 0, 0)
    if op == 'cst':
        return t
    if op in ('add', 'sub', 'mul'):
        return (op, sh_tree(t[1], Q), sh_tree(t[2], Q))
    return (op, sh_tree(t[1], Q))


def d3_of(D):
    """v2 --k3: the native k = 3 record of a padded D4 record"""
    assert D['k'] == 4 and D['pc'][3] == 0 and D['h'][3] == 0, 'D4 dummy parameter not zero'
    E = dict(D)
    E['k'] = 3
    E['pc'] = D['pc'][:3]
    E['h'] = D['h'][:3]
    E['V'] = [row[:3] for row in D['V']]
    E['Y1'] = D['Y1'][:3]
    return E


def canon_ell(D4, Q, rows):
    """v2 --canonE: ell of the canonical merge-once engine (HKD.P43C.KTE, ellOK4E) on the native k = 3 record of D4, twin kt43c_twin_v2 (its ell_cend: rows evaluated plain, one merge after the YF4 sum); ok iff ell < rad. Returns (ell list of 2n ints, ok, worst ell / rad)."""
    Qt = [KC.tup(q) for q in Q]
    n = D4['n']
    F = [KC.sh3q(KC.tup(r), Qt) for r in rows]
    D3 = {'k': 3, 'n': n, 'F': F, 'pc': D4['pc'][:3], 'h': D4['h'][:3], 'cR': D4['cR'], 'cI': D4['cI'],
          'V': [row[:3] for row in D4['V']], 'rR': D4['rR'], 'rI': D4['rI'], 'Y': D4['Y'], 'Y1': D4['Y1'][:3]}
    slopes = [[KC.GA.slope3(D3['F'][i], 3 + j, 3 + n) for j in range(n)] for i in range(n)]
    _, Mm = KC.T2.parts(D3, slopes)
    rq = KC.rowq(D3, Mm, True, rows_canon=False)
    ell = [KC.cdiv(x, KC.SC) for x in rq]
    r = list(D4['rR']) + list(D4['rI'])
    return ell, all(ell[a] < r[a] for a in range(2 * n)), max(ell[a] / max(r[a], 1) for a in range(2 * n))


def canone_guard():
    """not used in this folder"""
    raise SystemExit('--canonE belongs to another family')


def envX(D):
    k, n = D['k'], D['n']

    def env(t):
        if t < k:
            return ((D['pc'][t], [SC if s == t else 0 for s in range(k)], {}, 0), (0, [0] * k, {}, 0))
        if t < k + n:
            j = t - k
            return ((D['cR'][j], list(D['V'][j][:k]), {}, D['rR'][j]), (D['cI'][j], list(D['V'][n + j][:k]), {}, D['rI'][j]))
        return ((0, [0] * k, {}, 0), (0, [0] * k, {}, 0))
    return env


def val4(D, e):
    return CT.cteval4p(D['k'], D['h'], envX(D), e)


def dev(Tm, h):
    return TM.linmag(Tm, h) + TM.quadmag(Tm, h) + Tm[3]


def posT4(D, e):
    h = list(D['h'])
    if not all(x >= 0 for x in h):
        return False, None
    re_, _ = val4(D, e)
    d = dev(re_, h)
    return d < re_[0], (re_[0] - d) / max(abs(re_[0]), 1)


def nzT4(D, e):
    h = list(D['h'])
    if not all(x >= 0 for x in h):
        return False
    re_, im_ = val4(D, e)
    return dev(re_, h) < abs(re_[0]) or dev(im_, h) < abs(im_[0])


def eSi(s):
    return ('cst', 0, SC) if s else ('cst', 0, -SC)


def eRL(c, lo):
    return ('sub', ('var', 3 + c), ('cst', lo, 0))


def eRH(c, hi):
    return ('sub', ('cst', hi, 0), ('var', 3 + c))


def eIL(c, lo):
    return ('mul', eSi(False), ('sub', ('var', 3 + c), ('mul', eSi(True), ('cst', lo, 0))))


def eIH(c, hi):
    return ('mul', eSi(False), ('sub', ('mul', eSi(True), ('cst', hi, 0)), ('var', 3 + c)))


def ePh0TN(cR, cI, vR, vI, pT, a):
    """mirror of NPAMM1.FNR.ePh0T cR cI vR vI pT a = a / SC - |z0 - (c + v (T - pT / SC))|^2 (T = t^3)"""
    cen = ('add', ('cst', cR, cI), ('mul', ('cst', vR, vI), ('sub', ET3, ('cst', pT, 0))))
    d = ('sub', ('var', 3), cen)
    return ('sub', ('cst', a, 0), ('mul', d, ('conj', d)))


def boxes(w0, w1, q0, q1, t0, t1):
    def fl(x):
        return Fr(math.floor(x * D2), D2)

    def ce(x):
        return Fr(math.ceil(x * D2), D2)

    def iv(lo, hi):
        return '%s:%s' % (fl(lo), ce(hi))
    A = ','.join([iv(w0 ** 6, w1 ** 6), iv(q0 ** 6, q1 ** 6), iv(t0, t1)])
    B = ','.join([iv(w0 ** 2, w1 ** 2), iv(q0 ** 2, q1 ** 2), iv(t0, t1)])
    return A, B


def seedtag(w, q, t):
    """production seed rule (cell centre); v2 (12-17): w >= .836 uses w .845 seeds (npa_seeds_v4, all 120 classes converged): S845a / S845b (q .87, T .4 / .8) for q < .9, S845c / S845d (q .93) for q >= .9, split by t at .8326"""
    if w >= 0.836:
        s = ('S845c', 'S845d') if q >= 0.9 else ('S845a', 'S845b')
        return s[0] if t <= 0.8326 else s[1]
    s = ('CD' if q >= 0.9 else 'GH') if w < 0.75 else ('IJ' if q >= 0.9 else 'MN')
    return s[0] if t <= 0.8326 else s[1]


def rect_of(D, Q, pad=8):
    """slot rectangles of the shifted tube (scale SC): TM range of add(var (4 + c), Q_c) widened, then checked by posT4"""
    h = list(D['h'])
    rr = []
    for c in range(7):
        e = ('add', ('var', 4 + c), Q[c])
        re_, im_ = val4(D, e)
        dr, di = dev(re_, h), dev(im_, h)
        mr, mi = max(pad, dr // 1000), max(pad, di // 1000)
        rr.append([re_[0] - dr - mr, re_[0] + dr + mr, im_[0] - di - mi, im_[0] + di + mi])
    return rr


def rect_ok(D, Q, rr):
    for c in range(7):
        lo, hi, il, ih = rr[c]
        for e in (eRL(c, lo), eRH(c, hi), eIL(c, il), eIH(c, ih)):
            if not posT4(D, sh_tree(e, Q))[0]:
                return False
    return True


def mode_recs(a):
    gen, seeddir, slot = a[0], a[1], a[2]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[3:9]]
    key, out = a[9], a[10]
    TR = json.load(open(gen))
    spec = TR['kinds'][key]
    BA, BB = boxes(w0, w1, q0, q1, t0, t1)
    box3 = BB if key == 'PNf' else BA
    wc, qc, tc = float((w0 + w1) / 2), float((q0 + q1) / 2), float((t0 + t1) / 2)
    st = seedtag(wc, qc, tc)
    S = json.load(open(os.path.join(seeddir, 'seedsMM_%s_%s.json' % (slot, st))))
    kills = {kid: to_tuple(spec['kills'][kid]) for kid in MENU8}
    ex, ey = to_tuple(spec['ex']), to_tuple(spec['ey'])
    H = {}
    n = ng = 0
    with open(out, 'w') as fo:
        for s in S['seeds']:
            if s.get('key') != key:
                continue
            n += 1
            t_0 = time.time()
            r = {'key': key, 'idx': s['idx'], 'slot': slot, 'seedtag': st, 'box3': box3,
                 'cell': [str(x) for x in (w0, w1, q0, q1, t0, t1)]}
            rec = C4.build(spec, key, s['zeta'], box3, H, want_kills=False)
            r['ok'] = bool(rec['ok_ellOK4'])
            if CANONE:

                r['ok_plain'] = r['ok']
                try:
                    ellE, okE, worstE = canon_ell(rec['D'], rec['Q'], spec['rows'])
                except Exception:
                    ellE, okE, worstE = None, False, float('inf')
                r['ok'], r['ell_canonE'], r['ell_worst_canonE'] = okE, ellE, worstE
            r['ell_worst'] = rec['ell_worst']
            if r['ok']:
                D = rec['D']
                Q = [to_tuple(q) for q in rec['Q']]
                kc = None
                for kid in KORDER[key]:
                    pk, mg = posT4(D, sh_tree(kills[kid], Q))
                    if pk:
                        kc, r['kill_margin'] = MENU8.index(kid), mg
                        break
                r['kc'] = kc
                r['korder'] = 'cheap1'
                r['nzx'] = nzT4(D, sh_tree(ex, Q))
                r['nzy'] = nzT4(D, sh_tree(ey, Q))
                rr = rect_of(D, Q)
                r['rect_ok'] = rect_ok(D, Q, rr)
                r['rect'] = rr
                r['D'] = D
                r['Q'] = rec['Q']
                r['ell'] = r['ell_canonE'] if CANONE else rec['ell']
                r['engine'] = 'canonE' if CANONE else 'plain'
            r['good'] = bool(r['ok'] and r.get('kc') is not None and r.get('nzx') and r.get('nzy') and r.get('rect_ok'))
            ng += r['good']
            r['secs'] = round(time.time() - t_0, 1)
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print('class %s ok %s kill %s nz %s/%s rect %s good %s secs %s' % (s['idx'], r['ok'], r.get('kc'), r.get('nzx'),
                  r.get('nzy'), r.get('rect_ok'), r['good'], r['secs']) + (' ellE %.4g ellP %s' % (r['ell_worst_canonE'], r['ell_worst']) if CANONE else ''), flush=True)
    print('DONE %s good %d / %d' % (key, ng, n), flush=True)


# ---------------------------------------------------------------- pair checks (mirror of NPAMMW1.PR4.pairM)
def sepC(RA, RB, c, neg):
    a, b = RA[c], RB[c]
    if neg:
        return a[1] < -b[1] or -b[0] < a[0] or a[3] < -b[3] or -b[2] < a[2]
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]


def maxabs2R(R, c):
    """v2 --mag2: mirror of NPAMMW1.PM2.maxabs2R (upper bound of SC^2 |w|^2 on the rectangle)"""
    x = R[c]
    return max(x[0] ** 2, x[1] ** 2) + max(x[2] ** 2, x[3] ** 2)


def minabs2R(R, c):
    """v2 --mag2: mirror of NPAMMW1.PM2.minabs2R (squared axis distances of the rectangle from 0)"""
    x = R[c]
    return max(max(x[0], -x[1]), 0) ** 2 + max(max(x[2], -x[3]), 0) ** 2


def magok(RA, RB, c, c2, rev, ln, ld):
    """the magnitude tie test: NPAMMW1.PR4.magR (L1 / Linf bounds) or, with --mag2, NPAMMW1.PM2.magR2 (squared modulus)"""
    if MAG2:
        if rev:
            return ln * ln * maxabs2R(RB, c2) < ld * ld * minabs2R(RA, c)
        return ln * ln * maxabs2R(RA, c) < ld * ld * minabs2R(RB, c2)
    if rev:
        return ln * maxabsR(RB, c2) < ld * minabsR(RA, c)
    return ln * maxabsR(RA, c) < ld * minabsR(RB, c2)


def maxabsR(R, c):
    x = R[c]
    return max(abs(x[0]), abs(x[1])) + max(abs(x[2]), abs(x[3]))


def minabsR(R, c):
    x = R[c]
    return max(max(max(x[0], -x[1]), 0), max(max(x[2], -x[3]), 0))


def commQ(a, b, c):
    return ((a == 2 and b == 3) or (a == 3 and b == 2)) and 3 <= c <= 6


ALL7 = frozenset(range(7))


def pairM(RA, RB, a, b, ln, ld, kap, S=ALL7, SB=None):
    """mirror of NPAMMW1.PR4.pairM; v2: S (and SB for the second record, default S) = the slots with R.on c = true
    (sepC needs on c on both sides; magR needs on t.c on A and on t.c' on B; addR on slot 2 on both)"""
    SA = S
    SB = S if SB is None else SB
    same = a == b
    p1 = any((same or commQ(a, b, c)) and c in SA and c in SB and sepC(RA, RB, c, False) for c in range(7))
    p2 = any((same or commQ(a, b, c)) and c in SA and c in SB and sepC(RA, RB, c, SG[c]) for c in range(7))
    if p1 and p2:
        return 'rect'
    t = E3.tieQ(a, b)
    if t is not None:
        c, c2, rev = t
        if 0 <= ln and 0 < ld and c in SA and c2 in SB:
            lnp, ldp = TIE6[TIE6K[(a, b)]] if TIE6 else (ln, ld)
            if magok(RA, RB, c, c2, rev, lnp, ldp):
                return 'mag'
    if (a, b) in ((2, 3), (3, 2)) and 2 in SA and 2 in SB and maxabsR(RA, 2) + maxabsR(RB, 2) < kap:
        return 'add'
    return None


def pair_alts(RA, RB, a, b, ln, ld, kap):
    """v2 --kmask: the slot requirements under which pairM(RA, RB) passes, as a list of (mask on A's key, mask on B's key)
    bit masks (an alternative holds iff both masks are inside the keys' on-sets); same tests as pairM with per-key sets"""
    same = a == b
    alts = []
    C1 = [c for c in range(7) if (same or commQ(a, b, c)) and sepC(RA, RB, c, False)]
    C2 = [c for c in range(7) if (same or commQ(a, b, c)) and sepC(RA, RB, c, SG[c])]
    for c in C1:
        for c2 in C2:
            m = (1 << c) | (1 << c2)
            alts.append((m, m))
    t = E3.tieQ(a, b)
    if t is not None:
        c, c2, rev = t
        if 0 <= ln and 0 < ld:
            lnp, ldp = TIE6[TIE6K[(a, b)]] if TIE6 else (ln, ld)
            if magok(RA, RB, c, c2, rev, lnp, ldp):
                alts.append((1 << c, 1 << c2))
    if (a, b) in ((2, 3), (3, 2)) and maxabsR(RA, 2) + maxabsR(RB, 2) < kap:
        alts.append((1 << 2, 1 << 2))
    return frozenset(alts)


def min_kmask(recs, tags, ln, ld, kap):
    """v2 --kmask: per-key on-sets S_a minimising sum_a (records of key a) |S_a| with which every pair passes
    (branch and bound over the 127 nonempty slot sets per key; constraints deduplicated per key pair)"""
    K = len(recs)
    keys = sorted(set(tags))
    cnt = {a: tags.count(a) for a in keys}
    cons = {}
    for i in range(K):
        for j in range(i + 1, K):
            a, b = tags[i], tags[j]
            al = pair_alts(recs[i]['rect'], recs[j]['rect'], a, b, ln, ld, kap)
            assert al, ('pair fails even with all slots', i, j)
            if (a, b) <= (b, a):
                cons.setdefault((a, b), set()).add(al)
            else:
                cons.setdefault((b, a), set()).add(frozenset((mb, ma) for ma, mb in al))

    def ok(a, Sa, b, Sb):
        # constraints of key pair (a, b) with a <= b (a == b: Sa is Sb)
        for al in cons.get((a, b), ()):
            if not any((Sa & ma) == ma and (Sb & mb) == mb for ma, mb in al):
                return False
        return True
    cands = sorted(range(1, 128), key=lambda s: bin(s).count('1'))
    own = {a: [s for s in cands if ok(a, s, a, s)] for a in keys}
    best = [sum(cnt[a] for a in keys) * 7 + 1, None]

    def dfs(k, asg, cost):
        if cost >= best[0]:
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
    assert best[1] is not None
    return {a: frozenset(c for c in range(7) if (best[1][a] >> c) & 1) for a in keys}


def min_mask(recs, tags, ln, ld, kap):
    """v2 --mask: the smallest slot set S (ties broken by the slot list order) with which every pair passes"""
    import itertools
    K = len(recs)
    for size in range(1, 8):
        for S in itertools.combinations(range(7), size):
            Sf = frozenset(S)
            if all(pairM(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], ln, ld, kap, Sf) is not None
                   for i in range(K) for j in range(i + 1, K)):
                return Sf
    return ALL7


# ---------------------------------------------------------------- Lean text
def ce_lean(t):
    op = t[0]
    if op == 'cst':
        return '(CE.cst (%d) (%d))' % (t[1], t[2])
    if op == 'var':
        return '(CE.var %d)' % t[1]
    if op in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (op, ce_lean(t[1]), ce_lean(t[2]))
    return '(CE.%s %s)' % (op, ce_lean(t[1]))


def ce_lean_sh(t):
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < 3:
            return '(CE.var %d)' % v
        if v < 10:
            return '(CE.add (CE.var %d) Q%d)' % (LKR + (v - 3), v - 3)
        return '(CE.cst 0 0)'
    if op == 'cst':
        return '(CE.cst (%d) (%d))' % (t[1], t[2])
    if op in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (op, ce_lean_sh(t[1]), ce_lean_sh(t[2]))
    return '(CE.%s %s)' % (op, ce_lean_sh(t[1]))


def ilist(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'


def ilist2(xss):
    return '[' + ', '.join(ilist(xs) for xs in xss) + ']'


def ilist3(xsss):
    return '[' + ', '.join(ilist2(xss) for xss in xsss) + ']'


def qlean(x):
    x = Fr(x)
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator


HDR = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'


def mode_emit(a):
    gen = a[0]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[1:7]]
    outdir, mod, rmin, batch = a[7], a[8], float(a[9]), int(a[10])
    os.makedirs(outdir, exist_ok=True)   # v2 fix : emit_<P>.json of a PAIRS FAIL went to a missing OUTDIR
    if CANONE:
        print('canonE certificate module:', canone_guard(), flush=True)
    recfiles = a[11:]
    TR = json.load(open(gen))
    recs = []
    for f in recfiles:
        for l in open(f):
            if l.strip():
                recs.append(json.loads(l))
    bad = [(r['key'], r['idx']) for r in recs if not r['good']]
    if bad:
        raise SystemExit('NOT GOOD records: %s' % bad[:10])
    recs.sort(key=lambda r: (KEYS.index(r['key']), r['idx']))
    if CANONE:
        # v2 --canonE: the Lean leaf needs the canonical ell (twin ell_cend); records made without --canonE get it here
        nre = 0
        for r in recs:
            if r.get('engine') != 'canonE':
                ellE, okE, worstE = canon_ell(r['D'], r['Q'], TR['kinds'][r['key']]['rows'])
                if not okE:
                    raise SystemExit('canonE: record %s %s fails the canonical check (worst %.3g)' % (r['key'], r['idx'], worstE))
                r['ell'], r['ell_worst_canonE'], r['engine'] = ellE, worstE, 'canonE'
                nre += 1
        print('canonE: canonical ell recomputed for %d / %d records' % (nre, len(recs)), flush=True)
    if REKILL:
        # v2 --rekill: re-choose each record's kill in the cheap-first KORDER (records made with the v1 MENU8 search order)
        nchg = 0
        for r in recs:
            spec = TR['kinds'][r['key']]
            Q = [to_tuple(q) for q in r['Q']]
            for kid in KORDER[r['key']]:
                if posT4(r['D'], sh_tree(to_tuple(spec['kills'][kid]), Q))[0]:
                    nchg += MENU8.index(kid) != r['kc']
                    r['kc'] = MENU8.index(kid)
                    break
            else:
                raise SystemExit('rekill: no kill passes %s %s' % (r['key'], r['idx']))
        print('REKILL changed %d / %d kills' % (nchg, len(recs)), flush=True)
    K = len(recs)
    tags = [KEYS.index(r['key']) for r in recs]
    rep = {'mod': mod, 'box': [str(x) for x in (w0, w1, q0, q1, t0, t1)], 'K': K,
           'counts': {k: sum(1 for r in recs if r['key'] == k) for k in KEYS}, 'version': 'kt4mm1'}
    assert K >= 120, rep
    # ---- T-affine U over the router box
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
    W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC
    for _ in range(80):
        f, df = UTB.poly_val(True, sm, rm, Tm, W, -1, -1)
        dW = -f / df
        W += dW
        if abs(dW) < 1e-18 * max(1, abs(W)):
            break
    f, df = UTB.poly_val(True, sm, rm, Tm, W, -1, -1)
    g = 1 / df
    cRU, cIU = int(round(W.real * SC)), int(round(W.imag * SC))
    dT = 1e-6
    fp, _ = UTB.poly_val(True, sm, rm, Tm + dT, W, -1, -1)
    fm, _ = UTB.poly_val(True, sm, rm, Tm - dT, W, -1, -1)
    vW = -((fp - fm) / (2 * dT)) / df
    vRU, vIU = int(round(vW.real * SC)), int(round(vW.imag * SC))
    spread = 0.0
    for r in recs:
        x = r['rect'][0]
        tcr = r['D']['pc'][2] / SC
        cen = W + vW * (tcr ** 3 - Tm)
        for zr in (x[0], x[1]):
            for zi in (x[2], x[3]):
                spread = max(spread, abs(complex(zr, zi) / SC - cen))
    R = max(spread * 1.5, rmin, 1e-12)
    U, aU = None, None
    for it in range(40):
        Rr = int(R * SC)
        aU = (Rr * Rr) // SC
        Dd = dict(k=3, n=1, F=[UTB.rowN2(False, False)], pc=pc, h=h, cR=[cRU], cI=[cIU], V=[[0, 0, vRU], [0, 0, vIU]], rR=[Rr],
                  rI=[Rr], Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
        e = ePh0TN(cRU, cIU, vRU, vIU, pc[2], aU)
        if all(posT4(r['D'], sh_tree(e, [to_tuple(q) for q in r['Q']]))[0] for r in recs):
            okU, worstU, _ = GA.kcheckA(Dd)
            rep.setdefault('utry', []).append([R, bool(okU), worstU])
            if okU:
                U = Dd
                break
        R *= 1.25
    assert U is not None, ('no U radius passes the shifted disc tests + kcheckA', rep.get('utry'))
    rep['U'] = {'W': [W.real, W.imag], 'dWdT': [vW.real, vW.imag], 'R': R, 'aU': aU, 'pc': pc, 'h': h, 'spread': spread}
    # ---- pairs
    # v2 (12-17): rational tie constant LD / LN just under the hBt bound 1 / max_e zbound(...) (v1 used LN = 1, LD = floor(1 / w1^6):
    # at w1 = 49/64 that is 4 instead of 4.96, and 120 PNe-PNf pairs of K23 q0 t0 failed with tie ratios 4.007-4.410)
    MXB = max(E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0) for e1, e2 in E3.EXQ)
    LN = 2 ** 20
    LD = int(Fr(LN) / MXB)
    assert LD >= 1 and all(E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0) * LD <= LN for e1, e2 in E3.EXQ)
    # v2 --tie6: one tie constant pair per monomial , each just under its own hB6 bound
    TIE6.clear()
    if TIE6ON:
        for k, (e1, e2) in enumerate(E3.EXQ):
            Mk = E3.zbound(Fr(0), w1, e1) * E3.zbound(q0, q1, e2) * E3.zbound(t0, t1, 0)
            Dk = int(Fr(2 ** 20) / Mk)
            assert Dk >= 1 and Mk * Dk <= 2 ** 20
            TIE6[k] = (2 ** 20, Dk)
        rep['tie6'] = [[TIE6[k][0], TIE6[k][1]] for k in range(6)]
    KAP = (2 * SC * w1.denominator ** 12) // (w1.numerator ** 12)
    assert Fr(KAP) * w1 ** 12 <= 2 * SC
    badp, how = [], {}
    for i in range(K):
        for j in range(i + 1, K):
            m = pairM(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], LN, LD, KAP)
            if m is None:
                badp.append([i, j, recs[i]['key'], recs[j]['key'], recs[i]['idx'], recs[j]['idx']])
            else:
                how[m] = how.get(m, 0) + 1
    rep['pairs'] = how
    rep['bad_pairs'] = badp
    if badp:
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.split('.')[-1]), 'w'), indent=1)
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:5]))
    # ---- v2: slot mask (rectangle slots the pair checks need) and the native k = 3 forms
    S = ALL7
    SK = {a: ALL7 for a in set(tags)}
    if MASK:
        S = min_mask(recs, tags, LN, LD, KAP)
        SK = {a: S for a in set(tags)}
    if KMASK:
        SK = min_kmask(recs, tags, LN, LD, KAP)
    if MASK or KMASK:
        how = {}
        for i in range(K):
            for j in range(i + 1, K):
                m = pairM(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], LN, LD, KAP, SK[tags[i]], SK[tags[j]])
                assert m is not None, ('mask fails pair', i, j)
                how[m] = how.get(m, 0) + 1
        rep['pairs_mask'] = how
    rep['mask'] = {KEYS[a]: sorted(SK[a]) for a in sorted(SK)}
    rep['rect_trees_per_piece'] = 4 * sum(len(SK[a]) for a in tags)
    rep['k3'] = K3
    rep['version'] = 'kt4mm2' + ('k3' if K3 else '') + ('m' if MASK else '') + ('km' if KMASK else '')
    KRL = 3 if K3 else 4
    CERT = CANONE_CERT if CANONE else ('NPTL1.CO43.certO43' if K3 else 'NPTL1.CO4.certO4')
    ELLPP = 'HKD.P43C.ellOK4E_of_ellOK4PPE' if CANONE else ('HKD.P43.ellOK4_of_ellOK4PP' if K3 else 'O3P1.PK4.ellOK4_of_ellOK4PP')
    POS = 'HKD.T43K.posT43' if K3 else 'HKD.T4K.posT4'
    ROWIMP = ('HKD.P43C.KTE\nimport ' + CANONE_CERT_MOD) if CANONE else ('HKD.P43.Row' if K3 else 'O3P1.PK4.Row')
    PIECEMOD = 'NPAMMW1.PieceNR5K3CV1' if CANONE else ('NPAMMW1.PieceNR5KT43T6V1' if TIE6ON else (('NPAMMW1.PieceNR5KT43M2V1' if MAG2 else 'NPAMMW1.PieceNR5KT43V1') if K3 else 'NPAMMW1.PieceNR5KT4V1'))
    PIECEFN = (('NPAMMW1.FNR3C.pieceNR5k3m2tC ' if TIE6ON else 'NPAMMW1.FNR3C.pieceNR5k3m2C ') + CANONE_CERT) if CANONE else ('NPAMMW1.FNR43T6.pieceNR5kT43m2t' if TIE6ON else (('NPAMMW1.FNR43M2.pieceNR5kT43m2' if MAG2 else 'NPAMMW1.FNR43.pieceNR5kT43') if K3 else 'NPAMMW1.FNR4.pieceNR5kT4'))
    PAIRFN = 'NPAMMW1.PM2.pairM2' if MAG2 else 'NPAMMW1.PR4.pairM'
    def onl(a):
        return '[%s]' % ', '.join('true' if c in SK[a] else 'false' for c in range(7))

    def lk(x, wrap):
        return '(NPAMMW1.FNR4.ext3 %s)' % x if wrap else x
    # ---- Lean: UD
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    L = ['import %s' % PIECEMOD, 'import NPTL1.CEEqV1', 'import %s' % ROWIMP, '', HDR,
         '/-! # %s.UD (npamm_kt4_emit_v2): the T-affine phase-free U tube of the KT4 MM piece -/' % mod, '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv', '',
         'noncomputable def U : HA1.GK.KDataA where', '  k := 3', '  n := 1', '  F := fun _ => NPAMM1.FNR.FUQ',
         '  pc := fun t => (%s : List Int).getD t 0' % ilist(pc), '  h := fun t => (%s : List Int).getD t 0' % ilist(h),
         '  cR := fun j => (%s : List Int).getD j 0' % ilist([cRU]), '  cI := fun j => (%s : List Int).getD j 0' % ilist([cIU]),
         '  V := fun a t => ((%s : List (List Int)).getD a []).getD t 0' % ilist2([[0, 0, vRU], [0, 0, vIU]]),
         '  rR := fun j => (%s : List Int).getD j 0' % ilist([U['rR'][0]]), '  rI := fun j => (%s : List Int).getD j 0' % ilist([U['rI'][0]]),
         '  Y := fun a c => ((%s : List (List Int)).getD a []).getD c 0' % ilist2(U['Y']), '',
         'theorem U_ok : U.kcheckA = true := by decide +kernel', '', 'noncomputable def aU : Int := %d' % aU, '',
         'end %s' % mod, '']
    open(os.path.join(base, 'UD.lean'), 'w').write('\n'.join(L))
    # ---- Lean: record batches
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import %s.UD' % mod, '', HDR,
             '/-! # %s.B%d (npamm_kt4_emit_v2): KT4 records %d .. %d (MM label, order-4 checks on %s, rectangle slots %s) -/' % (
                 mod, b, b * batch, min(K, (b + 1) * batch) - 1, CERT, rep["mask"]), '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            r = recs[i]
            D = d3_of(r['D']) if K3 else r['D']
            a_ = tags[i]
            kc = r['kc']
            rows = TR['kinds'][r['key']]['rows']
            kill = TR['kinds'][r['key']]['kills'][MENU8[kc]]
            rr = r['rect']
            L += ['namespace %s.R%03d' % (mod, i), '', 'open HA1.GK CHTail.GK %s' % mod, '', 'noncomputable section', '',
                  'abbrev kfR := NPAMM1.FNR.kfQK2 ⟨%d, by decide⟩' % a_, '']
            for j, q in enumerate(r['Q']):
                L.append('def Q%d : CE := %s' % (j, ce_lean(q)))
            L += ['def QL : List CE := [Q0, Q1, Q2, Q3, Q4, Q5, Q6]', 'def Qs : Nat → CE := fun j => QL.getD j (CE.cst 0 0)', '',
                  'def pcL : List Int := %s' % ilist(D['pc']), 'def hL : List Int := %s' % ilist(D['h']),
                  'def cRL : List Int := %s' % ilist(D['cR']), 'def cIL : List Int := %s' % ilist(D['cI']),
                  'def VL : List (List Int) := %s' % ilist2(D['V']), 'def rRL : List Int := %s' % ilist(D['rR']),
                  'def rIL : List Int := %s' % ilist(D['rI']), 'def YL : List (List Int) := %s' % ilist2(D['Y']),
                  'def Y1L : List (List (List Int)) := %s' % ilist3(D['Y1']), '',
                  'def FL : List CE := [%s]' % ',\n  '.join(ce_lean_sh(t) for t in rows), '',
                  'def D : HA1.GK.TM2.KDataT :=', '  { k := %d, n := 7, F := fun r => FL.getD r (CE.cst 0 0),' % KRL,
                  '    pc := fun t => pcL.getD t 0, h := fun t => hL.getD t 0,',
                  '    cR := fun j => cRL.getD j 0, cI := fun j => cIL.getD j 0,', '    V := fun a t => (VL.getD a []).getD t 0,',
                  '    rR := fun j => rRL.getD j 0, rI := fun j => rIL.getD j 0,', '    Y := fun a c => (YL.getD a []).getD c 0,',
                  '    Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0 }', '',
                  'def ellL : List Int := %s' % ilist(r['ell']), 'def ell : Nat → Int := fun a => ellL.getD a 0', '',
                  'def rlL : List Int := %s' % ilist([x[0] for x in rr]), 'def rhL : List Int := %s' % ilist([x[1] for x in rr]),
                  'def ilL : List Int := %s' % ilist([x[2] for x in rr]), 'def ihL : List Int := %s' % ilist([x[3] for x in rr]),
                  'def onL : List Bool := %s' % onl(a_),
                  'def R : NPTL1.PT2.RectZ :=', '  ⟨fun c => onL.getD c false, fun c => rlL.getD c 0, fun c => rhL.getD c 0,',
                  '   fun c => ilL.getD c 0, fun c => ihL.getD c 0⟩', '', 'def KILL : CE := %s' % ce_lean_sh(to_tuple(kill)), '',
                  'theorem kfR_k : kfR.k = 3 := rfl', 'theorem kfR_n : kfR.kd.n = 7 := rfl', '',
                  'theorem cok : ∃ e : Nat → Int, %s.ok D e = true := by' % CERT,
                  '  refine ⟨ell, ?_⟩', '  rw [%s_ok]' % CERT, '  exact %s D ell (by decide +kernel)' % ELLPP, '']
            if K3:
                L += ['theorem ckR : kfR.k ≤ 3 := le_of_eq kfR_k', '']
            else:
                L += ['theorem ckR : kfR.k ≤ 4 := by', '  rw [kfR_k]', '  decide', '']
            L += ['theorem cTs : HRA1.RA.shapeOK D.toKDataA %d D.pc D.h = true := by' % KRL, '  decide +kernel', '',
                  'theorem cTn : D.n = kfR.kd.n := by', '  rw [kfR_n]', '  rfl', '',
                  'theorem cTF : ∀ r < D.n, D.F r = csubst (NPTL1.PT2.shF kfR.k kfR.kd.n %d Qs) (kfR.F r) :=' % KRL,
                  '  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => csubst (NPTL1.PT2.shF 3 7 %d Qs) (kfR.F r)) (by decide +kernel)' % KRL, '',
                  'theorem cnz : %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n %d Qs) kfR.ex) = true ∧' % (CERT, KRL),
                  '    %s.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n %d Qs) kfR.ey) = true :=' % (CERT, KRL),
                  '  ⟨by decide +kernel, by decide +kernel⟩', '',
                  'theorem killEq : csubst (NPTL1.PT2.shF 3 7 %d Qs) (kfR.kill %d) = KILL :=' % (KRL, kc),
                  '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)', '',
                  'theorem kpos : %s D KILL = true := by' % POS, '  decide +kernel', '',
                  'theorem cP : %s.pos D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n %d Qs) (kfR.kill %d)) = true := by' % (CERT, KRL, kc),
                  '  rw [%s_pos, kfR_k, kfR_n, killEq]' % CERT, '  exact kpos', '',
                  'theorem ok : NPAMMW1.PR4.RecOK4NG %s kfR %d Qs D.pc D.h %d D :=' % (CERT, KRL, kc),
                  '  ⟨cok, ckR, cTs, cTn, cTF, cnz, cP⟩', '',
                  'theorem cPh : %s.pos D (csubst (NPTL1.PT2.shF 3 7 %d Qs)' % (CERT, KRL),
                  '    (NPAMM1.FNR.ePh0T (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true := by', '  decide +kernel', '',
                  'theorem rect : NPTL1.PT2.rectOK %s D (NPTL1.PT2.shF kfR.k kfR.kd.n %d Qs) kfR.k kfR.kd.n R = true := by' % (CERT, KRL),
                  '  decide +kernel', '',
                  'theorem qT : NPTL1.PT.qchkK %d D.pc D.h %s' % (KRL, lk('(NPAMMW1.FNR4.LKQ %s %s %s %s %s %s ⟨%d, by decide⟩)' % (
                      qlean(w0), qlean(w1), qlean(q0), qlean(q1), qlean(t0), qlean(t1), a_), not K3)),
                  '    %s = true := by' % lk('(NPAMMW1.FNR4.HKQ %s %s %s %s %s ⟨%d, by decide⟩)' % (
                      qlean(w1), qlean(q0), qlean(q1), qlean(t0), qlean(t1), a_), not K3),
                  '  decide +kernel', '', 'end', '', 'end %s.R%03d' % (mod, i), '']
        txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
        open(os.path.join(base, 'B%d.lean' % b), 'w').write(txt)
    # ---- Lean: the piece
    L = ['\n'.join('import %s.B%d' % (mod, b) for b in range(nb)), '', HDR,
         '/-! # %s.Piece (npamm_kt4_emit_v2): the MM NR piece on order-4 records over w [%s, %s], q [%s, %s], t [%s, %s] -/' % (
             mod, w0, w1, q0, q1, t0, t1), '',
         'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR', '', 'noncomputable section', '',
         'def TL : List KDataT := [%s]' % ', '.join('R%03d.D' % i for i in range(K)),
         'def QsL : List (Nat → CE) := [%s]' % ', '.join('R%03d.Qs' % i for i in range(K)),
         'def RL : List NPTL1.PT2.RectZ := [%s]' % ', '.join('R%03d.R' % i for i in range(K)),
         'def tagL : List (Fin 5) := [%s]' % ', '.join(str(t) for t in tags),
         'def kcL : List Nat := [%s]' % ', '.join(str(r['kc']) for r in recs),
         'def T : Fin %d → KDataT := fun i => TL.getD i.val R000.D' % K,
         'def Qs : Fin %d → Nat → CE := fun i => QsL.getD i.val R000.Qs' % K,
         'def R : Fin %d → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R' % K,
         'def tag : Fin %d → Fin 5 := fun i => tagL.getD i.val 0' % K,
         'def kc : Fin %d → Nat := fun i => kcL.getD i.val 0' % K,
         'def cenT : Fin %d → Nat → Int := fun i => (T i).pc' % K,
         'def widT : Fin %d → Nat → Int := fun i => (T i).h' % K, '',
         'theorem okAll : ∀ i : Fin %d, NPAMMW1.PR4.RecOK4NG %s (kfQK2 (tag i)) %d (Qs i) (cenT i) (widT i) (kc i) (T i) :=' % (
             K, CERT, KRL),
         '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.ok' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cPhAll : ∀ i : Fin %d, %s.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 %d (Qs i))' % (K, CERT, KRL),
          '    (ePh0T (U.cR 0) (U.cI 0) (U.V 0 2) (U.V U.n 2) (U.pc 2) aU)) = true :=', '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.cPh' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem cRAll : ∀ i : Fin %d, NPTL1.PT2.rectOK %s (T i)' % (K, CERT),
          '    (NPTL1.PT2.shF (kfQK2 (tag i)).k (kfQK2 (tag i)).kd.n %d (Qs i)) (kfQK2 (tag i)).k (kfQK2 (tag i)).kd.n (R i) = true :=' % KRL,
          '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.rect' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          'theorem hqTAll : ∀ i : Fin %d, NPTL1.PT.qchkK %d (cenT i) (widT i)' % (K, KRL),
          '    %s' % lk('(NPAMMW1.FNR4.LKQ %s %s %s %s %s %s (tag i))' % tuple(qlean(x) for x in (w0, w1, q0, q1, t0, t1)), not K3),
          '    %s = true :=' % lk('(NPAMMW1.FNR4.HKQ %s %s %s %s %s (tag i))' % tuple(qlean(x) for x in (w1, q0, q1, t0, t1)), not K3),
          '  fun i => match i with']
    L += ['  | ⟨%d, _⟩ => R%03d.qT' % (i, i) for i in range(K)]
    L += ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
          ('def LLst : List Int := %s\ndef DDst : List Int := %s\ndef LL : Nat → Int := fun k => LLst.getD k 0\n'
           'def DD : Nat → Int := fun k => DDst.getD k 0\n' % (ilist([TIE6[k][0] for k in range(6)]), ilist([TIE6[k][1] for k in range(6)]))) if TIE6ON else '',
          'def check (i j : Nat) : Bool :=',
          '  %s (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))' % PAIRFN,
          '    (commQ (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (kfQK2 (tagL.getD j 0)).kd.n',
          ('    (NPAMH1.TQ6.tieQ6 LL DD (tagL.getD i 0) (tagL.getD j 0)) (tieAQ %d (tagL.getD i 0) (tagL.getD j 0))' % KAP) if TIE6ON else
          ('    (tieQ %d %d (tagL.getD i 0) (tagL.getD j 0)) (tieAQ %d (tagL.getD i 0) (tagL.getD j 0))' % (LN, LD, KAP)), '',
          'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '',
          '/-- **the KT4 MM piece** -/',
          'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=',
          '  %s %s %s %s %s %s %s (by decide +kernel)' % ((PIECEFN,) + tuple(qlean(x) for x in (w0, w1, q0, q1, t0, t1))),
          '    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)',
          '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) LL DD (by decide +kernel)' if TIE6ON else
          '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) %d %d (by decide)' % (LN, LD),
          '    (by decide +kernel) %d (by decide +kernel) %d tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll' % (KAP, K),
          '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '',
          'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    txt = '\n'.join(L).replace('\ndef ', '\nnoncomputable def ')
    open(os.path.join(base, 'Piece.lean'), 'w').write(txt)
    rep['modules'] = ['%s.UD' % mod] + ['%s.B%d' % (mod, b) for b in range(nb)] + ['%s.Piece' % mod]
    json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.split('.')[-1]), 'w'), indent=1)
    print('EMITTED %s: K %d U R %.3g aU %d pairs %s modules %s' % (mod, K, R, aU, how, rep['modules']))


K3 = False
MASK = False
KMASK = False
REKILL = False
MAG2 = False
TIE6ON = False
CANONE = False
CANONE_CERT = os.environ.get('CANONE_CERT', 'NPTL1.CO43E.certO43E')
CANONE_CERT_MOD = os.environ.get('CANONE_CERT_MOD', 'NPTL1.CertO43EV1')
TIE6 = {}
TIE6K = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (0, 3): 1, (3, 0): 1, (0, 4): 2, (4, 0): 2, (2, 1): 3, (1, 2): 3,
         (3, 1): 3, (1, 3): 3, (4, 1): 4, (1, 4): 4, (4, 2): 5, (2, 4): 5, (4, 3): 5, (3, 4): 5}

if __name__ == '__main__':
    flags = [x for x in sys.argv[1:] if x.startswith('--')]
    args = [x for x in sys.argv[1:] if not x.startswith('--')]
    for f_ in flags:
        assert f_ in ('--k3', '--mask', '--kmask', '--rekill', '--mag2', '--tie6', '--canonE'), 'unknown flag %s' % f_
    K3 = '--k3' in flags
    MASK = '--mask' in flags
    KMASK = '--kmask' in flags
    REKILL = '--rekill' in flags
    MAG2 = '--mag2' in flags
    TIE6ON = '--tie6' in flags
    CANONE = '--canonE' in flags
    assert (K3 and MAG2) or not CANONE, '--canonE needs --k3 --mag2 (generic-C pieces NPAMMW1.FNR3C.pieceNR5k3m2C / m2tC)'
    assert (K3 and MAG2) or not TIE6ON, '--tie6 needs --k3 --mag2 (NPAMMW1.FNR43T6.pieceNR5kT43m2t)'
    assert K3 or not MAG2, '--mag2 needs --k3 (NPAMMW1.FNR43M2.pieceNR5kT43m2)'
    if K3:
        LKR = 3
    m = args[0]
    {'recs': mode_recs, 'emit': mode_emit}[m](args[1:])

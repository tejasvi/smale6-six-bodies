"""Certificates of order 4 over (w, q, s), T = s^6 (mode_recs), the classes of solutions and the tests that tell two of them apart."""
import fixed_linear as FL
import json
import os
import sys
import time
from fractions import Fraction as Fr
import numpy as np
sys.setrecursionlimit(1000000)
HERE = os.path.dirname(os.path.abspath(__file__))
import npa_kt4_core_v1 as C4
import kt4_ct4p_v1 as CT
import npa_emit_s6f_mp_v2 as F2

E3, G, GA, UTB, SC = F2.E3, F2.G, F2.GA, F2.UTB, F2.SC
HDR = "set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
TM = CT.T2
CFG = F2.CONFIGS["PMF6"]
KEYS = CFG["keys"]
MENU8, MENU13 = F2.MENU8, F2.MENU13
MENUS = {k: CFG["menus"].get(k, MENU8) for k in KEYS}
KK = {k: CFG["kk"].get(k, 3) for k in KEYS}
KW = {k: CFG["kw"].get(k, 6) for k in KEYS}
FAMS = {"A": KEYS[0:5], "B": KEYS[5:9], "R": ["PFeR"]}
SG = [False, False, False, False, True, True, True]
KR = 4
KMARG = 0.02
KEYSE = KEYS[:9] + ["PFe"]
MENUS["PFe"] = MENU8
KK["PFe"] = 3
KW["PFe"] = 6
CFG = dict(CFG, ex=dict(CFG["ex"], PFe=F2.V(5)), ey=dict(CFG["ey"], PFe=F2.V(6)))
FAMS["E"] = ["PFe"]


def to_tuple(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple(to_tuple(x) for x in e[1:])


def tsize(t):
    if t[0] in ('cst', 'var'):
        return 1
    return 1 + sum(tsize(x) for x in t[1:] if isinstance(x, tuple))


_MON = {}


def mon_of(K):
    if K not in _MON:
        import itertools
        mon = sorted(set(m for d in range(4) for m in itertools.product(range(4), repeat=K) if sum(m) == d),
                     key=lambda m: (sum(m), [-x for x in m]))
        _MON[K] = (mon, {d: [i for i, m in enumerate(mon) if sum(m) == d] for d in range(4)})
    return _MON[K]


def q_polyK(zc, pcI, K, maxdeg=3):
    mon, deg = mon_of(K)
    terms = []
    for d in range(2, maxdeg + 1):
        for ix in deg[d]:
            w = zc[ix]
            wr, wi = int(round(w.real * SC)), int(round(w.imag * SC))
            if wr == 0 and wi == 0:
                continue
            t = ('cst', wr, wi)
            for s, e in enumerate(mon[ix]):
                for _ in range(e):
                    t = ('mul', t, ('sub', ('var', s), ('cst', pcI[s], 0)))
            terms.append(t)
    if not terms:
        return ('cst', 0, 0)
    r = terms[0]
    for x in terms[1:]:
        r = ('add', r, x)
    return r


def build_k4(spec, key, zeta, box4, H):
    K, N = 4, 7
    lo, hi = [], []
    for part in box4.split(','):
        a, b = part.split(':')
        lo.append(Fr(a))
        hi.append(Fr(b))
    assert len(lo) == K, ('box4 needs 4 parameters', box4)
    pcF = [(a + b) / 2 for a, b in zip(lo, hi)]
    hF = [(b - a) / 2 for a, b in zip(lo, hi)]
    pc = np.array([float(x) for x in pcF])
    h = np.array([float(x) for x in hF])
    t0 = time.time()
    rows = [to_tuple(r) for r in spec['rows']]
    Kd = G.Kind({'rows': spec['rows'], 'kills': {}, 'ex': ['var', K], 'ey': ['var', K + 1]}, K, N, H)
    z = np.array([complex(float(a), float(b)) for a, b in zeta])
    z0, conv = Kd.newton(pc, z, 40)
    D4, cond = G.make_record(Kd, pc, h, z0, 1e-6)
    _, Jz0, _ = Kd.jac(pc, z0)
    zt, tmonos, tres = C4.TT.taylor(rows, K, N, pc, z0, 3, Jz0)
    coef = zt.T
    mon, _ = mon_of(K)
    assert [tuple(m) for m in tmonos] == [tuple(m) for m in mon] or len(tmonos) == len(mon), 'Taylor monomial order'
    pos = {tuple(m): i for i, m in enumerate(tmonos)}
    pcI = [int(round(float(x) * SC)) for x in pcF]
    Q = [q_polyK([coef[pos[tuple(m)]][j] for m in mon], pcI, K, 3) for j in range(N)]

    def sig(v):
        if v < K:
            return ('var', v)
        if v < K + N:
            return ('add', ('var', v), Q[v - K])
        raise ValueError('row reads var %d' % v)
    memo = {}
    F4 = [C4.subst(f, sig, memo) for f in rows]
    D = {'k': K, 'n': N, 'F': F4, 'pc': list(D4['pc']), 'h': list(D4['h']),
         'cR': [int(round(v.real * SC)) for v in z0], 'cI': [int(round(v.imag * SC)) for v in z0],
         'V': [list(row) for row in D4['V']], 'Y': D4['Y'], 'Y1': list(D4['Y1']), 'rR': [1] * N, 'rI': [1] * N}
    slopes = [[GA.slope3(F4[i], K + j, K + N) for j in range(N)] for i in range(N)]
    hI = list(D['h'])
    yfm = [C4.KT4.P.t4mag(y, hI) for y in C4.KT4.yf4(D)]
    m2 = 2 * N

    def rowq_at(r):
        D['rR'], D['rI'] = r[:N], r[N:]
        _, Mm = C4.T2.parts(D, slopes)
        return [yfm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)], Mm

    def ratio(rq, r):
        return max(min(rq[a] * 10 ** 6 // max(r[a] * SC, 1), 10 ** 30) / 10 ** 6 for a in range(m2))
    ok, best, rq, r = False, None, None, None
    for mg in (1.3, 1.05, 2.0):
        r = [max(2 * yfm[a], 1) for a in range(m2)]
        for _ in range(12):
            rq, Mm = rowq_at(r)
            w = ratio(rq, r)
            if best is None or w < best[0]:
                best = (w, list(r), rq)
            if all(rq[a] < r[a] * SC for a in range(m2)):
                ok = True
                break
            Mf = np.array([[Mm[a][b] / SC for b in range(m2)] for a in range(m2)])
            rho = float(np.max(np.abs(np.linalg.eigvals(Mf))))
            if not np.isfinite(rho) or rho >= 0.999:
                break
            try:
                rn = FL.solve(np.eye(m2) - Mf, mg * np.array([yfm[a] / SC for a in range(m2)]) + 1e-30)
            except np.linalg.LinAlgError:
                break
            if not np.all(np.isfinite(rn)) or np.any(rn <= 0):
                break
            r = [max(int(rn[a] * SC) + 1, 1) for a in range(m2)]
        if ok:
            break
    if not ok:
        r = [max(yfm[a], 1) for a in range(m2)]
        r0 = max(r)
        for _ in range(80):
            rq, Mm = rowq_at(r)
            w = ratio(rq, r)
            if best is None or w < best[0]:
                best = (w, list(r), rq)
            if all(rq[a] < r[a] * SC for a in range(m2)):
                ok = True
                break
            rn = [max(r[a], (105 * rq[a]) // (100 * SC) + 1) for a in range(m2)]
            if max(rn) > 10 ** 8 * r0 or rn == r:
                break
            r = rn
    if ok:
        worst = ratio(rq, r)
        rowq = rq
    else:
        worst, r, rowq = best
    D['rR'], D['rI'] = r[:N], r[N:]
    ell = C4.KT4.ell4(rowq)
    okE = bool(ok and C4.KT4.ellok4(D, slopes, ell))
    return {'meta': {'tool': 'npaRLMP2 build_k4', 'key': key, 'box4': box4, 'cond': cond, 'taylor_resid': tres, 'newton_conv': bool(conv),
                     'secs': round(time.time() - t0, 1), 'layout': 'k = 4 native: var 0 w^6, 1 q^3, 2 s, 3 q^-12; unknowns var 4 + j'},
            'ok_ellOK4': okE, 'ell_worst': worst,
            'D': {f: D[f] for f in ('k', 'n', 'pc', 'h', 'cR', 'cI', 'V', 'rR', 'rI', 'Y', 'Y1')},
            'Q': Q, 'ell': list(ell)}


def shK(t, Q, K):
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < K:
            return ('var', v)
        if v < K + 7:
            return ('add', ('var', KR + (v - K)), Q[v - K])
        return ('cst', 0, 0)
    if op == 'cst':
        return t
    if op in ('add', 'sub', 'mul'):
        return (op, shK(t[1], Q, K), shK(t[2], Q, K))
    return (op, shK(t[1], Q, K))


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


def eRL(K, c, lo):
    return ('sub', ('var', K + c), ('cst', lo, 0))


def eRH(K, c, hi):
    return ('sub', ('cst', hi, 0), ('var', K + c))


def eIL(K, c, lo):
    return ('mul', eSi(False), ('sub', ('var', K + c), ('mul', eSi(True), ('cst', lo, 0))))


def eIH(K, c, hi):
    return ('mul', eSi(False), ('sub', ('mul', eSi(True), ('cst', hi, 0)), ('var', K + c)))


def rect_of(D, Q, pad=8):
    h = list(D['h'])
    rr = []
    for c in range(7):
        e = ('add', ('var', KR + c), Q[c])
        re_, im_ = val4(D, e)
        dr, di = dev(re_, h), dev(im_, h)
        mr, mi = max(pad, dr // 1000), max(pad, di // 1000)
        rr.append([re_[0] - dr - mr, re_[0] + dr + mr, im_[0] - di - mi, im_[0] + di + mi])
    return rr


def rect_ok(D, Q, K, rr):
    for c in range(7):
        lo, hi, il, ih = rr[c]
        for e in (eRL(K, c, lo), eRH(K, c, hi), eIL(K, c, il), eIH(K, c, ih)):
            if not posT4(D, shK(e, Q, K))[0]:
                return False
    return True


def boxes(w0, w1, q0, q1, s0, s1):
    E = 1048576

    def fl(x):
        return Fr(int(x * E) - 1, E)

    def cl(x):
        return Fr(int(x * E) + 2, E)

    def bx(xs):
        return ",".join("%s:%s" % (fl(a), cl(b)) for a, b in xs)
    A = bx([(w0 ** 6, w1 ** 6), (q0 ** 3, q1 ** 3), (s0, s1)])
    B = bx([(w0 ** 2, w1 ** 2), (q0 ** 3, q1 ** 3), (s0, s1)])
    R = bx([(w0 ** 6, w1 ** 6), (q0 ** 3, q1 ** 3), (s0, s1), (1 / q1 ** 12, 1 / q0 ** 12)])
    return {"A": A, "B": B, "R": R, "E": A}


def mode_recs(a):
    gen, seeds = a[0], a[1]
    w0, w1, q0, q1, s0, s1 = [Fr(x) for x in a[2:8]]
    fam, out = a[8], a[9]
    TR = json.load(open(gen))
    BX = boxes(w0, w1, q0, q1, s0, s1)
    S = json.load(open(seeds))
    failfast = os.environ.get('FAILFAST', '0') == '1'
    H = {}
    n = ng = 0
    keys = FAMS[fam]
    sr = os.environ.get('SEEDRANGE', '')
    sra, srb = (int(sr.split(':')[0]), int(sr.split(':')[1])) if sr else (0, 10 ** 9)
    nmatch = 0
    with open(out, 'w') as fo:
        for s in S['seeds']:
            skey = s.get('key')
            key = 'PFeR' if (fam == 'R' and skey == 'PFe') else skey
            if key not in keys:
                continue
            nmatch += 1
            if not (sra <= nmatch - 1 < srb):
                continue
            spec = TR['kinds']['PFe' if key == 'PFeR' else key]
            K = KK[key]
            kills = {kid: to_tuple(spec['kills'][kid]) for kid in MENUS[key] if kid in spec['kills']}
            assert all(k in kills for k in MENUS[key]), ('generator lacks the Lean menu', key, sorted(spec['kills']))
            n += 1
            t_0 = time.time()
            r = {'key': key, 'idx': s['idx'], 'K': K, 'cell': [str(x) for x in (w0, w1, q0, q1, s0, s1)], 'fam': fam,
                 'box': BX[fam], 'tool': 'npaRLMP2 npa_kt4_emit_s6f_mp_v3'}
            try:
                rec = C4.build(spec, key, s['zeta'], BX[fam], H, want_kills=False) if K == 3 else build_k4(spec, key, s['zeta'], BX[fam], H)
                r['ok'] = bool(rec['ok_ellOK4'])
                r['ell_worst'] = rec['ell_worst']
                if r['ok']:
                    D = rec['D']
                    Q = [to_tuple(q) for q in rec['Q']]
                    cands = sorted((tsize(shK(kills[kid], Q, K)), MENUS[key].index(kid), kid) for kid in MENUS[key])
                    best, tried = None, 0
                    for sz, _, kid in cands:
                        pk, mg = posT4(D, shK(kills[kid], Q, K))
                        tried += 1
                        if pk:
                            if mg >= KMARG:
                                best = (kid, mg, sz)
                                break
                            if best is None or mg > best[1]:
                                best = (kid, mg, sz)
                    r['kills_tried'] = tried
                    r['kc'] = MENUS[key].index(best[0]) if best else None
                    if best:
                        r['kill'], r['kill_margin'], r['kill_size'] = best
                    r['nzx'] = bool(nzT4(D, shK(CFG['ex'][key], Q, K)))
                    r['nzy'] = bool(nzT4(D, shK(CFG['ey'][key], Q, K)))
                    rr = rect_of(D, Q)
                    r['rect_ok'] = bool(rect_ok(D, Q, K, rr))
                    r['rect'] = rr
                    r['D'] = D
                    r['Q'] = rec['Q']
                    r['ell'] = rec['ell']
            except Exception as ex_:
                r['ok'] = False
                r['error'] = repr(ex_)[:300]
            r['good'] = bool(r.get('ok') and r.get('kc') is not None and r.get('nzx') and r.get('nzy') and r.get('rect_ok'))
            ng += r['good']
            r['secs'] = round(time.time() - t_0, 1)
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print('seed %s key %s ok %s worst %s kill %s nz %s/%s rect %s good %s secs %s' % (
                s['idx'], key, r.get('ok'), r.get('ell_worst'), r.get('kill'), r.get('nzx'), r.get('nzy'), r.get('rect_ok'), r['good'],
                r['secs']), flush=True)
            if failfast and not r['good']:
                print('FAILFAST %s good %d / %d' % (fam, ng, n), flush=True)
                sys.exit(3)
    print('DONE %s good %d / %d' % (fam, ng, n), flush=True)


def sepC(RA, RB, c, neg):
    a, b = RA[c], RB[c]
    if neg:
        return a[1] < -b[1] or -b[0] < a[0] or a[3] < -b[3] or -b[2] < a[2]
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]
def maxabsR(R, c):
    lo, hi, il, ih = R[c]
    return max(abs(lo), abs(hi)) + max(abs(il), abs(ih))


def minabsR(R, c):
    lo, hi, il, ih = R[c]
    return max(max(max(lo, -hi), 0), max(max(il, -ih), 0))


def pairM(RA, RB, a, b, TT, TA):
    same = a == b
    comm = (lambda c: F2.cmF(CFG, a, b, c))
    if any((same or comm(c)) and sepC(RA, RB, c, False) for c in range(7)) and \
            any((same or comm(c)) and sepC(RA, RB, c, SG[c]) for c in range(7)):
        return 'comm' if not same else 'same'
    t = TT.get((a, b))
    if t is not None:
        c, c2, ln, ld, rev = t
        if ln >= 0 and ld > 0:
            okm = (ln * maxabsR(RB, c2) < ld * minabsR(RA, c)) if rev else (ln * maxabsR(RA, c) < ld * minabsR(RB, c2))
            if okm:
                return 'mag'
    u = TA.get((a, b))
    if u is not None:
        c, c2, kap = u
        if maxabsR(RA, c) + maxabsR(RB, c2) < kap:
            return 'add'
    return None


def ce_lean(t):
    op = t[0]
    if op == 'cst':
        return '(CE.cst (%d) (%d))' % (t[1], t[2])
    if op == 'var':
        return '(CE.var %d)' % t[1]
    if op in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (op, ce_lean(t[1]), ce_lean(t[2]))
    return '(CE.%s %s)' % (op, ce_lean(t[1]))


def ce_lean_shK(t, K):
    op = t[0]
    if op == 'var':
        v = t[1]
        if v < K:
            return '(CE.var %d)' % v
        if v < K + 7:
            return '(CE.add (CE.var %d) Q%d)' % (KR + (v - K), v - K)
        return '(CE.cst 0 0)'
    if op == 'cst':
        return '(CE.cst (%d) (%d))' % (t[1], t[2])
    if op in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (op, ce_lean_shK(t[1], K), ce_lean_shK(t[2], K))
    return '(CE.%s %s)' % (op, ce_lean_shK(t[1], K))


def ilist(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'


def ilist2(xss):
    return '[' + ', '.join(ilist(xs) for xs in xss) + ']'


def ilist3(xsss):
    return '[' + ', '.join(ilist2(xss) for xss in xsss) + ']'


def qlean(x):
    x = Fr(x)
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator


def wr(path, text):
    tmp = path + '.tmp'
    with open(tmp, 'w') as f:
        f.write(text)
    os.replace(tmp, path)


def qchkN(n, cen, wid, L, Hh):
    return all(Fr(cen[t] - wid[t]) <= L[t] * SC and Hh[t] * SC <= Fr(cen[t] + wid[t]) for t in range(n))


def LK4(w0, q0, s0, q1, key):
    L = [w0 ** KW[key], q0 ** 3, s0, (1 / q1 ** 3) ** 4]
    return [L[t] if t < KK[key] else Fr(0) for t in range(4)]


def HK4(w1, q1, s1, q0, key):
    Hh = [w1 ** KW[key], q1 ** 3, s1, (1 / q0 ** 3) ** 4]
    return [Hh[t] if t < KK[key] else Fr(0) for t in range(4)]


def ePh6FUk(k, m, s, cR, cI, V, pc, a):
    ES6, Vv = F2.ES6, F2.V
    eK = ('mul', Vv(1), Vv(1))
    esi = ('cst', 0, SC) if s else ('cst', 0, -SC)
    eW = ('mul', eK, ('add', ('mul', ES6, ES6), ('cst', SC, 0)))
    eM = ('mul', eK, ('mul', ('add', ES6, esi), ('add', ES6, esi)))
    bc = ('add', ('add', ('add', ('mul', ('cst', cR, cI), eK),
                                 ('mul', ('cst', V[0][0], V[1][0]), ('sub', ('mul', eK, F2.eSr(m)), ('mul', ('cst', pc[0], 0), eK)))),
                         ('mul', ('cst', V[0][1], V[1][1]), ('sub', ('cst', SC, 0), ('mul', ('cst', pc[1], 0), eK)))),
          ('mul', ('cst', V[0][2], V[1][2]), ('sub', ('mul', eK, ES6), ('mul', ('cst', pc[2], 0), eK))))
    eCW = ('mul', ('add', ('mul', ES6, ES6), ('cst', SC, 0)), bc)
    d = ('sub', ('mul', eM, Vv(k)), eCW)
    return ('sub', ('mul', ('cst', a, 0), ('mul', eW, eW)), ('mul', d, ('conj', d)))


def u_best(w0, w1, q0, q1, s0, s1, r0, mode='FU'):
    w0, w1, q0, q1, s0, s1 = [Fr(x) for x in (w0, w1, q0, q1, s0, s1)]
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, s0 ** 6]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, s1 ** 6]
    pc = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
    h = []
    for t in range(3):
        c = Fr(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC * F2.phv(CFG["phase"], (r0['D']['pc'][2] / SC) ** 6)
    for _ in range(80):
        f, df = UTB.poly_val(False, sm, rm, Tm, W, *CFG['lab'])
        W -= f / df
    f, df = UTB.poly_val(False, sm, rm, Tm, W, *CFG['lab'])
    g = 1 / df

    def slope(i):
        d = 1e-6 * max([sm, rm, Tm][i], 1e-12)
        a = [sm, rm, Tm]
        b = list(a)
        a[i] += d
        b[i] -= d
        fp, _ = UTB.poly_val(False, a[0], a[1], a[2], W, *CFG['lab'])
        fm, _ = UTB.poly_val(False, b[0], b[1], b[2], W, *CFG['lab'])
        return -((fp - fm) / (2 * d)) / df
    vs = [slope(0), slope(1) if mode == 'FU' else 0j, slope(2)]
    if mode == 'T':
        vs[0] = 0j
    V = [[int(round(v.real * SC)) for v in vs], [int(round(v.imag * SC)) for v in vs]]
    best = (99.0, None)
    R = 0.005
    for _ in range(30):
        Rr = int(R * SC)
        Dd = dict(k=3, n=1, F=[UTB.rowF2(*CFG['rowflags'])], pc=pc, h=h, cR=[int(round(W.real * SC))], cI=[int(round(W.imag * SC))], V=V,
                  rR=[Rr], rI=[Rr], Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
        ok, worst, _ = GA.kcheckA(Dd)
        if worst < best[0]:
            best = (worst, R)
        R *= 1.25
    return best[0], best[1], W


def far_u(recs, w0, w1, q0, q1, s0, s1, rmin, rep):
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, s0 ** 6]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, s1 ** 6]
    pc = [((x + y) * SC) // 2 for x, y in zip(lo, hi)]
    h = []
    for t in range(3):
        c = Fr(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    r0 = next(r for r in recs if r['key'] == CFG['ukey'])
    W = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC * F2.phv(CFG["phase"], (r0['D']['pc'][2] / SC) ** 6)
    for _ in range(80):
        f, df = UTB.poly_val(False, sm, rm, Tm, W, *CFG['lab'])
        dW = -f / df
        W += dW
        if abs(dW) < 1e-18 * max(1, abs(W)):
            break
    f, df = UTB.poly_val(False, sm, rm, Tm, W, *CFG['lab'])
    g = 1 / df
    cRU, cIU = int(round(W.real * SC)), int(round(W.imag * SC))

    def slope(i):
        d = 1e-6 * max([sm, rm, Tm][i], 1e-12)
        a_, b_ = [sm, rm, Tm], [sm, rm, Tm]
        a_[i] += d
        b_[i] -= d
        fp, _ = UTB.poly_val(False, a_[0], a_[1], a_[2], W, *CFG['lab'])
        fm, _ = UTB.poly_val(False, b_[0], b_[1], b_[2], W, *CFG['lab'])
        return -((fp - fm) / (2 * d)) / df
    vS, vRh, vW = slope(0), slope(1), slope(2)
    V = [[int(round(v.real * SC)) for v in (vS, vRh, vW)], [int(round(v.imag * SC)) for v in (vS, vRh, vW)]]
    QQ = [[to_tuple(q) for q in r['Q']] for r in recs]
    spread = 0.0
    for r in recs:
        x = r['rect'][0]
        T6 = (r['D']['pc'][2] / SC) ** 6
        s_r = ((r['D']['pc'][1] / SC) ** 2) * ((r['D']['pc'][0] / SC) ** (1 if KW[r['key']] == 6 else 3))
        ph = F2.phv(CFG["phase"], T6)
        rho = 1 / (r['D']['pc'][1] / SC) ** 2
        cen = W + vS * (s_r - sm) + vRh * (rho - rm) + vW * (T6 - Tm)
        for zr in (x[0], x[1]):
            for zi in (x[2], x[3]):
                spread = max(spread, abs(complex(zr, zi) / SC * ph - cen))
    R = max(spread * 1.5, rmin, 1e-12)
    for it in range(40):
        Rr = int(R * SC)
        aU = (Rr * Rr) // SC
        Dd = dict(k=3, n=1, F=[UTB.rowF2(*CFG['rowflags'])], pc=pc, h=h, cR=[cRU], cI=[cIU], V=V, rR=[Rr], rI=[Rr],
                  Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
        okU, worstU, _ = GA.kcheckA(Dd)
        if not okU:
            rep.setdefault('utry', []).append(['FU', R, False, worstU])
            if it >= 6 and worstU > 1.5 * min(x[3] for x in rep['utry'] if x[2] is False):
                break
            R *= 1.25
            continue
        okph = all(posT4(r['D'], shK(ePh6FUk(3, 1 if KW[r['key']] == 6 else 3, CFG["phase"], cRU, cIU, V, pc, aU), Q, 3))[0] for r, Q in zip(recs, QQ))
        rep.setdefault('utry', []).append(['FU', R, True, worstU, bool(okph)])
        if okph:
            rep['U'] = {'mode': 'FU', 'W': [W.real, W.imag], 'dWdS': [vS.real, vS.imag], 'dWdrho': [vRh.real, vRh.imag], 'dWdT': [vW.real, vW.imag], 'R': R,
                        'aU': aU, 'pc': pc, 'h': h, 'spread': spread}
            return Dd, aU, R, pc, cRU, cIU
        R *= 1.25
    return None
